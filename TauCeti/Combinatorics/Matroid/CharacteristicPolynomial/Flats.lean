/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.CharPoly
public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Basic
public import TauCeti.Combinatorics.Matroid.Flat.Mobius
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Matroid.Flat.Interval

/-!
# The characteristic polynomial as a sum over flats

For a finite loopless matroid `M`, the signs of all ground subsets with closure `F` sum to the
Möbius value `μ(⊥, F)` in the lattice of flats (`Matroid.Flat.mu_bot_eq_sum`). Since closure
preserves rank, each flat contributes `μ(⊥, F) X^(r(M) - r(F))` to the polynomial
(`Matroid.characteristicPolynomial_eq_sum_flats`). So the polynomial of `M` is the characteristic
polynomial `TauCeti.charPoly` of the lattice of flats, graded by the rank
(`Matroid.characteristicPolynomial_eq_charPoly_flat`). In particular it depends only on the lattice
of flats (`Matroid.characteristicPolynomial_eq_of_orderIso`), and it is monic of degree the rank of
`M` (`Matroid.monic_characteristicPolynomial`, `Matroid.natDegree_characteristicPolynomial`).

For a matroid consisting of a single loop, the two subsets cancel in Whitney's sum, whereas
the only flat contributes one to the sum over flats.

## References

* H. Whitney, *A logical expansion in mathematics* (1932), for the graph expansion.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, §7.7.1,
  for the matroid characteristic polynomial.
* R. P. Stanley, *An introduction to hyperplane arrangements*, equation (22), p. 34,
  for the definition by a sum over flats.
-/

public section

open Finset Polynomial

namespace Matroid

variable {α : Type*} (M : Matroid α) [M.Finite]

/-- The characteristic polynomial of a finite loopless matroid as a sum over its flats,
with each flat weighted by the Möbius function from the bottom flat. -/
theorem characteristicPolynomial_eq_sum_flats [M.Loopless] [DecidableEq M.Flat] :
    M.characteristicPolynomial =
      ∑ F ∈ Icc (⊥ : M.Flat) ⊤,
        C (IncidenceAlgebra.mu ℤ ⊥ F) * X ^ (M.eRank.toNat - (M.eRk F).toNat) := by
  rw [characteristicPolynomial_eq_sum, ← sum_fiberwise_of_maps_to
    (t := Icc (⊥ : M.Flat) ⊤) (g := fun A : Finset α ↦ Flat.closure M A)
    (fun _ _ ↦ mem_Icc.mpr ⟨bot_le, le_top⟩)]
  refine sum_congr rfl fun F _ ↦ ?_
  rw [F.mu_bot_eq_sum, map_sum, sum_mul]
  refine sum_congr rfl fun A hA ↦ ?_
  -- Replacing F by the closure of A leaves the rank of A unchanged.
  simp [← (mem_filter.mp hA).2]

/-- The characteristic polynomial of a finite loopless matroid is the characteristic polynomial of
its lattice of flats, graded by the rank. -/
theorem characteristicPolynomial_eq_charPoly_flat [M.Loopless] [Fintype M.Flat] :
    M.characteristicPolynomial = TauCeti.charPoly M.Flat := by
  classical
  rw [characteristicPolynomial_eq_sum_flats, TauCeti.charPoly_def, Icc_bot_top]
  simp only [Flat.grade_eq_toNat_eRk, Flat.coe_top, eRk_ground]

/-- The characteristic polynomial of a finite loopless matroid is monic. -/
theorem monic_characteristicPolynomial [M.Loopless] : M.characteristicPolynomial.Monic := by
  have := Fintype.ofFinite M.Flat
  rw [characteristicPolynomial_eq_charPoly_flat]
  exact TauCeti.monic_charPoly _

/-- The degree of the characteristic polynomial of a finite loopless matroid is the rank. -/
@[simp]
theorem natDegree_characteristicPolynomial [M.Loopless] :
    M.characteristicPolynomial.natDegree = M.eRank.toNat := by
  have := Fintype.ofFinite M.Flat
  rw [characteristicPolynomial_eq_charPoly_flat, TauCeti.natDegree_charPoly]
  simp [Flat.grade_eq_toNat_eRk]

/-- The characteristic polynomial of a loopless matroid depends only on its lattice of flats. -/
theorem characteristicPolynomial_eq_of_orderIso {β : Type*} {M : Matroid α} {N : Matroid β}
    [M.Finite] [N.Finite] [M.Loopless] [N.Loopless] (e : M.Flat ≃o N.Flat) :
    M.characteristicPolynomial = N.characteristicPolynomial := by
  classical
  rw [characteristicPolynomial_eq_sum_flats, characteristicPolynomial_eq_sum_flats]
  refine sum_equiv e.toEquiv (by simp) fun F _ ↦ ?_
  rw [RelIso.coe_fn_toEquiv, Flat.eRk_orderIso_apply, Flat.eRank_eq_of_orderIso e,
    ← map_bot e, e.mu_map]

end Matroid
