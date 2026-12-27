/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Basic
public import TauCeti.NumberTheory.IntegralLattice.Dyadic.Symbol.JordanSplitting
public import TauCeti.NumberTheory.IntegralLattice.JordanSplitting
public import TauCeti.NumberTheory.IntegralLattice.Symbol.Excess
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.Squares
import TauCeti.RingTheory.Henselian.Basic

/-!
# The genus symbol determines the genus

The genus symbol of a nondegenerate integral lattice `L` (Conway–Sloane) is the family of its
`p`-adic symbols at the primes `p ∣ 2 · det L`. At an odd prime `p` this is the symbol
`TauCeti.IntegralLattice.oddPadicSymbol L p` of any Jordan splitting of the localization
`L_p = ℤ_p ⊗[ℤ] L`, the ranks and Legendre signs of its constituents; it does not depend on the
splitting (`TauCeti.IntegralLattice.oddPadicSymbol_eq`) and classifies `L_p` up to isometry
(`TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_oddPadicSymbol_eq`). At `p = 2` it is the
`2`-adic symbol of a Jordan splitting of `L_2` (`TauCeti.TwoAdicSymbol`), which depends on the
splitting, but only up to sign walking and oddity fusion.

The main theorem, `TauCeti.IntegralLattice.sameGenus_iff_oddPadicSymbol_eq_and_eqvGen_move`, says
that two lattices of the same nonzero determinant lie in one genus exactly when they have the same
signature, the same `p`-adic symbol at every odd prime `p ∣ det L`, and `2`-adic symbols related by
sign walking and oddity fusion. It combines the reduction of the genus to the primes dividing
`2 · det L` (`TauCeti.IntegralLattice.sameGenus_iff_localIntegralForm_equivalent_primeFactors`) with
the local classifications by symbols, at odd primes
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_oddPadicSymbol_eq`) and at `2`
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_iff_eqvGen_move`).

For example, at an odd prime `p` the rank-one lattice `⟨p ^ i * u⟩` with `p ∤ u` has one
constituent, of rank one and scale `p ^ i`, whose sign is the Legendre symbol `(u | p)`
(`TauCeti.IntegralLattice.oddPadicSymbol_rankOne_pow_mul_ranks`,
`TauCeti.IntegralLattice.oddPadicSymbol_rankOne_pow_mul_sign_eq_true_iff`). So `⟨1⟩` and `⟨2⟩` have
different `3`-adic symbols, and `⟨1⟩` and `⟨4⟩` the same one.

## Main definitions

* `TauCeti.IntegralLattice.oddPadicSymbol`: the `p`-adic symbol of an integral lattice at an odd
  prime `p`.
* `TauCeti.IntegralLattice.oddPadicExcess`: its excess modulo eight, the odd-prime contribution
  to the oddity formula.

## Main results

* `TauCeti.IntegralLattice.oddPadicSymbol_eq`: the symbol of a lattice is that of any Jordan
  splitting of its localization.
* `TauCeti.IntegralLattice.localIntegralForm_equivalent_iff_oddPadicSymbol_eq`: at an odd prime,
  the localizations of two nondegenerate lattices are isometric exactly when their symbols agree.
* `TauCeti.IntegralLattice.SameGenus.oddPadicSymbol_eq`: the symbols are genus invariants.
* `TauCeti.IntegralLattice.oddPadicSymbol_rankOne_pow_mul_ranks`,
  `TauCeti.IntegralLattice.oddPadicSymbol_rankOne_pow_mul_sign_eq_true_iff`: the symbol of a
  rank-one lattice.
* `TauCeti.IntegralLattice.sameGenus_iff_oddPadicSymbol_eq_and_eqvGen_move`: the genus symbol
  determines the genus.
* `TauCeti.IntegralLattice.oddPadicExcess_eq_zero_of_not_dvd_determinant`: only primes dividing
  the determinant can contribute to the excess.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 15, §7.
* O. T. O'Meara, *Introduction to Quadratic Forms*, 92:2 and §102A.
-/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

open Classical in
/-- **The `p`-adic symbol of an integral lattice at an odd prime `p`.** This is the symbol of any
Jordan splitting of the localization `ℤ_p ⊗[ℤ] L` (`TauCeti.IntegralLattice.oddPadicSymbol_eq`);
such a splitting exists whenever `L` is nondegenerate
(`TauCeti.IntegralLattice.exists_isJordanSplitting_localIntegralForm`). If there is none, the symbol
is the empty symbol. At `p = 2` the value is not an invariant of `L`; the `2`-adic symbol
`TauCeti.TwoAdicSymbol` replaces it. -/
noncomputable def oddPadicSymbol (L : IntegralLattice V) (p : ℕ) [Fact p.Prime] :
    OddPadicSymbol :=
  if h : ∃ N, (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N then
    h.choose_spec.oddPadicSymbol
  else 0

variable {p : ℕ} [Fact p.Prime]

/-- At an odd prime, the `p`-adic symbol of a lattice is the symbol of any Jordan splitting of its
localization. -/
theorem oddPadicSymbol_eq {L : IntegralLattice V} (hp : p ≠ 2)
    {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N) :
    L.oddPadicSymbol p = hN.oddPadicSymbol := by
  have h : ∃ N, (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N := ⟨N, hN⟩
  rw [oddPadicSymbol, dite_eq_left h]
  exact h.choose_spec.oddPadicSymbol_eq_of_equivalent hN (L.isSymm_localIntegralForm p)
    (L.isSymm_localIntegralForm p) (PadicInt.isUnit_two hp) PadicInt.irreducible_p.ne_zero
    PadicInt.irreducible_p.not_isUnit (.refl _)

/-- Without a Jordan splitting of the localization, the `p`-adic symbol is the empty symbol. -/
theorem oddPadicSymbol_eq_zero_of_forall_not_isJordanSplitting {L : IntegralLattice V}
    (h : ∀ N, ¬(L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N) :
    L.oddPadicSymbol p = 0 := by
  classical
  rw [oddPadicSymbol, dite_eq_right_iff]
  exact fun ⟨N, hN⟩ ↦ (h N hN).elim

/-- A lattice of determinant zero has the empty `p`-adic symbol, since its localization at `p` has
no Jordan splitting (`TauCeti.IntegralLattice.determinant_ne_zero_of_isJordanSplitting`). -/
theorem oddPadicSymbol_eq_zero_of_determinant_eq_zero {L : IntegralLattice V}
    (hdet : L.determinant = 0) : L.oddPadicSymbol p = 0 :=
  oddPadicSymbol_eq_zero_of_forall_not_isJordanSplitting fun _ hN ↦
    determinant_ne_zero_of_isJordanSplitting hN PadicInt.irreducible_p.ne_zero hdet

/-- The ranks recorded by the chosen symbol are the ranks of any Jordan splitting.
Unlike its signs, this statement also holds at two. -/
theorem oddPadicSymbol_ranks_eq (L : IntegralLattice V)
    {N : ℕ → Submodule ℤ_[p] (L.LocalCarrier p)}
    (hN : (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N) :
    (L.oddPadicSymbol p).ranks = hN.ranks := by
  have h : ∃ N, (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N := ⟨N, hN⟩
  rw [oddPadicSymbol, dite_eq_left h,
    LinearMap.BilinForm.IsJordanSplitting.oddPadicSymbol_ranks]
  ext i
  simp only [LinearMap.BilinForm.IsJordanSplitting.ranks_apply]
  exact h.choose_spec.finrank_eq hN PadicInt.irreducible_p.ne_zero
    PadicInt.irreducible_p.not_isUnit i

/-- **The `p`-adic symbol is a local invariant.** At an odd prime, lattices with isometric
localizations have the same `p`-adic symbol. -/
theorem oddPadicSymbol_eq_of_equivalent {L : IntegralLattice V} {M : IntegralLattice W}
    (hp : p ≠ 2) (h : (L.localIntegralForm p).Equivalent (M.localIntegralForm p)) :
    L.oddPadicSymbol p = M.oddPadicSymbol p := by
  obtain ⟨e⟩ := id h
  by_cases hL : ∃ N, (L.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N
  · obtain ⟨N, hN⟩ := hL
    rw [oddPadicSymbol_eq hp hN, oddPadicSymbol_eq hp (hN.map_isometryEquiv e)]
    exact hN.oddPadicSymbol_eq_of_equivalent _ (L.isSymm_localIntegralForm p)
      (M.isSymm_localIntegralForm p) (PadicInt.isUnit_two hp) PadicInt.irreducible_p.ne_zero
      PadicInt.irreducible_p.not_isUnit h
  · have hM : ¬∃ N, (M.localIntegralForm p).IsJordanSplitting (p : ℤ_[p]) N := fun ⟨N, hN⟩ ↦
      hL ⟨_, hN.map_isometryEquiv e.symm⟩
    rw [oddPadicSymbol, oddPadicSymbol, dite_eq_right hL, dite_eq_right hM]

/-- **Classification of localizations by `p`-adic symbols.** At an odd prime `p`, the localizations
of two nondegenerate integral lattices are isometric exactly when the lattices have the same
`p`-adic symbol. -/
theorem localIntegralForm_equivalent_iff_oddPadicSymbol_eq {L : IntegralLattice V}
    {M : IntegralLattice W} (hp : p ≠ 2) (hL : L.form.Nondegenerate) (hM : M.form.Nondegenerate) :
    (L.localIntegralForm p).Equivalent (M.localIntegralForm p) ↔
      L.oddPadicSymbol p = M.oddPadicSymbol p := by
  obtain ⟨N, hN⟩ := L.exists_isJordanSplitting_localIntegralForm p hL
  obtain ⟨N', hN'⟩ := M.exists_isJordanSplitting_localIntegralForm p hM
  rw [oddPadicSymbol_eq hp hN, oddPadicSymbol_eq hp hN']
  exact hN.equivalent_iff_oddPadicSymbol_eq hN' (L.isSymm_localIntegralForm p)
    (M.isSymm_localIntegralForm p) (PadicInt.isUnit_two hp) PadicInt.irreducible_p.ne_zero
    PadicInt.irreducible_p.not_isUnit

/-- **The `p`-adic symbols are genus invariants.** Lattices in one genus have the same `p`-adic
symbol at every odd prime `p`. -/
theorem SameGenus.oddPadicSymbol_eq {L : IntegralLattice V} {M : IntegralLattice W}
    (hp : p ≠ 2) (h : L.SameGenus M) : L.oddPadicSymbol p = M.oddPadicSymbol p :=
  oddPadicSymbol_eq_of_equivalent hp (h.localIntegralForm_equivalent p)

/-- The excess modulo eight of the `p`-adic symbol of a lattice at an odd prime `p`.
It is the contribution of `p` to the global oddity formula. As with `oddPadicSymbol`,
the value at `p = 2` is not asserted to be an invariant. -/
noncomputable def oddPadicExcess (L : IntegralLattice V) (p : ℕ) [Fact p.Prime] : ZMod 8 :=
  (L.oddPadicSymbol p).excess p

/-- The excess is computed from the local symbol. -/
theorem oddPadicExcess_def (L : IntegralLattice V) (p : ℕ) [Fact p.Prime] :
    L.oddPadicExcess p = (L.oddPadicSymbol p).excess p :=
  (rfl)

/-- The excess at an odd prime is invariant under local integral isometry. -/
theorem oddPadicExcess_eq_of_equivalent {L : IntegralLattice V} {M : IntegralLattice W}
    (hp : p ≠ 2) (h : (L.localIntegralForm p).Equivalent (M.localIntegralForm p)) :
    L.oddPadicExcess p = M.oddPadicExcess p := by
  rw [oddPadicExcess_def, oddPadicExcess_def, oddPadicSymbol_eq_of_equivalent hp h]

/-- Lattices in one genus have the same excess at every odd prime. -/
theorem SameGenus.oddPadicExcess_eq {L : IntegralLattice V} {M : IntegralLattice W}
    (hp : p ≠ 2) (h : L.SameGenus M) : L.oddPadicExcess p = M.oddPadicExcess p :=
  oddPadicExcess_eq_of_equivalent hp (h.localIntegralForm_equivalent p)

/-- At a prime not dividing the determinant the only constituent is unimodular, so the
excess computed from the symbol is zero. In particular, only the odd prime divisors of
a nonzero determinant contribute to the oddity formula. -/
theorem oddPadicExcess_eq_zero_of_not_dvd_determinant (L : IntegralLattice V)
    (hdet : ¬(p : ℤ) ∣ L.determinant) : L.oddPadicExcess p = 0 := by
  have hmod : (L.localIntegralForm p).IsModular ((p : ℤ_[p]) ^ 0) := by
    simpa using L.isModular_one_localIntegralForm_of_isUnit_determinant p
      (PadicInt.isUnit_intCast_iff.mpr hdet)
  have hr := L.oddPadicSymbol_ranks_eq hmod.isJordanSplitting
  rw [hmod.ranks_isJordanSplitting] at hr
  rw [oddPadicExcess_def, OddPadicSymbol.excess_eq_of_ranks_eq_single hr]
  simp

/-- **The `p`-adic symbol of `⟨p ^ i * u⟩`.** At an odd prime `p`, the rank-one lattice
`⟨p ^ i * u⟩` with `p ∤ u` has a single constituent, of rank one and scale `p ^ i`. -/
theorem oddPadicSymbol_rankOne_pow_mul_ranks (hp : p ≠ 2) (i : ℕ) {u : ℤ}
    (hu : ¬(p : ℤ) ∣ u) :
    ((rankOne ((p : ℤ) ^ i * u)).oddPadicSymbol p).ranks = Finsupp.single i 1 := by
  have hmod := isModular_localIntegralForm_rankOne_pow_mul p i hu
  rw [oddPadicSymbol_eq hp hmod.isJordanSplitting,
    LinearMap.BilinForm.IsJordanSplitting.oddPadicSymbol_ranks, hmod.ranks_isJordanSplitting,
    Module.finrank_baseChange, finrank_rankOne]

/-- **The sign of `⟨p ^ i * u⟩`.** At an odd prime `p`, the constituent of the rank-one lattice
`⟨p ^ i * u⟩` with `p ∤ u` has the Legendre symbol `(u | p)` as its sign. -/
theorem oddPadicSymbol_rankOne_pow_mul_sign_eq_true_iff (hp : p ≠ 2) (i : ℕ) {u : ℤ}
    (hu : ¬(p : ℤ) ∣ u) {j : ℕ} :
    ((rankOne ((p : ℤ) ^ i * u)).oddPadicSymbol p).sign j = true ↔
      j = i ∧ legendreSym p u = -1 := by
  have hmod := isModular_localIntegralForm_rankOne_pow_mul p i hu
  have hu' : IsUnit (u : ℤ_[p]) := PadicInt.isUnit_intCast_iff.mpr hu
  -- The unimodular rescaling has Gram matrix `(u)` in the base change of a basis.
  let b := (Module.finBasisOfFinrankEq ℤ _ (finrank_rankOne ((p : ℤ) ^ i * u))).baseChange ℤ_[p]
  let C := Matrix.toBilin b (Matrix.of fun _ _ ↦ (u : ℤ_[p]))
  have hC : (p : ℤ_[p]) ^ i • C = (rankOne ((p : ℤ) ^ i * u)).localIntegralForm p :=
    LinearMap.BilinForm.ext_basis b fun j k ↦ by
      simp only [C, b, LinearMap.smul_apply, Matrix.toBilin_apply_basis,
        localIntegralForm_baseChange_apply_of_unique, rankOne_determinant]
      simp
  have hdet : (C.toMatrix b).det = u := by simp [C, Matrix.det_unique]
  rw [oddPadicSymbol_eq hp hmod.isJordanSplitting,
    hmod.oddPadicSymbol_sign_eq_true_iff (mem_nonZeroDivisors_of_ne_zero
      PadicInt.irreducible_p.ne_zero) hC b, hdet, PadicInt.isSquare_iff_isSquare_toZMod hp hu',
    legendreSym.eq_neg_one_iff, map_intCast]

/-- The excess of a rank-one lattice `⟨p ^ i * u⟩` at an odd prime `p` with `p ∤ u`.
The extra four occurs precisely at nonsquare scale and negative Legendre sign. -/
theorem oddPadicExcess_rankOne_pow_mul (hp : p ≠ 2) (i : ℕ) {u : ℤ}
    (hu : ¬(p : ℤ) ∣ u) :
    (rankOne ((p : ℤ) ^ i * u)).oddPadicExcess p = (p : ZMod 8) ^ i - 1 +
      if Odd i ∧ legendreSym p u = -1 then 4 else 0 := by
  rw [oddPadicExcess_def, OddPadicSymbol.excess_eq_of_ranks_eq_single
    (oddPadicSymbol_rankOne_pow_mul_ranks hp i hu)]
  simp only [Nat.cast_one, one_mul,
    oddPadicSymbol_rankOne_pow_mul_sign_eq_true_iff hp i hu, true_and]

/-- The `3`-excess of `⟨3⟩` is two. -/
theorem oddPadicExcess_rankOne_three : (rankOne 3).oddPadicExcess 3 = 2 := by
  have h := oddPadicExcess_rankOne_pow_mul (p := 3) (by decide) 1 (u := 1) (by norm_num)
  norm_num at h
  exact h

/-- The `3`-excess of `⟨6⟩` is six: its scale-three constituent has negative sign,
and contributes the correction of four. -/
theorem oddPadicExcess_rankOne_six_at_three : (rankOne 6).oddPadicExcess 3 = 6 := by
  have h := oddPadicExcess_rankOne_pow_mul (p := 3) (by decide) 1 (u := 2) (by norm_num)
  rw [legendreSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight] at h
  norm_num at h
  exact h

/-- **The genus symbol determines the genus.** Let `L` and `M` be integral lattices of the same
nonzero determinant, and let `N` and `N'` be Jordan splittings of their dyadic localizations. Then
`L` and `M` lie in one genus if and only if they have the same signature, the same `p`-adic symbol
at every odd prime `p` dividing the determinant, and `2`-adic symbols related by sign walking and
oddity fusion. -/
theorem sameGenus_iff_oddPadicSymbol_eq_and_eqvGen_move {L : IntegralLattice V}
    {M : IntegralLattice W} (hdet : L.determinant = M.determinant) (hdet0 : L.determinant ≠ 0)
    {N : ℕ → Submodule ℤ_[2] (L.LocalCarrier 2)} {N' : ℕ → Submodule ℤ_[2] (M.LocalCarrier 2)}
    (hN : (L.localIntegralForm 2).IsJordanSplitting 2 N)
    (hN' : (M.localIntegralForm 2).IsJordanSplitting 2 N') :
    L.SameGenus M ↔ L.signature = M.signature ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ L.determinant.natAbs.primeFactors → p ≠ 2 →
        L.oddPadicSymbol p = M.oddPadicSymbol p) ∧
      Relation.EqvGen TwoAdicSymbol.Move (hN.twoAdicSymbol (L.isSymm_localIntegralForm 2))
        (hN'.twoAdicSymbol (M.isSymm_localIntegralForm 2)) := by
  have hL : L.form.Nondegenerate := L.determinant_ne_zero_iff.mp hdet0
  have hM : M.form.Nondegenerate := M.determinant_ne_zero_iff.mp (hdet ▸ hdet0)
  have hn : L.determinant.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hdet0
  -- The primes dividing `2 · |det L|` are `2` and the primes dividing `det L`.
  have hprimes : (2 * L.determinant.natAbs).primeFactors =
      insert 2 L.determinant.natAbs.primeFactors := by
    rw [Nat.primeFactors_mul two_ne_zero hn, Nat.prime_two.primeFactors, Finset.insert_eq]
  rw [sameGenus_iff_localIntegralForm_equivalent_primeFactors L M hdet hdet0, hprimes,
    ← hN.equivalent_iff_eqvGen_move _ hN' _]
  refine and_congr_right' ⟨fun h ↦ ⟨fun p _ hp hp2 ↦
    (localIntegralForm_equivalent_iff_oddPadicSymbol_eq hp2 hL hM).mp
      (h p (Finset.mem_insert_of_mem hp)), h 2 (Finset.mem_insert_self _ _)⟩,
    fun ⟨hodd, h2⟩ p _ hp ↦ ?_⟩
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact h2
  · by_cases hp2 : p = 2
    · subst hp2
      exact h2
    · exact (localIntegralForm_equivalent_iff_oddPadicSymbol_eq hp2 hL hM).mpr (hodd p hp hp2)

end TauCeti.IntegralLattice
