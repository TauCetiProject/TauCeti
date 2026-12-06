/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basis
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Combinatorics.Young.Diagram

/-!
# Positivity and factorial upper bound for the jet (Fock) self-pairing of bideterminants

On the polynomial model of dual Weyl modules, `MvPolynomial.jetPairing` serves as the Fock
(contravariant) pairing. Positivity and explicit size bounds for the self-pairing of bideterminants
supply the denominator positivity and growth estimates needed in Gram-matrix and integrality bounds
for dual Weyl modules.

For a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`, the highest-weight
bideterminant `v_μ := bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN))` is
nonzero over any nontrivial commutative ring (`bideterminant_highestWeight_ne_zero`), so its jet
self-pairing is strictly positive over any commutative linearly ordered strict ordered ring
(`TauCeti.DualWeylModule.jetPairing_bideterminant_highestWeight_pos`). Moreover, expanding the
column minors of any filling `T` over permutations (`bideterminant_eq_sum_monomial`) bounds the jet
self-pairing of `bideterminant R μ hμ T` by `(μ.card ! : R) ^ 3`
(`TauCeti.DualWeylModule.jetPairing_bideterminant_self_le_factorial_cube`), and hence by
`((L : R) ^ L) ^ 3` whenever `μ.card ≤ L`
(`TauCeti.DualWeylModule.jetPairing_bideterminant_self_le_pow_three`).

## Main results

* `TauCeti.DualWeylModule.jetPairing_bideterminant_highestWeight_pos`: `0 < jetPairing v_μ v_μ`.
* `TauCeti.DualWeylModule.jetPairing_bideterminant_self_le_factorial_cube`: self-pairing
  `≤ (μ.card ! : R) ^ 3`.
* `TauCeti.DualWeylModule.jetPairing_bideterminant_self_le_pow_three`: self-pairing
  `≤ ((L : R) ^ L) ^ 3` for `μ.card ≤ L`.

## References

* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003): the contravariant form on Weyl modules.

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), `src/Lib/GLn/SchurModule/WeylKernel.lean` (`New.hookNumber_pos`,
`New.fockPairing_tableauPoly_le`, `New.hookNumber_le`), for multi-coloured tableaux over `ℤ`.
-/

public section

open MvPolynomial Finset Nat

namespace TauCeti

namespace DualWeylModule

variable {R : Type*} {N n : ℕ}

variable (R) in
/-- **Positivity of the jet self-pairing of the highest-weight bideterminant.** Over any
commutative linearly ordered strict ordered ring, `0 < jetPairing v_μ v_μ`. -/
theorem jetPairing_bideterminant_highestWeight_pos [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    0 < jetPairing (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)))
      (bideterminant R μ hμ (ssytFilling (BoundedSSYT.highestWeight μ hN)) :
        MvPowerSeries (Fin N × Fin n) R) :=
  jetPairing_self_pos (bideterminant_highestWeight_ne_zero R μ hN hμ)

variable (R) in
/-- **Factorial cube upper bound.** Over any commutative partially ordered ring, the jet
self-pairing of `bideterminant R μ hμ T` is at most `(μ.card ! : R) ^ 3`. -/
theorem jetPairing_bideterminant_self_le_factorial_cube [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    jetPairing (bideterminant R μ hμ T)
      (bideterminant R μ hμ T : MvPowerSeries (Fin N × Fin n) R) ≤ (μ.card ! : R) ^ 3 := by
  classical
  let S : Type := ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j))
  -- Count the terms in the permutation expansion: `|S| = ∏ j, (μ.colLen j)! ≤ (μ.card)!`.
  have hcard : ∑ j : Fin (μ.rowLen 0), μ.colLen j = μ.card := by
    simpa [Fin.sum_univ_eq_sum_range] using
      (YoungDiagram.card_eq_sum_range_rowLen μ.transpose le_rfl).symm
  have hS : (Fintype.card S : R) ≤ (μ.card ! : R) := Nat.mono_cast <| by
    simpa [S, Fintype.card_perm, hcard] using Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.prod_factorial_dvd_factorial_sum Finset.univ fun j : Fin (μ.rowLen 0) ↦ μ.colLen j)
  -- Expand both factors and bound each monomial pair by `(μ.card)!`.
  rw [bideterminant_eq_sum_monomial R μ hμ T, map_sum, LinearMap.sum_apply]
  simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  calc ∑ s : S, ∑ t : S,
        jetPairing (monomial (bideterminantExponent μ hμ T s) ((bideterminantSign μ s : ℤ) : R))
          (MvPolynomial.coeToMvPowerSeries.ringHom
            (monomial (bideterminantExponent μ hμ T t) ((bideterminantSign μ t : ℤ) : R)))
    _ ≤ ∑ _s : S, ∑ _t : S, (μ.card ! : R) :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ by
        rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, ← degree_bideterminantExponent μ hμ T s]
        exact jetPairing_monomial_monomial_le _ _ _ _
    _ = (Fintype.card S : R) * (Fintype.card S : R) * (μ.card ! : R) := by simp [mul_assoc]
    _ ≤ (μ.card ! : R) ^ 3 := by
      rw [pow_three, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hS hS (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

variable (R) in
/-- **Polynomial-exponential upper bound.** If `μ.card ≤ L`, then for every filling `T` of `μ`, the
jet self-pairing of `bideterminant R μ hμ T` is at most `((L : R) ^ L) ^ 3`. -/
theorem jetPairing_bideterminant_self_le_pow_three [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) {L : ℕ} (hL : μ.card ≤ L) :
    jetPairing (bideterminant R μ hμ T)
      (bideterminant R μ hμ T : MvPowerSeries (Fin N × Fin n) R) ≤ ((L : R) ^ L) ^ 3 := by
  have hfac : (μ.card ! : R) ≤ (L : R) ^ L := by
    rw [← Nat.cast_pow]
    exact Nat.mono_cast ((Nat.factorial_le hL).trans (Nat.factorial_le_pow L))
  exact (jetPairing_bideterminant_self_le_factorial_cube R μ hμ T).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hfac 3)

end DualWeylModule

end TauCeti
