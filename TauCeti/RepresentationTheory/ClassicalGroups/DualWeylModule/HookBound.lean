/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Basic
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Combinatorics.Young.Diagram

/-!
# Positivity and factorial upper bound for the Fock pairing of bideterminants

For a Young diagram `μ` with `μ.colLen 0 ≤ N` and `μ.colLen 0 ≤ n`, the canonical highest-weight
filling `TauCeti.DualWeylModule.highestFilling μ hN` places row index `i` in every cell `(i, j)`.
Its bideterminant `v_μ = bideterminant R μ hμ (highestFilling μ hN)` evaluates to `1` at `δ_{i,j}`,
so `MvPolynomial.jetPairing v_μ v_μ > 0` over any commutative linearly ordered strict ordered ring.
Expanding the column minors of any filling `T` over permutations bounds the self-pairing by
`(μ.card ! : R) ^ 3`, and hence by `((L : R) ^ L) ^ 3` whenever `μ.card ≤ L`.

## Main definitions

* `TauCeti.DualWeylModule.highestFilling`: canonical filling of `μ` placing row `i` in `(i, j)`.

## Main results

* `TauCeti.DualWeylModule.val_highestFilling`: coercion of `highestFilling` to `ℕ`.
* `TauCeti.DualWeylModule.eval_bideterminant_highestFilling`: `v_μ` evaluates to `1` at `δ_{i,j}`.
* `TauCeti.DualWeylModule.bideterminant_highestFilling_ne_zero`: `v_μ ≠ 0`.
* `TauCeti.DualWeylModule.jetPairing_bideterminant_highestFilling_pos`: `0 < jetPairing v_μ v_μ`.
* `TauCeti.DualWeylModule.bideterminant_eq_sum_monomial`: permutation expansion of `bideterminant`.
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

namespace TauCeti

namespace DualWeylModule

open MvPolynomial Finset Nat

variable {R : Type*} {N n : ℕ}

/-- The canonical highest-weight filling of `μ`: cell `(i, j)` gets its row index `i : Fin N`. -/
def highestFilling (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) (i j : ℕ) (hij : (i, j) ∈ μ) :
    Fin N :=
  ⟨i, (YoungDiagram.mem_iff_lt_colLen.mp hij).trans_le
    ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hN)⟩

/-- The underlying natural number of `highestFilling` at `(i, j)` is `i`. -/
@[simp]
theorem val_highestFilling (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) {i j : ℕ} (hij : (i, j) ∈ μ) :
    (highestFilling μ hN i j hij : ℕ) = i := by
  simp [highestFilling]

variable (R) in
/-- The highest-weight bideterminant evaluates to `1` at `(i, j) ↦ δ_{i, j}`. -/
theorem eval_bideterminant_highestFilling [CommRing R] (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N)
    (hμ : μ.colLen 0 ≤ n) :
    eval (fun p : Fin N × Fin n ↦ if (p.fst : ℕ) = (p.snd : ℕ) then (1 : R) else 0)
      (bideterminant R μ hμ (highestFilling μ hN)) = 1 := by
  rw [bideterminant_eq_prod_univ, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [columnMinor_def, Matrix.mvPolynomialMinor_eq_det_submatrix, RingHom.map_det]
  convert Matrix.det_one (n := Fin (μ.colLen j)) (R := R) using 2
  ext a b; simp [Matrix.one_apply, Fin.ext_iff]

variable (R) in
/-- Over any nontrivial commutative ring, the highest-weight bideterminant is nonzero. -/
theorem bideterminant_highestFilling_ne_zero [CommRing R] [Nontrivial R] (μ : YoungDiagram)
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    bideterminant R μ hμ (highestFilling μ hN) ≠ 0 := fun hzero ↦ by
  have hev := eval_bideterminant_highestFilling R μ hN hμ
  rw [hzero, map_zero] at hev
  exact zero_ne_one hev

variable (R) in
/-- **Positivity of the hook number.** Over any commutative linearly ordered strict ordered ring,
the jet self-pairing of the highest-weight bideterminant is strictly positive. -/
theorem jetPairing_bideterminant_highestFilling_pos [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (μ : YoungDiagram) (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    0 < jetPairing (bideterminant R μ hμ (highestFilling μ hN))
      (bideterminant R μ hμ (highestFilling μ hN) : MvPowerSeries (Fin N × Fin n) R) := by
  rw [jetPairing_eq_sum]
  refine Finset.sum_pos (fun d hd ↦ ?_)
    (MvPolynomial.support_nonempty.mpr (bideterminant_highestFilling_ne_zero R μ hN hμ))
  rw [MvPolynomial.coeff_coe, mul_right_comm]
  exact mul_pos (mul_self_pos.mpr (MvPolynomial.mem_support_iff.mp hd))
    (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))

variable (R) in
/-- Permutation expansion of a bideterminant as a sum of signed monomials. -/
theorem bideterminant_eq_sum_monomial [CommRing R] (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    bideterminant R μ hμ T =
      ∑ s : ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j)),
        monomial (∑ j : Fin (μ.rowLen 0), ∑ a : Fin (μ.colLen j), Finsupp.single
          (T (s j a) j (YoungDiagram.mem_iff_lt_colLen.mpr (s j a).isLt),
            Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ) a) 1)
          (((∏ j : Fin (μ.rowLen 0), (s j).sign : ℤˣ) : ℤ) : R) := by
  have hprod (u : Finset (Fin (μ.rowLen 0))) (f : Fin (μ.rowLen 0) → Fin N × Fin n →₀ ℕ)
      (c : Fin (μ.rowLen 0) → R) :
      ∏ i ∈ u, monomial (f i) (c i) = monomial (∑ i ∈ u, f i) (∏ i ∈ u, c i) := by
    induction u using Finset.cons_induction with
    | empty => simp
    | cons i u hi ih =>
      rw [Finset.prod_cons, Finset.sum_cons, Finset.prod_cons, ih,
        MvPolynomial.monomial_mul_monomial]
  simp only [bideterminant_eq_prod_univ, columnMinor_def,
    Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_apply, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Matrix.submatrix_apply, Matrix.mvPolynomialX_apply,
    MvPolynomial.X, ← MvPolynomial.monomial_sum_one, MvPolynomial.smul_monomial]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hprod]; simp [Units.smul_def]

variable (R) in
/-- **Factorial cube upper bound.** For any filling `T` of `μ`, the jet self-pairing of
`bideterminant R μ hμ T` is at most `(μ.card ! : R) ^ 3`. -/
theorem jetPairing_bideterminant_self_le_factorial_cube [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) :
    jetPairing (bideterminant R μ hμ T)
      (bideterminant R μ hμ T : MvPowerSeries (Fin N × Fin n) R) ≤ (μ.card ! : R) ^ 3 := by
  classical
  let S : Type := ∀ j : Fin (μ.rowLen 0), Equiv.Perm (Fin (μ.colLen j))
  let α (s : S) : Fin N × Fin n →₀ ℕ := ∑ j : Fin (μ.rowLen 0), ∑ a : Fin (μ.colLen j),
    Finsupp.single (T (s j a) j (YoungDiagram.mem_iff_lt_colLen.mpr (s j a).isLt),
      Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hμ) a) 1
  let ε (s : S) : ℤˣ := ∏ j : Fin (μ.rowLen 0), (s j).sign
  have hcard : ∑ j : Fin (μ.rowLen 0), μ.colLen j = μ.card := by
    simpa [Fin.sum_univ_eq_sum_range] using
      (YoungDiagram.card_eq_sum_range_rowLen μ.transpose le_rfl).symm
  have hpair (s t : S) : jetPairing (monomial (α s) ((ε s : ℤ) : R))
      ((monomial (α t) ((ε t : ℤ) : R) : MvPolynomial (Fin N × Fin n) R) :
        MvPowerSeries (Fin N × Fin n) R) ≤ (μ.card ! : R) := by
    rw [jetPairing_monomial, MvPolynomial.coeff_coe, mul_right_comm]
    have hfac : ((α s).prod fun _ k ↦ (k ! : R)) ≤ (μ.card ! : R) := by
      rw [← (by simp [α, hcard] : (α s).degree = μ.card), ← Nat.cast_finsuppProd]
      exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.prod_factorial_dvd_factorial_sum (α s).support (α s)))
    have hcoeff : ((ε s : ℤ) : R) * (monomial (α t) ((ε t : ℤ) : R)).coeff (α s) ≤ 1 := by
      rw [MvPolynomial.coeff_monomial]
      by_cases hα : α t = α s
      · simp only [hα, ↓reduceIte, ← Int.cast_mul, ← Units.val_mul]
        rcases Int.units_eq_one_or (ε s * ε t) with h | h <;> simp [h, neg_le_self zero_le_one]
      · simp [hα]
    have hnn : 0 ≤ ((α s).prod fun _ k ↦ (k ! : R)) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right hcoeff hnn).trans (by simpa only [one_mul] using hfac)
  have hS : (Fintype.card S : R) ≤ (μ.card ! : R) := Nat.cast_le.mpr <| by
    simpa [S, Fintype.card_perm, hcard] using Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.prod_factorial_dvd_factorial_sum Finset.univ fun j : Fin (μ.rowLen 0) ↦ μ.colLen j)
  have hcoe : ((∑ s : S, monomial (α s) ((ε s : ℤ) : R) : MvPolynomial (Fin N × Fin n) R) :
      MvPowerSeries (Fin N × Fin n) R) = ∑ s : S, ((monomial (α s) ((ε s : ℤ) : R) :
        MvPolynomial (Fin N × Fin n) R) : MvPowerSeries (Fin N × Fin n) R) :=
    map_sum MvPolynomial.coeToMvPowerSeries.ringHom _ _
  rw [bideterminant_eq_sum_monomial R μ hμ T, map_sum, LinearMap.sum_apply, hcoe]
  simp only [map_sum]
  calc ∑ s : S, ∑ t : S, jetPairing (monomial (α s) ((ε s : ℤ) : R))
        ((monomial (α t) ((ε t : ℤ) : R) : MvPolynomial (Fin N × Fin n) R) :
          MvPowerSeries (Fin N × Fin n) R)
    _ ≤ ∑ _s : S, ∑ _t : S, (μ.card ! : R) :=
      Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ hpair s t
    _ = (Fintype.card S : R) * (Fintype.card S : R) * (μ.card ! : R) := by simp [mul_assoc]
    _ ≤ (μ.card ! : R) ^ 3 := by
      rw [pow_three, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hS hS (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

variable (R) in
/-- **Polynomial-exponential upper bound.** If `μ.card ≤ L`, then for every filling `T` of `μ`, the
jet self-pairing of `bideterminant R μ hμ T` is at most `((L : R) ^ L) ^ 3`. -/
theorem jetPairing_bideterminant_self_le_pow_three [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    (T : ∀ i j : ℕ, (i, j) ∈ μ → Fin N) {L : ℕ} (hL : μ.card ≤ L) :
    jetPairing (bideterminant R μ hμ T)
      (bideterminant R μ hμ T : MvPowerSeries (Fin N × Fin n) R) ≤ ((L : R) ^ L) ^ 3 := by
  have hfac : (μ.card ! : R) ≤ (L : R) ^ L := by
    rw [← Nat.cast_pow]
    exact Nat.cast_le.mpr ((Nat.factorial_le hL).trans (Nat.factorial_le_pow L))
  exact (jetPairing_bideterminant_self_le_factorial_cube R μ hμ T).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hfac 3)

end DualWeylModule

end TauCeti
