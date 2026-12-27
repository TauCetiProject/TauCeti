/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.UnitaryStar
public import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Algebra.Ring.Units
import TauCeti.Algebra.TypeAHeckeAlgebra.BalancedProjection.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Symmetrizer
import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.RootOfUnity
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm
import TauCeti.Analysis.StarAlgebra.CauchySchwarz

/-!
# Positive Markov traces at unit-circle parameters: necessity

Let `q` be a complex number of modulus one with `Q = q ^ 2 ≠ ±1`, and give the infinite type-A
Hecke algebra over `ℂ` the unit-circle involution, for which the generators are unitary. This file
proves the necessity half of Wenzl's classification: if the Ocneanu trace with parameter `z` is
positive, then its projection parameter `η = (z + q⁻¹) / (q + q⁻¹)` is `0` or `1`, or
`Q = exp (± 2 π i / l)` for some `l ≥ 3` and `η` is one of the discrete values `a_k(Q)`,
`1 ≤ k ≤ l - 1` (`TauCeti.wenzlParam`).

The values `η = 0, 1` are the sign and the index character, which are positive at every unitary
parameter. So the classification is complete at every `Q ≠ ±1` that is not `exp (± 2 π i / l)` with
`l ≥ 4`, in particular at the other primitive roots of unity and at the `Q` of infinite order: there
the two characters are the only positive Markov traces. The positivity of the traces with
`η = a_k(Q)`, `2 ≤ k ≤ l - 2`, at `Q = exp (± 2 π i / l)` is not proved here.

## The argument

Write `Q = exp (± 2 φ i)` with `0 < φ < π / 2` and let `l ≥ 3` be the least integer with `π ≤ l φ`.
Up to a positive scalar the values of the trace on `star x * x`, for `x` the index symmetrizer on
`n` strands, are the products over `k < n` of

`sin ((k + 1) φ) * (2 * cos φ * sin (k φ) * η - sin ((k - 1) φ))`.

* If `l φ = π`, then `Q = exp (± 2 π i / l)` and the symmetrizer on `l` strands is a null vector,
  so the product of the second factors over `k < l` vanishes, and `η = a_(-k)(Q) = a_(l - k)(Q)`.
* If `l φ > π` and `l ≥ 4`, the same products for `η` and, by the complement automorphism, for
  `1 - η` are nonnegative. As `sin (l φ) < 0`, this leaves only `η = 0, 1`.
* If `l φ > π` and `l = 3`, the symmetrizers give no condition. Here `(q + q⁻¹) ^ 2 < 1`, and the
  difference `d` of the first two eigenprojections satisfies `d ^ 3 = (1 - τ) d` with
  `τ = (q + q⁻¹)⁻² > 1`. A positive trace then vanishes on `d ^ 2`, which forces `η = η ^ 2`.

## Main results

* `UnitCircle.eq_zero_or_eq_one_or_exists_wenzlParam_of_ocneanuTrace_nonneg`: the necessity half
  of Wenzl's classification at unit-circle parameters.
* `UnitCircle.ocneanuTrace_star_mul_self_nonneg_of_eq_or_eq`: the traces with `z = q` and
  `z = -q⁻¹` are positive at every unitary parameter.
* `UnitCircle.ocneanuTrace_nonneg_iff_of_forall_ne`: if `Q ≠ ±1` is not `exp (± 2 π i / l)` for an
  `l ≥ 4`, the positive Markov traces are exactly those with `η = 0` or `η = 1`.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383,
  Theorem 3.6(b) and Proposition 2.9.
-/

public section

open Finset

namespace TauCeti.InfiniteTypeAHeckeAlgebra.UnitCircle

/-! ### Sign conditions on products of sines -/

section Trig

open Real

/-- The factor `2 * cos φ * sin (k φ) * x - sin ((k - 1) φ)`, with the last sine expanded. -/
private noncomputable def sinFactor (φ x : ℝ) (k : ℕ) : ℝ :=
  sin (k * φ) * cos φ * (2 * x - 1) + cos (k * φ) * sin φ

private theorem sinFactor_zero (φ x : ℝ) : sinFactor φ x 0 = sin φ := by
  simp [sinFactor]

private theorem sinFactor_one (φ x : ℝ) : sinFactor φ x 1 = sin (2 * φ) * x := by
  rw [sinFactor, sin_two_mul, Nat.cast_one, one_mul]
  ring

/-- The factors of `x` and of `1 - x` are linked by
`sin (k φ) * F_j (1 - x) + sin (j φ) * F_k (x) = sin φ * sin ((j + k) φ)`. -/
private theorem sin_mul_sinFactor_add (φ x : ℝ) (j k : ℕ) :
    sin (k * φ) * sinFactor φ (1 - x) j + sin (j * φ) * sinFactor φ x k =
      sin φ * sin ((j + k : ℕ) * φ) := by
  rw [Nat.cast_add, add_mul, sin_add, sinFactor, sinFactor]
  ring

variable {φ x : ℝ} {l : ℕ}

/-- If the `k`-th factor of `x` vanishes for some `2 ≤ k ≤ l - 2`, then the first negative factor
of `1 - x` is the one with index `l - k`, and the products for `1 - x` are not all nonnegative. -/
private theorem sinFactor_ne_zero (hpos : ∀ k : ℕ, 0 < k → k < l → 0 < sin (k * φ))
    (hneg : sin (l * φ) < 0)
    (h : ∀ n, 0 ≤ ∏ k ∈ range n, sin ((k + 1 : ℕ) * φ) * sinFactor φ (1 - x) k) {k : ℕ}
    (hk : 2 ≤ k) (hkl : k + 2 ≤ l) : sinFactor φ x k ≠ 0 := by
  intro h0
  have hφ : 0 < sin φ := by simpa using hpos 1 one_pos (by omega)
  have hsk := hpos k (by omega) (by omega)
  have hF (j : ℕ) : sin (k * φ) * sinFactor φ (1 - x) j = sin φ * sin ((j + k : ℕ) * φ) := by
    rw [← sin_mul_sinFactor_add φ x, h0, mul_zero, add_zero]
  have hlast : sin (k * φ) * sinFactor φ (1 - x) (l - k) < 0 := by
    rw [hF, Nat.sub_add_cancel (by omega)]
    exact mul_neg_of_pos_of_neg hφ hneg
  have hlast' : sinFactor φ (1 - x) (l - k) < 0 := (pos_iff_neg_of_mul_neg hlast).1 hsk
  have hfac := pos_of_prod_range_nonneg (fun n _ ↦ h n) (m := l - k + 1)
    (fun j hj ↦ ?_) (Nat.lt_succ_self _)
  · exact hfac.not_gt (mul_neg_of_pos_of_neg (hpos _ (by omega) (by omega)) hlast')
  · refine mul_ne_zero (hpos _ (by omega) (by omega)).ne' ?_
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj'
    · exact hlast'.ne
    · refine right_ne_zero_of_mul (a := sin (k * φ)) ?_
      rw [hF]
      exact (mul_pos hφ (hpos _ (by omega) (by omega))).ne'

/-- **The sine step of the necessity argument.** Suppose `sin (k φ) > 0` for `0 < k < l` and
`sin (l φ) < 0`, with `l ≥ 4`. If the products of `sin ((k + 1) φ) * F_k` are nonnegative for `x`
and for `1 - x`, then `x = 0` or `x = 1`. -/
private theorem eq_zero_or_eq_one_of_prod_nonneg (hl : 4 ≤ l)
    (hpos : ∀ k : ℕ, 0 < k → k < l → 0 < sin (k * φ)) (hneg : sin (l * φ) < 0)
    (h₁ : ∀ n, 0 ≤ ∏ k ∈ range n, sin ((k + 1 : ℕ) * φ) * sinFactor φ x k)
    (h₂ : ∀ n, 0 ≤ ∏ k ∈ range n, sin ((k + 1 : ℕ) * φ) * sinFactor φ (1 - x) k) :
    x = 0 ∨ x = 1 := by
  have hφ : 0 < sin φ := by simpa using hpos 1 one_pos (by omega)
  have hφ₂ : 0 < sin (2 * φ) := by simpa using hpos 2 two_pos (by omega)
  by_contra! hx
  -- Otherwise no factor with index at most `l - 2` vanishes, so all of them are positive.
  have key {y : ℝ} (hy : y ≠ 0)
      (h : ∀ n, 0 ≤ ∏ k ∈ range n, sin ((k + 1 : ℕ) * φ) * sinFactor φ y k)
      (h' : ∀ n, 0 ≤ ∏ k ∈ range n, sin ((k + 1 : ℕ) * φ) * sinFactor φ (1 - y) k) {k : ℕ}
      (hk : k + 2 ≤ l) : 0 < sinFactor φ y k := by
    have := pos_of_prod_range_nonneg (fun n _ ↦ h n) (m := l - 1) (k := k)
      (fun j hj ↦ ?_) (by omega)
    · exact (mul_pos_iff_of_pos_left (hpos _ (by omega) (by omega))).1 this
    · refine mul_ne_zero (hpos _ (by omega) (by omega)).ne' ?_
      obtain rfl | rfl | hj₂ : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
      · rw [sinFactor_zero]
        exact hφ.ne'
      · rw [sinFactor_one]
        exact mul_ne_zero hφ₂.ne' hy
      · exact sinFactor_ne_zero hpos hneg h' hj₂ (by omega)
  have hx' : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx.2)
  have hF₁ := key hx.1 h₁ h₂ (k := l - 2) (by omega)
  have hF₂ := key hx' h₂ (by simpa using h₁) (k := 2) (by omega)
  have hadd := sin_mul_sinFactor_add φ x 2 (l - 2)
  rw [Nat.add_sub_cancel' (by omega)] at hadd
  have h2 := mul_pos (hpos (l - 2) (by omega) (by omega)) hF₂
  have h3 := mul_pos (hpos 2 two_pos (by omega)) hF₁
  linarith [mul_neg_of_pos_of_neg hφ hneg]

end Trig

/-! ### Quantum integers on the unit circle -/

section QuantumInteger

open Complex

/-- The factors of the trace of the symmetrizers in trigonometric form. -/
private theorem star_geom_sum_mul_one_add (φ x : ℝ) {s : ℂ}
    (hs : 1 + s = (1 + exp (2 * I * φ)) * x) (k : ℕ) :
    star (∑ j ∈ range (k + 1), exp (2 * I * φ) ^ j) *
        (1 + s * ∑ j ∈ range k, exp (2 * I * φ) ^ j) * (sin φ * sin φ) =
      ((Real.sin ((k + 1 : ℕ) * φ) * sinFactor φ x k : ℝ) : ℂ) := by
  have hE : exp (I * (k * φ)) * exp (-(I * (k * φ))) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have h₁ : star (∑ j ∈ range (k + 1), exp (2 * I * φ) ^ j) * sin φ =
      exp (-(I * (k * φ))) * sin ((k + 1 : ℕ) * φ) := by
    simpa [← exp_conj, ← sin_conj] using
      congrArg star (geom_sum_exp_two_mul_I_mul_mul_sin φ (k + 1))
  have h₂ : (1 + s * ∑ j ∈ range k, exp (2 * I * φ) ^ j) * sin φ =
      exp (I * (k * φ)) * ((sinFactor φ x k : ℝ) : ℂ) := by
    have hg := geom_sum_exp_two_mul_I_mul_mul_sin φ k
    have hs' : s = 2 * exp (I * φ) * cos φ * x - 1 := by
      rw [← one_add_exp_two_mul_I_mul, ← hs]
      ring
    have hexp : exp (I * φ) * exp (I * ((k - 1) * φ)) = exp (I * (k * φ)) := by
      rw [← exp_add]
      ring_nf
    have hexp' : exp (I * ((k - 1) * φ)) = exp (I * (k * φ)) * (cos φ - sin φ * I) := by
      have h : cos φ - sin φ * I = exp (-φ * I) := by
        rw [exp_mul_I, cos_neg, sin_neg]
        ring
      rw [h, ← exp_add]
      ring_nf
    have hk : exp (I * (k * φ)) * (cos (k * φ) - sin (k * φ) * I) = 1 := by
      have h : cos (k * φ) - sin (k * φ) * I = exp (-(I * (k * φ))) := by
        rw [← mul_neg, mul_comm I, exp_mul_I, cos_neg, sin_neg]
        ring
      rw [h, hE]
    rw [sinFactor]
    push_cast
    linear_combination s * hg + exp (I * ((k - 1) * φ)) * sin (k * φ) * hs' +
      2 * cos φ * x * sin (k * φ) * hexp - sin (k * φ) * hexp' - sin φ * hk
  push_cast at h₁ h₂ ⊢
  linear_combination (1 + s * ∑ j ∈ range k, exp (2 * I * φ) ^ j) * sin φ * h₁ +
    sin ((k + 1) * φ) * exp (-(I * (k * φ))) * h₂ +
    sin ((k + 1) * φ) * (sinFactor φ x k : ℂ) * hE

end QuantumInteger

/-! ### The two scalar traces -/

open scoped ComplexOrder

/-- The Ocneanu traces with parameters `z = q` and `z = -q⁻¹`, the index and the sign character,
are positive for the unit-circle involution. -/
theorem ocneanuTrace_star_mul_self_nonneg_of_eq_or_eq {R : Type*} [CommRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {q : Rˣ} [Fact ((q : R) ∈ unitary R)] {z : R}
    (hz : z = q ∨ z = -↑q⁻¹) (x : InfiniteTypeAHeckeAlgebra R q) :
    0 ≤ ocneanuTrace R q z (star x * x) := by
  rcases hz with rfl | rfl
  · rw [ocneanuTrace_eq_indexCharacter, AlgHom.toLinearMap_apply, map_mul, indexCharacter_star]
    exact star_mul_self_nonneg _
  · rw [ocneanuTrace_eq_signCharacter, AlgHom.toLinearMap_apply, map_mul, signCharacter_star]
    exact star_mul_self_nonneg _

/-! ### Necessity -/

section Necessity

variable {q : ℂˣ} [hq : Fact ((q : ℂ) ∈ unitary ℂ)] {z : ℂ}

/-- Positivity passes to the complementary parameter `q - q⁻¹ - z`. -/
private theorem ocneanuTrace_complement_nonneg
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x))
    (x : InfiniteTypeAHeckeAlgebra ℂ q) :
    0 ≤ ocneanuTrace ℂ q ((q : ℂ) - ↑q⁻¹ - z) (star x * x) := by
  rw [← (isMarkovTrace_ocneanuTrace z).comp_complementEquiv.eq_ocneanuTrace,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, complementEquiv_star]
  exact h _

omit hq in
/-- The trace of `(T 0 - T 1) ^ 2`, in factored form. -/
private theorem ocneanuTrace_T_sub_T_sq (z : ℂ) :
    ocneanuTrace ℂ q z ((T q 0 - T q 1) ^ 2) = -2 * ((z - q) * (z + ↑q⁻¹)) := by
  have hτ := isMarkovTrace_ocneanuTrace (q := q) z
  have h01 : ocneanuTrace ℂ q z (T q 0 * T q 1) = z * z := by
    rw [hτ.map_mul_T (T_mem_stage (by omega)), ocneanuTrace_T]
  rw [sq, sub_mul, mul_sub, mul_sub, T_mul_self, T_mul_self]
  simp only [map_sub, map_add, map_smul, ocneanuTrace_T, ocneanuTrace_one, smul_eq_mul, h01,
    hτ.map_mul_comm (T q 1) (T q 0)]
  linear_combination -2 * q.mul_inv

/-- If `0 < (q + q⁻¹) ^ 2 ≤ 1`, a positive Ocneanu trace is the index or the sign character. The
difference `d` of the first two eigenprojections satisfies `d ^ 3 = (1 - τ) • d` with
`τ = (q + q⁻¹)⁻² ≥ 1`, so a positive trace vanishes on `d ^ 4` and hence on `d ^ 2`. -/
private theorem eq_or_eq_of_sq_le_one {r : ℝ} (hr₀ : 0 < r) (hr₁ : r ≤ 1)
    (hr : ((q : ℂ) + ↑q⁻¹) ^ 2 = r)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    z = q ∨ z = -↑q⁻¹ := by
  have hτ : ((r⁻¹ : ℝ) : ℂ) * ((q : ℂ) + ↑q⁻¹) ^ 2 = 1 := by
    rw [hr, ← Complex.ofReal_mul, inv_mul_cancel₀ hr₀.ne', Complex.ofReal_one]
  set c : ℂ := ((r⁻¹ : ℝ) : ℂ) * ((q : ℂ) + ↑q⁻¹)
  set d : InfiniteTypeAHeckeAlgebra ℂ q := c • (T q 0 - T q 1)
  have hc₀ : c ≠ 0 := left_ne_zero_of_mul (b := (q : ℂ) + ↑q⁻¹) <| by
    rw [mul_assoc, ← sq, hτ]
    exact one_ne_zero
  have hstar : star (q : ℂ) = ↑q⁻¹ := Units.mem_unitary_iff_star_eq_inv.1 hq.out
  have hc : star c = c := by
    simp only [c, star_mul', star_add, hstar, Units.star_inv_eq_of_mem_unitary hq.out,
      Complex.star_def, Complex.conj_ofReal]
    ring
  have hd : star d = d := by
    simp only [d, star_smul, hc, star_sub, star_T, val_inv_unitT, sub_sub_sub_cancel_right]
  have hd₃ : d ^ 3 = (1 - ((r⁻¹ : ℝ) : ℂ)) • d := by
    have he := congrArg (BalancedProjectionAlgebra.heckeEquiv q hτ)
      (BalancedProjectionAlgebra.e_sub_e_succ_pow_three (τ := ((r⁻¹ : ℝ) : ℂ)) 0)
    simpa only [map_pow, map_sub, map_smul, BalancedProjectionAlgebra.heckeEquiv_e, ← smul_sub,
      add_sub_add_right_eq_sub, zero_add] using he
  have h₂ : 0 ≤ ocneanuTrace ℂ q z (d ^ 2) := by simpa only [hd, ← sq] using h d
  have h₄ : ocneanuTrace ℂ q z (star (d ^ 2) * d ^ 2) =
      (1 - ((r⁻¹ : ℝ) : ℂ)) * ocneanuTrace ℂ q z (d ^ 2) := by
    rw [star_pow, hd, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_succ, hd₃, smul_mul_assoc, ← sq,
      map_smul, smul_eq_mul]
  have h₄' : ocneanuTrace ℂ q z (star (d ^ 2) * d ^ 2) = 0 := by
    refine le_antisymm ?_ (h _)
    rw [h₄]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ h₂
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_zero, Complex.real_le_real]
    exact sub_nonpos.2 ((one_le_inv₀ hr₀).2 hr₁)
  have hcs := (ocneanuTrace ℂ q z).norm_map_star_mul_sq_le h 1 (d ^ 2)
  rw [h₄', norm_zero, mul_zero, star_one, one_mul] at hcs
  have hd₂ := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (hcs.antisymm (sq_nonneg _)))
  rw [smul_pow, map_smul, ocneanuTrace_T_sub_T_sq, smul_eq_mul] at hd₂
  have hz : (z - q) * (z + ↑q⁻¹) = 0 := by simpa [hc₀] using hd₂
  exact (mul_eq_zero.1 hz).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

/-- The products of sines attached to a positive trace with real projection parameter. -/
private theorem prod_sinFactor_nonneg {θ φ x : ℝ} (hθ : θ = φ ∨ θ = -φ) (hφ : Real.sin φ ≠ 0)
    (hQ : (q : ℂ) ^ 2 = Complex.exp (2 * Complex.I * θ))
    (hx : 1 + (q : ℂ) * z = (1 + (q : ℂ) ^ 2) * x)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) (n : ℕ) :
    0 ≤ ∏ k ∈ range n, Real.sin ((k + 1 : ℕ) * φ) * sinFactor φ x k := by
  -- The products do not depend on the sign of the angle.
  have heven (k : ℕ) : Real.sin ((k + 1 : ℕ) * θ) * sinFactor θ x k =
      Real.sin ((k + 1 : ℕ) * φ) * sinFactor φ x k := by
    rcases hθ with rfl | rfl
    · rfl
    · simp only [sinFactor, mul_neg, Real.sin_neg, Real.cos_neg]
      ring
  have hsq : 0 < Real.sin θ * Real.sin θ := by
    refine mul_self_pos.2 ?_
    rcases hθ with rfl | rfl <;> simpa using hφ
  have hP := mul_nonneg (prod_star_mul_nonneg_of_ocneanuTrace_nonneg h n)
    (Complex.zero_le_real.2 (pow_pos hsq n).le)
  rw [hQ] at hP hx
  have hpow : (((Real.sin θ * Real.sin θ) ^ n : ℝ) : ℂ) =
      ∏ _k ∈ range n, (Complex.sin θ * Complex.sin θ) := by simp
  rw [hpow, ← prod_mul_distrib, prod_congr rfl fun k _ ↦ star_geom_sum_mul_one_add θ x hx k,
    ← Complex.ofReal_prod, Complex.zero_le_real] at hP
  simpa only [heven] using hP

/-- The projection parameter of a positive trace is real. -/
private theorem exists_ofReal_eq_of_ocneanuTrace_nonneg (hQ : 1 + (q : ℂ) ^ 2 ≠ 0) {η : ℂ}
    (hη : 1 + (q : ℂ) * z = (1 + (q : ℂ) ^ 2) * η)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    ∃ x : ℝ, η = x := by
  have h2 := prod_star_mul_nonneg_of_ocneanuTrace_nonneg h 2
  simp only [prod_range_succ, prod_range_zero, sum_range_succ, sum_range_zero, zero_add, pow_zero,
    pow_one, star_one, mul_zero, add_zero, one_mul, mul_one, hη] at h2
  have hpos : 0 < star (1 + (q : ℂ) ^ 2) * (1 + (q : ℂ) ^ 2) :=
    (star_mul_self_nonneg _).lt_of_ne' (mul_ne_zero (star_ne_zero.2 hQ) hQ)
  rw [← mul_assoc] at h2
  have h0 : 0 ≤ η := le_of_mul_le_mul_left (by rwa [mul_zero]) hpos
  exact ⟨η.re, Complex.ext rfl (by simpa using (Complex.nonneg_iff.1 h0).2.symm)⟩

/-- If `1 + q z [k]_Q = 0` then `η = a_(-k)(Q)`. -/
private theorem eq_wenzlParam_neg {Q s η : ℂ} (hQ : 1 + Q ≠ 0) (hs : 1 + s = (1 + Q) * η) {k : ℕ}
    (hk : 1 + s * ∑ j ∈ range k, Q ^ j = 0) : k ≠ 0 ∧ η = wenzlParam (-(k : ℤ)) Q := by
  have hS : ∑ j ∈ range k, Q ^ j ≠ 0 := fun hS ↦ by simp [hS] at hk
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hS)
  refine ⟨k.succ_ne_zero, ?_⟩
  rw [wenzlParam_neg_natCast, Nat.add_sub_cancel, eq_div_iff (mul_ne_zero hQ hS)]
  linear_combination hk + geom_sum_succ (x := Q) (n := k) - (∑ j ∈ range (k + 1), Q ^ j) * hs

/-- An angle `0 < φ < π / 2` has a least multiple `l φ` with `π ≤ l φ`, and `l ≥ 3`. -/
private theorem exists_nat_mul_angle {φ : ℝ} (hφ₀ : 0 < φ) (hφ : φ < Real.pi / 2) :
    ∃ l : ℕ, 3 ≤ l ∧ Real.pi ≤ l * φ ∧ (l * φ < Real.pi + φ) ∧
      ∀ k : ℕ, 0 < k → k < l → 0 < Real.sin (k * φ) := by
  have hlt : (⌈Real.pi / φ⌉₊ : ℝ) * φ < Real.pi + φ := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos Real.pi_pos hφ₀).le) hφ₀
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hφ₀.ne'] at this
  refine ⟨⌈Real.pi / φ⌉₊, Nat.lt_ceil.2 ?_, (div_le_iff₀ hφ₀).1 (Nat.le_ceil _), hlt,
    fun k hk hkl ↦ Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_⟩
  · rw [lt_div_iff₀ hφ₀]
    push_cast
    linarith
  · have : ((k + 1 : ℕ) : ℝ) * φ ≤ ⌈Real.pi / φ⌉₊ * φ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 hkl) hφ₀.le
    push_cast at this
    linarith

/-- A complex number `Q ≠ ±1` of modulus one is `exp (± 2 φ i)` with `0 < φ < π / 2`. -/
private theorem exists_angle {Q : ℂ} (hQ : ‖Q‖ = 1) (hQ₁ : Q ≠ 1) (hQ₂ : Q ≠ -1) :
    ∃ φ θ : ℝ, 0 < φ ∧ φ < Real.pi / 2 ∧ (θ = φ ∨ θ = -φ) ∧
      Q = Complex.exp (2 * Complex.I * θ) := by
  have hexp : Complex.exp (Q.arg * Complex.I) = Q := by
    simpa [hQ] using Complex.norm_mul_exp_arg_mul_I Q
  have h₀ : Q.arg ≠ 0 := fun h ↦ hQ₁ (by rw [← hexp, h]; simp)
  have hπ : Q.arg ≠ Real.pi := fun h ↦ hQ₂ (by rw [← hexp, h, Complex.exp_pi_mul_I])
  refine ⟨|Q.arg / 2|, Q.arg / 2, abs_pos.2 (by simpa using h₀), ?_, ?_, ?_⟩
  · have h₁ := (Complex.arg_le_pi Q).lt_of_ne hπ
    have h₂ := Complex.neg_pi_lt_arg Q
    rw [abs_lt]
    constructor <;> linarith
  · rcases abs_choice (Q.arg / 2) with h | h
    · exact .inl h.symm
    · exact .inr (by rw [h, neg_neg])
  · push_cast
    rw [show 2 * Complex.I * (Q.arg / 2 : ℂ) = Q.arg * Complex.I by ring, hexp]

omit hq in
/-- At `Q = exp (± 2 φ i)`, `(q + q⁻¹) ^ 2 = (2 cos φ) ^ 2`. -/
private theorem add_inv_sq_eq {θ φ : ℝ} (hθ : θ = φ ∨ θ = -φ)
    (hQ : (q : ℂ) ^ 2 = Complex.exp (2 * Complex.I * θ)) :
    ((q : ℂ) + ↑q⁻¹) ^ 2 = (((2 * Real.cos φ) ^ 2 : ℝ) : ℂ) := by
  have hcos : Real.cos θ = Real.cos φ := by rcases hθ with rfl | rfl <;> simp
  have hE : Complex.exp (Complex.I * θ) ^ 2 = (q : ℂ) ^ 2 := by
    rw [hQ, ← Complex.exp_natCast_mul]
    ring_nf
  refine mul_left_cancel₀ (pow_ne_zero 2 q.ne_zero) ?_
  rw [← mul_pow, q.val_mul_val_add_val_inv, hQ, Complex.one_add_exp_two_mul_I_mul, ← hcos,
    mul_pow, mul_pow, hE, hQ]
  push_cast
  ring

omit hq in
/-- The projection parameter `η` in terms of `1 + q z`. -/
private theorem one_add_mul_eq {η : ℂ} (hQ : 1 + (q : ℂ) ^ 2 ≠ 0)
    (hη : (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = η) :
    1 + (q : ℂ) * z = (1 + (q : ℂ) ^ 2) * η := by
  have hu := q.val_mul_val_add_val_inv
  have hd : (q : ℂ) + ↑q⁻¹ ≠ 0 := right_ne_zero_of_mul (hu.symm ▸ hQ)
  rw [div_eq_iff hd] at hη
  linear_combination (q : ℂ) * hη + η * hu - q.mul_inv

/-- The case `l φ = π`: at `Q = exp (± 2 π i / l)` the projection parameter is some `a_k(Q)`. -/
private theorem exists_wenzlParam_of_ocneanuTrace_nonneg {l : ℕ} (hl : 3 ≤ l)
    (hQ₁ : (q : ℂ) ^ 2 ≠ 1) (hQ : 1 + (q : ℂ) ^ 2 ≠ 0)
    (hQl : (q : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / l) ∨
      (q : ℂ) ^ 2 = Complex.exp (-(2 * Real.pi * Complex.I / l)))
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ l - 1 ∧
      (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = wenzlParam (k : ℤ) ((q : ℂ) ^ 2) := by
  have hpow : ((q : ℂ) ^ 2) ^ l = 1 := by
    have := (Complex.isPrimitiveRoot_exp l (by omega)).pow_eq_one
    rcases hQl with hQl | hQl <;> simp [hQl, Complex.exp_neg, this]
  have hsum : ∑ j ∈ range l, ((q : ℂ) ^ 2) ^ j = 0 := by
    have := geom_sum_mul ((q : ℂ) ^ 2) l
    rw [hpow, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hQ₁)
  obtain ⟨k, hkl, hk⟩ := exists_one_add_mul_eq_zero_of_ocneanuTrace_nonneg h (by omega) hsum
  obtain ⟨hk₀, hk⟩ := eq_wenzlParam_neg hQ (one_add_mul_eq hQ rfl) hk
  refine ⟨l - k, by omega, by omega, hk.trans ?_⟩
  rw [Nat.cast_sub hkl.le, sub_eq_neg_add, wenzlParam_add_of_pow_eq_one hQ₁ hpow]

/-- **Necessity in Wenzl's classification of the positive Markov traces at unit-circle
parameters** (Wenzl, Theorem 3.6(b), with Proposition 2.9 for the other unit-circle parameters).
Let `|q| = 1` with `Q = q ^ 2 ≠ ±1`, and give the infinite type-A Hecke algebra over `ℂ` the
involution sending every generator to its inverse and conjugating scalars. If the Ocneanu trace
with parameter `z` is positive, `0 ≤ τ (x* x)` for every `x`, then its projection parameter
`η = (z + q⁻¹) / (q + q⁻¹)` is `0` or `1`, or `Q = exp (± 2 π i / l)` for some `l ≥ 3` and
`η = a_k(Q)` for some `1 ≤ k ≤ l - 1`. -/
theorem eq_zero_or_eq_one_or_exists_wenzlParam_of_ocneanuTrace_nonneg
    (hQ₁ : (q : ℂ) ^ 2 ≠ 1) (hQ₂ : (q : ℂ) ^ 2 ≠ -1)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = 0 ∨ (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = 1 ∨
      ∃ l : ℕ, 3 ≤ l ∧ ((q : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / l) ∨
          (q : ℂ) ^ 2 = Complex.exp (-(2 * Real.pi * Complex.I / l))) ∧
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ l - 1 ∧
          (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = wenzlParam (k : ℤ) ((q : ℂ) ^ 2) := by
  have hQ : 1 + (q : ℂ) ^ 2 ≠ 0 := fun h0 ↦ hQ₂ (eq_neg_of_add_eq_zero_right h0)
  have hη := one_add_mul_eq (z := z) hQ rfl
  obtain ⟨x, hx⟩ := exists_ofReal_eq_of_ocneanuTrace_nonneg hQ hη h
  obtain ⟨φ, θ, hφ₀, hφ, hθ, hexp⟩ := exists_angle
    (by rw [norm_pow, CStarRing.norm_of_mem_unitary hq.out, one_pow]) hQ₁ hQ₂
  obtain ⟨l, hl, hπl, hlπ, hpos⟩ := exists_nat_mul_angle hφ₀ hφ
  have hsin : 0 < Real.sin φ := by simpa using hpos 1 one_pos (by omega)
  have hl₀ : (l : ℝ) ≠ 0 := by positivity
  rcases hπl.eq_or_lt with hlφ | hlφ
  · -- `Q = exp (± 2 π i / l)`.
    right; right
    obtain rfl : φ = Real.pi / l := by rw [eq_div_iff hl₀, mul_comm, hlφ]
    have hQl : (q : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / l) ∨
        (q : ℂ) ^ 2 = Complex.exp (-(2 * Real.pi * Complex.I / l)) := by
      rw [hexp]
      refine hθ.imp ?_ ?_ <;>
      · rintro rfl
        congr 1
        push_cast
        ring
    exact ⟨l, hl, hQl, exists_wenzlParam_of_ocneanuTrace_nonneg hl hQ₁ hQ hQl h⟩
  · -- `Q` is not one of these roots of unity, and `sin (l φ) < 0`.
    have hneg : Real.sin (l * φ) < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have hd : (q : ℂ) + ↑q⁻¹ ≠ 0 :=
      right_ne_zero_of_mul (q.val_mul_val_add_val_inv.symm ▸ hQ)
    rw [← or_assoc]
    left
    obtain rfl | hl : l = 3 ∨ 4 ≤ l := by omega
    · -- `π / 3 < φ < π / 2`, so `(q + q⁻¹) ^ 2 = (2 cos φ) ^ 2 ≤ 1`.
      have hcos₀ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ⟩
      have hcos : Real.cos φ ≤ 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        push_cast at hlφ
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
      rcases eq_or_eq_of_sq_le_one (by positivity)
        (pow_le_one₀ (by positivity) (by linarith)) (add_inv_sq_eq hθ hexp) h with rfl | rfl
      · exact .inr (div_self hd)
      · exact .inl (by rw [neg_add_cancel, zero_div])
    · rw [hx, Complex.ofReal_eq_zero, Complex.ofReal_eq_one]
      refine eq_zero_or_eq_one_of_prod_nonneg hl hpos hneg
        (prod_sinFactor_nonneg hθ hsin.ne' hexp (by rw [hη, hx]) h)
        (prod_sinFactor_nonneg hθ hsin.ne' hexp ?_ (ocneanuTrace_complement_nonneg h))
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hx]
      linear_combination -hη - q.mul_inv

/-- **Positive Markov traces away from the roots `exp (± 2 π i / l)`, `l ≥ 4`.** Let `|q| = 1` with
`Q = q ^ 2 ≠ ±1`, and suppose that `Q` is not `exp (± 2 π i / l)` for any `l ≥ 4`. For the
unit-circle involution the Ocneanu trace with parameter `z` is positive exactly when its
projection parameter `η = (z + q⁻¹) / (q + q⁻¹)` is `0` or `1`, that is, when it is the sign or the
index character. -/
theorem ocneanuTrace_nonneg_iff_of_forall_ne (hQ₁ : (q : ℂ) ^ 2 ≠ 1) (hQ₂ : (q : ℂ) ^ 2 ≠ -1)
    (hQ : ∀ l : ℕ, 4 ≤ l → (q : ℂ) ^ 2 ≠ Complex.exp (2 * Real.pi * Complex.I / l) ∧
      (q : ℂ) ^ 2 ≠ Complex.exp (-(2 * Real.pi * Complex.I / l))) :
    (∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) ↔
      (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = 0 ∨ (z + ↑q⁻¹) / ((q : ℂ) + ↑q⁻¹) = 1 := by
  have hd : (q : ℂ) + ↑q⁻¹ ≠ 0 := right_ne_zero_of_mul (q.val_mul_val_add_val_inv.symm ▸
    fun h0 ↦ hQ₂ (eq_neg_of_add_eq_zero_right h0))
  refine ⟨fun h ↦ ?_, fun h ↦ ocneanuTrace_star_mul_self_nonneg_of_eq_or_eq ?_⟩
  · obtain h | h | ⟨l, hl, hQl, k, hk, hkl, h⟩ :=
      eq_zero_or_eq_one_or_exists_wenzlParam_of_ocneanuTrace_nonneg hQ₁ hQ₂ h
    · exact .inl h
    · exact .inr h
    · -- Only `l = 3` is left, where `a_1(Q) = 1` and `a_2(Q) = 0`.
      obtain rfl : l = 3 := by
        by_contra hl3
        exact hQl.elim (hQ l (by omega)).1 (hQ l (by omega)).2
      have hmem := (wenzlParam_exp_two_pi_mul_I_div_mem_pair_iff (l := 3) (k := k) le_rfl
        (by omega) (by omega)).2 (by omega)
      rw [h]
      rcases hQl with hQl | hQl
      · rwa [hQl]
      · rwa [hQl, wenzlParam_exp_neg]
  · rw [div_eq_zero_iff, or_iff_left hd, div_eq_one_iff_eq hd, add_left_inj] at h
    exact h.symm.imp_right eq_neg_of_add_eq_zero_left

end Necessity

end TauCeti.InfiniteTypeAHeckeAlgebra.UnitCircle
