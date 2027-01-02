/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.ApproximationScheme.ApproxError
public import TauCeti.Analysis.MeanInequalities.DyadicCondensation
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Approximation quasi-norms

For an approximation scheme `A` for a quasi-norm `N` on `X`, a smoothness `s : ℝ` and an exponent
`0 < q ≤ ∞`, the decay of the errors of best approximation `E_n(f)` is measured by two
quasi-norms:

* Pietsch's quasi-norm `‖((n + 1)^{s - 1/q} E_n(f))_{n ≥ 0}‖_{ℓ_q}`
  (`TauCeti.ApproximationScheme.approxNorm`), whose finiteness defines Pietsch's approximation
  space `A^s_q`;
* the dyadic quasi-norm `N f + ‖(2^{ks} E_{2^k}(f))_{k ≥ 0}‖_{ℓ_q}`
  (`TauCeti.ApproximationScheme.approxNormDyadic`), which only samples the errors at the dyadic
  levels `2^k` and is the form used with Jackson and Bernstein inequalities, block
  decompositions and the E-functional.

Since `n ↦ E_n(f)` is antitone, the dyadic condensation of weighted `ℓ_q` norms
(`TauCeti.exists_eLpNorm_add_one_rpow_mul_le_of_antitone`,
`TauCeti.exists_add_eLpNorm_two_rpow_mul_le_of_antitone`) shows that the two quasi-norms are
equivalent, with constants depending only on `s` and `q`, and not on the scheme, the quasi-norm
or its quasi-triangle constant. The comparison holds for every real `s`. In particular both
quasi-norms define the same approximation space.

The `ℓ_q` quasi-norm of a sequence is its `L^q` seminorm `eLpNorm · q count` for the counting
measure; for `q = ∞` the weight of Pietsch's quasi-norm is `(n + 1)^s`, since `1 / q = 0`.

## Main definitions

* `TauCeti.ApproximationScheme.approxNorm`: Pietsch's approximation quasi-norm.
* `TauCeti.ApproximationScheme.approxNormDyadic`: the dyadic approximation quasi-norm.

## Main results

* `TauCeti.ApproximationScheme.exists_approxNorm_le_mul_approxNormDyadic` and
  `TauCeti.ApproximationScheme.exists_approxNormDyadic_le_mul_approxNorm`: the two quasi-norms
  are equivalent, with constants depending only on `s` and `q`.
* `TauCeti.ApproximationScheme.approxNorm_lt_top_iff_approxNormDyadic_lt_top`: they have the same
  finiteness domain.
* `TauCeti.ApproximationScheme.approxNorm_top`, `TauCeti.ApproximationScheme.approxNorm_eq_tsum`,
  `TauCeti.ApproximationScheme.approxNormDyadic_top`,
  `TauCeti.ApproximationScheme.approxNormDyadic_eq_tsum`: the explicit supremum (`q = ∞`) and
  series (`0 < q < ∞`) forms of both quasi-norms.
* `TauCeti.ApproximationScheme.approxNorm_zero_top`: at `s = 0`, `q = ∞` Pietsch's quasi-norm is
  `N f`, and `TauCeti.ApproximationScheme.approxNormDyadic_zero_top_le` bounds the dyadic one by
  `2 N f`.
* `TauCeti.ApproximationScheme.add_one_rpow_mul_approxError_le_approxNorm` and
  `TauCeti.ApproximationScheme.two_rpow_mul_approxError_le_approxNormDyadic`: for `q ≠ 0`, each
  weighted error is at most the quasi-norm.
* `TauCeti.ApproximationScheme.eLpNorm_two_rpow_mul_approxError_half_le`: the dyadic quasi-norm
  bounds the `ℓ_q` quasi-norm of the weighted errors `2^{ks} E_n(f)` at the levels `n = 2^k / 2`,
  that is `n = 0, 1, 2, 4, …`.
* `TauCeti.ApproximationScheme.approxNorm_smul` and
  `TauCeti.ApproximationScheme.approxNormDyadic_smul`: homogeneity of both quasi-norms.
* `TauCeti.ApproximationScheme.approxNormDyadic_add_le` and
  `TauCeti.ApproximationScheme.exists_approxNorm_add_le`: the quasi-triangle inequalities, with a
  constant depending only on `s`, `q` and the quasi-triangle constant of `N`.

## References

* A. Pietsch, *Approximation spaces*, J. Approx. Theory 32 (1981), 115–134.
* R. A. DeVore, *Nonlinear approximation*, Acta Numer. 7 (1998), 51–150, §4.1.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren 303, Springer,
  1993, Chapter 7.
-/

public section

noncomputable section

open MeasureTheory Measure
open scoped ENNReal NNReal

namespace TauCeti

namespace ApproximationScheme

variable {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X] {N : QuasiENorm 𝕜 X}
  (A : ApproximationScheme N)

/-- **Pietsch's approximation quasi-norm** `‖((n + 1)^{s - 1/q} E_n(f))_{n ≥ 0}‖_{ℓ_q}` of `f`,
the `ℓ_q` quasi-norm, for the counting measure, of the errors of best approximation weighted by
`(n + 1)^{s - 1/q}`. -/
def approxNorm (s : ℝ) (q : ℝ≥0∞) (f : X) : ℝ≥0∞ :=
  eLpNorm (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError n f) q count

theorem approxNorm_def (s : ℝ) (q : ℝ≥0∞) (f : X) :
    A.approxNorm s q f =
      eLpNorm (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError n f) q count :=
  (rfl)

/-- For `q = ∞`, Pietsch's approximation quasi-norm is `sup_n (n + 1)^s E_n(f)`. -/
theorem approxNorm_top (s : ℝ) (f : X) :
    A.approxNorm s ∞ f = ⨆ n : ℕ, ((n : ℝ≥0∞) + 1) ^ s * A.approxError n f := by
  simp only [approxNorm_def, eLpNorm_count_top, eNorm_eq_self, ENNReal.toReal_top, div_zero,
    sub_zero]

/-- For `0 < q < ∞`, Pietsch's approximation quasi-norm is
`(∑_n ((n + 1)^{s - 1/q} E_n(f))^q)^{1/q}`. -/
theorem approxNorm_eq_tsum (s : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (f : X) :
    A.approxNorm s q f = (∑' n : ℕ,
      (((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError n f) ^ q.toReal) ^ (1 / q.toReal) := by
  simp only [approxNorm_def, eLpNorm_count_eq_tsum hq0 hq, eNorm_eq_self]

/-- The **dyadic approximation quasi-norm** `N f + ‖(2^{ks} E_{2^k}(f))_{k ≥ 0}‖_{ℓ_q}` of `f`,
which samples the errors of best approximation at the dyadic levels `2^k`. -/
def approxNormDyadic (s : ℝ) (q : ℝ≥0∞) (f : X) : ℝ≥0∞ :=
  N f + eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) q count

theorem approxNormDyadic_def (s : ℝ) (q : ℝ≥0∞) (f : X) :
    A.approxNormDyadic s q f =
      N f + eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) q count :=
  (rfl)

/-- For `q = ∞`, the dyadic approximation quasi-norm is `N f + sup_k 2^{ks} E_{2^k}(f)`. -/
theorem approxNormDyadic_top (s : ℝ) (f : X) :
    A.approxNormDyadic s ∞ f = N f + ⨆ k : ℕ, (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f := by
  simp only [approxNormDyadic_def, eLpNorm_count_top, eNorm_eq_self]

/-- For `0 < q < ∞`, the dyadic approximation quasi-norm is
`N f + (∑_k (2^{ks} E_{2^k}(f))^q)^{1/q}`. -/
theorem approxNormDyadic_eq_tsum (s : ℝ) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞) (f : X) :
    A.approxNormDyadic s q f = N f + (∑' k : ℕ,
      ((2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) ^ q.toReal) ^ (1 / q.toReal) := by
  simp only [approxNormDyadic_def, eLpNorm_count_eq_tsum hq0 hq, eNorm_eq_self]

/-- The quasi-norm is at most the dyadic approximation quasi-norm. -/
theorem le_approxNormDyadic (s : ℝ) (q : ℝ≥0∞) (f : X) : N f ≤ A.approxNormDyadic s q f :=
  le_self_add

/-- For `q ≠ 0`, each weighted error `(n + 1)^{s - 1/q} E_n(f)` is at most Pietsch's approximation
quasi-norm. -/
theorem add_one_rpow_mul_approxError_le_approxNorm (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) (f : X)
    (n : ℕ) : ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError n f ≤ A.approxNorm s q f := by
  rw [approxNorm_def]
  exact eNorm_le_eLpNorm_count
    (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1) ^ (s - 1 / q.toReal) * A.approxError n f) n hq

/-- For `q ≠ 0`, the quasi-norm is at most Pietsch's approximation quasi-norm: it is the term
`n = 0`, since `E_0(f) = N f`. -/
theorem le_approxNorm (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) (f : X) : N f ≤ A.approxNorm s q f := by
  simpa using A.add_one_rpow_mul_approxError_le_approxNorm s hq f 0

/-- For `q ≠ 0`, each dyadically weighted error `2^{ks} E_{2^k}(f)` is at most the dyadic
approximation quasi-norm. So `E_{2^k}(f)` decays at least like `2^{-ks}` if the latter is finite. -/
theorem two_rpow_mul_approxError_le_approxNormDyadic (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) (f : X)
    (k : ℕ) : (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f ≤ A.approxNormDyadic s q f := by
  rw [approxNormDyadic_def]
  exact le_add_of_le_right <| eNorm_le_eLpNorm_count
    (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) k hq

/-- At `s = 0` and `q = ∞`, Pietsch's approximation quasi-norm is `sup_n E_n(f) = N f`. -/
@[simp]
theorem approxNorm_zero_top (f : X) : A.approxNorm 0 ∞ f = N f := by
  simp only [approxNorm_top, ENNReal.rpow_zero, one_mul]
  exact le_antisymm (iSup_le fun n ↦ A.approxError_le_self n f)
    (le_iSup_of_le 0 (A.approxError_zero_left f).ge)

/-- At `s = 0` and `q = ∞`, the dyadic approximation quasi-norm `N f + sup_k E_{2^k}(f)` is at
most `2 N f`. It is at least `N f` by `TauCeti.ApproximationScheme.le_approxNormDyadic`. -/
theorem approxNormDyadic_zero_top_le (f : X) : A.approxNormDyadic 0 ∞ f ≤ 2 * N f := by
  rw [approxNormDyadic_top, two_mul]
  simp only [zero_mul, ENNReal.rpow_zero, one_mul]
  gcongr
  exact iSup_le fun k ↦ A.approxError_le_self (2 ^ k) f

/-- **Pietsch's quasi-norm is bounded by the dyadic quasi-norm.** For every real `s` and every
exponent `q` there is a constant `C`, depending only on `s` and `q`, such that
`A.approxNorm s q f ≤ C * A.approxNormDyadic s q f` for every quasi-norm `N` on every space `X`,
every approximation scheme `A` for `N` and every `f`. -/
theorem exists_approxNorm_le_mul_approxNormDyadic (s : ℝ) (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N : QuasiENorm 𝕜 X} (A : ApproximationScheme N) (f : X),
      A.approxNorm s q f ≤ C * A.approxNormDyadic s q f := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_add_one_rpow_mul_le_of_antitone s q
  refine ⟨C, fun A f ↦ ?_⟩
  rw [approxNorm_def, approxNormDyadic_def, ← A.approxError_zero_left f]
  exact hC _ (A.approxError_antitone f)

/-- **The dyadic quasi-norm is bounded by Pietsch's quasi-norm.** For every real `s` and every
exponent `q ≠ 0` there is a constant `C`, depending only on `s` and `q`, such that
`A.approxNormDyadic s q f ≤ C * A.approxNorm s q f` for every quasi-norm `N` on every space `X`,
every approximation scheme `A` for `N` and every `f`. -/
theorem exists_approxNormDyadic_le_mul_approxNorm (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0) :
    ∃ C : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N : QuasiENorm 𝕜 X} (A : ApproximationScheme N) (f : X),
      A.approxNormDyadic s q f ≤ C * A.approxNorm s q f := by
  obtain ⟨C, hC⟩ := exists_add_eLpNorm_two_rpow_mul_le_of_antitone s hq
  refine ⟨C, fun A f ↦ ?_⟩
  rw [approxNorm_def, approxNormDyadic_def, ← A.approxError_zero_left f]
  exact hC _ (A.approxError_antitone f)

/-- For `q ≠ 0`, Pietsch's quasi-norm and the dyadic quasi-norm are finite for the same `f`, so
they define the same approximation space. -/
theorem approxNorm_lt_top_iff_approxNormDyadic_lt_top (s : ℝ) {q : ℝ≥0∞} (hq : q ≠ 0)
    (f : X) : A.approxNorm s q f < ∞ ↔ A.approxNormDyadic s q f < ∞ := by
  obtain ⟨C₁, hC₁⟩ := exists_approxNorm_le_mul_approxNormDyadic s q
  obtain ⟨C₂, hC₂⟩ := exists_approxNormDyadic_le_mul_approxNorm s hq
  exact ⟨fun h ↦ (hC₂ A f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h),
    fun h ↦ (hC₁ A f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h)⟩

/-- At the exponent `q = 0`, Pietsch's approximation quasi-norm is identically `0`. -/
@[simp]
theorem approxNorm_exponent_zero (s : ℝ) (f : X) : A.approxNorm s 0 f = 0 := by
  rw [approxNorm_def, eLpNorm_exponent_zero .of_discrete]

/-- At the exponent `q = 0`, the dyadic approximation quasi-norm is the quasi-norm `N f`. -/
@[simp]
theorem approxNormDyadic_exponent_zero (s : ℝ) (f : X) : A.approxNormDyadic s 0 f = N f := by
  rw [approxNormDyadic_def, eLpNorm_exponent_zero .of_discrete, add_zero]

/-- Homogeneity of Pietsch's approximation quasi-norm. -/
@[simp]
theorem approxNorm_smul (s : ℝ) (q : ℝ≥0∞) (c : 𝕜) (f : X) :
    A.approxNorm s q (c • f) = ‖c‖ₑ * A.approxNorm s q f := by
  simp only [approxNorm_def, approxError_smul, mul_left_comm _ ‖c‖ₑ]
  exact eLpNorm_const_mul_ennreal .of_discrete

/-- Homogeneity of the dyadic approximation quasi-norm. -/
@[simp]
theorem approxNormDyadic_smul (s : ℝ) (q : ℝ≥0∞) (c : 𝕜) (f : X) :
    A.approxNormDyadic s q (c • f) = ‖c‖ₑ * A.approxNormDyadic s q f := by
  simp only [approxNormDyadic_def, approxError_smul, mul_left_comm _ ‖c‖ₑ, N.map_smul_eq_mul,
    mul_add]
  rw [eLpNorm_const_mul_ennreal .of_discrete]

@[simp]
theorem approxNorm_zero_right (s : ℝ) (q : ℝ≥0∞) : A.approxNorm s q 0 = 0 := by
  simpa using A.approxNorm_smul s q 0 0

@[simp]
theorem approxNormDyadic_zero_right (s : ℝ) (q : ℝ≥0∞) : A.approxNormDyadic s q 0 = 0 := by
  simpa using A.approxNormDyadic_smul s q 0 0

@[simp]
theorem approxNorm_neg (s : ℝ) (q : ℝ≥0∞) (f : X) :
    A.approxNorm s q (-f) = A.approxNorm s q f := by
  simp only [approxNorm_def, approxError_neg]

@[simp]
theorem approxNormDyadic_neg (s : ℝ) (q : ℝ≥0∞) (f : X) :
    A.approxNormDyadic s q (-f) = A.approxNormDyadic s q f := by
  simp only [approxNormDyadic_def, approxError_neg, N.map_neg_eq_map]

/-- The errors of best approximation at the levels `0, 1, 2, 4, …`, written as the natural number
quotients `2 ^ k / 2`, with the weights `2^{ks}`, are bounded in `ℓ_q` by the dyadic approximation
quasi-norm, with the constant `L (1 + 2^s)`, where `L = ENNReal.LpAddConst q`. -/
theorem eLpNorm_two_rpow_mul_approxError_half_le (s : ℝ) (q : ℝ≥0∞) (f : X) :
    eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k / 2) f) q count ≤
      ENNReal.LpAddConst q * (1 + 2 ^ s) * A.approxNormDyadic s q f := by
  have hsucc (k : ℕ) : (2 : ℝ≥0∞) ^ (s * (k + 1 : ℕ)) * A.approxError (2 ^ (k + 1) / 2) f =
      2 ^ s * (2 ^ (s * k) * A.approxError (2 ^ k) f) := by
    rw [pow_succ, Nat.mul_div_cancel _ two_pos, ← mul_assoc]
    simp only [ENNReal.rpow_mul_natCast, pow_succ']
  refine (eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ _ q).trans ?_
  simp only [hsucc, eLpNorm_const_mul_ennreal .of_discrete, eNorm_eq_self, approxNormDyadic_def]
  rw [mul_assoc]
  gcongr
  rw [add_mul, one_mul]
  gcongr
  · simp
  · exact le_add_self

/-- The dyadically weighted errors at the levels `2^{k+1}`, `k ≥ 0`, of `f + g` are controlled by
those of `f` and `g` at the levels `2^k`, since the sum of two approximants of level `2^k` has level
`2^{k+1}`. -/
private theorem eLpNorm_two_rpow_mul_approxError_succ_add_le (s : ℝ) (q : ℝ≥0∞) (f g : X) :
    eLpNorm (fun k : ℕ ↦
        (2 : ℝ≥0∞) ^ (s * (k + 1 : ℕ)) * A.approxError (2 ^ (k + 1)) (f + g)) q count ≤
      2 ^ s * N.K * (ENNReal.LpAddConst q *
        (eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) f) q count +
          eLpNorm (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ (s * k) * A.approxError (2 ^ k) g) q count)) := by
  set u : X → ℕ → ℝ≥0∞ := fun h k ↦ 2 ^ (s * k) * A.approxError (2 ^ k) h with hu
  have hstep (k : ℕ) : u (f + g) (k + 1) ≤ (2 ^ s * N.K) * (u f + u g) k := by
    have hpow : (2 : ℝ≥0∞) ^ (s * (k + 1 : ℕ)) = 2 ^ s * 2 ^ (s * k) := by
      simp only [ENNReal.rpow_mul_natCast, pow_succ']
    calc u (f + g) (k + 1)
        = 2 ^ s * 2 ^ (s * k) * A.approxError (2 ^ k + 2 ^ k) (f + g) := by
          simp only [hu, hpow, pow_succ, mul_two]
      _ ≤ 2 ^ s * 2 ^ (s * k) * (N.K * (A.approxError (2 ^ k) f + A.approxError (2 ^ k) g)) := by
          gcongr
          exact A.approxError_add_le _ _ f g
      _ = (2 ^ s * N.K) * (u f + u g) k := by
          simp only [hu, Pi.add_apply]
          ring
  calc eLpNorm (fun k ↦ u (f + g) (k + 1)) q count
      ≤ eLpNorm (fun k ↦ (2 ^ s * N.K) * (u f + u g) k) q count :=
        eLpNorm_mono_eNorm .of_discrete hstep
    _ = 2 ^ s * N.K * eLpNorm (u f + u g) q count := eLpNorm_const_mul_ennreal .of_discrete
    _ ≤ _ := by
        gcongr
        exact eLpNorm_add_le' q

/-- **The quasi-triangle inequality for the dyadic approximation quasi-norm**, with the constant
`(1 + L + L² 2^s) K`, where `K` is the quasi-triangle constant of `N` and
`L = ENNReal.LpAddConst q` is that of `ℓ_q`. -/
theorem approxNormDyadic_add_le (s : ℝ) (q : ℝ≥0∞) (f g : X) :
    A.approxNormDyadic s q (f + g) ≤
      (1 + ENNReal.LpAddConst q + ENNReal.LpAddConst q ^ 2 * 2 ^ s) * N.K *
        (A.approxNormDyadic s q f + A.approxNormDyadic s q g) := by
  set L := ENNReal.LpAddConst q
  set u : X → ℕ → ℝ≥0∞ := fun h k ↦ 2 ^ (s * k) * A.approxError (2 ^ k) h with hu
  -- the term `k = 0` is controlled by the quasi-norm
  have hhead : u (f + g) 0 ≤ N.K * (N f + N g) := by
    simpa [hu] using (A.approxError_le_self 1 (f + g)).trans (N.add_le f g)
  have htail := A.eLpNorm_two_rpow_mul_approxError_succ_add_le s q f g
  simp only [approxNormDyadic_def]
  calc N (f + g) + eLpNorm (u (f + g)) q count
      ≤ N.K * (N f + N g) + L * (N.K * (N f + N g) +
          2 ^ s * N.K * (L * (eLpNorm (u f) q count + eLpNorm (u g) q count))) := by
        gcongr
        · exact N.add_le f g
        · exact (eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ _ q).trans
            (mul_le_mul_right (add_le_add hhead htail) _)
    _ = (1 + L) * N.K * (N f + N g) +
          L ^ 2 * 2 ^ s * N.K * (eLpNorm (u f) q count + eLpNorm (u g) q count) := by ring
    _ ≤ (1 + L + L ^ 2 * 2 ^ s) * N.K * (N f + N g) +
          (1 + L + L ^ 2 * 2 ^ s) * N.K * (eLpNorm (u f) q count + eLpNorm (u g) q count) := by
        gcongr ?_ * _ * _ + ?_ * _ * _
        exacts [le_self_add, le_add_self]
    _ = _ := by ring

/-- **The quasi-triangle inequality for Pietsch's approximation quasi-norm.** For every real `s`
and every exponent `q` there is a constant `C`, depending only on `s` and `q`, such that
`A.approxNorm s q (f + g) ≤ C K (A.approxNorm s q f + A.approxNorm s q g)` for every quasi-norm `N`
on every space `X`, with quasi-triangle constant `K`, every approximation scheme `A` for `N` and
all `f` and `g`. -/
theorem exists_approxNorm_add_le (s : ℝ) (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, ∀ {𝕜 X : Type*} [NormedField 𝕜] [AddCommGroup X] [Module 𝕜 X]
      {N : QuasiENorm 𝕜 X} (A : ApproximationScheme N) (f g : X),
      A.approxNorm s q (f + g) ≤ C * N.K * (A.approxNorm s q f + A.approxNorm s q g) := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨0, fun A f g ↦ by simp⟩
  obtain ⟨C₁, hC₁⟩ := exists_approxNorm_le_mul_approxNormDyadic s q
  obtain ⟨C₂, hC₂⟩ := exists_approxNormDyadic_le_mul_approxNorm s hq
  have hL : ENNReal.LpAddConst q ≠ ∞ := (ENNReal.LpAddConst_lt_top q).ne
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0,
      (D : ℝ≥0∞) = 1 + ENNReal.LpAddConst q + ENNReal.LpAddConst q ^ 2 * 2 ^ s :=
    ⟨_, ENNReal.coe_toNNReal (by finiteness)⟩
  refine ⟨C₁ * D * C₂, fun {_ _} _ _ _ {N} A f g ↦ ?_⟩
  calc A.approxNorm s q (f + g)
      ≤ C₁ * (D * N.K * (A.approxNormDyadic s q f + A.approxNormDyadic s q g)) := by
        grw [hC₁ A, A.approxNormDyadic_add_le s q f g, hD]
    _ ≤ C₁ * (D * N.K * (C₂ * A.approxNorm s q f + C₂ * A.approxNorm s q g)) := by
        gcongr <;> exact hC₂ A _
    _ = (C₁ * D * C₂ : ℝ≥0) * N.K * (A.approxNorm s q f + A.approxNorm s q g) := by
        push_cast
        ring

end ApproximationScheme

end TauCeti
