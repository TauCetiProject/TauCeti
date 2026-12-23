/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Lattice.Law
public import TauCeti.MeasureTheory.Measure.Dirac
public import TauCeti.Probability.InfinitelyDivisible.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Topology.Instances.NNRat

/-!
# Stable laws

A probability law `μ` on `ℝ` is *stable* (`TauCeti.IsStableLaw`) when it is not degenerate and,
for every `n ≥ 1`, the sum of `n` independent draws from `μ` has the law of `a X + b` for some
`a > 0` and `b`, where `X` has law `μ`. It is *stable with index `α`*
(`TauCeti.IsStableLawWithIndex`) when one can take `a = n ^ (1 / α)`.

A stable law is infinitely divisible: if `X₁ + ⋯ + Xₙ` has the law of `a X + b`, then `n`
independent copies of `(X - b / n) / a` sum to a variable with the law of `X`.

In terms of the characteristic function `φ` of `μ`, the stability relation for `n`, `a`, `b`
reads `φ(t) ^ n = exp (i b t) φ(a t)`. With it, a nondegenerate normal law is stable with index
`2` and a nondegenerate Cauchy law is stable with index `1`. Taking moduli removes the centering:
`‖φ(t)‖ ^ n = ‖φ(n ^ (1 / α) t)‖` for `n ≥ 1`. This extends to nonnegative real exponents by
continuity, so the index alone determines the modulus of `φ` up to a scale:
`‖φ(t)‖ = exp (-c |t| ^ α)` for some `c > 0`.

## Main definitions

* `TauCeti.IsStableLaw μ`: `μ` is a stable law on `ℝ`.
* `TauCeti.IsStableLawWithIndex α μ`: `μ` is a stable law on `ℝ` with index `α`.

## Main results

* `TauCeti.IsStableLaw.isInfinitelyDivisible`: a stable law is infinitely divisible.
* `TauCeti.IsStableLawWithIndex.isStableLaw`: a law that is stable with an index is stable.
* `TauCeti.iidSumLaw_eq_map_mul_add_iff_charFun`, `TauCeti.isStableLaw_iff_charFun`,
  `TauCeti.isStableLawWithIndex_iff_charFun`: the stability relation in terms of the
  characteristic function.
* `TauCeti.norm_charFun_pow_of_iidSumLaw_eq_map`: the stability relation for the modulus of the
  characteristic function.
* `TauCeti.IsStableLaw.one_lt_of_iidSumLaw_eq_map`: the norming factors `a` of a stable law, for
  `n ≥ 2`, are greater than one.
* `TauCeti.IsStableLaw.norm_charFun_lt_one`: the characteristic function of a stable law has
  modulus less than one off `0`; `TauCeti.IsStableLaw.not_isLatticeLaw`: a stable law is not a
  lattice law.
* `TauCeti.not_isDegenerate_iidSumLaw`: the sum of `k ≥ 1` independent draws from a
  nondegenerate law is nondegenerate.
* `TauCeti.IsStableLawWithIndex.index_pos`: the index of a stable law is positive.
* `TauCeti.IsStableLawWithIndex.norm_charFun_rpow_mul`: `‖φ(r ^ (1 / α) t)‖ = ‖φ(t)‖ ^ r` for
  real `r ≥ 0`, where `φ` is the characteristic function of a stable law with index `α`.
* `TauCeti.IsStableLawWithIndex.exists_norm_charFun_eq`: the characteristic function of a stable
  law with index `α` has modulus `exp (-c |t| ^ α)` for some `c > 0`.
* `TauCeti.isStableLawWithIndex_two_gaussianReal`: a normal law with nonzero variance is stable
  with index `2`.
* `TauCeti.isStableLawWithIndex_one_cauchyMeasure`: a Cauchy law with nonzero scale is stable
  with index `1`.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Definition 16.20, pp. 382–383.
* V. V. Petrov, *Sums of Independent Random Variables*, Ergebnisse der Mathematik 82, Springer,
  1975, Chapter IV.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex Filter

open scoped NNReal Topology

namespace TauCeti

variable {μ : Measure ℝ} {α : ℝ}

/-! ### Stable laws -/

/-- A law on `ℝ` is **stable** (in the broad sense) when it is a nondegenerate probability law
and, for every `n ≥ 1`, the sum of `n` independent draws from it has the law of `a X + b` for
some `a > 0` and `b`. -/
def IsStableLaw (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
    ∀ n : ℕ, 0 < n → ∃ a > 0, ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ a * x + b

theorem isStableLaw_iff :
    IsStableLaw μ ↔ IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
      ∀ n : ℕ, 0 < n → ∃ a > 0, ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ a * x + b :=
  Iff.rfl

/-- A stable law is a probability law. -/
theorem IsStableLaw.isProbabilityMeasure (h : IsStableLaw μ) : IsProbabilityMeasure μ :=
  h.1

/-- A stable law is not a point mass. -/
theorem IsStableLaw.not_isDegenerate (h : IsStableLaw μ) : ¬ IsDegenerate μ :=
  h.2.1

/-- The stability relation: for `n ≥ 1`, the sum of `n` independent draws from a stable law `μ`
has the law of `a X + b` for some `a > 0` and `b`. -/
theorem IsStableLaw.exists_iidSumLaw_eq_map (h : IsStableLaw μ) {n : ℕ} (hn : 0 < n) :
    ∃ a > 0, ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ a * x + b :=
  h.2.2 n hn

/-- **A stable law is infinitely divisible**: if the sum of `n` independent draws from `μ` has
the law of `a X + b` with `a > 0`, then the law of `(X - b / n) / a` is an `n`-th root of `μ`. -/
theorem IsStableLaw.isInfinitelyDivisible (h : IsStableLaw μ) : IsInfinitelyDivisible μ := by
  have := h.isProbabilityMeasure
  refine isInfinitelyDivisible_iff.2 ⟨h.isProbabilityMeasure, fun n hn ↦ ?_⟩
  obtain ⟨a, ha, b, hab⟩ := h.exists_iidSumLaw_eq_map hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  refine ⟨μ.map fun x ↦ a⁻¹ • x + -(a⁻¹ * b / n), inferInstance, ?_⟩
  rw [iidSumLaw_map_smul_add, hab, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id using 2
  ext x
  simp only [Function.comp_apply, smul_eq_mul, nsmul_eq_mul, id_eq]
  field_simp
  ring

/-! ### Stable laws with an index -/

/-- A law on `ℝ` is **stable with index `α`** when it is a nondegenerate probability law and,
for every `n ≥ 1`, the sum of `n` independent draws from it has the law of `n ^ (1 / α) X + b`
for some `b`. The definition is stated for every real `α`, but only `α > 0` occurs
(`TauCeti.IsStableLawWithIndex.index_pos`). -/
def IsStableLawWithIndex (α : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
    ∀ n : ℕ, 0 < n → ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ (n : ℝ) ^ α⁻¹ * x + b

theorem isStableLawWithIndex_iff :
    IsStableLawWithIndex α μ ↔ IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
      ∀ n : ℕ, 0 < n → ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ (n : ℝ) ^ α⁻¹ * x + b :=
  Iff.rfl

/-- A law that is stable with an index is a probability law. -/
theorem IsStableLawWithIndex.isProbabilityMeasure (h : IsStableLawWithIndex α μ) :
    IsProbabilityMeasure μ :=
  h.1

/-- A law that is stable with an index is not a point mass. -/
theorem IsStableLawWithIndex.not_isDegenerate (h : IsStableLawWithIndex α μ) :
    ¬ IsDegenerate μ :=
  h.2.1

/-- The stability relation with index `α`: for `n ≥ 1`, the sum of `n` independent draws from
`μ` has the law of `n ^ (1 / α) X + b` for some `b`. -/
theorem IsStableLawWithIndex.exists_iidSumLaw_eq_map (h : IsStableLawWithIndex α μ) {n : ℕ}
    (hn : 0 < n) : ∃ b : ℝ, iidSumLaw μ n = μ.map fun x ↦ (n : ℝ) ^ α⁻¹ * x + b :=
  h.2.2 n hn

/-- A law that is stable with index `α` is stable, with the factors `a = n ^ (1 / α)`. -/
theorem IsStableLawWithIndex.isStableLaw (h : IsStableLawWithIndex α μ) : IsStableLaw μ :=
  ⟨h.isProbabilityMeasure, h.not_isDegenerate, fun _ hn ↦
    ⟨_, Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _, h.exists_iidSumLaw_eq_map hn⟩⟩

/-! ### The stability relation for characteristic functions -/

/-- For a finite measure `μ` on `ℝ`, the sum of `n` independent draws from `μ` has the law of
`a X + b` exactly when the characteristic function `φ` of `μ` satisfies
`φ(t) ^ n = exp (i b t) φ(a t)` for all `t`. -/
theorem iidSumLaw_eq_map_mul_add_iff_charFun (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ)
    (a b : ℝ) :
    (iidSumLaw μ n = μ.map fun x ↦ a * x + b) ↔
      ∀ t : ℝ, charFun μ t ^ n = cexp (b * t * I) * charFun μ (a * t) := by
  have hmap : (fun x : ℝ ↦ a * x + b) = fun x ↦ b + a * x := funext fun x ↦ add_comm _ _
  rw [hmap]
  refine ⟨fun h t ↦ ?_, fun h ↦ Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  · rw [← charFun_iidSumLaw, h, Probability.charFun_map_affine]
  · rw [charFun_iidSumLaw, h, Probability.charFun_map_affine]

/-- A law on `ℝ` is stable exactly when it is a nondegenerate probability law whose
characteristic function `φ` satisfies, for every `n ≥ 1`, `φ(t) ^ n = exp (i b t) φ(a t)` for
some `a > 0` and `b`. -/
theorem isStableLaw_iff_charFun :
    IsStableLaw μ ↔ IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
      ∀ n : ℕ, 0 < n → ∃ a > 0, ∃ b : ℝ,
        ∀ t : ℝ, charFun μ t ^ n = cexp (b * t * I) * charFun μ (a * t) := by
  refine and_congr_right fun _ ↦ ?_
  simp_rw [iidSumLaw_eq_map_mul_add_iff_charFun]

/-- A law on `ℝ` is stable with index `α` exactly when it is a nondegenerate probability law
whose characteristic function `φ` satisfies, for every `n ≥ 1`,
`φ(t) ^ n = exp (i b t) φ(n ^ (1 / α) t)` for some `b`. -/
theorem isStableLawWithIndex_iff_charFun :
    IsStableLawWithIndex α μ ↔ IsProbabilityMeasure μ ∧ ¬ IsDegenerate μ ∧
      ∀ n : ℕ, 0 < n → ∃ b : ℝ,
        ∀ t : ℝ, charFun μ t ^ n = cexp (b * t * I) * charFun μ ((n : ℝ) ^ α⁻¹ * t) := by
  refine and_congr_right fun _ ↦ ?_
  simp_rw [iidSumLaw_eq_map_mul_add_iff_charFun]

/-- The stability relation for moduli, from which the shift `b` disappears: if the sum of `n`
independent draws from a σ-finite measure `μ` has the law of `a X + b`, then
`‖φ(t)‖ ^ n = ‖φ(a t)‖`, where `φ` is the characteristic function of `μ`. -/
theorem norm_charFun_pow_of_iidSumLaw_eq_map [SigmaFinite μ] {n : ℕ} {a b : ℝ}
    (h : iidSumLaw μ n = μ.map fun x ↦ a * x + b) (t : ℝ) :
    ‖charFun μ t‖ ^ n = ‖charFun μ (a * t)‖ := by
  simp_rw [add_comm (a * _)] at h
  rw [← norm_pow, ← charFun_iidSumLaw, h, Probability.charFun_map_affine, norm_mul, ← ofReal_mul,
    norm_exp_ofReal_mul_I, one_mul]

/-- The iterates of `TauCeti.norm_charFun_pow_of_iidSumLaw_eq_map`:
`‖φ(a ^ k t)‖ = ‖φ(t)‖ ^ (n ^ k)`. -/
private theorem norm_charFun_pow_mul_of_iidSumLaw_eq_map [SigmaFinite μ] {n : ℕ} {a b : ℝ}
    (h : iidSumLaw μ n = μ.map fun x ↦ a * x + b) (k : ℕ) (t : ℝ) :
    ‖charFun μ (a ^ k * t)‖ = ‖charFun μ t‖ ^ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← norm_charFun_pow_of_iidSumLaw_eq_map h, ih, ← pow_mul, ← pow_succ]

/-- **The norming factors of a stable law exceed one.** If the sum of `n ≥ 2` independent draws
from a stable law `μ` has the law of `a X + b` with `a > 0`, then `a > 1`. -/
theorem IsStableLaw.one_lt_of_iidSumLaw_eq_map (h : IsStableLaw μ) {n : ℕ} (hn : 1 < n) {a b : ℝ}
    (ha : 0 < a) (hab : iidSumLaw μ n = μ.map fun x ↦ a * x + b) : 1 < a := by
  have := h.isProbabilityMeasure
  by_contra! ha1
  refine h.not_isDegenerate (isDegenerate_of_forall_norm_charFun_eq_one μ fun t ↦ ?_)
  by_contra ht
  -- `‖φ(a ^ k t)‖ = ‖φ(t)‖ ^ (n ^ k)` tends to `0`, while `a ^ k t` stays in a compact set, on
  -- which the characteristic function `φ` is bounded away from `0`.
  obtain ⟨m, hm0, hm⟩ := (isCompact_closedBall (0 : ℝ) |t|).exists_forall_le'
    (f := fun s ↦ ‖charFun μ s‖) continuous_charFun_of_opensMeasurableSpace.norm.continuousOn
    fun s _ ↦ norm_pos_iff.2 (h.isInfinitelyDivisible.charFun_ne_zero s)
  refine hm0.not_ge (ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    ((norm_charFun_le_one t).lt_of_ne ht)).comp (tendsto_pow_atTop_atTop_of_one_lt hn)) fun k ↦ ?_)
  rw [Function.comp_apply, ← norm_charFun_pow_mul_of_iidSumLaw_eq_map hab]
  refine hm _ ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos ha k)]
  exact mul_le_of_le_one_left (abs_nonneg t) (pow_le_one₀ ha.le ha1)

/-- The characteristic function of a stable law has modulus less than one at every nonzero
frequency. -/
theorem IsStableLaw.norm_charFun_lt_one (h : IsStableLaw μ) {t : ℝ} (ht : t ≠ 0) :
    ‖charFun μ t‖ < 1 := by
  have := h.isProbabilityMeasure
  obtain ⟨a, ha, b, hab⟩ := h.exists_iidSumLaw_eq_map two_pos
  have ha1 := h.one_lt_of_iidSumLaw_eq_map one_lt_two ha hab
  refine (norm_charFun_le_one t).lt_of_ne fun h1 ↦ h.not_isDegenerate
    (isDegenerate_of_frequently_norm_charFun_eq_one μ ?_)
  -- With `t`, the frequencies `a⁻¹ ^ k t → 0` also have modulus one.
  have hpow (k : ℕ) : ‖charFun μ (a⁻¹ ^ k * t)‖ = 1 := by
    have hk := norm_charFun_pow_mul_of_iidSumLaw_eq_map hab k (a⁻¹ ^ k * t)
    rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero k ha.ne'), h1] at hk
    rw [inv_pow]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by positivity)).1 hk.symm
  have hlim : Tendsto (fun k : ℕ ↦ a⁻¹ ^ k * t) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ mul_ne_zero (by positivity) ht⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 ha.le)
      (inv_lt_one_of_one_lt₀ ha1)).mul_const t
  exact hlim.frequently (.of_forall hpow)

/-- A stable law is not a lattice law. -/
theorem IsStableLaw.not_isLatticeLaw (h : IsStableLaw μ) : ¬ μ.IsLatticeLaw := by
  have := h.isProbabilityMeasure
  rw [Measure.isLatticeLaw_iff_exists_norm_charFun_eq_one]
  rintro ⟨t, ht, h1⟩
  exact (h.norm_charFun_lt_one ht).ne h1

/-- The sum of `k ≥ 1` independent draws from a nondegenerate σ-finite measure on `ℝ` is
nondegenerate. -/
theorem not_isDegenerate_iidSumLaw [SigmaFinite μ] (hμ : ¬ IsDegenerate μ) {k : ℕ} (hk : 0 < k) :
    ¬ IsDegenerate (iidSumLaw μ k) := by
  refine fun h ↦ hμ (isDegenerate_of_forall_norm_charFun_eq_one μ fun t ↦ ?_)
  have := h.norm_charFun_eq_one t
  rwa [charFun_iidSumLaw, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne'] at this

/-! ### The modulus of the characteristic function -/

/-- If `μ` is stable with index `α` and characteristic function `φ`, then
`‖φ(t)‖ ^ n = ‖φ(n ^ (1 / α) t)‖` for every `n ≥ 1`. The centering of the stability relation does
not enter. For nonnegative real exponents see
`TauCeti.IsStableLawWithIndex.norm_charFun_rpow_mul`. -/
private theorem IsStableLawWithIndex.norm_charFun_pow (h : IsStableLawWithIndex α μ) {n : ℕ}
    (hn : 0 < n) (t : ℝ) : ‖charFun μ t‖ ^ n = ‖charFun μ ((n : ℝ) ^ α⁻¹ * t)‖ := by
  obtain ⟨b, hb⟩ := (isStableLawWithIndex_iff_charFun.1 h).2.2 n hn
  rw [← norm_pow, hb, norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]

/-- The index of a stable law is positive. -/
theorem IsStableLawWithIndex.index_pos (h : IsStableLawWithIndex α μ) : 0 < α := by
  have := h.isProbabilityMeasure
  by_contra! hα
  refine h.not_isDegenerate (isDegenerate_of_forall_norm_charFun_eq_one μ fun t ↦ ?_)
  -- `‖φ(n ^ (1 / α) t)‖ = ‖φ(t)‖ ^ n` stays away from `0`, as `n ^ (1 / α) t` stays in
  -- `[-|t|, |t|]`.
  obtain ⟨s, -, hs⟩ := (isCompact_Icc (a := -|t|) (b := |t|)).exists_isMinOn
    ⟨0, by simp⟩ (continuous_charFun_of_opensMeasurableSpace (μ := μ)).norm.continuousOn
  by_contra ht
  have hlt : ‖charFun μ t‖ < 1 := (norm_charFun_le_one t).lt_of_ne ht
  refine (norm_pos_iff.2 (h.isStableLaw.isInfinitelyDivisible.charFun_ne_zero s)).not_ge ?_
  refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [h.norm_charFun_pow hn]
  refine hs (abs_le.1 ?_)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (abs_nonneg t)
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hn) (inv_nonpos.2 hα))

/-- If `μ` is stable with index `α` and characteristic function `φ`, then
`‖φ(r ^ (1 / α) t)‖ = ‖φ(t)‖ ^ r` for every real `r ≥ 0`. -/
theorem IsStableLawWithIndex.norm_charFun_rpow_mul (h : IsStableLawWithIndex α μ) {r : ℝ}
    (hr : 0 ≤ r) (t : ℝ) : ‖charFun μ (r ^ α⁻¹ * t)‖ = ‖charFun μ t‖ ^ r := by
  have := h.isProbabilityMeasure
  have hα := h.index_pos
  have hne (s : ℝ) : ‖charFun μ s‖ ≠ 0 :=
    norm_ne_zero_iff.2 (h.isStableLaw.isInfinitelyDivisible.charFun_ne_zero s)
  -- Both sides are continuous in `r`, so it is enough to take `r` rational.
  lift r to ℝ≥0 using hr
  refine congrFun (NNRat.denseRange_cast_nnreal.equalizer
    (g := fun r : ℝ≥0 ↦ ‖charFun μ ((r : ℝ) ^ α⁻¹ * t)‖) (h := fun r ↦ ‖charFun μ t‖ ^ (r : ℝ))
    ?_ ?_ (funext fun q ↦ ?_)) r
  · exact (continuous_charFun_of_opensMeasurableSpace.comp ((NNReal.continuous_coe.rpow_const
      fun _ ↦ Or.inr (inv_nonneg.2 hα.le)).mul_const t)).norm
  · exact continuous_const.rpow NNReal.continuous_coe fun _ ↦ Or.inl (hne t)
  -- For `r = m / n`, both sides have the `n`-th power `‖φ(t)‖ ^ m`.
  have hq : ((q : ℝ≥0) : ℝ) * q.den = q.num :=
    mod_cast congrArg (NNRat.cast : ℚ≥0 → ℝ≥0) q.mul_den_eq_num
  have hroot : (q.den : ℝ) ^ α⁻¹ * (((q : ℝ≥0) : ℝ) ^ α⁻¹ * t) = (q.num : ℝ) ^ α⁻¹ * t := by
    rw [← mul_assoc, ← Real.mul_rpow (Nat.cast_nonneg _) (NNReal.coe_nonneg _),
      mul_comm (q.den : ℝ), hq]
  simp only [Function.comp_apply]
  refine (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _) q.den_ne_zero).1 ?_
  rw [h.norm_charFun_pow q.den_pos, hroot, ← Real.rpow_mul_natCast (norm_nonneg _), hq,
    Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos q.num with h0 | h0
  · simp [h0, Real.zero_rpow (inv_ne_zero hα.ne')]
  · rw [h.norm_charFun_pow h0]

/-- **The modulus of a stable characteristic function.** If `μ` is stable with index `α`, then
`‖φ(t)‖ = exp (-c |t| ^ α)` for some `c > 0`, where `φ` is the characteristic function of `μ`. -/
theorem IsStableLawWithIndex.exists_norm_charFun_eq (h : IsStableLawWithIndex α μ) :
    ∃ c > 0, ∀ t : ℝ, ‖charFun μ t‖ = Real.exp (-(c * |t| ^ α)) := by
  have := h.isProbabilityMeasure
  have hα := h.index_pos
  have hpos : 0 < ‖charFun μ 1‖ :=
    norm_pos_iff.2 (h.isStableLaw.isInfinitelyDivisible.charFun_ne_zero 1)
  have habs (t : ℝ) : ‖charFun μ t‖ = ‖charFun μ 1‖ ^ (|t| ^ α) := by
    rw [← h.norm_charFun_rpow_mul (by positivity), Real.rpow_rpow_inv (abs_nonneg t) hα.ne',
      mul_one, Measure.norm_charFun_abs]
  have hlt : ‖charFun μ 1‖ < 1 := (norm_charFun_le_one 1).lt_of_ne fun h1 ↦
    h.not_isDegenerate (isDegenerate_of_forall_norm_charFun_eq_one μ fun t ↦ by simp [habs t, h1])
  refine ⟨-Real.log ‖charFun μ 1‖, neg_pos.2 (Real.log_neg hpos hlt), fun t ↦ ?_⟩
  rw [habs, Real.rpow_def_of_pos hpos, neg_mul, neg_neg]

/-! ### Examples -/

/-- A normal law with nonzero variance is stable with index `2`: its characteristic function
`φ(t) = exp (i m t - v t² / 2)` satisfies `φ(t) ^ n = exp (i (n - √n) m t) φ(√n t)`. -/
theorem isStableLawWithIndex_two_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsStableLawWithIndex 2 (gaussianReal m v) := by
  refine isStableLawWithIndex_iff.2 ⟨inferInstance, fun h ↦ ?_, fun n _ ↦
    ⟨(n - (n : ℝ) ^ (2 : ℝ)⁻¹) * m, ?_⟩⟩
  · have h1 := h.norm_charFun_eq_one 1
    rw [charFun_gaussianReal, Complex.norm_exp] at h1
    exact hv (by simpa using h1)
  · have hsq : ((n : ℝ) ^ (2 : ℝ)⁻¹) ^ 2 = n := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
      norm_num
    simp_rw [add_comm ((n : ℝ) ^ (2 : ℝ)⁻¹ * _)]
    rw [iidSumLaw_eq_convolutionPower, Probability.gaussianReal_convolutionPower,
      Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · ext
      simp [hsq]

/-- A Cauchy law with nonzero scale is stable with index `1`: its characteristic function
`φ(t) = exp (i x₀ t - γ |t|)` satisfies `φ(t) ^ n = φ(n t)`. -/
theorem isStableLawWithIndex_one_cauchyMeasure (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    IsStableLawWithIndex 1 (cauchyMeasure x₀ γ) := by
  refine isStableLawWithIndex_iff_charFun.2 ⟨inferInstance, fun h ↦ ?_, fun n _ ↦ ⟨0, fun t ↦ ?_⟩⟩
  · have h1 := h.norm_charFun_eq_one 1
    rw [Probability.charFun_cauchyMeasure, Complex.norm_exp] at h1
    exact hγ (by simpa using h1)
  · rw [Probability.charFun_cauchyMeasure, Probability.charFun_cauchyMeasure,
      ← Complex.exp_natCast_mul, inv_one, Real.rpow_one, abs_mul, Nat.abs_cast]
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    congr 1
    push_cast
    ring

end TauCeti
