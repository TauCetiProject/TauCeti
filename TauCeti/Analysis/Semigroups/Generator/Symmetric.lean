/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
public import TauCeti.Analysis.Semigroups.GrowthBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Symmetric semigroups

Let `S` be a strongly continuous semigroup on a real Hilbert space `H`, with generator `A`. The
operators `S t` are self-adjoint exactly when `A` is symmetric, `⟪A x, y⟫ = ⟪x, A y⟫` on its domain
(`TauCeti.Semigroups.StronglyContinuousSemigroup.isSelfAdjoint_iff_isFormalAdjoint_generator`).
This is how self-adjoint semigroups such as heat and Markov semigroups are recognized from their
generators.

If `A` is symmetric, then for `x` and `y` in its domain and a fixed time `t` the function
`u ↦ ⟪S u x, S (t - u) y⟫` has derivative `⟪A (S u x), S (t - u) y⟫ - ⟪S u x, A (S (t - u) y)⟫ = 0`
on `[0, t)`, so it is constant on `[0, t]`, and comparing its values at `0` and `t` gives
`⟪x, S t y⟫ = ⟪S t x, y⟫`. The domain is dense, so this extends to all `x` and `y`. Conversely the
symmetry of the difference quotients `(S t x - x) / t` passes to their limit `A x`.

The operators of a symmetric semigroup are nonnegative, being squares. A growth bound `‖S t‖ ≤ M e ^
(ω t)` of a symmetric semigroup holds with `M = 1`, because `‖S t‖ ^ (2 ^ n) = ‖S (2 ^ n * t)‖` for
every `n`, so `ω` bounds the quadratic form of the generator.

## Main results

* `TauCeti.Semigroups.StronglyContinuousSemigroup.inner_apply_eq_inner_apply`: a semigroup with
  symmetric generator is symmetric, `⟪S t x, y⟫ = ⟪x, S t y⟫`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isSelfAdjoint_iff_isFormalAdjoint_generator`:
  the operators `S t` are self-adjoint if and only if the generator is symmetric.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.inner_apply_self_nonneg`: the operators of a
  symmetric semigroup are nonnegative.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.inner_apply_apply_eq_norm_sq_of_isSelfAdjoint`:
  for a semigroup of self-adjoint operators, `⟪S s x, S t x⟫ = ‖S ((s + t) / 2) x‖²`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.one_of_isFormalAdjoint`: a
  symmetric semigroup with growth bound `(ω, M)` has growth bound `(ω, 1)`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.inner_generator_le`: the quadratic
  form of a symmetric generator is bounded by the growth exponent.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Springer,
  2000, Corollary II.4.7 and Exercise II.4.11.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace NNReal

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (S : StronglyContinuousSemigroup H)

/-- On the generator domain, a semigroup with symmetric generator is symmetric. -/
private theorem inner_realOperator_eq_of_mem_domain
    (hS : S.generator.IsFormalAdjoint S.generator) {x y : H} (hx : x ∈ S.domain)
    (hy : y ∈ S.domain) {t : ℝ} (ht : 0 ≤ t) :
    ⟪S.realOperator t x, y⟫_ℝ = ⟪x, S.realOperator t y⟫_ℝ := by
  set φ : ℝ → ℝ := fun u ↦ ⟪S.realOperator u x, S.realOperator (t - u) y⟫_ℝ
  have hcont : ContinuousOn φ (Icc 0 t) :=
    ((S.continuous_realOperator_apply x).inner
      ((S.continuous_realOperator_apply y).comp (continuous_sub_left t))).continuousOn
  have hderiv : ∀ u ∈ Ico (0 : ℝ) t, HasDerivWithinAt φ 0 (Ici u) u := by
    rintro u ⟨hu0, hut⟩
    have hxu : S.realOperator u x ∈ S.domain := S.realOperator_mem_domain hx
    have hyu : S.realOperator (t - u) y ∈ S.domain := S.realOperator_mem_domain hy
    have hf := S.realOperator_hasDerivWithinAt hu0 hxu
    have hg := hasDerivAt_realOperator_sub (sub_pos.2 hut) (S.generator_domain ▸ hy) rfl
    rw [← S.realOperator_generator_map ⟨y, hy⟩] at hg
    convert hf.inner ℝ hg.hasDerivWithinAt using 1
    rw [inner_neg_right, hS ⟨_, S.generator_domain ▸ hxu⟩ ⟨_, S.generator_domain ▸ hyu⟩,
      neg_add_cancel]
  have h := constant_of_has_deriv_right_zero hcont hderiv t (right_mem_Icc.2 ht)
  simpa [φ, S.realOperator_zero_apply] using h

/-- **A semigroup with symmetric generator is symmetric**: if `⟪A x, y⟫ = ⟪x, A y⟫` on the domain
of the generator `A`, then `⟪S t x, y⟫ = ⟪x, S t y⟫` for every `t` and all `x` and `y`. -/
theorem inner_apply_eq_inner_apply (hS : S.generator.IsFormalAdjoint S.generator) (t : ℝ≥0)
    (x y : H) : ⟪S t x, y⟫_ℝ = ⟪x, S t y⟫_ℝ := by
  have hD := S.dense_domain
  have hdom : ∀ y ∈ S.domain, ∀ x, ⟪S t x, y⟫_ℝ = ⟪x, S t y⟫_ℝ := fun y hy ↦
    congrFun <| ((S t).continuous.inner continuous_const).ext_on hD
      (continuous_id.inner continuous_const) fun x hx ↦ by
        simpa using S.inner_realOperator_eq_of_mem_domain hS hx hy t.coe_nonneg
  exact congrFun (((continuous_const : Continuous fun _ : H ↦ S t x).inner continuous_id).ext_on
    hD (continuous_const.inner (S t).continuous) fun y hy ↦ hdom y hy x) y

/-- The operators of a semigroup with symmetric generator are nonnegative. -/
theorem inner_apply_self_nonneg (hS : S.generator.IsFormalAdjoint S.generator) (t : ℝ≥0) (x : H) :
    0 ≤ ⟪S t x, x⟫_ℝ := by
  rw [← add_halves t, S.map_add_apply, S.inner_apply_eq_inner_apply hS]
  exact real_inner_self_nonneg

/-- **Self-adjoint semigroups.** The operators `S t` of a strongly continuous semigroup on a real
Hilbert space are self-adjoint if and only if its generator is symmetric. -/
theorem isSelfAdjoint_iff_isFormalAdjoint_generator :
    (∀ t, IsSelfAdjoint (S t)) ↔ S.generator.IsFormalAdjoint S.generator := by
  refine ⟨fun h x y ↦ ?_, fun hS t ↦ ?_⟩
  · have hquot := fun z : S.generator.domain ↦
      S.generator_tendsto ⟨z, S.generator_domain ▸ z.property⟩
    refine tendsto_nhds_unique ((hquot x).inner tendsto_const_nhds) ?_
    refine (tendsto_const_nhds.inner (hquot y)).congr' ?_
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hsymm := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (h t.toNNReal)) x y
    simp only [ContinuousLinearMap.coe_coe, ← realOperator_def] at hsymm
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hsymm]
  · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun x y ↦
      S.inner_apply_eq_inner_apply hS t x y

/-- For a semigroup of self-adjoint operators, `⟪S s x, S t x⟫ = ‖S ((s + t) / 2) x‖²`. -/
theorem inner_apply_apply_eq_norm_sq_of_isSelfAdjoint
    (hS : ∀ t, IsSelfAdjoint (S t)) (x : H) (s t : ℝ≥0) :
    ⟪S s x, S t x⟫_ℝ = ‖S ((s + t) / 2) x‖ ^ 2 := by
  have hs := (hS s).isSymmetric x (S t x)
  have hm := (hS ((s + t) / 2)).isSymmetric x (S ((s + t) / 2) x)
  simp only [ContinuousLinearMap.coe_coe] at hs hm
  rw [← real_inner_self_eq_norm_sq, hs, hm, ← S.map_add_apply, ← S.map_add_apply, add_halves]

variable {S}

/-- If a semigroup with symmetric generator satisfies `‖S t‖ ≤ M e ^ (ω t)` for every `t`, then
`‖S t‖ ≤ e ^ (ω t)` for every `t`. -/
theorem HasGrowthBound.one_of_isFormalAdjoint {ω M : ℝ} (hM : S.HasGrowthBound ω M)
    (hS : S.generator.IsFormalAdjoint S.generator) : S.HasGrowthBound ω 1 := by
  refine hasGrowthBound_of_bound le_rfl fun t ht ↦ ?_
  lift t to ℝ≥0 using ht
  rw [S.realOperator_coe, one_mul]
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M ((one_lt_div (Real.exp_pos _)).2 h)
  have hle : ‖S t‖ ^ 2 ^ n ≤ M * Real.exp (ω * t) ^ 2 ^ n := by
    rw [← (S.isSelfAdjoint_iff_isFormalAdjoint_generator.2 hS t).norm_pow_two_pow, ← S.map_nsmul,
      ← Real.exp_natCast_mul]
    have hb := hM.bound ((2 ^ n • t : ℝ≥0) : ℝ) (NNReal.coe_nonneg _)
    rw [S.realOperator_coe] at hb
    refine hb.trans_eq ?_
    simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
    ring_nf
  rw [← div_le_iff₀ (by positivity), ← div_pow] at hle
  exact (hn.trans_le (pow_le_pow_right₀ ((one_lt_div (Real.exp_pos _)).2 h).le
    Nat.lt_two_pow_self.le)).not_ge hle

/-- If a semigroup with symmetric generator `A` satisfies `‖S t‖ ≤ M e ^ (ω t)` for every `t`, then
`⟪A x, x⟫ ≤ ω ‖x‖ ^ 2` on the domain of `A`. -/
theorem HasGrowthBound.inner_generator_le {ω M : ℝ} (hM : S.HasGrowthBound ω M)
    (hS : S.generator.IsFormalAdjoint S.generator) (x : S.generator.domain) :
    ⟪S.generator x, (x : H)⟫_ℝ ≤ ω * ‖(x : H)‖ ^ 2 := by
  have hgen := (congrArg generator (S.expShiftContraction_toStronglyContinuousSemigroup ω
    (hM.one_of_isFormalAdjoint hS))).trans (S.generator_expShift ω)
  have hx : (x : H) ∈ (LinearPMap.subScalar S.generator ω).domain := by
    rw [LinearPMap.subScalar_domain]
    exact x.property
  have h := ContractionSemigroup.real_inner_generator_nonpos
    (S.expShiftContraction ω (hM.one_of_isFormalAdjoint hS)) ⟨x, hgen ▸ hx⟩
  rw [LinearPMap.congr_fun hgen _ hx, LinearPMap.subScalar_apply, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  exact sub_nonpos.1 h

end TauCeti.Semigroups.StronglyContinuousSemigroup
