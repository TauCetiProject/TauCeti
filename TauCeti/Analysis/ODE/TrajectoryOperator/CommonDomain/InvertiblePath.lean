/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.Fredholm
public import TauCeti.MeasureTheory.Function.Lp.SmoothSegmentPath
import TauCeti.Analysis.InnerProductSpace.Symmetric.Basic
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Bounds
import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.IndexLocalization
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Path.Map

/-!
# The index of the trajectory operator between limits joined by invertible operators

Let `ι : D →L[ℝ] H` be a compact embedding of a Banach space `D` into a Hilbert space `H`, and
let `A` be a family of operators `D →L[ℝ] H` with an `L∞` class `AL`, converging to invertible
`ι`-symmetric operators `B₀` at `-∞` and `B₁` at `∞` (`⟪B x, ι y⟫ = ⟪ι x, B y⟫`), and differing
from `B₁` on every bounded interval by operators bounded through `ι`. Then
`D_A u = (ι ∘ u)' + A u`, from `L²(ℝ, D) ∩ W^{1,2}(ℝ, H)` to `L²(ℝ, H)`, is Fredholm
(`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator`), and its index depends only
on `B₀` and `B₁` (`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq`).

This file proves that the index vanishes when `B₀` and `B₁` are joined by a path `γ` of
invertible `ι`-symmetric operators `γ t` whose differences from `B₀` are bounded through `ι`
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_zero_of_path`). In particular,
for an `ι`-symmetric `B` such that `B - c ι` is invertible for every `c` between `a` and `b`, that
is, when no eigenvalue of `B` lies between `a` and `b`, a family from `B - a ι` to `B - b ι` gives
an operator of index zero
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_zero_of_isInvertible_sub_smul`).

Combined with the catenation law
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_add`),
the limit at `∞` of a family can be moved along any continuous path of invertible operators
without changing the index
(`TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_of_forall_isInvertible`): the
index can change only when the limits pass through noninvertible operators.

For each `t`, the family `M_t(s) = B₀ + ψ(s) (γ t - B₀)` (`TauCeti.smoothSegmentPath`), where `ψ`
is `Real.smoothTransition`, runs from `B₀` to `γ t`. Its trajectory operator is Fredholm for every
`t`, since `γ t` is invertible, and it depends continuously on `t`, so its index does not depend
on `t`. At `t = 0` the family is constant, with index zero, and at `t = 1` it has the limits of
`A`, so it has the index of `D_A`.

## Main results

* `TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_smoothSegmentPathLp`,
  `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_smoothSegmentPathLp`,
  `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_add`,
  `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_zero_of_path`,
  `index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_zero_of_forall_isInvertible`:
  Fredholm and index lemmas for the smooth segment model `TauCeti.smoothSegmentPathLp`.
* `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_zero_of_path`: the index vanishes
  when the limits are joined by a path of invertible `ι`-symmetric operators.
* `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_zero_of_isInvertible_sub_smul`:
  the index vanishes between the shifts `B - a ι` and `B - b ι` when every intermediate shift is
  invertible.
* `TauCeti.WeakDerivStep.index_familyDomainTrajectoryOperator_eq_of_forall_isInvertible`: moving
  the limit at `∞` along a path of invertible operators does not change the index.

## References

* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1--33, §4.
-/

public section

noncomputable section

namespace TauCeti.WeakDerivStep

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {ι : D →L[ℝ] H}

/-- The trajectory operator along `TauCeti.smoothSegmentPathLp B₀ B₁` is Fredholm when `B₀` and
`B₁` are invertible, `ι`-symmetric, and `B₁ - B₀` is bounded through `ι`. -/
theorem isFredholm_familyDomainTrajectoryOperator_smoothSegmentPathLp
    [CompleteSpace H] (hι : IsCompactOperator ι) {B₀ B₁ : D →L[ℝ] H}
    (hSymm₀ : ∀ x y : D, ⟪B₀ x, ι y⟫_ℝ = ⟪ι x, B₀ y⟫_ℝ) (hB₀ : B₀.IsInvertible)
    (hSymm₁ : ∀ x y : D, ⟪B₁ x, ι y⟫_ℝ = ⟪ι x, B₁ y⟫_ℝ) (hB₁ : B₁.IsInvertible)
    (hbdd : ∃ c, ∀ x, ‖(B₁ - B₀) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι
      (smoothSegmentPathLp (μ := μ₀) B₀ B₁)).IsFredholm := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hB₀
  exact isFredholm_familyDomainTrajectoryOperator hι hSymm₀ hB₀ hSymm₁ hB₁
    (coeFn_smoothSegmentPathLp B₀ B₁) (eventuallyEq_smoothSegmentPath_atBot B₀ B₁).tendsto
    (eventuallyEq_smoothSegmentPath_atTop B₀ B₁).tendsto
    (ContinuousLinearMap.exists_ae_norm_smoothSegmentPath_sub_apply_le hbdd)

/-- A family `AL` with invertible `ι`-symmetric limits `B₀` and `B₁` whose difference `B₁ - B₀`
is bounded through `ι` has the same index as `TauCeti.smoothSegmentPathLp B₀ B₁`. -/
theorem index_familyDomainTrajectoryOperator_eq_smoothSegmentPathLp
    [CompleteSpace H] (hι : IsCompactOperator ι) {B₀ B₁ : D →L[ℝ] H}
    (hSymm₀ : ∀ x y : D, ⟪B₀ x, ι y⟫_ℝ = ⟪ι x, B₀ y⟫_ℝ) (hB₀ : B₀.IsInvertible)
    (hSymm₁ : ∀ x y : D, ⟪B₁ x, ι y⟫_ℝ = ⟪ι x, B₁ y⟫_ℝ) (hB₁ : B₁.IsInvertible)
    {A : ℝ → D →L[ℝ] H} {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] A)
    (hbot : Tendsto A atBot (𝓝 B₀)) (htop : Tendsto A atTop (𝓝 B₁))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - B₁) x‖ ≤ c * ‖ι x‖)
    (hbdd : ∃ c, ∀ x, ‖(B₁ - B₀) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index =
      (familyDomainTrajectoryOperator (p := 2) ι (smoothSegmentPathLp (μ := μ₀) B₀ B₁)).index := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hB₀
  exact index_familyDomainTrajectoryOperator_eq hι hSymm₀ hB₀ hSymm₁ hB₁ hAL hbot htop hc
    (coeFn_smoothSegmentPathLp B₀ B₁) (eventuallyEq_smoothSegmentPath_atBot B₀ B₁).tendsto
    (eventuallyEq_smoothSegmentPath_atTop B₀ B₁).tendsto
    (ContinuousLinearMap.exists_ae_norm_smoothSegmentPath_sub_apply_le hbdd)

/-- Catenation for the index of `TauCeti.smoothSegmentPathLp`. -/
theorem index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_add
    [CompleteSpace H] (hι : IsCompactOperator ι) {B₁ B₂ B₃ : D →L[ℝ] H}
    (hSymm₁ : ∀ x y : D, ⟪B₁ x, ι y⟫_ℝ = ⟪ι x, B₁ y⟫_ℝ) (hB₁ : B₁.IsInvertible)
    (hSymm₂ : ∀ x y : D, ⟪B₂ x, ι y⟫_ℝ = ⟪ι x, B₂ y⟫_ℝ) (hB₂ : B₂.IsInvertible)
    (hSymm₃ : ∀ x y : D, ⟪B₃ x, ι y⟫_ℝ = ⟪ι x, B₃ y⟫_ℝ) (hB₃ : B₃.IsInvertible)
    (h₁₂ : ∃ c, ∀ x, ‖(B₂ - B₁) x‖ ≤ c * ‖ι x‖)
    (h₂₃ : ∃ c, ∀ x, ‖(B₃ - B₂) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι (smoothSegmentPathLp (μ := μ₀) B₁ B₃)).index =
      (familyDomainTrajectoryOperator (p := 2) ι (smoothSegmentPathLp (μ := μ₀) B₁ B₂)).index +
        (familyDomainTrajectoryOperator (p := 2) ι
          (smoothSegmentPathLp (μ := μ₀) B₂ B₃)).index := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible hB₁
  have h₁₂' : ∃ c, ∀ x, ‖(B₁ - B₂) x‖ ≤ c * ‖ι x‖ :=
    h₁₂.imp fun _ hc x ↦ by simpa only [sub_apply, norm_sub_rev] using hc x
  have h₁₃ : ∃ c, ∀ x, ‖(B₃ - B₁) x‖ ≤ c * ‖ι x‖ := by
    simpa only [zero_smul, sub_zero] using
      ContinuousLinearMap.exists_norm_sub_smul_sub_sub_smul_apply_le h₂₃ h₁₂' 0 0
  have h₂₃' : ∃ c, ∀ x, ‖(B₂ - B₃) x‖ ≤ c * ‖ι x‖ :=
    h₂₃.imp fun _ hc x ↦ by simpa only [sub_apply, norm_sub_rev] using hc x
  exact index_familyDomainTrajectoryOperator_eq_add hι hSymm₁ hB₁ hSymm₂ hB₂ hSymm₃ hB₃ h₂₃'
    (coeFn_smoothSegmentPathLp B₁ B₂) (eventuallyEq_smoothSegmentPath_atBot B₁ B₂).tendsto
    (eventuallyEq_smoothSegmentPath_atTop B₁ B₂).tendsto
    (ContinuousLinearMap.exists_ae_norm_smoothSegmentPath_sub_apply_le h₁₂)
    (coeFn_smoothSegmentPathLp B₂ B₃) (eventuallyEq_smoothSegmentPath_atBot B₂ B₃).tendsto
    (eventuallyEq_smoothSegmentPath_atTop B₂ B₃).tendsto
    (ContinuousLinearMap.exists_ae_norm_smoothSegmentPath_sub_apply_le h₂₃)
    (coeFn_smoothSegmentPathLp B₁ B₃) (eventuallyEq_smoothSegmentPath_atBot B₁ B₃).tendsto
    (eventuallyEq_smoothSegmentPath_atTop B₁ B₃).tendsto
    (ContinuousLinearMap.exists_ae_norm_smoothSegmentPath_sub_apply_le h₁₃)

/-- **The index of `TauCeti.smoothSegmentPathLp B₀ B₁` vanishes between limits joined by invertible
operators.** -/
theorem index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_zero_of_path
    [CompleteSpace H] (hι : IsCompactOperator ι) {B₀ B₁ : D →L[ℝ] H} (γ : Path B₀ B₁)
    (hSymm : ∀ t, ∀ x y : D, ⟪γ t x, ι y⟫_ℝ = ⟪ι x, γ t y⟫_ℝ) (hγ : ∀ t, (γ t).IsInvertible)
    (hbdd : ∀ t, ∃ c, ∀ x, ‖(γ t - B₀) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι
      (smoothSegmentPathLp (μ := μ₀) B₀ B₁)).index = 0 := by
  have hSymm₀ : ∀ x y : D, ⟪B₀ x, ι y⟫_ℝ = ⟪ι x, B₀ y⟫_ℝ := by
    simpa only [Path.source] using hSymm 0
  have hB₀ : B₀.IsInvertible := by simpa only [Path.source] using hγ 0
  let := ContinuousLinearMap.completeSpace_of_isInvertible hB₀
  -- The smooth segment family from `B₀` to `γ t` satisfies the hypotheses of the Fredholm theorem.
  have hF (t : unitInterval) :
      (familyDomainTrajectoryOperator (p := 2) ι (smoothSegmentPathLp B₀ (γ t))).IsFredholm :=
    isFredholm_familyDomainTrajectoryOperator_smoothSegmentPathLp hι hSymm₀ hB₀ (hSymm t) (hγ t)
      (hbdd t)
  -- Along the path, the index of the smooth segment family is constant.
  have hpath := Continuous.index_eq_of_preconnectedSpace
    ((continuous_familyDomainTrajectoryOperator ι).comp
      ((lipschitzWith_smoothSegmentPathLp B₀).continuous.comp γ.continuous)) hF 0 1
  simp only [Path.source, Path.target] at hpath
  rw [← hpath]
  simpa only [smoothSegmentPathLp_self, familyDomainTrajectoryOperator_toLp_const] using
    index_domainTrajectoryOperator hSymm₀ hB₀

/-- **The index of `TauCeti.smoothSegmentPathLp (A u) (A v)` vanishes when `A` stays invertible on
`[u, v]`.** -/
theorem index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_zero_of_forall_isInvertible
    [CompleteSpace H] (hι : IsCompactOperator ι) {A : ℝ → D →L[ℝ] H}
    {u v : ℝ} (huv : u ≤ v) (hA : ContinuousOn A (Icc u v))
    (hSymm : ∀ t ∈ Icc u v, ∀ x y : D, ⟪A t x, ι y⟫_ℝ = ⟪ι x, A t y⟫_ℝ)
    (hinv : ∀ t ∈ Icc u v, (A t).IsInvertible)
    (hbdd : ∀ t ∈ Icc u v, ∃ C, ∀ x, ‖(A t - A u) x‖ ≤ C * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι
      (smoothSegmentPathLp (μ := μ₀) (A u) (A v))).index = 0 := by
  let := ContinuousLinearMap.completeSpace_of_isInvertible (hinv u (left_mem_Icc.2 huv))
  have hmem (t : unitInterval) : Path.segment u v t ∈ Icc u v := by
    rw [← segment_eq_Icc huv, ← Path.range_segment]
    exact mem_range_self t
  let γ : Path (A u) (A v) :=
    (Path.segment u v).map' (by rwa [Path.range_segment, segment_eq_Icc huv])
  have hγ (t : unitInterval) : γ t = A (Path.segment u v t) := by
    simp only [γ, Path.map'_coe, Function.comp_apply]
  exact index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_zero_of_path hι γ
    (fun t x y ↦ by rw [hγ]; exact hSymm _ (hmem t) x y)
    (fun t ↦ by rw [hγ]; exact hinv _ (hmem t))
    (fun t ↦ by simpa only [hγ] using hbdd _ (hmem t))

/-- **The index vanishes between limits joined by invertible operators.** Let `ι` be compact and
let `γ` be a path from `B₀` to `B₁` of invertible `ι`-symmetric operators `γ t` whose differences
`γ t - B₀` are bounded through `ι`. Let `A(s)` converge to `B₀` at `-∞` and to `B₁` at `∞`, and
differ from `B₁` on every bounded interval by operators bounded through `ι`. Then
`u ↦ (ι ∘ u)' + A u` has index zero. -/
theorem index_familyDomainTrajectoryOperator_eq_zero_of_path [CompleteSpace H]
    (hι : IsCompactOperator ι)
    {B₀ B₁ : D →L[ℝ] H} (γ : Path B₀ B₁)
    (hSymm : ∀ t, ∀ x y : D, ⟪γ t x, ι y⟫_ℝ = ⟪ι x, γ t y⟫_ℝ) (hγ : ∀ t, (γ t).IsInvertible)
    (hbdd : ∀ t, ∃ c, ∀ x, ‖(γ t - B₀) x‖ ≤ c * ‖ι x‖) {A : ℝ → D →L[ℝ] H}
    {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] A) (hbot : Tendsto A atBot (𝓝 B₀))
    (htop : Tendsto A atTop (𝓝 B₁))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - B₁) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index = 0 := by
  have hSymm₀ : ∀ x y : D, ⟪B₀ x, ι y⟫_ℝ = ⟪ι x, B₀ y⟫_ℝ := by
    simpa only [Path.source] using hSymm 0
  have hB₀ : B₀.IsInvertible := by simpa only [Path.source] using hγ 0
  have hSymm₁ : ∀ x y : D, ⟪B₁ x, ι y⟫_ℝ = ⟪ι x, B₁ y⟫_ℝ := by
    simpa only [Path.target] using hSymm 1
  have hB₁ : B₁.IsInvertible := by simpa only [Path.target] using hγ 1
  rw [index_familyDomainTrajectoryOperator_eq_smoothSegmentPathLp hι hSymm₀ hB₀ hSymm₁ hB₁ hAL hbot
    htop hc (by simpa only [Path.target] using hbdd 1)]
  exact index_familyDomainTrajectoryOperator_smoothSegmentPathLp_eq_zero_of_path hι γ hSymm hγ hbdd

/-- **The index vanishes between shifts across no eigenvalue.** Let `ι` be compact and `B` an
`ι`-symmetric operator such that `B - c ι` is invertible for every `c` between `a` and `b`. Let
`A(s)` converge to `B - a ι` at `-∞` and to `B - b ι` at `∞`, and differ from `B - b ι` on every
bounded interval by operators bounded through `ι`. Then `u ↦ (ι ∘ u)' + A u` has index zero. -/
theorem index_familyDomainTrajectoryOperator_eq_zero_of_isInvertible_sub_smul
    [CompleteSpace H] (hι : IsCompactOperator ι) {B : D →L[ℝ] H}
    (hSymm : ∀ x y : D, ⟪B x, ι y⟫_ℝ = ⟪ι x, B y⟫_ℝ) {a b : ℝ}
    (hB : ∀ c ∈ uIcc a b, (B - c • ι).IsInvertible) {A : ℝ → D →L[ℝ] H}
    {AL : Lp (D →L[ℝ] H) ∞ μ₀} (hAL : AL =ᵐ[μ₀] A) (hbot : Tendsto A atBot (𝓝 (B - a • ι)))
    (htop : Tendsto A atTop (𝓝 (B - b • ι)))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - (B - b • ι)) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι AL).index = 0 := by
  -- The shifts `c t = (1 - t) a + t b` run through the interval between `a` and `b`.
  have hmem (t : unitInterval) : (1 - (t : ℝ)) * a + t * b ∈ uIcc a b := by
    rw [← segment_eq_uIcc]
    exact ⟨1 - t, t, sub_nonneg.2 t.property.2, t.property.1, by ring, by simp [smul_eq_mul]⟩
  let γ : Path (B - a • ι) (B - b • ι) :=
    { toFun t := B - ((1 - (t : ℝ)) * a + t * b) • ι
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine index_familyDomainTrajectoryOperator_eq_zero_of_path hι γ (fun t x y ↦ ?_)
    (fun t ↦ hB _ (hmem t)) (fun t ↦ ⟨|a - ((1 - (t : ℝ)) * a + t * b)|, fun x ↦ le_of_eq ?_⟩)
    hAL hbot htop hc
  · simp [γ, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hSymm]
  · rw [← Real.norm_eq_abs, ← norm_smul]
    congr 1
    simp only [γ, Path.coe_mk_mk, sub_apply, smul_apply]
    module

/-- **Deforming the limit at `∞` through invertible operators preserves the index.** Let `ι` be
compact, and let `A` run from `B₀` at `-∞` to `B₁` at `∞` and `A'` from `B₀` to `B₂`, each
differing from its limit at `∞` on every bounded interval by an operator bounded through `ι`, with
`B₀`, `B₁`, `B₂` invertible, `B₀` symmetric through `ι` and `B₁ - B₂` bounded through `ι`. If a
continuous path `γ` of invertible `ι`-symmetric operators runs from `B₁` at `-∞` to `B₂` at `∞`,
differing from `B₂` on every bounded interval by operators bounded through `ι`, then
`u ↦ (ι ∘ u)' + A u` and `u ↦ (ι ∘ u)' + A' u` have the same index. -/
theorem index_familyDomainTrajectoryOperator_eq_of_forall_isInvertible [CompleteSpace D]
    [CompleteSpace H] (hι : IsCompactOperator ι)
    {B₀ B₁ B₂ : D →L[ℝ] H} (hSymm₀ : ∀ x y : D, ⟪B₀ x, ι y⟫_ℝ = ⟪ι x, B₀ y⟫_ℝ)
    (hB₀ : B₀.IsInvertible) (hB₁ : B₁.IsInvertible) (hB₂ : B₂.IsInvertible)
    (h₁₂ : ∃ c, ∀ x, ‖(B₁ - B₂) x‖ ≤ c * ‖ι x‖) {γ : ℝ → D →L[ℝ] H} (hγ : Continuous γ)
    (hγSymm : ∀ s x y, ⟪γ s x, ι y⟫_ℝ = ⟪ι x, γ s y⟫_ℝ) (hγinv : ∀ s, (γ s).IsInvertible)
    {γL : Lp (D →L[ℝ] H) ∞ μ₀} (hγL : γL =ᵐ[μ₀] γ) (hγbot : Tendsto γ atBot (𝓝 B₁))
    (hγtop : Tendsto γ atTop (𝓝 B₂))
    (hγc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(γ s - B₂) x‖ ≤ c * ‖ι x‖)
    {A A' : ℝ → D →L[ℝ] H} {AL AL' : Lp (D →L[ℝ] H) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] A) (hbot : Tendsto A atBot (𝓝 B₀)) (htop : Tendsto A atTop (𝓝 B₁))
    (hc : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A s - B₁) x‖ ≤ c * ‖ι x‖)
    (hAL' : AL' =ᵐ[μ₀] A') (hbot' : Tendsto A' atBot (𝓝 B₀)) (htop' : Tendsto A' atTop (𝓝 B₂))
    (hc' : ∀ T, ∃ c, ∀ᵐ s ∂volume, s ∈ Ioo (-T) T → ∀ x, ‖(A' s - B₂) x‖ ≤ c * ‖ι x‖) :
    (familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  -- Catenate `A` with `γ`; the operator of `γ` has index zero.
  rw [index_familyDomainTrajectoryOperator_eq_add hι hSymm₀ hB₀
    (fun x y ↦ ContinuousLinearMap.inner_apply_eq_inner_apply_of_tendsto hγbot
      (.of_forall (hγSymm · x y))) hB₁
    (fun x y ↦ ContinuousLinearMap.inner_apply_eq_inner_apply_of_tendsto hγtop
      (.of_forall (hγSymm · x y))) hB₂ h₁₂
    hAL hbot htop hc hγL hγbot hγtop hγc hAL' hbot' htop' hc',
    index_familyDomainTrajectoryOperator_eq_zero_of_forall_isInvertible hι hγ hγSymm hγinv hB₁ hB₂
      hγL hγbot hγtop hγc, add_zero]

end TauCeti.WeakDerivStep
