/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Dual
public import TauCeti.Topology.ContinuousMap.Compact

/-!
# Extreme points of the dual unit ball of `C(X, 𝕜)`

Let `X` be a nonempty compact Hausdorff space and let `𝕜` be `ℝ` or `ℂ`. The extreme points of the
closed unit ball of the dual of `C(X, 𝕜)` are exactly the functionals `f ↦ c f(x)` with `x ∈ X`
and `|c| = 1`, the unimodular multiples of the point evaluations (Arens–Kelley). When `X` is empty
the dual is zero and its unit ball has the single extreme point `0`.

The adjoint of a surjective linear isometry `C(X, 𝕜) → C(Y, 𝕜)` permutes these extreme points, and
this is how the Banach–Stone theorem recovers a homeomorphism between `Y` and `X` from such an
isometry.

## The argument

By the Riesz representation theorem (`MeasureTheory.VectorMeasure.regularSubmodule.dualEquiv`) a
functional `φ` is integration against a scalar measure `μ` of regular variation, and
`‖φ‖ = |μ|(X)`.

* Let `φ = c • δₓ` be a proper convex combination `a φ₁ + b φ₂` of two functionals of norm at most
  one, represented by `μ₁` and `μ₂`. Evaluating at `{x}` gives `a μ₁{x} + b μ₂{x} = c`, so
  `μ₁{x} = μ₂{x} = c`, since `c` is an extreme point of the unit ball of `𝕜`. Then
  `|μᵢ|(X) ≤ 1 = |μᵢ{x}|` forces `|μᵢ|` to vanish off `x`, so `μᵢ = c • δₓ`.
* Let `φ` be extreme, so that `‖φ‖ = 1`. No Borel set `A` splits `|μ|` into two nonzero parts:
  otherwise `φ` is the proper convex combination `|μ|(A) φ_A + |μ|(Aᶜ) φ_{Aᶜ}` of the normalized
  functionals of the restrictions of `μ` to `A` and `Aᶜ`, and these differ from `φ`. Two distinct
  points of the support of `|μ|` have disjoint open neighbourhoods, which would split `|μ|`, so the
  support is a single point `x`. By regularity `|μ|` vanishes off `x`, hence `μ = μ{x} • δₓ`, and
  `|μ{x}| = ‖φ‖ = 1`.

## Main results

* `StrongDual.smul_evalCLM_mem_extremePoints_closedBall`: `c • δₓ` with `‖c‖ = 1` is an extreme
  point of the closed unit ball of the dual of `C(X, 𝕜)`.
* `StrongDual.exists_smul_evalCLM_eq_of_mem_extremePoints_closedBall`: every extreme point of that
  ball is of this form.
* `StrongDual.extremePoints_closedBall_continuousMap`: for nonempty `X`, the extreme points of the
  dual unit ball are exactly the functionals `c • δₓ` with `‖c‖ = 1`.
* `StrongDual.extremePoints_closedBall_continuousMap_of_isEmpty`: for empty `X`, the only extreme
  point is `0`.

## References

* R. F. Arens and J. L. Kelley, *Characterizations of the space of continuous functions over a
  compact Hausdorff space*, Trans. Amer. Math. Soc. 62 (1947), 499–508.
* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer (1990), §V.8.
-/

public section

noncomputable section

open Metric Set MeasureTheory VectorMeasure regularSubmodule

namespace StrongDual

variable {X 𝕜 : Type*} [TopologicalSpace X] [RCLike 𝕜]

/-- When `X` is empty, `C(X, 𝕜)` and its dual are zero, so `0` is the only extreme point of the
closed unit ball of the dual. -/
theorem extremePoints_closedBall_continuousMap_of_isEmpty [IsEmpty X] :
    extremePoints ℝ (closedBall (0 : StrongDual 𝕜 C(X, 𝕜)) 1) = {0} := by
  have : Subsingleton (StrongDual 𝕜 C(X, 𝕜)) :=
    ⟨fun φ ψ ↦ ContinuousLinearMap.ext fun f ↦ by
      rw [Subsingleton.elim f 0, _root_.map_zero, _root_.map_zero]⟩
  have h : closedBall (0 : StrongDual 𝕜 C(X, 𝕜)) 1 = {0} :=
    Set.subsingleton_of_subsingleton.eq_singleton_of_mem (mem_closedBall_self zero_le_one)
  rw [h, extremePoints_singleton]

variable [CompactSpace X] [T2Space X]

section Borel

variable [MeasurableSpace X] [BorelSpace X]

/-- A functional on `C(X, 𝕜)` whose representing measure `μ` has variation vanishing off a point
`x` is `μ {x} • δₓ`. -/
private theorem eq_smul_evalCLM_of_variation_compl_singleton_eq_zero {φ : StrongDual 𝕜 C(X, 𝕜)}
    {x : X} (h : ((dualEquiv X 𝕜).symm φ : VectorMeasure X 𝕜).variation {x}ᶜ = 0) :
    φ = ((dualEquiv X 𝕜).symm φ : VectorMeasure X 𝕜) {x} • ContinuousMap.evalCLM 𝕜 x := by
  rw [← integralContinuousMap_dirac, ← variation_compl_singleton_eq_zero_iff.1 h,
    ← toDual_eq_integralContinuousMap, toDual_dualEquiv_symm_apply]

/-- The variation of the measure representing an extreme point of the dual unit ball of `C(X, 𝕜)`
is not split by any Borel set into two nonzero parts. -/
private theorem variation_eq_zero_or_variation_compl_eq_zero {φ : StrongDual 𝕜 C(X, 𝕜)}
    (hφ : φ ∈ extremePoints ℝ (closedBall (0 : StrongDual 𝕜 C(X, 𝕜)) 1)) (hφ1 : ‖φ‖ = 1)
    {A : Set X} (hA : MeasurableSet A) :
    ((dualEquiv X 𝕜).symm φ : VectorMeasure X 𝕜).variation A = 0 ∨
      ((dualEquiv X 𝕜).symm φ : VectorMeasure X 𝕜).variation Aᶜ = 0 := by
  set μ := (dualEquiv X 𝕜).symm φ
  by_contra! h
  obtain ⟨hA0, hAc0⟩ := h
  set s := (μ : VectorMeasure X 𝕜).variation.real A
  set t := (μ : VectorMeasure X 𝕜).variation.real Aᶜ
  have hs : 0 < s := ENNReal.toReal_pos hA0 (measure_ne_top _ _)
  have ht : 0 < t := ENNReal.toReal_pos hAc0 (measure_ne_top _ _)
  have hst : s + t = 1 := by
    rw [measureReal_add_measureReal_compl hA, ← norm_def, LinearIsometryEquiv.norm_map, hφ1]
  -- The restrictions of `μ` to `A` and `Aᶜ`, as scalar measures of regular variation.
  let μA : regularSubmodule X 𝕜 := ⟨(μ : VectorMeasure X 𝕜).restrict A,
    mem_regularSubmodule.2 inferInstance⟩
  let μAc : regularSubmodule X 𝕜 := ⟨(μ : VectorMeasure X 𝕜).restrict Aᶜ,
    mem_regularSubmodule.2 inferInstance⟩
  have hμA : ‖μA‖ = s := by
    rw [norm_def, variation_restrict hA, measureReal_restrict_apply_univ]
  have hμAc : ‖μAc‖ = t := by
    rw [norm_def, variation_restrict hA.compl, measureReal_restrict_apply_univ]
  have hsum : μA + μAc = μ := Subtype.ext (restrict_add_restrict_compl hA)
  -- `φ` is a proper convex combination of the normalized functionals of `μA` and `μAc`.
  have hball (r : ℝ) (hr : 0 < r) (m : regularSubmodule X 𝕜) (hm : ‖m‖ = r) :
      toDual X 𝕜 ((r⁻¹ : 𝕜) • m) ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, regularSubmodule.norm_toDual, norm_smul, hm, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hsmul (r : ℝ) (hr : 0 < r) (m : regularSubmodule X 𝕜) :
      r • toDual X 𝕜 ((r⁻¹ : 𝕜) • m) = toDual X 𝕜 m := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (E := StrongDual 𝕜 C(X, 𝕜)), ← _root_.map_smul,
      smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 hr.ne'), one_smul]
  have hseg : φ ∈ openSegment ℝ (toDual X 𝕜 ((s⁻¹ : 𝕜) • μA)) (toDual X 𝕜 ((t⁻¹ : 𝕜) • μAc)) :=
    ⟨s, t, hs, ht, hst, by rw [hsmul s hs, hsmul t ht, ← _root_.map_add, hsum,
      toDual_dualEquiv_symm_apply]⟩
  -- Extremality makes the first functional equal to `φ`, so `μ` would vanish off `A`.
  have hμ : (s⁻¹ : 𝕜) • μA = μ :=
    toDual_injective <| (hφ.2 (hball s hs μA hμA) (hball t ht μAc hμAc) hseg).trans
      (toDual_dualEquiv_symm_apply φ).symm
  apply hAc0
  rw [← hμ]
  simp [μA, variation_smul, variation_restrict hA, Measure.restrict_apply hA.compl]

end Borel

/-- A unimodular multiple `c • δₓ` of a point evaluation is an extreme point of the closed unit
ball of the dual of `C(X, 𝕜)`. -/
theorem smul_evalCLM_mem_extremePoints_closedBall {c : 𝕜} (hc : ‖c‖ = 1) (x : X) :
    c • ContinuousMap.evalCLM 𝕜 x ∈ extremePoints ℝ (closedBall (0 : StrongDual 𝕜 C(X, 𝕜)) 1) := by
  borelize X
  -- A functional of norm at most one whose measure gives `{x}` the mass `c` is `c • δₓ`.
  have key (ψ : StrongDual 𝕜 C(X, 𝕜)) (hψ : ψ ∈ closedBall 0 1)
      (hψx : ((dualEquiv X 𝕜).symm ψ : VectorMeasure X 𝕜) {x} = c) :
      ψ = c • ContinuousMap.evalCLM 𝕜 x := by
    set μ := ((dualEquiv X 𝕜).symm ψ : VectorMeasure X 𝕜)
    have h1 : μ.variation univ ≤ 1 := by
      rw [← eNorm_eq, LinearIsometryEquiv.eNorm_map, ← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.1 hψ)
    have h2 : μ.variation {x} = 1 := by
      rw [variation_apply_singleton, hψx, ← ofReal_norm, hc, ENNReal.ofReal_one]
    rw [← hψx]
    refine eq_smul_evalCLM_of_variation_compl_singleton_eq_zero ?_
    rw [measure_compl (measurableSet_singleton x) (measure_ne_top _ _), h2]
    exact tsub_eq_zero_of_le h1
  refine ⟨mem_closedBall_zero_iff.2 ?_, fun φ₁ hφ₁ φ₂ hφ₂ ⟨a, b, ha, hb, hab, hφ⟩ ↦ ?_⟩
  · rw [norm_smul, hc, one_mul, ContinuousMap.norm_evalCLM]
  -- Evaluating the representing measures at `{x}` gives `a μ₁{x} + b μ₂{x} = c`.
  set u := ((dualEquiv X 𝕜).symm φ₁ : VectorMeasure X 𝕜) {x}
  set v := ((dualEquiv X 𝕜).symm φ₂ : VectorMeasure X 𝕜) {x}
  have huv : a • u + b • v = c := by
    have := congr_arg (fun ψ ↦ ((dualEquiv X 𝕜).symm ψ : VectorMeasure X 𝕜) {x}) hφ
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) (E := StrongDual 𝕜 C(X, 𝕜)) a,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) (E := StrongDual 𝕜 C(X, 𝕜)) b] at this
    simp only [_root_.map_add, _root_.map_smul, dualEquiv_symm_evalCLM, Submodule.coe_add,
      Submodule.coe_smul, coe_dirac, add_apply, smul_apply,
      dirac_apply_of_mem (measurableSet_singleton x) (mem_singleton x)] at this
    simpa only [smul_eq_mul, mul_one, RCLike.real_smul_eq_coe_mul] using this
  have hu : u ∈ closedBall (0 : 𝕜) 1 := mem_closedBall_zero_iff.2 <|
    (norm_apply_le _ _).trans (by simpa using hφ₁)
  have hv : v ∈ closedBall (0 : 𝕜) 1 := mem_closedBall_zero_iff.2 <|
    (norm_apply_le _ _).trans (by simpa using hφ₂)
  -- Since `c` is an extreme point of the unit ball of `𝕜`, the mass `μ₁{x}` is `c`.
  exact key φ₁ hφ₁ <| (StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : 𝕜) 1
    (mem_sphere_zero_iff_norm.2 hc)).2 hu hv ⟨a, b, ha, hb, hab, huv⟩

/-- An extreme point of the closed unit ball of the dual of `C(X, 𝕜)` is a unimodular multiple
`c • δₓ` of a point evaluation. -/
theorem exists_smul_evalCLM_eq_of_mem_extremePoints_closedBall [Nonempty X]
    {φ : StrongDual 𝕜 C(X, 𝕜)}
    (hφ : φ ∈ extremePoints ℝ (closedBall (0 : StrongDual 𝕜 C(X, 𝕜)) 1)) :
    ∃ x : X, ∃ c : 𝕜, ‖c‖ = 1 ∧ c • ContinuousMap.evalCLM 𝕜 x = φ := by
  borelize X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : Nontrivial (StrongDual 𝕜 C(X, 𝕜)) := ⟨⟨ContinuousMap.evalCLM 𝕜 x₀, 0, fun h ↦ by
    simpa [h] using ContinuousMap.norm_evalCLM (𝕜 := 𝕜) (E := 𝕜) x₀⟩⟩
  have hφ1 : ‖φ‖ = 1 := mem_sphere_zero_iff_norm.1
    (extremePoints_closedBall_subset_sphere (A := StrongDual 𝕜 C(X, 𝕜)) hφ)
  set ν := ((dualEquiv X 𝕜).symm φ : VectorMeasure X 𝕜).variation
  have hν : ν ≠ 0 := by
    rw [Ne, variation_eq_zero, ZeroMemClass.coe_eq_zero, LinearIsometryEquiv.map_eq_zero_iff]
    rintro rfl
    simp at hφ1
  -- The support of `ν` is a single point `x`.
  obtain ⟨x, hx⟩ : ν.support.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    apply hν
    rw [← Measure.measure_univ_eq_zero, ← compl_empty, ← h]
    exact Measure.measure_compl_support_of_regular
  have hsupp : ν.support ⊆ {x} := by
    intro y hy
    by_contra hyx
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation (Ne.symm hyx)
    have hU0 : ν U ≠ 0 := ((Measure.mem_support_iff_forall x).1 hx U (hU.mem_nhds hxU)).ne'
    have hUc0 : ν Uᶜ ≠ 0 := (((Measure.mem_support_iff_forall y).1 hy V (hV.mem_nhds hyV)).trans_le
      (measure_mono hUV.subset_compl_left)).ne'
    exact (variation_eq_zero_or_variation_compl_eq_zero hφ hφ1 hU.measurableSet).elim hU0 hUc0
  -- By regularity `ν` vanishes off its support, so `φ = μ {x} • δₓ`.
  have h0 : ν {x}ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 hsupp) Measure.measure_compl_support_of_regular
  have hφx := eq_smul_evalCLM_of_variation_compl_singleton_eq_zero h0
  refine ⟨x, _, ?_, hφx.symm⟩
  rw [hφx, norm_smul, ContinuousMap.norm_evalCLM, mul_one] at hφ1
  exact hφ1

/-- **Arens–Kelley.** For a nonempty compact Hausdorff space `X`, the extreme points of the closed
unit ball of the dual of `C(X, 𝕜)` are exactly the unimodular multiples `c • δₓ` of the point
evaluations. -/
theorem extremePoints_closedBall_continuousMap [Nonempty X] :
    extremePoints ℝ (closedBall (0 : StrongDual 𝕜 C(X, 𝕜)) 1) =
      {φ | ∃ x : X, ∃ c : 𝕜, ‖c‖ = 1 ∧ c • ContinuousMap.evalCLM 𝕜 x = φ} := by
  ext φ
  refine ⟨exists_smul_evalCLM_eq_of_mem_extremePoints_closedBall, ?_⟩
  rintro ⟨x, c, hc, rfl⟩
  exact smul_evalCLM_mem_extremePoints_closedBall hc x

end StrongDual
