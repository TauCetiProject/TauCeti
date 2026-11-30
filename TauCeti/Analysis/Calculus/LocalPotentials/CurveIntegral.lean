/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import TauCeti.Analysis.Calculus.LocalPotentials.PathIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparison of `TauCeti.potentialIntegral` with Mathlib's `curveIntegral`

Along a path `γ` admitting a primitive `G : I → F` of a covector field `α : E → E →L[ℝ] F`,
extending `G` to `ℝ` via `Set.IccExtend` yields a continuous function whose derivative at any
interior point where `γ.extend` is differentiable equals `curveIntegralFun α γ t`
(`TauCeti.IsPrimitiveAlong.hasDerivAt_IccExtend`). Under completeness of `F`, the fundamental
theorem of calculus therefore identifies `TauCeti.potentialIntegral α γ` with Mathlib's
`curveIntegral α γ` whenever `γ.extend` is differentiable on `(0, 1)` and `CurveIntegrable α γ`
holds (`TauCeti.IsPrimitiveAlong.potentialIntegral_eq_curveIntegral`), and in particular for `C¹`
paths in the domain of `HasLocalPotentials`
(`TauCeti.HasLocalPotentials.potentialIntegral_eq_curveIntegral`).

## Main results

* `TauCeti.IsPrimitiveAlong.hasDerivAt_IccExtend`: pointwise derivative on `(0, 1)` of the
  `IccExtend` extension of a primitive along `γ`.
* `TauCeti.IsPrimitiveAlong.potentialIntegral_eq_curveIntegral`: `potentialIntegral α γ =
  curveIntegral α γ` for differentiable `γ.extend` on `(0, 1)` with `CurveIntegrable α γ`.
* `TauCeti.HasLocalPotentials.potentialIntegral_eq_curveIntegral`: specialization to
  `HasLocalPotentials U α` and paths `C¹` on `[0, 1]`.
-/

public section

noncomputable section

open Set MeasureTheory Filter unitInterval
open scoped Topology ContDiff

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near an interior time `t ∈ (0, 1)` where `γ.extend` is differentiable, the `IccExtend`
extension of a primitive `G` of `α` along `γ` has derivative `curveIntegralFun α γ t`. -/
theorem IsPrimitiveAlong.hasDerivAt_IccExtend {α : E → E →L[ℝ] F} {a b : E} {γ : Path a b}
    {G : I → F} (hG : IsPrimitiveAlong α γ G) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hγ : DifferentiableAt ℝ γ.extend t) :
    HasDerivAt (IccExtend zero_le_one G) (curveIntegralFun α γ t) t := by
  let t₀ : unitInterval := ⟨t, Ioo_subset_Icc_self ht⟩
  obtain ⟨g, hg_fderiv, hG_inc⟩ := isPrimitiveAlongAt_iff.mp (isPrimitiveAlong_iff.mp hG t₀)
  have ht_nhds : Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have ht_icc : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have heq_G : IccExtend zero_le_one G =ᶠ[𝓝 t] fun s ↦ g (γ.extend s) + (G t₀ - g (γ t₀)) := by
    have hproj : Tendsto (Set.projIcc (0 : ℝ) 1 zero_le_one) (𝓝 t) (𝓝 t₀) := by
      have h : ContinuousAt (Set.projIcc (0 : ℝ) 1 zero_le_one) t := continuous_projIcc.continuousAt
      simpa only [t₀, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)] using h.tendsto
    filter_upwards [ht_nhds, hproj.eventually hG_inc] with s hs hGs
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
    rw [Set.projIcc_of_mem zero_le_one hs'] at hGs
    simp only [IccExtend_of_mem _ _ hs', γ.extend_apply hs']
    rw [eq_add_of_sub_eq hGs]
    abel
  have hγ_deriv : HasDerivAt γ.extend (derivWithin γ.extend (Icc 0 1) t) t := by
    rw [derivWithin_of_mem_nhds ht_icc]
    exact hγ.hasDerivAt
  have hγt : γ.extend t = γ t₀ := γ.extend_apply (Ioo_subset_Icc_self ht)
  have hg_deriv : HasDerivAt (fun s ↦ g (γ.extend s) + (G t₀ - g (γ t₀)))
      (curveIntegralFun α γ t) t := by
    have hd : HasDerivAt (g ∘ γ.extend) (α (γ.extend t) (derivWithin γ.extend (Icc 0 1) t)) t :=
      ((by simpa only [← hγt] using hg_fderiv.self_of_nhds) :
        HasFDerivAt g (α (γ.extend t)) (γ.extend t)).comp_hasDerivAt t hγ_deriv
    simpa only [Function.comp_def, curveIntegralFun_def] using hd.add_const (G t₀ - g (γ t₀))
  exact hg_deriv.congr_of_eventuallyEq heq_G

/-- When `γ` admits a primitive along `α`, `γ.extend` is differentiable on `(0, 1)`,
`CurveIntegrable α γ` holds, and `F` is complete, `TauCeti.potentialIntegral α γ` agrees with
Mathlib's `curveIntegral α γ`. -/
theorem IsPrimitiveAlong.potentialIntegral_eq_curveIntegral [CompleteSpace F]
    {α : E → E →L[ℝ] F} {a b : E} {γ : Path a b} {G : I → F} (hG : IsPrimitiveAlong α γ G)
    (hγ : DifferentiableOn ℝ γ.extend (Ioo 0 1)) (hint : CurveIntegrable α γ) :
    potentialIntegral α γ = curveIntegral α γ := by
  have hGext_cont : ContinuousOn (IccExtend zero_le_one G) (Icc 0 1) :=
    (continuous_IccExtend_iff.mpr (hG.continuous γ.continuous)).continuousOn
  have hGext_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (IccExtend zero_le_one G) (curveIntegralFun α γ t) t :=
    fun t ht ↦ hG.hasDerivAt_IccExtend ht ((hγ t ht).differentiableAt (isOpen_Ioo.mem_nhds ht))
  rw [hG.potentialIntegral_eq, curveIntegral_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hGext_cont hGext_deriv hint]
  simp [IccExtend_left, IccExtend_right]

/-- For a covector field `α : E → E →L[ℝ] F` with `HasLocalPotentials U α` and complete
coefficients, `TauCeti.potentialIntegral` along a path `γ` that is `C¹` on `[0, 1]` and stays in
`U` agrees with Mathlib's `curveIntegral α γ`. -/
theorem HasLocalPotentials.potentialIntegral_eq_curveIntegral [CompleteSpace F]
    {U : Set E} {α : E → E →L[ℝ] F} (hα : HasLocalPotentials U α)
    {a b : E} {γ : Path a b} (hγ : ContDiffOn ℝ 1 γ.extend (Icc 0 1))
    (hγU : ∀ t : unitInterval, γ t ∈ U) :
    potentialIntegral α γ = curveIntegral α γ := by
  obtain ⟨G, hG⟩ := hα.exists_isPrimitiveAlong γ.continuous hγU
  exact hG.potentialIntegral_eq_curveIntegral
    ((hγ.differentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
    (hα.continuousOn.curveIntegrable_of_contDiffOn hγ hγU)

end TauCeti
