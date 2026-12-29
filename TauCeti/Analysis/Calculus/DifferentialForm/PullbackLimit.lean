/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Convergence of the integrals of pullbacks of differential forms

Let `v : V → F` be a `C¹` map and `ψ i` maps of `F` with uniformly bounded derivatives, such that
`ψ i ∘ v` is eventually equal to `v` near every point. For a bounded continuous `n`-form `θ` on `F`,
the integrals of the pullbacks `(ψ i ∘ v)^* θ` tend to the integral of `v^* θ`, provided that the
pullbacks of the constant forms along `v` are integrable. The image of `v` may have wild closure:
the maps `ψ i` can then be used to flatten `θ` near a part of the closure which `v` does not reach.

The domination comes from the finite dimension of the space of alternating forms: the value of
`(ψ i ∘ v)^* θ` is bounded by the values of the pullbacks of finitely many constant forms.

## Main results

* `TauCeti.tendsto_integral_mul_compContinuousLinearMap_fderiv`: the convergence of the integrals.
-/

public section

open Filter MeasureTheory Module Topology

namespace TauCeti

/-- The values of an alternating form on a finite-dimensional space are bounded by its norm and the
values of finitely many forms, the elements of a basis. -/
private theorem exists_forall_abs_apply_le (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (n : ℕ) :
    ∃ (m : ℕ) (l : Fin m → F [⋀^Fin n]→L[ℝ] ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ (ξ : F [⋀^Fin n]→L[ℝ] ℝ) (w : Fin n → F), |ξ w| ≤ C * ‖ξ‖ * ∑ i, |l i w| := by
  let b := finBasis ℝ (F [⋀^Fin n]→L[ℝ] ℝ)
  let R := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  refine ⟨_, b, ‖R‖, norm_nonneg R, fun ξ w ↦ ?_⟩
  have hξ : ξ w = ∑ i, b.repr ξ i * b i w := by
    conv_lhs => rw [← b.sum_repr ξ]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [hξ, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  gcongr
  exact (norm_le_pi_norm (b.equivFun ξ) i).trans (R.le_opNorm ξ)

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [OpensMeasurableSpace V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {n : ℕ}

/-- **Convergence of the integrals of pullbacks.** Let `v : V → F` be a `C¹` map along which the
constant `n`-forms of `F` are integrable, `θ` a bounded continuous `n`-form and `a` a bounded
continuous function on `V`. If the `C¹` maps `ψ i` of `F` have uniformly bounded derivatives and,
near each point `c` with `a c ≠ 0`, `ψ i ∘ v` is eventually equal to `v`, then the integrals of
`a (ψ i ∘ v)^* θ` tend to the integral of `a v^* θ`. -/
theorem tendsto_integral_mul_compContinuousLinearMap_fderiv {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μ : Measure V} {v : V → F} (hv : ContDiff ℝ 1 v) (w : Fin n → V)
    (hint : ∀ α : F [⋀^Fin n]→L[ℝ] ℝ, Integrable (fun c ↦ α fun j ↦ fderiv ℝ v c (w j)) μ)
    {a : V → ℝ} (ha : Continuous a) {A : ℝ} (haA : ∀ c, |a c| ≤ A)
    {θ : F → F [⋀^Fin n]→L[ℝ] ℝ} (hθ : Continuous θ) {D : ℝ} (hD : ∀ z, ‖θ z‖ ≤ D)
    {ψ : ι → F → F} (hψ : ∀ i, ContDiff ℝ 1 (ψ i)) {B : ℝ} (hB : ∀ i z, ‖fderiv ℝ (ψ i) z‖ ≤ B)
    (hlim : ∀ c, a c ≠ 0 → ∀ᶠ i in l, ψ i ∘ v =ᶠ[𝓝 c] v) :
    Tendsto (fun i ↦ ∫ c, a c * (θ (ψ i (v c))).compContinuousLinearMap
      (fderiv ℝ (ψ i ∘ v) c) w ∂μ) l
        (𝓝 (∫ c, a c * (θ (v c)).compContinuousLinearMap (fderiv ℝ v c) w ∂μ)) := by
  obtain ⟨m, α, C, hC, hα⟩ := exists_forall_abs_apply_le F n
  refine tendsto_integral_filter_of_dominated_convergence
    (fun c ↦ A * (C * (D * B ^ n) * ∑ j, |α j fun i ↦ fderiv ℝ v c (w i)|))
    (.of_forall fun i ↦ ?_) (.of_forall fun i ↦ .of_forall fun c ↦ ?_)
    (((integrable_finsetSum _ fun j _ ↦ (hint (α j)).abs).const_mul _).const_mul _)
    (.of_forall fun c ↦ ?_)
  · have h1 : Continuous (fun c ↦ fderiv ℝ (ψ i ∘ v) c) :=
      ((hψ i).comp hv).continuous_fderiv one_ne_zero
    have h2 : Continuous fun c ↦ θ (ψ i (v c)) := hθ.comp ((hψ i).continuous.comp hv.continuous)
    have h3 : Continuous fun c ↦ θ (ψ i (v c)) fun j ↦ fderiv ℝ (ψ i ∘ v) c (w j) :=
      h2.eval (continuous_pi fun j ↦ h1.clm_apply continuous_const)
    exact (ha.mul h3).aestronglyMeasurable
  · have hchain : fderiv ℝ (ψ i ∘ v) c = (fderiv ℝ (ψ i) (v c)).comp (fderiv ℝ v c) :=
      fderiv_comp c ((hψ i).differentiable one_ne_zero _) (hv.differentiable one_ne_zero _)
    have : 0 ≤ B := (norm_nonneg _).trans (hB i 0)
    rw [Real.norm_eq_abs, abs_mul, hchain]
    refine mul_le_mul (haA c) ?_ (abs_nonneg _) ((abs_nonneg _).trans (haA c))
    refine (hα ((θ (ψ i (v c))).compContinuousLinearMap (fderiv ℝ (ψ i) (v c)))
      fun j ↦ fderiv ℝ v c (w j)).trans ?_
    gcongr
    refine (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Fintype.card_fin]
    gcongr
    exacts [(norm_nonneg _).trans (hD 0), hD _, hB i _]
  · by_cases hc : a c = 0
    · simpa [hc] using tendsto_const_nhds
    refine tendsto_const_nhds.congr' ((hlim c hc).mono fun i hi ↦ ?_)
    have h : ψ i (v c) = v c := hi.self_of_nhds
    dsimp only
    rw [h, hi.fderiv_eq]

end TauCeti
