/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Analysis.Sobolev.Local.FirstOrder.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.LinearSurjection
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Pullback of first-order local Sobolev classes by submersions

Let `E₀` and `E` be finite-dimensional real normed spaces with additive Haar measures, `Ω ⊆ E` and
`Ω₀ ⊆ E₀` open, and `θ : E₀ → E` a `C¹` map on `Ω₀` with surjective derivative at every point of
`Ω₀` and `θ(Ω₀) ⊆ Ω`. Precomposition with `θ` maps `W^{1,p}_loc(Ω; F)` into `W^{1,p}_loc(Ω₀; F)`
(`TauCeti.MemW1pLoc.comp_contDiffOn_of_surjective_fderiv`). A submersion need not be injective or
proper, and `E₀` and `E` may have different dimensions. The corresponding statement for local `Lᵖ`
classes is `TauCeti.MemLpLoc.comp_contDiffOn_of_surjective_fderiv`. The weak derivative is given
by the chain rule: if `u` has weak derivative `Du` on `Ω`, then `u ∘ θ` has weak derivative
`x ↦ Du(θ x) ∘ Dθ(x)` on `Ω₀` (`TauCeti.HasWeakFDerivOn.comp_contDiffOn_of_surjective_fderiv`).
For the projection `θ(x, t) = x` this is `TauCeti.HasWeakFDerivOn.comp_fst`: the weak derivative
at `(x, t)` sends `(h, s)` to `Du(x) h`, and the derivative in the added variable is zero.

The proof first treats linear maps. For the projection `Prod.fst : E₁ × E₂ → E₁`, the local `Lᵖ`
condition is `TauCeti.MemLpLoc.comp_fst` and the weak derivative is supplied by
`TauCeti.HasWeakFDerivOn.comp_fst` (`TauCeti.MemW1pLoc.comp_fst`). A surjective linear map `A` is
the first coordinate of the linear equivalence `ContinuousLinearMap.linearCoord`
(`TauCeti.MemW1pLoc.comp_surjective`). Near each point a submersion is `A ∘ Ψ` for `A = Dθ(x₀)` and
a `C¹` map `Ψ` with invertible derivative
(`ContDiffOn.exists_straightening_of_surjective_fderiv`), so `u ∘ θ = (u ∘ A) ∘ Ψ` is a change of
variables (`TauCeti.MemW1pLoc.comp_contDiffOn_diffeo`). Membership is local
(`TauCeti.memW1pLoc_iff_locally`).

## Main results

* `TauCeti.MemW1pLoc.comp_fst`: pullback along the first projection.
* `TauCeti.MemW1pLoc.comp_surjective`: pullback along a surjective linear map.
* `TauCeti.MemW1pLoc.comp_contDiffOn_of_surjective_fderiv`: pullback along a `C¹` submersion.
* `TauCeti.HasWeakFDerivOn.comp_contDiffOn_of_surjective_fderiv`: the weak chain rule along a
  `C¹` submersion.
-/

public section

open MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal

namespace TauCeti

section Linear

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {u : E₁ → F}

/-- **Pullback along the first projection.** If `u` belongs to `W^{1,p}_loc(V; F)`, then
`(x₁, x₂) ↦ u x₁` belongs to `W^{1,p}_loc(V × E₂; F)`. -/
theorem MemW1pLoc.comp_fst {μ₁ : Measure E₁} [μ₁.IsAddHaarMeasure] {μ₂ : Measure E₂}
    [μ₂.IsAddHaarMeasure] {V : Opens E₁} (hu : MemW1pLoc p V u μ₁) :
    MemW1pLoc p (Opens.comap (ContinuousMap.fst : C(E₁ × E₂, E₁)) V) (fun x ↦ u x.1)
      (μ₁.prod μ₂) := by
  obtain ⟨Du, hDu, hDup⟩ := hu.exists_hasWeakFDerivOn
  have hV : (Opens.comap (ContinuousMap.fst : C(E₁ × E₂, E₁)) V : Set (E₁ × E₂)) =
      Prod.fst ⁻¹' (V : Set E₁) := Opens.coe_comap _ _
  refine memW1pLoc_iff.2 ⟨hV ▸ hu.memLpLoc.comp_fst, _, hDu.comp_fst, ?_⟩
  rw [hV]
  exact (hDup.comp_fst (ν := μ₂)).clm_comp
    ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ F).flip (ContinuousLinearMap.fst ℝ E₁ E₂))

/-- **Pullback along a surjective linear map.** If `u` belongs to `W^{1,p}_loc(Ω; F)` and
`A : E₂ → E₁` is a surjective linear map, then `u ∘ A` belongs to `W^{1,p}_loc(A⁻¹ Ω; F)`. -/
theorem MemW1pLoc.comp_surjective {μ : Measure E₁} [μ.IsAddHaarMeasure] {ν : Measure E₂}
    [ν.IsAddHaarMeasure] {Ω : Opens E₁} (hu : MemW1pLoc p Ω u μ) {A : E₂ →L[ℝ] E₁}
    (hA : Function.Surjective A) :
    MemW1pLoc p (Opens.comap (ContinuousMap.ofClass A) Ω) (u ∘ A) ν := by
  have hp := hu.comp_fst (μ₂ := (Measure.addHaar : Measure (A : E₂ →ₗ[ℝ] E₁).ker))
  have h := hp.comp_continuousLinearEquiv (μ := ν) (A.linearCoord hA)
    (U := Opens.comap (ContinuousMap.ofClass A) Ω) fun x hx ↦ by simpa using hx
  convert h using 1
  ext x
  simp

end Linear

/-! ### Submersions -/

section Submersion

variable {E₀ E F : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {μ₀ : Measure E₀} [μ₀.IsAddHaarMeasure]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} {u : E → F}

/-- **Pullback by a `C¹` submersion.** If `u` belongs to `W^{1,p}_loc(Ω; F)` and `θ` is `C¹` on an
open set `Ω₀`, with surjective derivative at every point of `Ω₀`, and maps `Ω₀` into `Ω`, then
`u ∘ θ` belongs to `W^{1,p}_loc(Ω₀; F)`. The map `θ` need not be injective or proper, and the
dimensions of source and target may differ. -/
theorem MemW1pLoc.comp_contDiffOn_of_surjective_fderiv {Ω : Opens E} {Ω₀ : Opens E₀} {θ : E₀ → E}
    (hu : MemW1pLoc p Ω u μ) (hθ : ContDiffOn ℝ 1 θ Ω₀)
    (hsurj : ∀ x ∈ (Ω₀ : Set E₀), Function.Surjective (fderiv ℝ θ x)) (hmaps : MapsTo θ Ω₀ Ω) :
    MemW1pLoc p Ω₀ (fun x ↦ u (θ x)) μ₀ := by
  have : CompleteSpace F := hu.completeSpace
  refine memW1pLoc_iff_locally.2 fun x₀ hx₀ ↦ ?_
  obtain ⟨Ω₁, hΩ₁o, hx₀₁, hΩ₁, Ψ, hΨ, hdet, hAΨ⟩ :=
    hθ.exists_straightening_of_surjective_fderiv Ω₀.isOpen hx₀ (hsurj x₀ hx₀)
  refine ⟨⟨Ω₁, hΩ₁o⟩, hx₀₁, hΩ₁, ?_⟩
  have hv := (hu.comp_surjective (ν := μ₀) (hsurj x₀ hx₀)).comp_contDiffOn_diffeo
    (Ω' := ⟨Ω₁, hΩ₁o⟩) hΨ hdet fun x hx ↦ by simpa [hAΨ] using hmaps (hΩ₁ hx)
  simpa only [Function.comp_apply, hAΨ] using hv

/-- **The weak chain rule along a `C¹` submersion.** If `u` has weak derivative `Du` on an open set
`Ω`, and `θ` is `C¹` on an open set `Ω₀`, with surjective derivative at every point of `Ω₀`, and
maps `Ω₀` into `Ω`, then `u ∘ θ` has weak derivative `x ↦ Du (θ x) ∘L Dθ(x)` on `Ω₀`. -/
theorem HasWeakFDerivOn.comp_contDiffOn_of_surjective_fderiv {Ω : Opens E} {Ω₀ : Opens E₀}
    {θ : E₀ → E} {Du : E → E →L[ℝ] F} (hu : HasWeakFDerivOn μ Ω u Du)
    (hθ : ContDiffOn ℝ 1 θ Ω₀)
    (hsurj : ∀ x ∈ (Ω₀ : Set E₀), Function.Surjective (fderiv ℝ θ x)) (hmaps : MapsTo θ Ω₀ Ω) :
    HasWeakFDerivOn μ₀ Ω₀ (fun x ↦ u (θ x)) fun x ↦ (Du (θ x)).comp (fderiv ℝ θ x) := by
  have : CompleteSpace F := hu.completeSpace
  refine hasWeakFDerivOn_iff_locally.2 fun x₀ hx₀ ↦ ?_
  obtain ⟨Ω₁, hΩ₁o, hx₀₁, hΩ₁, Ψ, hΨ, hdet, hAΨ⟩ :=
    hθ.exists_straightening_of_surjective_fderiv Ω₀.isOpen hx₀ (hsurj x₀ hx₀)
  refine ⟨⟨Ω₁, hΩ₁o⟩, hx₀₁, ?_⟩
  have hv := (hu.comp_surjective (μ := μ₀) (hsurj x₀ hx₀)).comp_contDiffOn_diffeo
    (U := ⟨Ω₁, hΩ₁o⟩) hΨ hdet fun x hx ↦ by
      change fderiv ℝ θ x₀ (Ψ x) ∈ Ω
      rw [hAΨ]
      exact hmaps (hΩ₁ hx)
  have hfun : (fun x ↦ (u ∘ fderiv ℝ θ x₀) (Ψ x)) = fun x ↦ u (θ x) :=
    funext fun x ↦ by rw [Function.comp_apply, hAΨ]
  rw [hfun] at hv
  refine hv.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem hΩ₁o.measurableSet] with x hx
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ x) x :=
    ((hΨ.differentiableOn one_ne_zero x hx).differentiableAt (hΩ₁o.mem_nhds hx)).hasFDerivAt
  have hd : fderiv ℝ θ x = (fderiv ℝ θ x₀).comp (fderiv ℝ Ψ x) := by
    have hθΨ : θ = fun x ↦ fderiv ℝ θ x₀ (Ψ x) := funext fun x ↦ (hAΨ x).symm
    conv_lhs => rw [hθΨ]
    exact ((fderiv ℝ θ x₀).hasFDerivAt.comp x hΨd).fderiv
  simp only [hAΨ, hd, ContinuousLinearMap.comp_assoc]

end Submersion

end TauCeti
