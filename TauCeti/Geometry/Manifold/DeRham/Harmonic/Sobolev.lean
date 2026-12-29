/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.SobolevPairing
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.AlternatingForm

/-!
# Pairings of Sobolev forms with harmonic forms

On a closed oriented Riemannian manifold, the `L²` pairings `∫ ⟨u, α i⟩ dV` with a family `α` of
harmonic `k`-forms are defined for `k`-forms `u` in the Sobolev space `H^s`, for every real order
`s`, since the `α i` are smooth. They form a continuous linear map `H^s → ℝ^ι`. If the `α i` span
the harmonic forms, for instance if they are a basis, this map is injective on the harmonic forms.
So it can serve as the lower-order term in the elliptic estimate `‖u‖ ≤ C (‖D u‖ + ‖j u‖)` for an
operator `D` whose kernel consists of harmonic forms.

## Main definitions

* `TauCeti.SquareChartPartition.harmonicPairing`: the `L²` pairings with a family of harmonic forms,
  as a continuous linear map on `H^s`.

## Main results

* `TauCeti.SquareChartPartition.harmonicPairing_ofContMDiffSection_apply`: on smooth forms the
  pairings are the integrals `∫ ⟨θ, α i⟩ dV`.
* `TauCeti.SquareChartPartition.eq_zero_of_harmonicPairing_eq_zero`: a harmonic form that pairs to
  zero with a spanning family of harmonic forms vanishes.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), Chapter 6 (the Hodge theorem).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.SquareChartPartition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace M] [BorelSpace M]
  {m k l : ℕ} {o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)} {hkl : k + l = m}
  {κ ι : Type*} [Fintype κ]
  (P : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n)
    ((CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) →L[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

-- The Riemannian volume is defined for a continuous metric, which the smooth one is.
attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

local notation "gram" =>
  alternatingFormRiemannianMetric (CoordinateSpace n) I₀ (fun x : M ↦ TangentSpace I₀ x) ∞ k

/-- **The `L²` pairings with harmonic forms**, `u ↦ (∫ ⟨u, α i⟩ dV)ᵢ` for a family `α` of harmonic
`k`-forms, as a continuous linear map on the Sobolev space `H^s` of `k`-forms, for any real order
`s`. -/
def harmonicPairing (s : ℝ) (α : ι → harmonicForms o hkl) : P.sobolevSpace s →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ (P.sobolevMetricPairing P gram (add_neg_cancel s).ge).flip
    (P.ofContMDiffSection (-s) (SmoothBundleForm.toContMDiffSection (α i).val))

/-- On smooth forms the pairings with harmonic forms are the integrals `∫ ⟨θ, α i⟩ dV`. -/
@[simp]
theorem harmonicPairing_ofContMDiffSection_apply (s : ℝ) (α : ι → harmonicForms o hkl)
    (θ : SmoothForm I₀ M ℝ k) (i : ι) :
    P.harmonicPairing s α (P.ofContMDiffSection s (SmoothBundleForm.toContMDiffSection θ)) i =
      ∫ x, alternatingFormInner (TangentSpace I₀ x) k (θ.val x) ((α i).val.val x)
        ∂riemannianVolume I₀ M := by
  simp [harmonicPairing]

/-- **The pairings with harmonic forms are injective on the harmonic forms.** If the `α i` span the
harmonic `k`-forms, a harmonic form whose `L²` pairings with all `α i` vanish is zero. -/
theorem eq_zero_of_harmonicPairing_eq_zero {s : ℝ} {α : ι → harmonicForms o hkl}
    (hα : Submodule.span ℝ (Set.range α) = ⊤) {θ : SmoothForm I₀ M ℝ k}
    (hθ : θ ∈ harmonicForms o hkl)
    (h : P.harmonicPairing s α
      (P.ofContMDiffSection s (SmoothBundleForm.toContMDiffSection θ)) = 0) : θ = 0 := by
  -- The pairing with `θ`, as a linear functional on the harmonic forms.
  let ℓ : harmonicForms o hkl →ₗ[ℝ] ℝ :=
    (P.sobolevMetricPairing P gram (add_neg_cancel s).ge
      (P.ofContMDiffSection s (SmoothBundleForm.toContMDiffSection θ))).toLinearMap ∘ₗ
        P.ofContMDiffSection (-s) ∘ₗ
          (SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial M ℝ) k).toLinearMap ∘ₗ
            Submodule.subtype _
  have hℓ (β : harmonicForms o hkl) : ℓ β =
      ∫ x, alternatingFormInner (TangentSpace I₀ x) k (θ.val x) (β.val.val x)
        ∂riemannianVolume I₀ M := by
    simp [ℓ, SmoothBundleForm.toContMDiffSectionEquiv_apply]
  -- It vanishes on the `α i`, hence on all harmonic forms, and so on `θ`.
  have hℓ₀ : ℓ = 0 := LinearMap.ext_on_range hα fun i ↦ by
    rw [hℓ, ← P.harmonicPairing_ofContMDiffSection_apply s, h]
    rfl
  have hθθ : P.sobolevMetricPairing P gram (add_zero (0 : ℝ)).ge
      (P.ofContMDiffSection 0 (SmoothBundleForm.toContMDiffSection θ))
      (P.ofContMDiffSection 0 (SmoothBundleForm.toContMDiffSection θ)) = 0 := by
    simpa [hℓ₀] using (hℓ ⟨θ, hθ⟩).symm
  have h₀ := P.ofContMDiffSection_injective 0
    (((P.sobolevMetricPairing_self_eq_zero_iff _ _).1 hθθ).trans (map_zero _).symm)
  exact (SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial M ℝ) k).injective (by
    simpa [SmoothBundleForm.toContMDiffSectionEquiv_apply] using h₀)

end TauCeti.SquareChartPartition
