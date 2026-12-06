/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Kahler

/-!
# Pulling back compatible and Kähler forms along pseudoholomorphic immersions

Let `u : M' → M` be a smooth map which is pseudoholomorphic for almost complex structures `j` on
`M'` and `J` on `M`, so that its derivative intertwines them, `du ∘ j = J ∘ du`. Then the pullback
`u^* σ` of a two-form `σ` invariant under `J` is invariant under `j`
(`TauCeti.SmoothTwoForm.Invariant.mpullback`). If moreover the derivative of `u` is injective at
every point, as for an immersion, the pullback of a form taming `J` tames `j`, since
`(u^* σ)(v, j v) = σ(du v, J du v) > 0` for `v ≠ 0` (`TauCeti.SmoothTwoForm.Tames.mpullback`). So
compatible forms pull back to compatible forms along pseudoholomorphic immersions
(`TauCeti.SmoothTwoForm.Compatible.mpullback`).

Closed forms pull back to closed forms, and the almost complex structure of a complex manifold is
integrable. Hence the restriction of a Kähler form to a complex submanifold, or more generally its
pullback along a holomorphic immersion of complex manifolds, is again Kähler
(`TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold`). This is how projective
manifolds, such as complex submanifolds of products of projective spaces, inherit Kähler forms
from the Fubini–Study forms.

## Main results

* `TauCeti.SmoothTwoForm.Invariant.mpullback`, `TauCeti.SmoothTwoForm.Tames.mpullback` and
  `TauCeti.SmoothTwoForm.Compatible.mpullback`: pullbacks along pseudoholomorphic maps, with
  injective derivative for tameness.
* `TauCeti.SmoothTwoForm.IsKahler.mpullback_ofComplexManifold`: the pullback of a Kähler form
  along a holomorphic immersion of complex manifolds is Kähler.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Section 3.1 (complex submanifolds of Kähler manifolds are Kähler).
-/

public section

open Function
open scoped ContDiff Manifold TauCeti.ComplexManifold

noncomputable section

namespace TauCeti.SmoothTwoForm

section Pseudoholomorphic

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {j : SmoothAlmostComplexStructure I' M'} {u : M' → M}

/-- **Invariance pulls back along pseudoholomorphic maps.** If `σ` is invariant under `J` and `u`
is pseudoholomorphic for `j` and `J`, then `u^* σ` is invariant under `j`. -/
theorem Invariant.mpullback (hσ : σ.Invariant J) (hu : ContMDiff I' I ∞ u)
    (hJ : IsPseudoholomorphic j J u) : Invariant (SmoothForm.mpullback u hu σ) j :=
  invariant_iff.2 fun x v w ↦ by
    rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
      (hJ.isPseudoholomorphicAt x).mfderiv_apply_commute,
      (hJ.isPseudoholomorphicAt x).mfderiv_apply_commute, invariant_iff.1 hσ]

/-- **Tameness pulls back along pseudoholomorphic immersions.** If `σ` tames `J` and `u` is
pseudoholomorphic for `j` and `J` with injective derivative at every point, then `u^* σ` tames
`j`. -/
theorem Tames.mpullback (hσ : σ.Tames J) (hu : ContMDiff I' I ∞ u)
    (hJ : IsPseudoholomorphic j J u) (hinj : ∀ x, Injective (mfderiv I' I u x)) :
    Tames (SmoothForm.mpullback u hu σ) j :=
  tames_iff.2 fun x v hv ↦ by
    rw [SmoothForm.eval₂_mpullback, (hJ.isPseudoholomorphicAt x).mfderiv_apply_commute]
    exact tames_iff.1 hσ _ _ fun h ↦ hv (hinj x (h.trans (map_zero _).symm))

/-- **Compatibility pulls back along pseudoholomorphic immersions.** If `σ` is compatible with `J`
and `u` is pseudoholomorphic for `j` and `J` with injective derivative at every point, then `u^* σ`
is compatible with `j`. -/
theorem Compatible.mpullback (hσ : σ.Compatible J) (hu : ContMDiff I' I ∞ u)
    (hJ : IsPseudoholomorphic j J u) (hinj : ∀ x, Injective (mfderiv I' I u x)) :
    Compatible (SmoothForm.mpullback u hu σ) j :=
  ⟨hσ.invariant.mpullback hu hJ, hσ.tames.mpullback hu hJ hinj⟩

end Pseudoholomorphic

section ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℂ, E') ∞ M']
  {σ : SmoothTwoForm 𝓘(ℝ, E) M} {u : M' → M}

/-- **Kähler forms pull back along holomorphic immersions.** If `σ` is a Kähler form on the
complex manifold `M` and `u : M' → M` is a holomorphic map of complex manifolds whose real
derivative is injective at every point, then `u^* σ` is a Kähler form on `M'`. In particular the
restriction of a Kähler form to a complex submanifold is Kähler. -/
theorem IsKahler.mpullback_ofComplexManifold
    (hσ : σ.IsKahler (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hu : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ u) (hhol : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) u)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) u x)) :
    IsKahler (SmoothForm.mpullback u hu σ)
      (SmoothAlmostComplexStructure.ofComplexManifold E' M') :=
  isKahler_ofComplexManifold_iff.2 ⟨hσ.isClosed.mpullback u hu, hσ.compatible.mpullback hu
    (isPseudoholomorphic_ofComplexManifold_iff.2 hhol) hinj⟩

end ComplexManifold

end TauCeti.SmoothTwoForm
