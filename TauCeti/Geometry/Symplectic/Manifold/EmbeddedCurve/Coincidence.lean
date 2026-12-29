/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Area
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.UnitDisc

/-!
# Distinct embedded pseudoholomorphic images meet in finitely many points

Let `X` be a Hausdorff manifold with a smooth almost complex structure `J`. Two embedded
pseudoholomorphic images (`TauCeti.IsEmbeddedPseudoholomorphicImage`) either coincide or meet in a
finite set. This is the global form, for closed embedded curves, of the local fact that the
coincidences of two pseudoholomorphic curves accumulate only where one of them factors through the
other (McDuff–Salamon, Lemma 2.4.3, in the form
`TauCeti.germFactorsThrough_of_frequently_mem_image`). So two distinct embedded images meet in
finitely many points, as needed to define a sum of local intersection multiplicities.

The argument is `TauCeti.finite_preimage_range_or_range_subset_range`: if infinitely many points of
a compact connected curve `u₁` are mapped into the image of a closed immersed curve `u₀`, they
accumulate, so the germ of `u₁` at the accumulation point factors through a germ of `u₀`; the
points of the source of `u₁` at which this happens form an open and closed set, hence all of it, so
`u₁` takes its values in the image of `u₀`. Embedded curves are immersed
(`TauCeti.EmbeddedPseudoholomorphicCurve.mfderiv_ne_zero`) and, by elliptic regularity, smooth
(`TauCeti.EmbeddedPseudoholomorphicCurve.contMDiff`), so the argument applies to them in both
directions. Since an embedded image is infinite
(`TauCeti.IsEmbeddedPseudoholomorphicImage.infinite`), an embedded image contained in another one
is equal to it.

The same argument applies to a pseudoholomorphic disc `𝔻 → X` meeting an embedded curve in a
compact set of parameters. The disc cannot lie in the curve, since `𝔻` is not compact, so this set
is finite.

## Main results

* `TauCeti.EmbeddedPseudoholomorphicCurve.finite_preimage_range_or_range_subset_range`: a closed
  pseudoholomorphic curve, embedded or not, meets an embedded one finitely often or lies in it.
* `TauCeti.EmbeddedPseudoholomorphicCurve.finite_inter_range_or_range_eq`: the images of two
  embedded pseudoholomorphic curves meet in a finite set or are equal.
* `TauCeti.EmbeddedPseudoholomorphicCurve.mapsTo_range_mfderiv_of_range_subset`: a `C¹` map from a
  surface into the image of an embedded curve has `J`-invariant tangent planes where it is
  immersive.
* `TauCeti.EmbeddedPseudoholomorphicCurve.finite_preimage_range_of_isCompact`: a pseudoholomorphic
  disc meeting an embedded curve in a compact set of parameters meets it in a finite set.
* `TauCeti.IsEmbeddedPseudoholomorphicImage.finite_inter_or_eq`,
  `TauCeti.IsEmbeddedPseudoholomorphicImage.finite_inter_of_ne`: two distinct embedded
  pseudoholomorphic images meet in a finite set.
* `TauCeti.IsEmbeddedPseudoholomorphicImage.eq_of_subset`: an embedded pseudoholomorphic image
  contained in another one is equal to it.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), §2.4 (Lemma 2.4.3).
-/

public section

open Metric Set
open scoped Complex.UnitDisc Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {J : SmoothAlmostComplexStructure I X}

/-- **A closed curve meets an embedded curve finitely often or lies in it.** A pseudoholomorphic
map `g` from a compact connected Riemann surface, which may be singular or multiply covered, either
maps only finitely many points into the image of the embedded curve `C`, or takes all its values
there. -/
theorem EmbeddedPseudoholomorphicCurve.finite_preimage_range_or_range_subset_range
    (C : EmbeddedPseudoholomorphicCurve J) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ∞ S] [CompactSpace S] [PreconnectedSpace S] {g : S → X}
    (hg : ContMDiff 𝓘(ℝ, ℂ) I 1 g) (hJg : IsPseudoholomorphic (ofComplexManifold ℂ S) J g) :
    (g ⁻¹' range C.toFun).Finite ∨ range g ⊆ range C.toFun :=
  _root_.TauCeti.finite_preimage_range_or_range_subset_range (C.contMDiff.of_le (by simp))
    C.isPseudoholomorphic C.mfderiv_ne_zero hg hJg
    ((isCompact_range C.continuous).isClosed.preimage hg.continuous).isCompact

/-- **The images of two embedded pseudoholomorphic curves meet in a finite set or are equal.** -/
theorem EmbeddedPseudoholomorphicCurve.finite_inter_range_or_range_eq
    (C C' : EmbeddedPseudoholomorphicCurve J) :
    (range C.toFun ∩ range C'.toFun).Finite ∨ range C.toFun = range C'.toFun := by
  have h (C C' : EmbeddedPseudoholomorphicCurve J) :
      (C'.toFun ⁻¹' range C.toFun).Finite ∨ range C'.toFun ⊆ range C.toFun :=
    C.finite_preimage_range_or_range_subset_range C'.isImmersion.contMDiff C'.isPseudoholomorphic
  -- The intersection is the image of the points of either curve mapped into the other image.
  rcases h C C' with h₁ | h₁
  · exact .inl (by simpa only [image_preimage_eq_inter_range] using h₁.image C'.toFun)
  rcases h C' C with h₂ | h₂
  · exact .inl (by simpa only [image_preimage_eq_range_inter] using h₂.image C.toFun)
  · exact .inr (h₂.antisymm h₁)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- **Immersed surfaces in an embedded curve have invariant tangent planes.** If a `C¹` map `w` from
a surface takes its values in the image of an embedded pseudoholomorphic curve and has injective
differential at `y`, then the image of that differential is invariant under `J`: it is the tangent
plane of the curve. -/
theorem EmbeddedPseudoholomorphicCurve.mapsTo_range_mfderiv_of_range_subset
    (C : EmbeddedPseudoholomorphicCurve J) {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {w : S → X} (hw : ContMDiff 𝓘(ℝ, ℂ) I 1 w) (hwC : range w ⊆ range C.toFun) {y : S}
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) I w y)) :
    MapsTo (J (w y)) (range (mfderiv 𝓘(ℝ, ℂ) I w y)) (range (mfderiv 𝓘(ℝ, ℂ) I w y)) := by
  -- Factor `w` through the curve, by a differentiable map `ψ` of surfaces.
  choose ψ hψ using range_subset_iff.1 hwC
  obtain rfl : C.toFun ∘ ψ = w := funext hψ
  have hcomp := mfderiv_comp y (C.isImmersion.contMDiff.mdifferentiableAt one_ne_zero)
    ((C.isSmoothEmbedding.contMDiff_iff_comp.2 hw).mdifferentiableAt one_ne_zero)
  -- The differential of `ψ` is an injective endomorphism of the plane, hence surjective.
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y) := by
    have : FiniteDimensional ℝ ℂ := .of_finrank_pos (by simp)
    refine @LinearMap.surjective_of_injective ℝ ℂ _ _ _ this
      (f := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y : ℂ →L[ℝ] ℂ).toLinearMap) ?_
    rw [hcomp] at hinj
    exact Function.Injective.of_comp hinj
  have hrange : range (mfderiv 𝓘(ℝ, ℂ) I (C.toFun ∘ ψ) y) =
      range (mfderiv 𝓘(ℝ, ℂ) I C.toFun (ψ y)) := by
    rw [hcomp]
    exact hsurj.range_comp _
  rw [hrange]
  exact (C.isPseudoholomorphic.isPseudoholomorphicAt (ψ y)).mapsTo_range_mfderiv

/-- **Pseudoholomorphic discs meet an embedded curve finitely often.** Let `σ : 𝔻 → X` be the
restriction of a map `u : ℂ → X` which is `C¹` and `J`-holomorphic on the open unit disc. If `σ`
meets the curve `C` in a compact set of parameters, this set is finite: otherwise its points would
accumulate, `σ` would lie in `C`, and the set would be all of the noncompact `𝔻`. -/
theorem EmbeddedPseudoholomorphicCurve.finite_preimage_range_of_isCompact
    (C : EmbeddedPseudoholomorphicCurve J) {σ : C(𝔻, X)}
    (hσ : IsCompact (σ ⁻¹' range C.toContinuousMap)) {u : ℂ → X} (hu : ∀ z : 𝔻, u z = σ z)
    (huC : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 1))
    (hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 1)) :
    (σ ⁻¹' range C.toContinuousMap).Finite := by
  rw [C.coe_toContinuousMap] at hσ ⊢
  refine (_root_.TauCeti.finite_preimage_range_or_range_subset_range (C.contMDiff.of_le (by simp))
    C.isPseudoholomorphic C.mfderiv_ne_zero (huC.contMDiff_unitDisc hu)
    (hhol.isPseudoholomorphic_unitDisc hu) hσ).resolve_right fun hσC ↦ ?_
  rw [preimage_eq_univ_iff.2 hσC] at hσ
  exact noncompact_univ 𝔻 hσ

namespace IsEmbeddedPseudoholomorphicImage

variable {S T : Set X}

/-- **Two embedded pseudoholomorphic images meet in a finite set or are equal.** -/
theorem finite_inter_or_eq (hS : IsEmbeddedPseudoholomorphicImage J S)
    (hT : IsEmbeddedPseudoholomorphicImage J T) : (S ∩ T).Finite ∨ S = T := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  obtain ⟨C', rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hT
  exact C.finite_inter_range_or_range_eq C'

/-- **Distinct embedded pseudoholomorphic images meet in a finite set.** -/
theorem finite_inter_of_ne (hS : IsEmbeddedPseudoholomorphicImage J S)
    (hT : IsEmbeddedPseudoholomorphicImage J T) (hST : S ≠ T) : (S ∩ T).Finite :=
  (hS.finite_inter_or_eq hT).resolve_right hST

/-- **An embedded pseudoholomorphic image contained in another one is equal to it.** -/
theorem eq_of_subset (hS : IsEmbeddedPseudoholomorphicImage J S)
    (hT : IsEmbeddedPseudoholomorphicImage J T) (hST : S ⊆ T) : S = T := by
  have hinf := hS.infinite
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  obtain ⟨C', rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hT
  exact range_eq_range_of_range_subset_range (C.contMDiff.of_le (by simp)) C.isPseudoholomorphic
    C.mfderiv_ne_zero (C'.contMDiff.of_le (by simp)) C'.isPseudoholomorphic hST hinf

end IsEmbeddedPseudoholomorphicImage

end TauCeti
