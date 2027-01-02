/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.IncidenceSign
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TorusLabel
import TauCeti.Geometry.Manifold.Diffeomorph.Regularity
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence.AmbientMap
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.AmbientMap

/-!
# Embedded pseudoholomorphic curves under pseudoholomorphic diffeomorphisms

Let `v : X ≃ X'` be a pseudoholomorphic diffeomorphism of almost complex manifolds `(X, J)` and
`(X', K)`. Composing with `v` carries the embedded pseudoholomorphic curves `u : Σ → X` to those of
`X'` (`TauCeti.EmbeddedPseudoholomorphicCurve.map`), so `S ↦ v '' S` is a bijection between the
embedded pseudoholomorphic images of `X` and those of `X'`
(`TauCeti.isEmbeddedPseudoholomorphicImage_image_iff`). This file shows that the bijection respects
the invariants from which Taubes's count of curves in a four-manifold is built:

* the class of `v '' S` is `v_*[S]` (`TauCeti.embeddedCurveClass_image`);
* the incidence sign of `v '' S` through the points `v (y i)` is that of `S` through the points
  `y i` (`TauCeti.embeddedCurveIncidenceSign_image`);
* the label `(σ, i)` of `v '' S` as a torus is that of `S` (`TauCeti.embeddedTorusLabel_image`).

The signs and labels are defined through metrics on `X` and `X'`, which are unrelated here.

## Main definitions

* `TauCeti.EmbeddedPseudoholomorphicCurve.map`: the composite of an embedded curve with a
  pseudoholomorphic diffeomorphism of the ambient manifold.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

noncomputable section

open AlgebraicTopology Bundle Module Set TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

section Image

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X X' : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [TopologicalSpace X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  {J : SmoothAlmostComplexStructure I X} {K : SmoothAlmostComplexStructure I X'}

namespace EmbeddedPseudoholomorphicCurve

variable (C : EmbeddedPseudoholomorphicCurve J) (v : X ≃ₘ⟮I, I⟯ X') (hv : IsPseudoholomorphic J K v)

/-- **The image of an embedded curve under a pseudoholomorphic diffeomorphism.** The composite of an
embedded pseudoholomorphic curve `u : Σ → X` with a pseudoholomorphic diffeomorphism `v : X ≃ X'` is
an embedded pseudoholomorphic curve in `X'`, with the same parametrizing surface. -/
@[expose, simps carrier]
def map : EmbeddedPseudoholomorphicCurve K where
  carrier := C.carrier
  toFun := v ∘ C.toFun
  isImmersion := by
    have h := C.isImmersion.comp_diffeomorph (v.ofLE (m := 1) (by simp))
    rwa [Diffeomorph.coe_ofLE] at h
  injective := v.injective.comp C.injective
  isPseudoholomorphic := hv.comp C.isPseudoholomorphic

@[simp]
theorem toFun_map : (C.map v hv).toFun = v ∘ C.toFun :=
  (rfl)

/-- The image of the composite `v ∘ u` is the image under `v` of the image of `u`. -/
theorem range_toFun_map : range (C.map v hv).toFun = v '' range C.toFun := by
  rw [toFun_map]
  exact range_comp v C.toFun

/-- **The class of the image of an embedded curve** under `v` is the image under `v_*` of its
class. -/
@[simp]
theorem homologyClass_map :
    (C.map v hv).homologyClass =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom C.homologyClass := by
  have hcomp : ⇑(v.toHomeomorph.toContinuousMap.comp C.toContinuousMap) = v ∘ C.toFun := by
    rw [ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, Diffeomorph.coe_toHomeomorph,
      C.coe_toContinuousMap]
  have h : (C.map v hv).toContinuousMap =
      v.toHomeomorph.toContinuousMap.comp C.toContinuousMap :=
    DFunLike.coe_injective
      (((C.map v hv).coe_toContinuousMap.trans (C.toFun_map v hv)).trans hcomp.symm)
  rw [homologyClass_def, homologyClass_def, ← HomologicalOrientation.mapFundamentalClass_comp]
  -- The two sides push forward the fundamental classes of the surfaces `(C.map v hv).carrier` and
  -- `C.carrier`, which agree only by unfolding `map`, so `h` is applied as a term, not by `rw`.
  exact congrArg _ h

end EmbeddedPseudoholomorphicCurve

variable {v : X ≃ₘ⟮I, I⟯ X'} {S : Set X}

/-- A pseudoholomorphic diffeomorphism carries embedded pseudoholomorphic images to embedded
pseudoholomorphic images. -/
theorem IsEmbeddedPseudoholomorphicImage.image (hS : IsEmbeddedPseudoholomorphicImage J S)
    (hv : IsPseudoholomorphic J K v) : IsEmbeddedPseudoholomorphicImage K (v '' S) := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  exact isEmbeddedPseudoholomorphicImage_iff.2 ⟨C.map v hv, C.range_toFun_map v hv⟩

/-- A subset is an embedded pseudoholomorphic image exactly when its image under a
pseudoholomorphic diffeomorphism is. -/
theorem isEmbeddedPseudoholomorphicImage_image_iff (hv : IsPseudoholomorphic J K v) :
    IsEmbeddedPseudoholomorphicImage K (v '' S) ↔ IsEmbeddedPseudoholomorphicImage J S := by
  refine ⟨fun hS ↦ ?_, fun hS ↦ hS.image hv⟩
  have h := hS.image (hv.diffeomorph_symm (by simp))
  rwa [v.symm_image_image] at h

/-- **The class of the image of `S` under a pseudoholomorphic diffeomorphism** `v` is `v_*[S]`. -/
theorem embeddedCurveClass_image [T2Space X] [T2Space X'] (hv : IsPseudoholomorphic J K v)
    (S : Set X) :
    embeddedCurveClass K (v '' S) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom (embeddedCurveClass J S) := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    rw [← C.range_toFun_map v hv, embeddedCurveClass_range, embeddedCurveClass_range,
      C.homologyClass_map]
  · rw [embeddedCurveClass_of_not hS, map_zero,
      embeddedCurveClass_of_not ((isEmbeddedPseudoholomorphicImage_image_iff hv).not.2 hS)]

end Image

section IncidenceSign

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X X' : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [T2Space X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  {J : SmoothAlmostComplexStructure I X} {K : SmoothAlmostComplexStructure I X'}
  {ι : Type*} [Finite ι] {v : X ≃ₘ⟮I, I⟯ X'}

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexCurveMap : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

/-- The smooth embedding of the image of `C` under `v` is the smooth embedding of `C` transported
by `v`. -/
@[simp]
theorem EmbeddedPseudoholomorphicCurve.toSmoothEmbedding_map (C : EmbeddedPseudoholomorphicCurve J)
    (hv : IsPseudoholomorphic J K v) :
    (C.map v hv).toSmoothEmbedding = C.toSmoothEmbedding.transDiffeomorph v :=
  -- The two embeddings are defined on `(C.map v hv).carrier` and on `C.carrier`, which agree only
  -- by unfolding `map`, so `rw [SmoothEmbedding.coe_transDiffeomorph]` does not apply and the
  -- coercion lemmas are chained as terms.
  DFunLike.coe_injective (((C.map v hv).coe_toSmoothEmbedding.trans (C.toFun_map v hv)).trans
    ((congrArg (v ∘ ·) C.coe_toSmoothEmbedding.symm).trans
      (SmoothEmbedding.coe_transDiffeomorph _ _).symm))

variable [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X' ↦ TangentSpace I y)]

/-- **The incidence sign of an embedded curve is invariant under pseudoholomorphic
diffeomorphisms**: the signs of `u` and `v ∘ u` through the same parameters agree. -/
@[simp]
theorem EmbeddedPseudoholomorphicCurve.incidenceSign_map (C : EmbeddedPseudoholomorphicCurve J)
    (hv : IsPseudoholomorphic J K v) (hE : finrank ℝ E = 4) (x : ι → C.carrier) :
    (C.map v hv).incidenceSign hE x = C.incidenceSign hE x := by
  -- The sign on the left is formed over `(C.map v hv).carrier` and the one on the right over
  -- `C.carrier`, which agree only by unfolding `map`: the parameters `x` of `C` are read as
  -- parameters of `C.map v hv`. So `rw [incidenceSign_def]` cannot unfold the left sign (its motive
  -- is not type correct), and the two definitions are chained as terms.
  refine ((C.map v hv).incidenceSign_def hE x).trans (.trans ?_ (C.incidenceSign_def hE x).symm)
  exact SmoothEmbedding.normalIncidenceSign_of_comp_left_eq (f := C.toSmoothEmbedding)
    (g := (C.map v hv).toSmoothEmbedding) _ _ _ _ _
    (by rw [toSmoothEmbedding_map, SmoothEmbedding.coe_transDiffeomorph])
    v.contMDiff
    (fun _ ↦ v.isInvertible_mfderiv (by simp)) (.of_forall hv.isPseudoholomorphicAt) _ _ x

/-- **The incidence sign of an image is invariant under pseudoholomorphic diffeomorphisms**: the
sign of `v '' S` through the points `v (y i)` is the sign of `S` through the points `y i`. -/
theorem embeddedCurveIncidenceSign_image (hv : IsPseudoholomorphic J K v) (hE : finrank ℝ E = 4)
    (S : Set X) (y : ι → X) :
    embeddedCurveIncidenceSign K hE (v '' S) (v ∘ y) = embeddedCurveIncidenceSign J hE S y := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · by_cases hy : ∀ i, y i ∈ S
    · obtain ⟨C, x, rfl, rfl, h⟩ := hS.exists_embeddedCurveIncidenceSign_eq hE hy
      rw [h, ← C.incidenceSign_map hv, ← C.range_toFun_map v hv, ← Function.comp_assoc,
        ← C.toFun_map v hv]
      exact embeddedCurveIncidenceSign_range hE (C.map v hv) x
    · obtain ⟨i, hi⟩ := not_forall.1 hy
      rw [embeddedCurveIncidenceSign_of_notMem hE hi, embeddedCurveIncidenceSign_of_notMem hE
        (i := i) (mt v.injective.mem_set_image.1 hi)]
  · rw [embeddedCurveIncidenceSign_of_not hE hS, embeddedCurveIncidenceSign_of_not hE
      ((isEmbeddedPseudoholomorphicImage_image_iff hv).not.2 hS)]

end IncidenceSign

section TorusLabel

variable {W H' X X' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  [TopologicalSpace X'] [ChartedSpace H' X'] [IsManifold I' ∞ X']
  {J : SmoothAlmostComplexStructure I' X} {K : SmoothAlmostComplexStructure I' X'}
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X' ↦ TangentSpace I' y)]
  {v : X ≃ₘ⟮I', I'⟯ X'}

/-- **The label of a torus is invariant under pseudoholomorphic diffeomorphisms**: the label of
`v '' S` is that of `S`. -/
theorem embeddedTorusLabel_image (hv : IsPseudoholomorphic J K v) (hW : finrank ℝ W = 4)
    (S : Set X) : embeddedTorusLabel K hW (v '' S) = embeddedTorusLabel J hW S := by
  by_cases hS : ∃ T : NormallyFramedTorus J hW, range T.toSmoothEmbedding = S
  · obtain ⟨T, rfl⟩ := hS
    rw [embeddedTorusLabel_range, ← T.range_toSmoothEmbedding_map v hv, embeddedTorusLabel_range,
      T.label_map v hv]
  · rw [embeddedTorusLabel_of_not hS, embeddedTorusLabel_of_not]
    rintro ⟨T, hT⟩
    refine hS ⟨T.map v.symm (hv.diffeomorph_symm (by simp)), ?_⟩
    rw [T.range_toSmoothEmbedding_map, hT, v.symm_image_image]

end TorusLabel

end TauCeti
