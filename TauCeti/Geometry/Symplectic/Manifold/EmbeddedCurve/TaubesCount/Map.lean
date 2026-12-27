/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import TauCeti.Geometry.Manifold.Degree.Homological
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount.Map
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Map

/-!
# Naturality of Taubes's count under pseudoholomorphic diffeomorphisms

Let `v : X ≃ X'` be a pseudoholomorphic diffeomorphism of closed almost complex four-manifolds
`(X, J)` and `(X', K)`, each oriented by its almost complex structure. Then Taubes's weighted
counts of curves through points correspond:

`Gr_K(v_* A; v ∘ y) = Gr_J(A; y)`

for every class `A ∈ H₂(X; ℤ)` and all points `y i` of `X`
(`TauCeti.SmoothAlmostComplexStructure.taubesCount_map`).

The configurations of `X` in the class `A` through the points `y i` are carried by `S ↦ v '' S` to
those of `X'` in the class `v_* A` through the points `v (y i)`, and every component keeps its
weight:

* `v` preserves the orientations defined by `J` and `K`, hence the fundamental classes and the
  intersection numbers (`TauCeti.IsPseudoholomorphic.intersectionForm_map`), so it preserves
  square-zero tori (`TauCeti.image_mem_squareZeroTorusImages_iff`);
* it preserves the labels `(σ, i)` of tori and the incidence signs of curves through points, so it
  preserves the weights (`TauCeti.embeddedCurveWeight_image`,
  `TauCeti.SmoothAlmostComplexStructure.pointIncidenceSign_image`).

No genericity is assumed: the identity holds for every `J`, including those for which the counts are
not Taubes's invariant.

A pseudoholomorphic self-diffeomorphism of `(X, J)` which fixes the class `A` therefore moves the
points without changing the count
(`TauCeti.SmoothAlmostComplexStructure.taubesCount_comp_of_map_eq`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005, §5.
-/

public section

noncomputable section

open AlgebraicTopology Bundle Module Set
open scoped Manifold ContDiff

namespace TauCeti

section Weight

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X X' : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [T2Space X'] [ChartedSpace H X'] [IsManifold I ∞ X']
  {J : SmoothAlmostComplexStructure I X} {K : SmoothAlmostComplexStructure I X'}
  {B : IntersectionForm X} {B' : IntersectionForm X'} {v : X ≃ₘ⟮I, I⟯ X'}

/-- **Square-zero tori correspond under pseudoholomorphic diffeomorphisms** which preserve the
intersection numbers: `v '' S` is a square-zero torus image exactly when `S` is. -/
theorem image_mem_squareZeroTorusImages_iff (hv : IsPseudoholomorphic J K v)
    (hB : ∀ x y : secondHomology X,
      B' (((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom) x)
        (((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom) y) = B x y) {S : Set X} :
    v '' S ∈ squareZeroTorusImages K B' ↔ S ∈ squareZeroTorusImages J B := by
  rw [mem_squareZeroTorusImages, mem_squareZeroTorusImages, embeddedCurveClass_image hv, hB]
  refine and_congr_left fun _ ↦ ⟨fun ⟨C, hC, hg⟩ ↦ ?_, fun ⟨C, hC, hg⟩ ↦ ?_⟩
  · refine ⟨C.map v.symm (hv.diffeomorph_symm (by simp)), ?_, hg⟩
    rw [C.range_toFun_map, hC, v.symm_image_image]
  · exact ⟨C.map v hv, by rw [C.range_toFun_map, hC], hg⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X' ↦ TangentSpace I y)]

/-- **The weights of embedded images are invariant under pseudoholomorphic diffeomorphisms** which
preserve the intersection numbers, if the signs `ε'` and `ε` of the ordinary components
correspond. -/
theorem embeddedCurveWeight_image (hv : IsPseudoholomorphic J K v) (hE : finrank ℝ E = 4)
    (hB : ∀ x y : secondHomology X,
      B' (((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom) x)
        (((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom) y) = B x y)
    {ε : Set X → ℤ} {ε' : Set X' → ℤ} {S : Set X} (hε : ε' (v '' S) = ε S) :
    embeddedCurveWeight K hE B' ε' (v '' S) = embeddedCurveWeight J hE B ε S := by
  funext m
  rw [embeddedCurveWeight_def, embeddedCurveWeight_def]
  by_cases hS : S ∈ squareZeroTorusImages J B
  · rw [embeddedCurveSeries_of_mem hS, embeddedCurveSeries_of_mem
      ((image_mem_squareZeroTorusImages_iff hv hB).2 hS), embeddedTorusLabel_image hv]
  · rw [embeddedCurveSeries_of_notMem hS, embeddedCurveSeries_of_notMem
      ((image_mem_squareZeroTorusImages_iff hv hB).not.2 hS), hε]

end Weight

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X X' : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold I ∞ X]
  [TopologicalSpace X'] [T2Space X'] [ChartedSpace E X'] [IsManifold I ∞ X']
  {J : SmoothAlmostComplexStructure I X} {K : SmoothAlmostComplexStructure I X'}
  {v : X ≃ₘ⟮I, I⟯ X'}

/-- **Pseudoholomorphic diffeomorphisms preserve intersection numbers**: if `v : X ≃ X'` is a
pseudoholomorphic diffeomorphism of closed almost complex four-manifolds, oriented by their almost
complex structures, then `v_* x · v_* y = x · y`. -/
theorem IsPseudoholomorphic.intersectionForm_map [CompactSpace X] [CompactSpace X']
    (hv : IsPseudoholomorphic J K v) (hE : finrank ℝ E = 4) (x y : secondHomology X) :
    HomologicalOrientation.intersectionForm
        (Manifold.Orientation.toHomologicalOrientation hE (K.orientation hE)) hE rfl
        (((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom) x)
        (((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom) y) =
      HomologicalOrientation.intersectionForm
        (Manifold.Orientation.toHomologicalOrientation hE (J.orientation hE)) hE rfl x y :=
  HomologicalOrientation.intersectionForm_map_of_homeomorph _ hE rfl _ hE v.toHomeomorph
    (v.mapFundamentalClass_toHomologicalOrientation hE hE _ _ fun z ↦
      J.isOrientationPreservingAt_orientation hE hE
        (hv.isPseudoholomorphicAt z).mfderiv_apply_commute
        (v.isInvertible_mfderiv (by simp)).injective) x y

namespace SmoothAlmostComplexStructure

variable [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  [RiemannianBundle (fun y : X' ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X' ↦ TangentSpace I y)]
  {P : Type*} [Finite P]

/-- **The sign of a component is invariant under pseudoholomorphic diffeomorphisms**: the sign of
`v '' S` through those of the points `v (y i)` which lie on it is the sign of `S` through those of
the points `y i` which lie on it. -/
theorem pointIncidenceSign_image (hv : IsPseudoholomorphic J K v) (hE : finrank ℝ E = 4)
    (y : P → X) (S : Set X) :
    K.pointIncidenceSign hE (v ∘ y) (v '' S) = J.pointIncidenceSign hE y S := by
  rw [pointIncidenceSign_def, pointIncidenceSign_def, ← embeddedCurveIncidenceSign_image hv hE S]
  exact embeddedCurveIncidenceSign_comp_equiv hE (v '' S) (fun i : {i // y i ∈ S} ↦ v (y i))
    (Equiv.subtypeEquivRight fun i ↦ v.injective.mem_set_image)

variable [CompactSpace X] [CompactSpace X']

/-- **Taubes's count is natural under pseudoholomorphic diffeomorphisms.** Let `v : X ≃ X'` be a
pseudoholomorphic diffeomorphism of closed almost complex four-manifolds `(X, J)` and `(X', K)`.
Then the count of the class `v_* A` through the points `v (y i)` is the count of the class `A`
through the points `y i`. The metrics on `X` and `X'` are unrelated, and neither `J` nor the points
are assumed to be generic. -/
theorem taubesCount_map (hv : IsPseudoholomorphic J K v) (hE : finrank ℝ E = 4) (y : P → X)
    (A : secondHomology X) :
    K.taubesCount hE (v ∘ y)
        (((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom) A) = J.taubesCount hE y A := by
  -- `v_*` is injective, as the map induced by a homeomorphism.
  let vStar := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
      (TopCat.isoOfHomeo (X := .of X) (Y := .of X') v.toHomeomorph)).toLinearEquiv
  -- The embedded images of `X'` are the images of those of `X`.
  have himage : {S | IsEmbeddedPseudoholomorphicImage K S} =
      Equiv.setCongr v.toEquiv '' {S | IsEmbeddedPseudoholomorphicImage J S} := by
    ext S'
    obtain ⟨S, rfl⟩ := (Equiv.setCongr v.toEquiv).surjective S'
    rw [(Equiv.setCongr v.toEquiv).injective.mem_set_image]
    exact isEmbeddedPseudoholomorphicImage_image_iff hv
  rw [taubesCount_def, taubesCount_def, himage]
  refine (pointConfigurationCount_image_equiv (Equiv.setCongr v.toEquiv)
    (r := Disjoint) (cls := vStar.toLinearMap.toAddMonoidHom ∘ embeddedCurveClass J)
    (pts := fun S ↦ (toFinite {i | y i ∈ S}).toFinset)
    (fun S _ T _ _ ↦ ?_) (fun S _ ↦ ?_) (fun S _ ↦ ?_) (fun S _ ↦ ?_)).trans
    (pointConfigurationCount_comp_of_injective vStar.injective A)
  · exact and_congr (disjoint_image_iff v.injective) (disjoint_image_iff v.injective)
  · exact embeddedCurveClass_image hv S
  · ext i
    simp only [Finite.mem_toFinset]
    exact v.injective.mem_set_image
  · exact embeddedCurveWeight_image hv hE (hv.intersectionForm_map hE)
      (congrArg _ (pointIncidenceSign_image hv hE y S))

/-- **Moving the points by a symmetry does not change the count.** If a pseudoholomorphic
self-diffeomorphism `v` of `(X, J)` fixes the class `A`, then the counts of `A` through the points
`v (y i)` and through the points `y i` agree. -/
theorem taubesCount_comp_of_map_eq {v : X ≃ₘ⟮I, I⟯ X} (hv : IsPseudoholomorphic J J v)
    (hE : finrank ℝ E = 4) (y : P → X) {A : secondHomology X}
    (hA : ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom v.toHomeomorph.toContinuousMap)).hom) A = A) :
    J.taubesCount hE (v ∘ y) A = J.taubesCount hE y A := by
  conv_lhs => rw [← hA]
  exact taubesCount_map hv hE y A

end SmoothAlmostComplexStructure

end Closed

end TauCeti
