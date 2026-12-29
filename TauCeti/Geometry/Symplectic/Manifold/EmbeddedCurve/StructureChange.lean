/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence.AmbientMap
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Realization

/-!
# Embedded curves under a change of the almost complex structure

Let `J` and `J'` be almost complex structures on a manifold `X`, and let `S` be a subset of `X`.

* **If `J'` agrees with `J` at the points of `S`**, then `S` is an embedded pseudoholomorphic image
  for `J'` exactly when it is one for `J`, by the same parametrizations
  (`TauCeti.EmbeddedPseudoholomorphicCurve.changeStructure`), and it has the same class
  (`TauCeti.embeddedCurveClass_eq_of_eqOn`). In dimension four the normal line bundle of the curve
  is the same, and hence so are its normal Chern number, the self-intersection `[S] · [S]`, the
  index `[S] · [S] - κ · [S]`
  (`TauCeti.apply_self_sub_apply_canonicalClass_eq_of_eqOn`) and the property of being a
  square-zero torus (`TauCeti.HomologicalOrientation.mem_squareZeroTorusImages_iff_of_eqOn`). Here
  `J` and `J'` define the orientations and the canonical classes, which are not compared on all of
  `X`.
* **If `J'` agrees with `J` near `S`**, then the normal Cauchy–Riemann operators agree as well. So
  the incidence signs of `S` through finitely many points are the same
  (`TauCeti.embeddedCurveIncidenceSign_eq_of_eventuallyEq`,
  `TauCeti.SmoothAlmostComplexStructure.pointIncidenceSign_eq_of_eventuallyEq`), and so is the label
  `(σ, i)` of `S` as a torus (`TauCeti.embeddedTorusLabel_eq_of_eventuallyEq`). Agreement along `S`
  is not enough for this: the normal operator involves the derivative of the structure in the normal
  directions.

So the almost complex structure can be changed near one curve of a disjoint family without affecting
the contributions of the others to a count.

## Main definitions

* `TauCeti.EmbeddedPseudoholomorphicCurve.changeStructure`: an embedded `J`-holomorphic curve, as a
  curve for a structure that agrees with `J` along it.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1 (the normal operator of an embedded curve).
-/

public section

noncomputable section

open Bundle Module Set TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

section Image

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {J J' : SmoothAlmostComplexStructure I X}

namespace EmbeddedPseudoholomorphicCurve

variable (C : EmbeddedPseudoholomorphicCurve J)
  (h : ∀ y ∈ range C.toFun, J'.toEndomorphism y = J.toEndomorphism y)

/-- **An embedded curve for another almost complex structure.** An embedded `J`-holomorphic curve is
an embedded `J'`-holomorphic curve, with the same parametrization, if `J'` agrees with `J` along
it. -/
@[expose, simps carrier]
def changeStructure : EmbeddedPseudoholomorphicCurve J' where
  carrier := C.carrier
  toFun := C.toFun
  isImmersion := C.isImmersion
  injective := C.injective
  isPseudoholomorphic := isPseudoholomorphic_iff.2 fun x ↦
    (C.isPseudoholomorphic.isPseudoholomorphicAt x).congr_target (h _ (mem_range_self x)).symm

@[simp]
theorem toFun_changeStructure : (C.changeStructure h).toFun = C.toFun :=
  (rfl)

/-- The two curves have the same image. -/
theorem range_toFun_changeStructure : range (C.changeStructure h).toFun = range C.toFun :=
  (rfl)

@[simp]
theorem homologyClass_changeStructure :
    (C.changeStructure h).homologyClass = C.homologyClass := by
  rw [homologyClass_def, homologyClass_def]
  -- The two parametrizations are the same map, on surfaces which agree by unfolding.
  exact congrArg _ (DFunLike.coe_injective (((C.changeStructure h).coe_toContinuousMap.trans
    (C.toFun_changeStructure h)).trans C.coe_toContinuousMap.symm))

/-- The parametrizing surface has the same genus. -/
@[simp]
theorem genus_changeStructure :
    RiemannSurface.genus (C.changeStructure h).carrier = RiemannSurface.genus C.carrier :=
  (rfl)

/-- The parametrizing surface has the same Euler characteristic. -/
@[simp]
theorem eulerChar_changeStructure :
    eulerChar (C.changeStructure h).carrier = eulerChar C.carrier :=
  (rfl)

end EmbeddedPseudoholomorphicCurve

variable {S : Set X}

/-- An embedded `J`-holomorphic image is an embedded `J'`-holomorphic image if `J'` agrees with `J`
at its points. -/
theorem IsEmbeddedPseudoholomorphicImage.of_eqOn (hS : IsEmbeddedPseudoholomorphicImage J S)
    (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    IsEmbeddedPseudoholomorphicImage J' S := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  exact isEmbeddedPseudoholomorphicImage_iff.2
    ⟨C.changeStructure h, C.range_toFun_changeStructure h⟩

/-- Whether `S` is an embedded pseudoholomorphic image depends only on the almost complex structure
at the points of `S`. -/
theorem isEmbeddedPseudoholomorphicImage_iff_of_eqOn
    (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    IsEmbeddedPseudoholomorphicImage J' S ↔ IsEmbeddedPseudoholomorphicImage J S :=
  ⟨fun hS ↦ hS.of_eqOn fun y hy ↦ (h y hy).symm, fun hS ↦ hS.of_eqOn h⟩

/-- **The class of an embedded image** `S` depends only on the almost complex structure at the
points of `S`. -/
theorem embeddedCurveClass_eq_of_eqOn [T2Space X]
    (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    embeddedCurveClass J' S = embeddedCurveClass J S := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    rw [embeddedCurveClass_range, ← C.homologyClass_changeStructure h, ← embeddedCurveClass_range,
      C.range_toFun_changeStructure h]
  · rw [embeddedCurveClass_of_not hS,
      embeddedCurveClass_of_not ((isEmbeddedPseudoholomorphicImage_iff_of_eqOn h).not.2 hS)]

/-- A square-zero torus image for `J` is one for `J'` if `J'` agrees with `J` at its points. -/
private theorem mem_squareZeroTorusImages_of_eqOn [T2Space X] {B : IntersectionForm X}
    (hS : S ∈ squareZeroTorusImages J B) (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    S ∈ squareZeroTorusImages J' B := by
  obtain ⟨⟨C, rfl, hg⟩, hsq⟩ := mem_squareZeroTorusImages.1 hS
  refine mem_squareZeroTorusImages.2 ⟨⟨C.changeStructure h, C.range_toFun_changeStructure h,
    (C.genus_changeStructure h).trans hg⟩, ?_⟩
  rwa [embeddedCurveClass_eq_of_eqOn h]

/-- **Whether an image is a square-zero torus** for a given intersection form depends only on the
almost complex structure at its points. For two orientations of a closed four-manifold see
`TauCeti.HomologicalOrientation.mem_squareZeroTorusImages_iff_of_eqOn`. -/
theorem mem_squareZeroTorusImages_iff_of_eqOn [T2Space X] {B : IntersectionForm X}
    (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    S ∈ squareZeroTorusImages J' B ↔ S ∈ squareZeroTorusImages J B :=
  ⟨fun hS ↦ mem_squareZeroTorusImages_of_eqOn hS fun y hy ↦ (h y hy).symm,
    fun hS ↦ mem_squareZeroTorusImages_of_eqOn hS h⟩

end Image

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexStructureChange : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

section SmoothEmbedding

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J J' : SmoothAlmostComplexStructure I X}

/-- The curve `C` for the structure `J'` has the same smooth embedding. -/
@[simp]
theorem EmbeddedPseudoholomorphicCurve.toSmoothEmbedding_changeStructure
    (C : EmbeddedPseudoholomorphicCurve J)
    (h : ∀ y ∈ range C.toFun, J'.toEndomorphism y = J.toEndomorphism y) :
    (C.changeStructure h).toSmoothEmbedding = C.toSmoothEmbedding :=
  -- The two embeddings are defined on `(C.changeStructure h).carrier` and on `C.carrier`, which
  -- agree only by unfolding `changeStructure`, so the coercion lemmas are chained as terms.
  DFunLike.coe_injective (((C.changeStructure h).coe_toSmoothEmbedding.trans
    (C.toFun_changeStructure h)).trans C.coe_toSmoothEmbedding.symm)

/-- The smooth embedding of an embedded `J`-holomorphic curve is `J'`-holomorphic if `J'` agrees
with `J` along the curve. -/
private theorem EmbeddedPseudoholomorphicCurve.isPseudoholomorphic_toSmoothEmbedding_of_eqOn
    (C : EmbeddedPseudoholomorphicCurve J)
    (h : ∀ y ∈ range C.toFun, J'.toEndomorphism y = J.toEndomorphism y) :
    IsPseudoholomorphic (ofComplexManifold ℂ C.carrier) J' C.toSmoothEmbedding :=
  isPseudoholomorphic_iff.2 fun x ↦
    (C.isPseudoholomorphic_toSmoothEmbedding.isPseudoholomorphicAt x).congr_target
      (h _ (by simp)).symm

/-- The curve `C` for the structure `J'` is the curve of its smooth embedding. -/
private theorem EmbeddedPseudoholomorphicCurve.changeStructure_eq_ofSmoothEmbedding
    (C : EmbeddedPseudoholomorphicCurve J)
    (h : ∀ y ∈ range C.toFun, J'.toEndomorphism y = J.toEndomorphism y) :
    C.changeStructure h = ofSmoothEmbedding C.toSmoothEmbedding
      (C.isPseudoholomorphic_toSmoothEmbedding_of_eqOn h) := by
  simp only [changeStructure, ofSmoothEmbedding, coe_toSmoothEmbedding]

end SmoothEmbedding

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J J' : SmoothAlmostComplexStructure I X}
  (hE : finrank ℝ E = 4) {S : Set X}

/-- The normal Chern number of an embedded curve depends only on the almost complex structure along
the curve. -/
@[simp]
theorem EmbeddedPseudoholomorphicCurve.normalChernNumber_changeStructure
    (C : EmbeddedPseudoholomorphicCurve J)
    (h : ∀ y ∈ range C.toFun, J'.toEndomorphism y = J.toEndomorphism y) :
    (C.changeStructure h).normalChernNumber hE = C.normalChernNumber hE := by
  have hf' := C.isPseudoholomorphic_toSmoothEmbedding_of_eqOn h
  rw [C.changeStructure_eq_ofSmoothEmbedding h, normalChernNumber_ofSmoothEmbedding _ hf' hE,
    C.normalChernNumber_def hE]
  let := C.toSmoothEmbedding.normalSpaceFiberBundle (n := ∞) (by simp) (P := ℂ) (by simp [hE])
  let := C.toSmoothEmbedding.normalSpaceVectorBundle (n := ∞) (by simp) (P := ℂ) (by simp [hE])
  have hdim : finrank ℝ ℂ = finrank ℝ E - finrank ℝ ℂ := by simp [hE]
  have hN := congrArg
    (fun N ↦ firstChernClass ℂ (TauCeti.Bundle.ContinuousComplexStructure.Fiber N))
    (SmoothEmbedding.normalComplexStructure_congr hdim (fun x ↦ h (C.toSmoothEmbedding x) (by simp))
      (fun x ↦ SmoothEmbedding.mapsTo_tangentRange_of_isPseudoholomorphicAt (by simp)
        (hf'.isPseudoholomorphicAt x))
      (C.mapsTo_tangentRange_toSmoothEmbedding _))
  beta_reduce at hN
  rw [hN]

variable [CompactSpace X]

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- The intersection form of `X` for its orientation by `J'`. -/
local notation "BJ'" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J' hE)) hE rfl

/-- **The index of an embedded image** `S`, the number `[S] · [S] - κ · [S]` for the canonical class
`κ`, depends only on the almost complex structure at the points of `S`. The orientation of `X` and
the canonical class on the left are those of `J'`, and on the right those of `J`. -/
theorem apply_self_sub_apply_canonicalClass_eq_of_eqOn (G' : Type) [NormedAddCommGroup G']
    [NormedSpace ℂ G'] [FiniteDimensional ℂ G'] [Fact (finrank ℝ E = 2 * finrank ℂ G')]
    (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    BJ' (embeddedCurveClass J' S) (embeddedCurveClass J' S) -
        BJ' (J'.canonicalClass G' hE) (embeddedCurveClass J' S) =
      BJ (embeddedCurveClass J S) (embeddedCurveClass J S) -
        BJ (J.canonicalClass G' hE) (embeddedCurveClass J S) := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    have h' := (C.changeStructure h).eulerChar_add_two_mul_normalChernNumber_eq_sub G' hE
    rw [C.normalChernNumber_changeStructure, ← embeddedCurveClass_range,
      C.range_toFun_changeStructure, C.eulerChar_changeStructure] at h'
    rw [← h', embeddedCurveClass_range]
    exact C.eulerChar_add_two_mul_normalChernNumber_eq_sub G' hE
  · simp [embeddedCurveClass_of_not hS,
      embeddedCurveClass_of_not ((isEmbeddedPseudoholomorphicImage_iff_of_eqOn h).not.2 hS)]

/-- **Whether an image is a square-zero torus** depends only on the almost complex structure at its
points, and not on the orientation of the closed four-manifold `X`: the squares on the two sides are
taken for arbitrary orientations `o'` and `o`, for example those by `J'` and `J`. -/
theorem HomologicalOrientation.mem_squareZeroTorusImages_iff_of_eqOn
    (o o' : HomologicalOrientation X E 4)
    (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    S ∈ squareZeroTorusImages J' (o'.intersectionForm hE rfl) ↔
      S ∈ squareZeroTorusImages J (o.intersectionForm hE rfl) := by
  rw [TauCeti.mem_squareZeroTorusImages_iff_of_eqOn h,
    o'.mem_squareZeroTorusImages_iff_exists_range_eq hE,
    o.mem_squareZeroTorusImages_iff_exists_range_eq hE]

end Closed

section IncidenceSign

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J J' : SmoothAlmostComplexStructure I X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
  (hE : finrank ℝ E = 4) {S : Set X} {ι : Type*} [Finite ι]

/-- **The incidence sign of an embedded curve depends only on the almost complex structure near
it.** If `J'` agrees with `J` near the curve `C`, then the incidence signs of `C` for `J'` and for
`J` through the same parameters agree. -/
theorem EmbeddedPseudoholomorphicCurve.incidenceSign_changeStructure
    (C : EmbeddedPseudoholomorphicCurve J)
    (h : ∀ᶠ y in 𝓝ˢ (range C.toFun), J'.toEndomorphism y = J.toEndomorphism y)
    (x : ι → C.carrier) :
    (C.changeStructure h.self_of_nhdsSet).incidenceSign hE x = C.incidenceSign hE x := by
  -- The parameters `x` of `C` are read as parameters of `C.changeStructure _`, whose carrier is
  -- `C.carrier` only by unfolding `changeStructure`. So `rw` cannot replace the curve on the left
  -- (its motive is not type correct), and the formulas for the two signs are chained as terms.
  have hf' := C.isPseudoholomorphic_toSmoothEmbedding_of_eqOn h.self_of_nhdsSet
  have hC := C.changeStructure_eq_ofSmoothEmbedding h.self_of_nhdsSet
  refine (incidenceSign_eq_of_range_eq _ (ofSmoothEmbedding C.toSmoothEmbedding hf') hE
    (congrArg (fun C' ↦ range C'.toFun) hC) (x' := x) fun i ↦ ?_).trans
      ((incidenceSign_ofSmoothEmbedding C.toSmoothEmbedding hf' hE x).trans
        (.trans ?_ (C.incidenceSign_def hE x).symm))
  · rw [toFun_ofSmoothEmbedding, coe_toSmoothEmbedding, toFun_changeStructure]
  · exact SmoothEmbedding.normalIncidenceSign_eq_of_eventuallyEq _ _ _ _
      (fun z ↦ h.filter_mono (nhds_le_nhdsSet (by simp))) _ _ x

/-- **The incidence sign of an embedded image depends only on the almost complex structure near
it.** If `J'` agrees with `J` near `S`, then the incidence signs of `S` for `J'` and for `J` through
the same points agree. -/
theorem embeddedCurveIncidenceSign_eq_of_eventuallyEq
    (h : ∀ᶠ y in 𝓝ˢ S, J'.toEndomorphism y = J.toEndomorphism y) (y : ι → X) :
    embeddedCurveIncidenceSign J' hE S y = embeddedCurveIncidenceSign J hE S y := by
  have hS' (z : X) (hz : z ∈ S) : J'.toEndomorphism z = J.toEndomorphism z := h.self_of_nhdsSet z hz
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · by_cases hy : ∀ i, y i ∈ S
    · obtain ⟨C, x, rfl, rfl, hC⟩ := hS.exists_embeddedCurveIncidenceSign_eq hE hy
      rw [hC, ← C.incidenceSign_changeStructure hE h]
      -- `x` is read as parameters of `C.changeStructure _`, whose carrier and map are those of `C`
      -- by unfolding `changeStructure`.
      exact embeddedCurveIncidenceSign_range hE (C.changeStructure hS') x
    · obtain ⟨i, hi⟩ := not_forall.1 hy
      rw [embeddedCurveIncidenceSign_of_notMem hE hi, embeddedCurveIncidenceSign_of_notMem hE hi]
  · rw [embeddedCurveIncidenceSign_of_not hE hS, embeddedCurveIncidenceSign_of_not hE
      ((isEmbeddedPseudoholomorphicImage_iff_of_eqOn hS').not.2 hS)]

end IncidenceSign

section PointIncidenceSign

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J J' : SmoothAlmostComplexStructure I X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]

/-- **The sign of a component of a configuration depends only on the almost complex structure near
it.** If `J'` agrees with `J` near `S`, then the signs of `S` for `J'` and for `J` through those of
the points `y i` which lie on it agree. -/
theorem SmoothAlmostComplexStructure.pointIncidenceSign_eq_of_eventuallyEq
    (hE : finrank ℝ E = 4) {P : Type*} [Finite P] (y : P → X) {S : Set X}
    (h : ∀ᶠ z in 𝓝ˢ S, J'.toEndomorphism z = J.toEndomorphism z) :
    J'.pointIncidenceSign hE y S = J.pointIncidenceSign hE y S := by
  rw [pointIncidenceSign_def, pointIncidenceSign_def,
    embeddedCurveIncidenceSign_eq_of_eventuallyEq hE h]

end PointIncidenceSign

section TorusLabel

variable {W H' X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {J J' : SmoothAlmostComplexStructure I' X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]

/-- **The label of a torus depends only on the almost complex structure near it.** If `J'` agrees
with `J` near `S`, then the labels `(σ, i)` of `S` for `J'` and for `J` agree. -/
theorem embeddedTorusLabel_eq_of_eventuallyEq (hW : finrank ℝ W = 4) {S : Set X}
    (h : ∀ᶠ y in 𝓝ˢ S, J'.toEndomorphism y = J.toEndomorphism y) :
    embeddedTorusLabel J' hW S = embeddedTorusLabel J hW S := by
  by_cases hS : ∃ T : NormallyFramedTorus J hW, range T.toSmoothEmbedding = S
  · obtain ⟨T, rfl⟩ := hS
    obtain ⟨T', hΛ, hr, hν, hμ⟩ := T.exists_torusCoeff_eq_of_eventuallyEq h
    rw [embeddedTorusLabel_range, ← hr, embeddedTorusLabel_range,
      NormallyFramedTorus.label_eq_of_torusCoeff_eq hΛ hν hμ]
  · rw [embeddedTorusLabel_of_not hS, embeddedTorusLabel_of_not]
    rintro ⟨T', rfl⟩
    obtain ⟨T, -, hr, -⟩ := T'.exists_torusCoeff_eq_of_eventuallyEq (h.mono fun _ hy ↦ hy.symm)
    exact hS ⟨T, hr⟩

end TorusLabel

end TauCeti
