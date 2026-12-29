/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence.AmbientMap
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Realization
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.FramedTorus

/-!
# Embedded pseudoholomorphic curves under a change of the almost complex structure

Let `J` and `J'` be almost complex structures on a manifold `X`, and let `S` be the image of an
embedded `J`-holomorphic curve `u : Σ → X`. If `J' = J` at the points of `S`, then `u` is also
`J'`-holomorphic (`TauCeti.EmbeddedPseudoholomorphicCurve.ofEqOn`). So `S` is an embedded
`J'`-holomorphic image, and its class and genus are the same for `J'` as for `J`. This file proves
these facts and their consequences for the invariants from which Taubes's count of curves in a
closed four-manifold is built:

* the square-zero torus images and the configurations through given points
  (`TauCeti.mem_squareZeroTorusImages_congr`,
  `TauCeti.mem_pointConfigurations_embeddedCurveClass_congr`). Being a square-zero torus image does
  not depend on the orientations used for the squares either
  (`TauCeti.HomologicalOrientation.mem_squareZeroTorusImages_congr`);
* the normal Chern number
  (`TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber_ofEqOn`) and the index
  `[S] · [S] - κ · [S]` (`TauCeti.apply_self_sub_apply_canonicalClass_congr`). Here `J` and `J'` may
  induce different orientations, and each index is formed with the orientation and the canonical
  class of its own structure;
* the pairing `κ · [S]` with the canonical class, when `J` and `J'` induce the same orientation
  (`TauCeti.SmoothAlmostComplexStructure.intersectionForm_canonicalClass_congr`). The canonical
  classes of `J` and `J'` are not compared: both pairings are given by the adjunction formula;
* the incidence sign of `S` through finitely many points and the label `(σ, i)` of `S` as a torus,
  when `J' = J` near `S` (`TauCeti.embeddedCurveIncidenceSign_congr`,
  `TauCeti.embeddedTorusLabel_congr`). Agreement at the points of `S` does not suffice here, since
  the normal Cauchy–Riemann operator involves the derivative of `J` normal to `S`.

The corresponding statement for the normal operator of a framed torus is
`TauCeti.NormallyFramedTorus.exists_torusCoeff_eq_of_eventuallyEq`.

## Main definitions

* `TauCeti.EmbeddedPseudoholomorphicCurve.ofEqOn`: an embedded `J`-holomorphic curve as an embedded
  curve for a structure equal to `J` on its image.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.1.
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

/-- **An embedded curve for a structure equal to `J` on its image.** If `J' = J` at the points of
the image of an embedded `J`-holomorphic curve, the same parametrization is an embedded
`J'`-holomorphic curve. -/
@[expose, simps carrier]
def ofEqOn : EmbeddedPseudoholomorphicCurve J' where
  carrier := C.carrier
  toFun := C.toFun
  isImmersion := C.isImmersion
  injective := C.injective
  isPseudoholomorphic := isPseudoholomorphic_iff.2 fun x ↦
    (C.isPseudoholomorphic.isPseudoholomorphicAt x).congr_target (h _ (mem_range_self x)).symm

@[simp]
theorem toFun_ofEqOn : (C.ofEqOn h).toFun = C.toFun :=
  (rfl)

/-- Regarding an embedded curve as a curve for `J'` does not change its image. -/
theorem range_toFun_ofEqOn : range (C.ofEqOn h).toFun = range C.toFun :=
  (rfl)

/-- Regarding an embedded curve as a curve for `J'` does not change its genus. -/
@[simp]
theorem genus_ofEqOn : RiemannSurface.genus (C.ofEqOn h).carrier = RiemannSurface.genus C.carrier :=
  (rfl)

/-- Regarding an embedded curve as a curve for `J'` does not change its Euler characteristic. -/
@[simp]
theorem eulerChar_ofEqOn : eulerChar (C.ofEqOn h).carrier = eulerChar C.carrier :=
  (rfl)

/-- The class of an embedded curve does not change with the structure off its image. -/
@[simp]
theorem homologyClass_ofEqOn : (C.ofEqOn h).homologyClass = C.homologyClass := by
  have hc : (C.ofEqOn h).toContinuousMap = C.toContinuousMap := DFunLike.coe_injective
    (((C.ofEqOn h).coe_toContinuousMap.trans (C.toFun_ofEqOn h)).trans C.coe_toContinuousMap.symm)
  rw [homologyClass_def, homologyClass_def]
  -- The two sides push forward the fundamental classes of `(C.ofEqOn h).carrier` and `C.carrier`,
  -- which agree only by unfolding `ofEqOn`, so `hc` is applied as a term, not by `rw`.
  exact congrArg _ hc

end EmbeddedPseudoholomorphicCurve

variable {S : Set X} (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y)

include h

/-- Whether `S` is an embedded pseudoholomorphic image depends only on the almost complex structure
at the points of `S`. -/
theorem isEmbeddedPseudoholomorphicImage_congr :
    IsEmbeddedPseudoholomorphicImage J' S ↔ IsEmbeddedPseudoholomorphicImage J S := by
  simp only [isEmbeddedPseudoholomorphicImage_iff]
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C.ofEqOn fun y hy ↦ (h y hy).symm, C.range_toFun_ofEqOn _⟩
  · rintro ⟨C, rfl⟩
    exact ⟨C.ofEqOn h, C.range_toFun_ofEqOn h⟩

/-- **The class of an embedded image `S` depends only on the almost complex structure at the points
of `S`.** -/
theorem embeddedCurveClass_congr [T2Space X] :
    embeddedCurveClass J' S = embeddedCurveClass J S := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    rw [embeddedCurveClass_range, ← C.homologyClass_ofEqOn h, ← embeddedCurveClass_range,
      C.range_toFun_ofEqOn]
  · rw [embeddedCurveClass_of_not hS,
      embeddedCurveClass_of_not ((isEmbeddedPseudoholomorphicImage_congr h).not.2 hS)]

/-- Whether `S` is a square-zero torus image, for a fixed intersection form, depends only on the
almost complex structure at the points of `S`. -/
theorem mem_squareZeroTorusImages_congr [T2Space X] {B : IntersectionForm X} :
    S ∈ squareZeroTorusImages J' B ↔ S ∈ squareZeroTorusImages J B := by
  rw [mem_squareZeroTorusImages, mem_squareZeroTorusImages, embeddedCurveClass_congr h]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨C, rfl, hg⟩
    exact ⟨C.ofEqOn fun y hy ↦ (h y hy).symm, C.range_toFun_ofEqOn _, (C.genus_ofEqOn _).trans hg⟩
  · rintro ⟨C, rfl, hg⟩
    exact ⟨C.ofEqOn h, C.range_toFun_ofEqOn h, (C.genus_ofEqOn h).trans hg⟩

omit h in
/-- **Configurations persist when the structure changes off their components.** If `J' = J` at the
points of the components of `l`, then `l` is a configuration of embedded images through given points
in the class `A` for `J'` exactly when it is one for `J`. -/
theorem mem_pointConfigurations_embeddedCurveClass_congr [T2Space X] {r : Set X → Set X → Prop}
    {P : Type*} {pts : Set X → Finset P} {A : secondHomology X} {l : Set X →₀ ℕ}
    (h : ∀ S ∈ l.support, ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    l ∈ pointConfigurations r (embeddedCurveClass J') pts
        {S | IsEmbeddedPseudoholomorphicImage J' S} A ↔
      l ∈ pointConfigurations r (embeddedCurveClass J) pts
        {S | IsEmbeddedPseudoholomorphicImage J S} A :=
  mem_pointConfigurations_congr (fun S hS ↦ embeddedCurveClass_congr (h S hS))
    fun S hS ↦ isEmbeddedPseudoholomorphicImage_congr (h S hS)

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
theorem EmbeddedPseudoholomorphicCurve.toSmoothEmbedding_ofEqOn
    (C : EmbeddedPseudoholomorphicCurve J)
    (h : ∀ y ∈ range C.toFun, J'.toEndomorphism y = J.toEndomorphism y) :
    (C.ofEqOn h).toSmoothEmbedding = C.toSmoothEmbedding :=
  -- The two embeddings are defined on `(C.ofEqOn h).carrier` and on `C.carrier`, which
  -- agree only by unfolding `ofEqOn`, so the coercion lemmas are chained as terms.
  DFunLike.coe_injective (((C.ofEqOn h).coe_toSmoothEmbedding.trans
    (C.toFun_ofEqOn h)).trans C.coe_toSmoothEmbedding.symm)

/-- The smooth embedding of an embedded `J`-holomorphic curve is `J'`-holomorphic if `J'` agrees
with `J` along the curve. -/
private theorem EmbeddedPseudoholomorphicCurve.isPseudoholomorphic_toSmoothEmbedding_of_eqOn
    (C : EmbeddedPseudoholomorphicCurve J)
    (h : ∀ y ∈ range C.toFun, J'.toEndomorphism y = J.toEndomorphism y) :
    IsPseudoholomorphic (ofComplexManifold ℂ C.carrier) J' C.toSmoothEmbedding := by
  rw [C.coe_toSmoothEmbedding]
  exact (C.ofEqOn h).isPseudoholomorphic

/-- The curve `C` for the structure `J'` is the curve of its smooth embedding. -/
private theorem EmbeddedPseudoholomorphicCurve.ofEqOn_eq_ofSmoothEmbedding
    (C : EmbeddedPseudoholomorphicCurve J)
    (h : ∀ y ∈ range C.toFun, J'.toEndomorphism y = J.toEndomorphism y) :
    C.ofEqOn h = ofSmoothEmbedding C.toSmoothEmbedding
      (C.isPseudoholomorphic_toSmoothEmbedding_of_eqOn h) := by
  simp only [ofEqOn, ofSmoothEmbedding, coe_toSmoothEmbedding]

end SmoothEmbedding

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J J' : SmoothAlmostComplexStructure I X}
  (hE : finrank ℝ E = 4) {S : Set X}

/-- The normal Chern number of an embedded curve depends only on the almost complex structure along
the curve. -/
@[simp]
theorem EmbeddedPseudoholomorphicCurve.normalChernNumber_ofEqOn
    (C : EmbeddedPseudoholomorphicCurve J)
    (h : ∀ y ∈ range C.toFun, J'.toEndomorphism y = J.toEndomorphism y) :
    (C.ofEqOn h).normalChernNumber hE = C.normalChernNumber hE := by
  have hf' := C.isPseudoholomorphic_toSmoothEmbedding_of_eqOn h
  rw [C.ofEqOn_eq_ofSmoothEmbedding h, normalChernNumber_ofSmoothEmbedding _ hf' hE,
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
theorem apply_self_sub_apply_canonicalClass_congr (G' : Type) [NormedAddCommGroup G']
    [NormedSpace ℂ G'] [FiniteDimensional ℂ G'] [Fact (finrank ℝ E = 2 * finrank ℂ G')]
    (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    BJ' (embeddedCurveClass J' S) (embeddedCurveClass J' S) -
        BJ' (J'.canonicalClass G' hE) (embeddedCurveClass J' S) =
      BJ (embeddedCurveClass J S) (embeddedCurveClass J S) -
        BJ (J.canonicalClass G' hE) (embeddedCurveClass J S) := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    have h' := (C.ofEqOn h).eulerChar_add_two_mul_normalChernNumber_eq_sub G' hE
    rw [C.normalChernNumber_ofEqOn, ← embeddedCurveClass_range, C.range_toFun_ofEqOn,
      C.eulerChar_ofEqOn] at h'
    rw [← h', embeddedCurveClass_range]
    exact C.eulerChar_add_two_mul_normalChernNumber_eq_sub G' hE
  · simp [embeddedCurveClass_of_not hS,
      embeddedCurveClass_of_not ((isEmbeddedPseudoholomorphicImage_congr h).not.2 hS)]

/-- **Whether an image is a square-zero torus** depends only on the almost complex structure at its
points, and not on the orientation of the closed four-manifold `X`: the squares on the two sides are
taken for arbitrary orientations `o'` and `o`, for example those by `J'` and `J`. -/
theorem HomologicalOrientation.mem_squareZeroTorusImages_congr
    (o o' : HomologicalOrientation X E 4)
    (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    S ∈ squareZeroTorusImages J' (o'.intersectionForm hE rfl) ↔
      S ∈ squareZeroTorusImages J (o.intersectionForm hE rfl) := by
  rw [TauCeti.mem_squareZeroTorusImages_congr h,
    mem_squareZeroTorusImages_iff_exists_normallyFramedTorus o' hE,
    mem_squareZeroTorusImages_iff_exists_normallyFramedTorus o hE]

end Closed

section IncidenceSign

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J J' : SmoothAlmostComplexStructure I X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] {ι : Type*} [Finite ι]
  {S : Set X}

/-- The incidence sign of an embedded curve is the same for a structure equal to `J` near its
image. -/
theorem EmbeddedPseudoholomorphicCurve.incidenceSign_ofEqOn (C : EmbeddedPseudoholomorphicCurve J)
    (h : ∀ᶠ y in 𝓝ˢ (range C.toFun), J'.toEndomorphism y = J.toEndomorphism y)
    (hE : finrank ℝ E = 4) (x : ι → C.carrier) :
    (C.ofEqOn fun _ ↦ h.self_of_nhdsSet _).incidenceSign hE x = C.incidenceSign hE x := by
  -- The two signs are formed over `(C.ofEqOn _).carrier` and `C.carrier`, which agree only by
  -- unfolding `ofEqOn`, so the definitions are chained as terms.
  have h' (y : X) (hy : y ∈ range C.toFun) := h.self_of_nhdsSet y hy
  refine ((C.ofEqOn h').incidenceSign_def hE x).trans (.trans ?_ (C.incidenceSign_def hE x).symm)
  refine SmoothEmbedding.normalIncidenceSign_of_comp_left_eq (v := id) (f := C.toSmoothEmbedding)
    (g := (C.ofEqOn h').toSmoothEmbedding) _ _ _ _ _ ?_ contMDiff_id (fun _ ↦ ?_) ?_ _ _ x
  · rw [Function.id_comp, coe_toSmoothEmbedding]
    exact ((C.ofEqOn h').coe_toSmoothEmbedding.trans (C.toFun_ofEqOn h')).symm
  · rw [mfderiv_id]
    exact ContinuousLinearMap.isInvertible_id
  · rw [coe_toSmoothEmbedding]
    exact h.mono fun y hy ↦ (isPseudoholomorphicAt_id J y).congr_target hy.symm

/-- **The incidence sign of an image depends only on the almost complex structure near it.** If
`J' = J` on a neighbourhood of `S`, the incidence signs of `S` for `J'` and `J` through the same
points agree. -/
theorem embeddedCurveIncidenceSign_congr
    (h : ∀ᶠ y in 𝓝ˢ S, J'.toEndomorphism y = J.toEndomorphism y) (hE : finrank ℝ E = 4)
    (y : ι → X) : embeddedCurveIncidenceSign J' hE S y = embeddedCurveIncidenceSign J hE S y := by
  have h' (z : X) (hz : z ∈ S) := h.self_of_nhdsSet z hz
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · by_cases hy : ∀ i, y i ∈ S
    · obtain ⟨C, x, rfl, rfl, hC⟩ := hS.exists_embeddedCurveIncidenceSign_eq hE hy
      rw [hC, ← C.incidenceSign_ofEqOn h]
      have hC' := embeddedCurveIncidenceSign_range hE (C.ofEqOn h') x
      -- The image and the parametrization of `C.ofEqOn h'` are those of `C`.
      rw [C.range_toFun_ofEqOn h', C.toFun_ofEqOn h'] at hC'
      exact hC'
    · obtain ⟨i, hi⟩ := not_forall.1 hy
      rw [embeddedCurveIncidenceSign_of_notMem hE hi, embeddedCurveIncidenceSign_of_notMem hE hi]
  · rw [embeddedCurveIncidenceSign_of_not hE hS,
      embeddedCurveIncidenceSign_of_not hE ((isEmbeddedPseudoholomorphicImage_congr h').not.2 hS)]

end IncidenceSign

namespace SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E X] [IsManifold I ∞ X] {J J' : SmoothAlmostComplexStructure I X}
  {S : Set X}

/-- **The sign of a component depends only on the almost complex structure near it.** -/
theorem pointIncidenceSign_congr [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] {P : Type*} [Finite P]
    (h : ∀ᶠ y in 𝓝ˢ S, J'.toEndomorphism y = J.toEndomorphism y) (hE : finrank ℝ E = 4)
    (y : P → X) : J'.pointIncidenceSign hE y S = J.pointIncidenceSign hE y S := by
  rw [pointIncidenceSign_def, pointIncidenceSign_def, embeddedCurveIncidenceSign_congr h]

/-- **The pairing `κ · [S]` depends only on the almost complex structure on `S`.** Let `J` and `J'`
induce the same orientation of the closed four-manifold `X`, and let `S` be a set at whose points
`J' = J`. Then the canonical classes of `J` and `J'` have the same intersection number with `[S]`.
If `S` is an embedded `J`-holomorphic image, by the adjunction formula it is `2 g - 2 - [S] · [S]`,
for the genus `g` of `S`; otherwise `[S]` is zero. -/
theorem intersectionForm_canonicalClass_congr [CompactSpace X]
    (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ E = 2 * finrank ℂ G')] (hE : finrank ℝ E = 4)
    (ho : J'.orientation hE = J.orientation hE)
    (h : ∀ y ∈ S, J'.toEndomorphism y = J.toEndomorphism y) :
    ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        (J'.canonicalClass G' hE) (embeddedCurveClass J S) =
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        (J.canonicalClass G' hE) (embeddedCurveClass J S) := by
  by_cases hS : IsEmbeddedPseudoholomorphicImage J S
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    have h₁ := C.two_mul_genus_sub_two_eq_add_canonicalClass G' hE
    have h₂ := (C.ofEqOn h).two_mul_genus_sub_two_eq_add_canonicalClass G' hE
    rw [C.genus_ofEqOn, C.homologyClass_ofEqOn, ho] at h₂
    rw [embeddedCurveClass_range]
    exact add_left_cancel (h₂.symm.trans h₁)
  · rw [embeddedCurveClass_of_not hS, map_zero, map_zero]

end SmoothAlmostComplexStructure

section TorusLabel

variable {W H' X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ W H'} [I'.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {J J' : SmoothAlmostComplexStructure I' X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ W (fun y : X ↦ TangentSpace I' y)]

/-- **The label of a torus depends only on the almost complex structure near it.** If `J'` agrees
with `J` near `S`, then the labels `(σ, i)` of `S` for `J'` and for `J` agree. -/
theorem embeddedTorusLabel_congr (hW : finrank ℝ W = 4) {S : Set X}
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
