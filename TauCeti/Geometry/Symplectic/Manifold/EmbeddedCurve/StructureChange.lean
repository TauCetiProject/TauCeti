/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Incidence.AmbientMap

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
  `TauCeti.mem_pointConfigurations_embeddedCurveClass_congr`);
* the pairing `κ · [S]` with the canonical class, when `J` and `J'` induce the same orientation
  (`TauCeti.SmoothAlmostComplexStructure.intersectionForm_canonicalClass_congr`). The canonical
  classes of `J` and `J'` are not compared: both pairings are given by the adjunction formula;
* the incidence sign of `S` through finitely many points, when `J' = J` near `S`
  (`TauCeti.embeddedCurveIncidenceSign_congr`). Agreement at the points of `S` does not suffice
  here, since the normal Cauchy–Riemann operator involves the derivative of `J` normal to `S`.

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

section IncidenceSign

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
  {J J' : SmoothAlmostComplexStructure I X}
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] {ι : Type*} [Finite ι]
  {S : Set X}

/-- The complex line `ℂ` is the model fibre of the normal bundle of a curve. -/
local instance instFactFinrankComplexStructureChange : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) :=
  ⟨by simp⟩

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

end TauCeti
