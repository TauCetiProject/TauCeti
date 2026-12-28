/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Sphere
import TauCeti.Geometry.Symplectic.JHolomorphic.PointConfigurationCount.Rigid
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Coincidence

/-!
# Taubes's count in the class of an embedded sphere

Let `X` be a closed four-manifold with an almost complex structure `J` tamed by a closed two-form,
oriented by `J`. This file evaluates Taubes's count of embedded pseudoholomorphic curves
(`TauCeti.SmoothAlmostComplexStructure.taubesCount`) in the class of an embedded pseudoholomorphic
sphere `S`, through the number `[S] · [S] + 1` of points that its index `2 ([S] · [S] + 1)` calls
for. If the points are distinct and lie on `S`, the count is `1`, for every such `J`: no genericity
and no integrability is assumed
(`TauCeti.SmoothAlmostComplexStructure.taubesCount_homologyClass_eq_one_of_genus_eq_zero`).

* **Only one configuration.** Let `S` be an embedded pseudoholomorphic image, of any genus, and let
  points be given on `S`, more than `[S] · [S]` of them distinct. A configuration in the class `[S]`
  through the points contains `S`: otherwise its components would meet `S` at all the points, while
  by positivity of intersections they meet it in at most `[S] · [S]` points altogether. As the area
  of the class is that of `S`, there is no other component. So the only configuration is `S` with
  multiplicity one
  (`TauCeti.SmoothAlmostComplexStructure.pointConfigurations_embeddedCurveClass_eq_singleton`),
  and the count is the weight of `S`
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_embeddedCurveClass_eq_embeddedCurveWeight`).
* **The sign of a sphere is `1`.** An embedded sphere through `[S] · [S] + 1` distinct points has
  incidence sign `1`, whatever `J`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.incidenceSign_eq_one_of_genus_eq_zero`). So it has sign
  `1` as a component of a configuration, if `[S] · [S] + 1` of the given points lie on it and these
  are distinct
  (`TauCeti.SmoothAlmostComplexStructure.pointIncidenceSign_range_eq_one_of_genus_eq_zero`). In
  particular, an exceptional sphere through none of the points has sign `1`
  (`TauCeti.SmoothAlmostComplexStructure.pointIncidenceSign_eq_one_of_mem_exceptionalImages`).

The case `[S] · [S] = -1`, without points, is that of the exceptional spheres: the count of the
class of an exceptional sphere is `1`. This is the case of a single sphere of
`TauCeti.SmoothAlmostComplexStructure.taubesCount_sum_embeddedCurveClass_eq_one`, in
`TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount.SplitOff`.
For `[S] · [S] = 0` the count through a point of `S` is `1`, as for the fibres of a ruled surface,
and for `[S] · [S] = 1` the count through two points of `S` is `1`, as for the lines of `CP²`
(`TauCeti.ComplexProjectiveSpace.taubesCount_lineHomologyClass_eq_one`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *The structure of rational and ruled symplectic 4-manifolds*, J. Amer. Math. Soc. 3
  (1990), 679–712 (embedded spheres of nonnegative square, and exceptional spheres).
* H. Hofer, V. Lizan, J.-C. Sikorav, *On genericity for holomorphic curves in four-dimensional
  almost-complex manifolds*, J. Geom. Anal. 7 (1997), 149–159.
-/

public section

noncomputable section

open Bundle Function Module Set
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {hE : finrank ℝ E = 4} {P : Type*} [Finite P] {y : P → X} {σ : closedForms I X 2} {S : Set X}

/-! ### The incidence sign of an embedded sphere -/

omit [CompactSpace X] in
/-- **Embedded spheres have incidence sign `1`.** For every almost complex structure `J`, integrable
or not, the incidence sign of an embedded pseudoholomorphic sphere with normal Chern number `d`
through `d + 1` distinct points is `1`. -/
theorem EmbeddedPseudoholomorphicCurve.incidenceSign_eq_one_of_genus_eq_zero
    [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]
    (C : EmbeddedPseudoholomorphicCurve J) (hE : finrank ℝ E = 4)
    (hg : RiemannSurface.genus C.carrier = 0) {x : P → C.carrier} (hx : Injective x)
    (hcard : (Nat.card P : ℤ) = C.normalChernNumber hE + 1) : C.incidenceSign hE x = 1 := by
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier := .restrictScalars ℝ C.isManifold
  have : Fact (finrank ℝ ℂ = 2 * finrank ℂ ℂ) := ⟨by simp⟩
  have hχ : eulerChar C.carrier = 2 := by
    rw [RiemannSurface.eulerChar_eq_two_sub_two_mul_genus, hg]
    simp
  rw [incidenceSign_def]
  exact SmoothEmbedding.normalIncidenceSign_eq_one_of_eulerChar_eq_two _ J _ _ _ _ hχ hx
    (by rw [hcard, normalChernNumber_def])

namespace SmoothAlmostComplexStructure

/-! ### The count through points of an embedded curve -/

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- Among embedded images other than `S`, the intersection number with `S` bounds the number of
points on the image, for distinct points of `S`. -/
private theorem card_toFinset_le_intersectionForm (hS : IsEmbeddedPseudoholomorphicImage J S)
    (hy : Injective y) (hyS : ∀ i, y i ∈ S) {T : Set X} (hT : IsEmbeddedPseudoholomorphicImage J T)
    (hTS : T ≠ S) :
    ((toFinite {i | y i ∈ T}).toFinset.card : ℤ) ≤
      BJ (embeddedCurveClass J S) (embeddedCurveClass J T) := by
  refine le_trans ?_ (J.ncard_inter_le_intersectionForm_embeddedCurveClass hE hS hT hTS.symm)
  rw [← ncard_eq_toFinset_card, ← ncard_image_of_injective _ hy]
  have hsub : y '' {i | y i ∈ T} ⊆ S ∩ T := image_subset_iff.2 fun i hi ↦ ⟨hyS i, hi⟩
  exact_mod_cast ncard_le_ncard hsub (hS.finite_inter_of_ne hT hTS.symm)

/-- **The only configuration through many points of an embedded curve.** On a closed four-manifold
oriented by an almost complex structure `J` tamed by a closed two-form, let `S` be an embedded
pseudoholomorphic image and let points be given on `S`, possibly with repetitions, more than
`[S] · [S]` of them distinct. Then the only configuration of embedded pseudoholomorphic images in
the class `[S]` through the points is `S` with multiplicity one, for any compatibility relation. -/
theorem pointConfigurations_embeddedCurveClass_eq_singleton (hσ : SmoothTwoForm.Tames σ.val J)
    (hS : IsEmbeddedPseudoholomorphicImage J S) (hyS : ∀ i, y i ∈ S)
    (hcard : BJ (embeddedCurveClass J S) (embeddedCurveClass J S) < (range y).ncard)
    {r : Set X → Set X → Prop} :
    pointConfigurations r (embeddedCurveClass J) (fun T ↦ (toFinite {i | y i ∈ T}).toFinset)
      {T | IsEmbeddedPseudoholomorphicImage J T} (embeddedCurveClass J S) =
        {Finsupp.single S 1} := by
  have := Fintype.ofFinite (range y)
  obtain ⟨area, -, hpos⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  refine (pointConfigurations_eq_of_surjective
    (pts' := fun T ↦ (toFinite {p : range y | p.val ∈ T}).toFinset)
    rangeFactorization_surjective (by simp)).trans ?_
  exact pointConfigurations_eq_singleton_of_lt_card
    (f := (BJ (embeddedCurveClass J S)).toAddMonoidHom) hpos hS (by simpa using hyS)
    (by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
    fun T hT hTS ↦ card_toFinset_le_intersectionForm hS Subtype.val_injective
      (fun p ↦ range_subset_iff.2 hyS p.property) hT hTS

variable [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]

/-- **The count through many points of an embedded curve is the weight of the curve.** On a closed
four-manifold oriented by an almost complex structure `J` tamed by a closed two-form, let points be
given on an embedded pseudoholomorphic image `S`, possibly with repetitions, more than `[S] · [S]`
of them distinct. Then Taubes's count of the class `[S]` through the points is the weight of `S`
with multiplicity one. -/
theorem taubesCount_embeddedCurveClass_eq_embeddedCurveWeight (hσ : SmoothTwoForm.Tames σ.val J)
    (hS : IsEmbeddedPseudoholomorphicImage J S) (hyS : ∀ i, y i ∈ S)
    (hcard : BJ (embeddedCurveClass J S) (embeddedCurveClass J S) < (range y).ncard) :
    J.taubesCount hE y (embeddedCurveClass J S) =
      embeddedCurveWeight J hE BJ (fun T ↦ J.pointIncidenceSign hE y T) S 1 := by
  rw [taubesCount_def]
  exact pointConfigurationCount_eq_of_pointConfigurations_eq_singleton
    (pointConfigurations_embeddedCurveClass_eq_singleton hσ hS hyS hcard) one_ne_zero

/-- **An embedded sphere through the right number of points has sign `1`.** Let `C` be an embedded
pseudoholomorphic sphere. If those of the points `y i` which lie on `C` are distinct, and there are
`[C] · [C] + 1` of them, then the sign of `C` through them is `1`. Other points may be given off
`C`. -/
theorem pointIncidenceSign_range_eq_one_of_genus_eq_zero (C : EmbeddedPseudoholomorphicCurve J)
    (hg : RiemannSurface.genus C.carrier = 0) (hy : InjOn y {i | y i ∈ range C.toFun})
    (hcard : ({i | y i ∈ range C.toFun}.ncard : ℤ) = BJ C.homologyClass C.homologyClass + 1) :
    J.pointIncidenceSign hE y (range C.toFun) = 1 := by
  choose x hx using fun i : {i // y i ∈ range C.toFun} ↦ i.property
  have hxy : (fun i : {i // y i ∈ range C.toFun} ↦ y i) = C.toFun ∘ x :=
    funext fun i ↦ (hx i).symm
  rw [pointIncidenceSign_def, hxy, embeddedCurveIncidenceSign_range]
  refine C.incidenceSign_eq_one_of_genus_eq_zero hE hg
    (fun i j hij ↦ Subtype.ext (hy i.property j.property (by rw [← hx i, ← hx j, hij]))) ?_
  rw [← C.intersectionForm_homologyClass_self_eq_normalChernNumber hE, ← hcard,
    ← Nat.card_coe_set_eq, coe_ofPred]

/-- **Taubes's count in the class of an embedded sphere is `1`.** On a closed four-manifold oriented
by an almost complex structure `J` tamed by a closed two-form, let `C` be an embedded
pseudoholomorphic sphere, and let `[C] · [C] + 1` distinct points be given on it. Then the count of
the class `[C]` through the points is `1`. -/
theorem taubesCount_homologyClass_eq_one_of_genus_eq_zero (hσ : SmoothTwoForm.Tames σ.val J)
    (C : EmbeddedPseudoholomorphicCurve J) (hg : RiemannSurface.genus C.carrier = 0)
    (hy : Injective y) (hyC : ∀ i, y i ∈ range C.toFun)
    (hcard : (Nat.card P : ℤ) = BJ C.homologyClass C.homologyClass + 1) :
    J.taubesCount hE y C.homologyClass = 1 := by
  have hT : range C.toFun ∉ squareZeroTorusImages J BJ := fun h ↦
    zero_ne_one (hg.symm.trans (C.range_mem_squareZeroTorusImages_iff.1 h).1)
  rw [← embeddedCurveClass_range, taubesCount_embeddedCurveClass_eq_embeddedCurveWeight hσ
    C.isEmbeddedPseudoholomorphicImage hyC
      (by rw [embeddedCurveClass_range, ncard_range_of_injective hy]; omega),
    embeddedCurveWeight_one_of_notMem hT,
    pointIncidenceSign_range_eq_one_of_genus_eq_zero C hg hy.injOn
      (by rw [show {i | y i ∈ range C.toFun} = univ from eq_univ_of_forall hyC, ncard_univ, hcard]),
    SignType.coe_one]

/-- **An exceptional sphere through none of the points has sign `1`.** -/
theorem pointIncidenceSign_eq_one_of_mem_exceptionalImages (hS : S ∈ exceptionalImages J BJ)
    (hyS : ∀ i, y i ∉ S) : J.pointIncidenceSign hE y S = 1 := by
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1
    (isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hS)
  obtain ⟨⟨e⟩, hsq⟩ := C.range_mem_exceptionalImages_iff.1 hS
  have hy : {i | y i ∈ range C.toFun} = ∅ := eq_empty_of_forall_notMem hyS
  exact pointIncidenceSign_range_eq_one_of_genus_eq_zero C e.toHomotopyEquiv.genus_eq_zero
    (by rw [hy]; exact injOn_empty y) (by rw [hy, hsq, ncard_empty]; norm_num)

end SmoothAlmostComplexStructure

end TauCeti
