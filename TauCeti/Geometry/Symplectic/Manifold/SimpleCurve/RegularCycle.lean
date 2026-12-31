/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Weight
public import TauCeti.Geometry.Symplectic.Manifold.SimpleCurve.Cycle
import TauCeti.Geometry.Manifold.Diffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity.Global
import TauCeti.Geometry.Symplectic.JHolomorphic.RawCycle
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.CanonicalClass
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.ImmersedCycle

/-!
# Conjugate pairs of cycles of pseudoholomorphic curves and good classes

Let `X` be a closed connected four-manifold with an almost complex structure `J`, oriented by `J`,
with its intersection form and its canonical class `κ`
(`TauCeti.SmoothAlmostComplexStructure.canonicalClass`). A finite family of closed
pseudoholomorphic curves with multiplicities, some of them possibly constant, multiply covered or
with the same image, has a cycle of simple images `TauCeti.simpleImageCycle` in the same class. This
file applies the structure theorems for canonical and good cycles to that cycle, when its images are
regular immersed images: images of immersions of nonnegative index. The main result is that a class
`A` such that both `A` and `κ - A` are represented by families whose images are regular immersed
images is good; so a bad class has no conjugate pair of such cycles.

* **Regular immersed images.** `TauCeti.regularImmersedImages J G' hE` is the set of images of
  simple closed pseudoholomorphic immersions `u : S → X`, possibly with double points, whose index
  `2 g - 2 - 2 κ · [u]` is nonnegative, as it is for all simple curves when `J` is generic. This can
  be read off any simple parametrization
  (`TauCeti.SimplePseudoholomorphicCurve.range_mem_regularImmersedImages_iff`). The image of an
  embedded curve `C` belongs to it exactly when `κ · [C] ≤ [C] · [C]`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.range_mem_regularImmersedImages_iff`), so exceptional
  spheres always do (`TauCeti.exceptionalImages_subset_regularImmersedImages`). Immersed simple
  curves with distinct images meet nonnegatively, and in intersection number zero exactly when they
  are disjoint
  (`TauCeti.SimplePseudoholomorphicCurve.intersectionForm_homologyClass_eq_zero_iff_of_range_ne`),
  so distinct regular immersed images do too
  (`TauCeti.intersectionForm_simpleCurveClass_eq_zero_iff_of_mem_regularImmersedImages`), and those
  of negative square are exceptional spheres
  (`TauCeti.mem_exceptionalImages_of_mem_regularImmersedImages_of_apply_self_neg`).
* **The canonical class.** Let `l` be a positive cycle of regular immersed images in the class `κ`,
  and `a ≤ l` a subcycle, of class `e`. The images of `a` are embedded and pairwise disjoint
  (`TauCeti.mem_embeddedCurveConfigurations_of_le_of_linearCombination_simpleCurveClass_eq`), images
  of multiplicity at least two are square-zero tori
  (`TauCeti.mem_squareZeroTorusImages_of_one_lt_of_linearCombination_simpleCurveClass_eq`), every
  exceptional sphere `T` of `X` occurs in `l` exactly once
  (`TauCeti.apply_eq_one_of_mem_exceptionalImages_of_linearCombination_simpleCurveClass_eq`), and
  `e · [T] = -a T` is `0` or `-1`
  (`TauCeti.intersectionForm_linearCombination_embeddedCurveClass_eq_neg_of_le`). In particular `e`
  is good (`TauCeti.isGoodClass_of_le_of_linearCombination_simpleCurveClass_eq`), and
  `κ · e = e · e` (`TauCeti.intersectionForm_canonicalClass_eq_intersectionForm_self_of_le`).
* **Conjugate pairs.** If two families of closed curves represent `A` and `κ - A`, their cycles of
  images add up to such an `l`. So `A` is good
  (`TauCeti.isGoodClass_of_sum_add_sum_eq_canonicalClass`), and the cycle of the first family is a
  configuration of disjoint embedded curves in the class `A`
  (`TauCeti.simpleImageCycle_mem_embeddedCurveConfigurations_of_sum_add_sum_eq_canonicalClass`). For
  a bad class `A` the second family cannot exist
  (`TauCeti.sum_ne_canonicalClass_sub_of_not_isGoodClass`).
* **A good class through points.** If `A` is good and `d(A) / 2 = (A · A - κ · A) / 2` points lie on
  the nonconstant curves of a family in the class `A`, and the points on each image cut its index
  down to a nonnegative dimension, then the cycle of images is one of the point configurations of
  embedded curves over which Taubes's count runs
  (`TauCeti.simpleImageCycle_mem_pointConfigurations_of_isGoodClass`), and repeated images are
  square-zero tori (`TauCeti.mem_squareZeroTorusImages_of_one_lt_of_isGoodClass`).

Simple curves with critical points are excluded: the adjunction formula used here is for immersions.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *Seiberg–Witten and Gromov invariants for symplectic 4-manifolds*,
  First International Press Lecture Series 2 (2000).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 2.6 (positivity of intersections and adjunction).
-/

public section

open Module Set
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
  (J : SmoothAlmostComplexStructure I X)
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')] (hE : finrank ℝ E = 4)

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- The class `u_*[S]` of a closed curve `u : C(S, X)`. -/
local notation "cl" => HomologicalOrientation.mapFundamentalClass
  (complexHomologicalOrientation _) Complex.finrank_real_complex

/-! ### Regular immersed images -/

/-- The **regular immersed images** of an almost complex structure `J` on a closed four-manifold:
the images of the simple closed pseudoholomorphic curves `u : S → X` which are immersions and whose
moduli space has nonnegative index `2 g - 2 - 2 κ · [u]`, for the genus `g` of `S` and the canonical
class `κ`. Double points are allowed. -/
def regularImmersedImages : Set (Set X) :=
  {T | ∃ C : SimplePseudoholomorphicCurve J, range C.toFun = T ∧
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I C.toFun x)) ∧
      0 ≤ 2 * (RiemannSurface.genus C.carrier : ℤ) - 2 -
        2 * BJ (J.canonicalClass G' hE) C.homologyClass}

variable {J G' hE} {T T' : Set X}

@[simp]
theorem mem_regularImmersedImages :
    T ∈ regularImmersedImages J G' hE ↔ ∃ C : SimplePseudoholomorphicCurve J, range C.toFun = T ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I C.toFun x)) ∧
        0 ≤ 2 * (RiemannSurface.genus C.carrier : ℤ) - 2 -
          2 * BJ (J.canonicalClass G' hE) C.homologyClass :=
  Iff.rfl

/-- A regular immersed image is a simple pseudoholomorphic image. -/
theorem isSimplePseudoholomorphicImage_of_mem_regularImmersedImages
    (hT : T ∈ regularImmersedImages J G' hE) : IsSimplePseudoholomorphicImage J T :=
  let ⟨C, hC, _⟩ := mem_regularImmersedImages.1 hT
  isSimplePseudoholomorphicImage_iff.2 ⟨C, hC⟩

namespace SimplePseudoholomorphicCurve

variable (C : SimplePseudoholomorphicCurve J)

/-- **Membership can be read off any simple parametrization**: the image of a simple curve is a
regular immersed image exactly when the given parametrization is an immersion of nonnegative index.
Two simple curves with the same image differ by a biholomorphism. -/
theorem range_mem_regularImmersedImages_iff :
    range C.toFun ∈ regularImmersedImages J G' hE ↔
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I C.toFun x)) ∧
        0 ≤ 2 * (RiemannSurface.genus C.carrier : ℤ) - 2 -
          2 * BJ (J.canonicalClass G' hE) C.homologyClass := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨C, rfl, h⟩⟩
  obtain ⟨D, hD, himm, hind⟩ := mem_regularImmersedImages.1 h
  refine ⟨fun x ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_biholomorph_of_range_subset hD.symm.subset
    rw [← ha, ← a.coe_restrictScalarsSelf ℝ]
    exact (((a.restrictScalarsSelf ℝ).isLocalDiffeomorph x).injective_mfderiv_comp_iff
      (by simp)).2 (himm _)
  · rwa [← homologyClass_eq_of_range_eq hD, ← genus_eq_of_range_eq hD]

omit [I.Boundaryless] [CompactSpace X] [FiniteDimensional ℝ E] [T2Space X] in
variable {C} in
/-- The properties of an immersed simple curve, for its bundled continuous map. -/
private theorem toContinuousMap_props
    (hC : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I C.toFun x)) :
    ContMDiff 𝓘(ℝ, ℂ) I 1 C.toContinuousMap ∧
      IsPseudoholomorphic (ofComplexManifold ℂ C.carrier) J C.toContinuousMap ∧
        (∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I C.toContinuousMap x)) ∧
          IsSomewhereInjective 𝓘(ℝ, ℂ) I C.toContinuousMap := by
  rw [C.coe_toContinuousMap]
  exact ⟨C.contMDiff_one, C.isPseudoholomorphic, hC, C.isSomewhereInjective⟩

/-- **Singular adjunction for a regular immersed image.** A simple curve `C` with regular immersed
image satisfies the numerical conditions of `TauCeti.IsRegularSimpleCurve`, for its class, its genus
and a singularity number `δ` which vanishes exactly when the image is embedded. -/
theorem exists_isRegularSimpleCurve_of_range_mem_regularImmersedImages [ConnectedSpace X]
    (hC : range C.toFun ∈ regularImmersedImages J G' hE) :
    ∃ δ : ℕ, IsRegularSimpleCurve BJ (J.canonicalClass G' hE) C.homologyClass
        (RiemannSurface.genus C.carrier) δ ∧
      (δ = 0 ↔ IsEmbeddedPseudoholomorphicImage J (range C.toFun)) := by
  obtain ⟨himm, hind⟩ := C.range_mem_regularImmersedImages_iff.1 hC
  obtain ⟨hu, hJu, himm', hs⟩ := toContinuousMap_props himm
  rw [C.homologyClass_def] at hind ⊢
  obtain ⟨δ, hreg, hδ⟩ := hs.exists_isRegularSimpleCurve hE G' hu hJu himm' hind
  refine ⟨δ, hreg, hδ.trans ⟨fun hinj ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [← C.coe_toContinuousMap,
      ← EmbeddedPseudoholomorphicCurve.range_toFun_ofInjective _ hu hJu himm' hinj]
    exact EmbeddedPseudoholomorphicCurve.isEmbeddedPseudoholomorphicImage _
  · rw [C.coe_toContinuousMap]
    exact (C.isEmbeddedPseudoholomorphicImage_range_iff.1 h).2

end SimplePseudoholomorphicCurve

/-- **An embedded curve has a regular immersed image exactly when `κ · [C] ≤ [C] · [C]`**: by
adjunction its index is `[C] · [C] - κ · [C]`. -/
theorem EmbeddedPseudoholomorphicCurve.range_mem_regularImmersedImages_iff
    (C : EmbeddedPseudoholomorphicCurve J) :
    range C.toFun ∈ regularImmersedImages J G' hE ↔
      BJ (J.canonicalClass G' hE) C.homologyClass ≤ BJ C.homologyClass C.homologyClass := by
  have hadj := C.two_mul_genus_sub_two_eq_add_canonicalClass G' hE
  have himm (x : C.carrier) := C.isImmersion.mfderiv_injective one_ne_zero x
  rw [← C.range_toFun_toSimple, C.toSimple.range_mem_regularImmersedImages_iff,
    C.homologyClass_toSimple, C.toFun_toSimple, C.genus_toSimple]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨himm, by linarith⟩⟩

/-- **Exceptional spheres are regular immersed images**, for every almost complex structure: their
index is zero. -/
theorem exceptionalImages_subset_regularImmersedImages :
    exceptionalImages J BJ ⊆ regularImmersedImages J G' hE := fun T hT ↦ by
  have hκ := J.intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages G' hE hT
  have hsq := apply_self_eq_neg_one_of_mem_exceptionalImages hT
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1
    (isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hT)
  rw [embeddedCurveClass_range] at hκ hsq
  exact C.range_mem_regularImmersedImages_iff.2 (hκ.trans hsq.symm).le

/-- A class is good once it pairs to at least `-1` with every regular immersed image of negative
square, as exceptional spheres are such images. -/
private theorem isGoodClass_of_forall_neg_one_le {e : secondHomology X}
    (h : ∀ T ∈ regularImmersedImages J G' hE,
      BJ (simpleCurveClass J T) (simpleCurveClass J T) < 0 → -1 ≤ BJ e (simpleCurveClass J T)) :
    IsGoodClass J BJ e := by
  refine isGoodClass_iff.2 fun T hT ↦ ?_
  have hsq := apply_self_eq_neg_one_of_mem_exceptionalImages hT
  rw [← simpleCurveClass_eq_embeddedCurveClass
    (isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hT)] at hsq ⊢
  exact h T (exceptionalImages_subset_regularImmersedImages hT) (by rw [hsq]; norm_num)

/-- An embedded image orthogonal to itself and to the canonical class is a square-zero torus. -/
private theorem mem_squareZeroTorusImages_of_apply_eq_zero
    (hT : IsEmbeddedPseudoholomorphicImage J T)
    (hsq : BJ (simpleCurveClass J T) (simpleCurveClass J T) = 0)
    (hκ : BJ (J.canonicalClass G' hE) (simpleCurveClass J T) = 0) :
    T ∈ squareZeroTorusImages J BJ := by
  rw [simpleCurveClass_eq_embeddedCurveClass hT] at hsq hκ
  rw [J.intersectionForm_canonicalClass_left G' hE, neg_eq_zero] at hκ
  exact (HomologicalOrientation.mem_squareZeroTorusImages_iff G' _ hE).2 ⟨hT, hsq, hκ⟩

variable [ConnectedSpace X]

namespace SimplePseudoholomorphicCurve

variable {C D : SimplePseudoholomorphicCurve J}

/-- **Immersed simple curves with distinct images meet nonnegatively.** -/
theorem intersectionForm_homologyClass_nonneg_of_range_ne
    (hC : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I C.toFun x))
    (hD : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I D.toFun x))
    (hne : range C.toFun ≠ range D.toFun) : 0 ≤ BJ C.homologyClass D.homologyClass := by
  rw [homologyClass_def, homologyClass_def]
  obtain ⟨hu, hJu, hdu, -⟩ := toContinuousMap_props hC
  obtain ⟨hv, hJv, hdv, -⟩ := toContinuousMap_props hD
  exact intersectionForm_mapFundamentalClass_nonneg_of_range_ne hE _ hu hJu hdu _ hv hJv hdv
    (by simpa only [coe_toContinuousMap] using hne)

/-- **Immersed simple curves with distinct images are disjoint exactly when their classes have
intersection number zero.** -/
theorem intersectionForm_homologyClass_eq_zero_iff_of_range_ne
    (hC : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I C.toFun x))
    (hD : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℂ) I D.toFun x))
    (hne : range C.toFun ≠ range D.toFun) :
    BJ C.homologyClass D.homologyClass = 0 ↔ Disjoint (range C.toFun) (range D.toFun) := by
  rw [homologyClass_def, homologyClass_def]
  obtain ⟨hu, hJu, hdu, -⟩ := toContinuousMap_props hC
  obtain ⟨hv, hJv, hdv, -⟩ := toContinuousMap_props hD
  have h := intersectionForm_mapFundamentalClass_eq_zero_iff_of_range_ne hE _ hu hJu hdu _ hv hJv
    hdv (by simpa only [coe_toContinuousMap] using hne)
  rwa [C.coe_toContinuousMap, D.coe_toContinuousMap] at h

end SimplePseudoholomorphicCurve

/-- **Distinct regular immersed images meet nonnegatively**, by
`TauCeti.SimplePseudoholomorphicCurve.intersectionForm_homologyClass_nonneg_of_range_ne`. -/
theorem intersectionForm_simpleCurveClass_nonneg_of_mem_regularImmersedImages
    (hT : T ∈ regularImmersedImages J G' hE) (hT' : T' ∈ regularImmersedImages J G' hE)
    (hne : T ≠ T') : 0 ≤ BJ (simpleCurveClass J T) (simpleCurveClass J T') := by
  obtain ⟨C, rfl, hC, -⟩ := mem_regularImmersedImages.1 hT
  obtain ⟨D, rfl, hD, -⟩ := mem_regularImmersedImages.1 hT'
  rw [simpleCurveClass_range, simpleCurveClass_range]
  exact SimplePseudoholomorphicCurve.intersectionForm_homologyClass_nonneg_of_range_ne hC hD hne

/-- **Distinct regular immersed images are disjoint exactly when their classes have intersection
number zero**, by
`TauCeti.SimplePseudoholomorphicCurve.intersectionForm_homologyClass_eq_zero_iff_of_range_ne`. -/
theorem intersectionForm_simpleCurveClass_eq_zero_iff_of_mem_regularImmersedImages
    (hT : T ∈ regularImmersedImages J G' hE) (hT' : T' ∈ regularImmersedImages J G' hE)
    (hne : T ≠ T') :
    BJ (simpleCurveClass J T) (simpleCurveClass J T') = 0 ↔ Disjoint T T' := by
  obtain ⟨C, rfl, hC, -⟩ := mem_regularImmersedImages.1 hT
  obtain ⟨D, rfl, hD, -⟩ := mem_regularImmersedImages.1 hT'
  rw [simpleCurveClass_range, simpleCurveClass_range]
  exact SimplePseudoholomorphicCurve.intersectionForm_homologyClass_eq_zero_iff_of_range_ne hC hD
    hne

/-- **Regular immersed images of negative square are exceptional spheres.** -/
theorem mem_exceptionalImages_of_mem_regularImmersedImages_of_apply_self_neg
    (hT : T ∈ regularImmersedImages J G' hE)
    (hneg : BJ (simpleCurveClass J T) (simpleCurveClass J T) < 0) :
    T ∈ exceptionalImages J BJ := by
  obtain ⟨C, rfl, himm, hind⟩ := mem_regularImmersedImages.1 hT
  obtain ⟨hu, hJu, hdu, hs⟩ := SimplePseudoholomorphicCurve.toContinuousMap_props himm
  rw [simpleCurveClass_range, C.homologyClass_def] at hneg
  rw [C.homologyClass_def] at hind
  have h := (hs.injective_and_range_mem_exceptionalImages_of_apply_self_neg hE G' hu hJu hdu hind
    hneg).2
  rwa [C.coe_toContinuousMap] at h

variable (J G' hE) in
/-- Genera and singularity numbers of all regular immersed images, as functions of the image. -/
private theorem exists_forall_isRegularSimpleCurve :
    ∃ g δ : Set X → ℕ, ∀ T ∈ regularImmersedImages J G' hE,
      IsRegularSimpleCurve BJ (J.canonicalClass G' hE) (simpleCurveClass J T) (g T) (δ T) ∧
        (δ T = 0 ↔ IsEmbeddedPseudoholomorphicImage J T) ∧
          ∃ C : SimplePseudoholomorphicCurve J, range C.toFun = T ∧
            RiemannSurface.genus C.carrier = g T := by
  have h (T : Set X) : ∃ g δ : ℕ, T ∈ regularImmersedImages J G' hE →
      IsRegularSimpleCurve BJ (J.canonicalClass G' hE) (simpleCurveClass J T) g δ ∧
        (δ = 0 ↔ IsEmbeddedPseudoholomorphicImage J T) ∧
          ∃ C : SimplePseudoholomorphicCurve J, range C.toFun = T ∧
            RiemannSurface.genus C.carrier = g := by
    by_cases hT : T ∈ regularImmersedImages J G' hE
    · obtain ⟨C, rfl⟩ := isSimplePseudoholomorphicImage_iff.1
        (isSimplePseudoholomorphicImage_of_mem_regularImmersedImages hT)
      obtain ⟨δ, hreg, hδ⟩ := C.exists_isRegularSimpleCurve_of_range_mem_regularImmersedImages hT
      exact ⟨_, δ, fun _ ↦ ⟨by rwa [simpleCurveClass_range], hδ, C, rfl, rfl⟩⟩
    · exact ⟨0, 0, fun h ↦ absurd h hT⟩
  choose g δ hgδ using h
  exact ⟨g, δ, hgδ⟩

/-! ### Cycles of regular immersed images in the canonical class -/

section CanonicalClass

variable {l a : Set X →₀ ℕ} (hs : ↑l.support ⊆ regularImmersedImages J G' hE)
  (hl : Finsupp.linearCombination ℕ (simpleCurveClass J) l = J.canonicalClass G' hE)
include hs hl

/-- **A positive cycle of regular immersed images in the canonical class is a canonical cycle**,
indexed by its support. -/
theorem isCanonicalCycle_of_linearCombination_simpleCurveClass_eq :
    IsCanonicalCycle BJ (J.canonicalClass G' hE) (fun T : l.support ↦ simpleCurveClass J T)
      (fun T ↦ l T) := by
  obtain ⟨g, δ, h⟩ := exists_forall_isRegularSimpleCurve J G' hE
  exact isCanonicalCycle_of_linearCombination_eq
    (fun _ hc _ hd ↦ intersectionForm_simpleCurveClass_nonneg_of_mem_regularImmersedImages hc hd)
    (fun T hT ↦ (h T hT).1) hs hl

/-- **Subcycles of a canonical cycle are configurations of disjoint embedded curves.** Let `l` be a
positive cycle of regular immersed images in the canonical class. The images of every subcycle
`a ≤ l` are embedded and pairwise disjoint, so that `a` is one of the configurations of embedded
curves in its class. -/
theorem mem_embeddedCurveConfigurations_of_le_of_linearCombination_simpleCurveClass_eq
    (ha : a ≤ l) :
    a ∈ embeddedCurveConfigurations J (Finsupp.linearCombination ℕ (simpleCurveClass J) a) := by
  obtain ⟨g, δ, h⟩ := exists_forall_isRegularSimpleCurve J G' hE
  have hmem := mem_compatibleConfigurations_of_le_of_linearCombination_eq (r := Disjoint)
    (fun _ hc _ hd ↦ intersectionForm_simpleCurveClass_nonneg_of_mem_regularImmersedImages hc hd)
    (fun T hT ↦ (h T hT).1) hs hl (HomologicalOrientation.isSymm_intersectionForm _ hE rfl)
    (fun _ hc _ hd hcd ↦
      (intersectionForm_simpleCurveClass_eq_zero_iff_of_mem_regularImmersedImages hc hd hcd).1) ha
  obtain ⟨hsub, hdisj, -⟩ := mem_compatibleConfigurations.1 hmem
  exact mem_embeddedCurveConfigurations_linearCombination_simpleCurveClass
    (fun T hT ↦ (h T (hsub hT).1).2.1.1 (hsub hT).2) hdisj

/-- **Repeated components are square-zero tori**: an image occurring with multiplicity at least two
in a positive cycle of regular immersed images in the canonical class is an embedded torus of square
zero. -/
theorem mem_squareZeroTorusImages_of_one_lt_of_linearCombination_simpleCurveClass_eq
    (hT : 1 < l T) : T ∈ squareZeroTorusImages J BJ := by
  have hB := HomologicalOrientation.isSymm_intersectionForm
    ((J.orientation hE).toHomologicalOrientation hE) hE rfl
  have hcan := isCanonicalCycle_of_linearCombination_simpleCurveClass_eq hs hl
  have hTl : T ∈ l.support := Finsupp.mem_support_iff.2 (by omega)
  exact mem_squareZeroTorusImages_of_apply_eq_zero
    ((mem_embeddedCurveConfigurations.1
      (mem_embeddedCurveConfigurations_of_le_of_linearCombination_simpleCurveClass_eq
        hs hl le_rfl)).1 T hTl)
    (hcan.apply_self_eq_zero_of_one_lt_mult hB (i := ⟨T, hTl⟩) hT)
    (hcan.apply_canonical_eq_zero_of_one_lt_mult hB (i := ⟨T, hTl⟩) hT)

/-- **Every exceptional sphere occurs exactly once** in a positive cycle of regular immersed images
in the canonical class. -/
theorem apply_eq_one_of_mem_exceptionalImages_of_linearCombination_simpleCurveClass_eq
    (hT : T ∈ exceptionalImages J BJ) : l T = 1 := by
  have hB := HomologicalOrientation.isSymm_intersectionForm
    ((J.orientation hE).toHomologicalOrientation hE) hE rfl
  have hemb := (mem_embeddedCurveConfigurations.1
    (mem_embeddedCurveConfigurations_of_le_of_linearCombination_simpleCurveClass_eq hs hl le_rfl)).1
  have hcan := isCanonicalCycle_of_linearCombination_simpleCurveClass_eq hs hl
  rw [show (fun T : l.support ↦ simpleCurveClass J T) = embeddedCurveClass J ∘ Subtype.val from
    funext fun T ↦ simpleCurveClass_eq_embeddedCurveClass (hemb T T.property)] at hcan
  have hpos (T' : l.support) (hne : (T' : Set X) ≠ T) :
      0 ≤ BJ (embeddedCurveClass J T') (embeddedCurveClass J T) := by
    rw [← simpleCurveClass_eq_embeddedCurveClass (hemb T' T'.property),
      ← simpleCurveClass_eq_embeddedCurveClass
        (isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hT)]
    exact intersectionForm_simpleCurveClass_nonneg_of_mem_regularImmersedImages (hs T'.property)
      (exceptionalImages_subset_regularImmersedImages hT) hne
  obtain ⟨T', rfl⟩ := hcan.exists_eq_of_mem_exceptionalImages hpos hT
    (by rw [J.intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages G' hE hT,
      apply_self_eq_neg_one_of_mem_exceptionalImages hT]; norm_num)
  exact hcan.mult_eq_one_of_mem_exceptionalImages hB hT

/-- **The class of a subcycle of a canonical cycle is `-a T` on an exceptional sphere `T`**, for the
multiplicity `a T` of `T` in the subcycle `a`, which is `0` or `1`. -/
theorem intersectionForm_linearCombination_embeddedCurveClass_eq_neg_of_le
    (ha : a ≤ l) (hT : T ∈ exceptionalImages J BJ) :
    BJ (Finsupp.linearCombination ℕ (simpleCurveClass J) a) (embeddedCurveClass J T) = -a T := by
  have hB := HomologicalOrientation.isSymm_intersectionForm
    ((J.orientation hE).toHomologicalOrientation hE) hE rfl
  have hcan := isCanonicalCycle_of_linearCombination_simpleCurveClass_eq hs hl
  have hTl : T ∈ l.support := Finsupp.mem_support_iff.2 <| by
    rw [apply_eq_one_of_mem_exceptionalImages_of_linearCombination_simpleCurveClass_eq hs hl hT]
    exact one_ne_zero
  have hsq := apply_self_eq_neg_one_of_mem_exceptionalImages hT
  rw [← simpleCurveClass_eq_embeddedCurveClass
    (isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hT)] at hsq ⊢
  rw [Finsupp.linearCombination_eq_sum_coe_of_support_subset (Finsupp.support_mono ha)]
  exact (hcan.apply_sum_eq_mul hB (fun T : l.support ↦ a T) ⟨T, hTl⟩).trans (by simp [hsq])

/-- **The class of every subcycle of a canonical cycle is good.** -/
theorem isGoodClass_of_le_of_linearCombination_simpleCurveClass_eq (ha : a ≤ l) :
    IsGoodClass J BJ (Finsupp.linearCombination ℕ (simpleCurveClass J) a) := by
  obtain ⟨g, δ, h⟩ := exists_forall_isRegularSimpleCurve J G' hE
  exact isGoodClass_of_forall_neg_one_le fun T hT hneg ↦
    neg_one_le_apply_of_le_of_linearCombination_eq
      (fun _ hc _ hd ↦ intersectionForm_simpleCurveClass_nonneg_of_mem_regularImmersedImages hc hd)
      (fun T hT ↦ (h T hT).1) hs hl (HomologicalOrientation.isSymm_intersectionForm _ hE rfl) ha hT
      hneg

/-- **The class `e` of every subcycle of a canonical cycle has virtual dimension zero**:
`κ · e = e · e`. -/
theorem intersectionForm_canonicalClass_eq_intersectionForm_self_of_le
    (ha : a ≤ l) :
    BJ (J.canonicalClass G' hE) (Finsupp.linearCombination ℕ (simpleCurveClass J) a) =
      BJ (Finsupp.linearCombination ℕ (simpleCurveClass J) a)
        (Finsupp.linearCombination ℕ (simpleCurveClass J) a) := by
  obtain ⟨g, δ, h⟩ := exists_forall_isRegularSimpleCurve J G' hE
  exact apply_canonical_eq_apply_self_of_le_of_linearCombination_eq
    (fun _ hc _ hd ↦ intersectionForm_simpleCurveClass_nonneg_of_mem_regularImmersedImages hc hd)
    (fun T hT ↦ (h T hT).1) hs hl (HomologicalOrientation.isSymm_intersectionForm _ hE rfl) ha

end CanonicalClass

/-! ### Conjugate pairs of cycles of closed curves -/

section ConjugatePair

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {S : ι → Type} [∀ i, TopologicalSpace (S i)]
  [∀ i, T2Space (S i)] [∀ i, ChartedSpace ℂ (S i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (S i)]
  [∀ i, CompactSpace (S i)] [∀ i, PreconnectedSpace (S i)] {S' : ι' → Type}
  [∀ i, TopologicalSpace (S' i)] [∀ i, T2Space (S' i)] [∀ i, ChartedSpace ℂ (S' i)]
  [∀ i, IsManifold 𝓘(ℂ) ∞ (S' i)] [∀ i, CompactSpace (S' i)] [∀ i, PreconnectedSpace (S' i)]
  {u : ∀ i, C(S i, X)} {m : ι → ℕ} {v : ∀ i, C(S' i, X)} {n : ι' → ℕ} {A : secondHomology X}

variable (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
  (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
  (hregu : ↑(simpleImageCycle J u m).support ⊆ regularImmersedImages J G' hE)
  (hv : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (v i))
  (hJv : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S' i)) J (v i))
  (hregv : ↑(simpleImageCycle J v n).support ⊆ regularImmersedImages J G' hE)
  (hA : ∑ i, m i • cl (u i) = A) (hκ : A + ∑ i, n i • cl (v i) = J.canonicalClass G' hE)

include hu hJu hregu hv hJv hregv hA hκ

omit [ConnectedSpace X] in
/-- The two cycles of a conjugate pair add up to a cycle of regular immersed images in the canonical
class. -/
private theorem support_add_subset_and_linearCombination_add_eq :
    ↑(simpleImageCycle J u m + simpleImageCycle J v n).support ⊆ regularImmersedImages J G' hE ∧
      Finsupp.linearCombination ℕ (simpleCurveClass J)
        (simpleImageCycle J u m + simpleImageCycle J v n) = J.canonicalClass G' hE := by
  classical
  refine ⟨(Finset.coe_subset.2 Finsupp.support_add).trans (by simpa using ⟨hregu, hregv⟩), ?_⟩
  rw [map_add, linearCombination_simpleCurveClass_simpleImageCycle hu hJu,
    linearCombination_simpleCurveClass_simpleImageCycle hv hJv, hA, hκ]

/-- **A class with a conjugate pair of cycles is good.** On a closed connected four-manifold
oriented by its almost complex structure, let `u i` and `v j` be finite families of closed
pseudoholomorphic curves with multiplicities, representing the classes `A` and `κ - A`. The curves
may be constant or multiply covered, and curves of the same or of different families may have the
same image, but the images of the nonconstant ones of nonzero multiplicity are regular immersed
images. Then `A` is good. -/
theorem isGoodClass_of_sum_add_sum_eq_canonicalClass : IsGoodClass J BJ A := by
  obtain ⟨g, δ, h⟩ := exists_forall_isRegularSimpleCurve J G' hE
  rw [← hA, ← linearCombination_simpleCurveClass_simpleImageCycle hu hJu]
  exact isGoodClass_of_forall_neg_one_le fun T hT hneg ↦
    neg_one_le_apply_of_linearCombination_add_eq
      (fun _ hc _ hd ↦ intersectionForm_simpleCurveClass_nonneg_of_mem_regularImmersedImages hc hd)
      (fun T hT ↦ (h T hT).1) (HomologicalOrientation.isSymm_intersectionForm _ hE rfl) hregu
      hregv (by rw [linearCombination_simpleCurveClass_simpleImageCycle hu hJu,
        linearCombination_simpleCurveClass_simpleImageCycle hv hJv, hA, hκ]) hT hneg

/-- **Each cycle of a conjugate pair is a configuration of disjoint embedded curves.** Under the
hypotheses of `TauCeti.isGoodClass_of_sum_add_sum_eq_canonicalClass`, the images of the nonconstant
curves `u i` of nonzero multiplicity are embedded and pairwise disjoint, and the cycle of these
images is one of the configurations of embedded curves in the class `A`. -/
theorem simpleImageCycle_mem_embeddedCurveConfigurations_of_sum_add_sum_eq_canonicalClass :
    simpleImageCycle J u m ∈ embeddedCurveConfigurations J A := by
  obtain ⟨hs, hl⟩ :=
    support_add_subset_and_linearCombination_add_eq hu hJu hregu hv hJv hregv hA hκ
  have h := mem_embeddedCurveConfigurations_of_le_of_linearCombination_simpleCurveClass_eq hs hl
    le_self_add
  rwa [linearCombination_simpleCurveClass_simpleImageCycle hu hJu, hA] at h

/-- **A class with a conjugate pair of cycles has virtual dimension zero**: `κ · A = A · A`. -/
theorem intersectionForm_canonicalClass_eq_intersectionForm_self_of_sum_add_sum_eq_canonicalClass :
    BJ (J.canonicalClass G' hE) A = BJ A A := by
  obtain ⟨hs, hl⟩ :=
    support_add_subset_and_linearCombination_add_eq hu hJu hregu hv hJv hregv hA hκ
  have h := intersectionForm_canonicalClass_eq_intersectionForm_self_of_le hs hl
    le_self_add
  rwa [linearCombination_simpleCurveClass_simpleImageCycle hu hJu, hA] at h

omit hκ in
/-- **A bad class has no conjugate pair of cycles.** If `A` is not good and is represented by a
cycle of closed pseudoholomorphic curves whose nonconstant curves of nonzero multiplicity have
regular immersed images, then `κ - A` is not represented by such a cycle. -/
theorem sum_ne_canonicalClass_sub_of_not_isGoodClass (hbad : ¬IsGoodClass J BJ A) :
    ∑ i, n i • cl (v i) ≠ J.canonicalClass G' hE - A := fun h ↦
  hbad (isGoodClass_of_sum_add_sum_eq_canonicalClass hu hJu hregu hv hJv hregv hA
    (by rw [h, add_sub_cancel]))

end ConjugatePair

/-! ### Cycles of regular immersed images in a good class -/

section GoodClass

variable {P : Type*} {y : P → X} {A : secondHomology X}

/-- The point and exceptional-sphere hypotheses of the good-curve structure theorem
(`TauCeti.isGoodCycle_of_linearCombination_eq`) for a cycle of regular immersed images in a good
class, for genera `g` of the images. -/
private theorem forall_card_le_and_forall_neg_one_le [Finite P] {l : Set X →₀ ℕ} {g δ : Set X → ℕ}
    (h : ∀ T ∈ regularImmersedImages J G' hE,
      IsRegularSimpleCurve BJ (J.canonicalClass G' hE) (simpleCurveClass J T) (g T) (δ T) ∧
        (δ T = 0 ↔ IsEmbeddedPseudoholomorphicImage J T) ∧
          ∃ C : SimplePseudoholomorphicCurve J, range C.toFun = T ∧
            RiemannSurface.genus C.carrier = g T)
    (hs : ↑l.support ⊆ regularImmersedImages J G' hE)
    (hind : ∀ C : SimplePseudoholomorphicCurve J, range C.toFun ∈ l.support →
      2 * ({p | y p ∈ range C.toFun}.ncard : ℤ) ≤
        2 * RiemannSurface.genus C.carrier - 2 - 2 * BJ (J.canonicalClass G' hE) C.homologyClass)
    (hA : IsGoodClass J BJ A) :
    (∀ T ∈ (l.support : Set (Set X)), 2 * ((toFinite {p | y p ∈ T}).toFinset.card : ℤ) ≤
        2 * (g T : ℤ) - 2 - 2 * BJ (J.canonicalClass G' hE) (simpleCurveClass J T)) ∧
      ∀ T ∈ (l.support : Set (Set X)), BJ (simpleCurveClass J T) (simpleCurveClass J T) < 0 →
        -1 ≤ BJ A (simpleCurveClass J T) := by
  refine ⟨fun T hT ↦ ?_, fun T hT hneg ↦ ?_⟩
  · obtain ⟨C, rfl, hg⟩ := (h T (hs hT)).2.2
    rw [← hg, simpleCurveClass_range, ← ncard_eq_toFinset_card]
    exact hind C hT
  · have hex := mem_exceptionalImages_of_mem_regularImmersedImages_of_apply_self_neg (hs hT) hneg
    rw [simpleCurveClass_eq_embeddedCurveClass
      (isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hex)]
    exact isGoodClass_iff.1 hA T hex

variable [Fintype P]

section Images

variable {l : Set X →₀ ℕ}

/-- **The structure theorem for cycles of images in a good class.** On a closed connected
four-manifold oriented by its almost complex structure, let `l` be a positive cycle of regular
immersed images in a good class `A`, and let `y p` be `d(A) / 2 = (A · A - κ · A) / 2` points, each
on one of the images, such that the points on each image cut its index down to a nonnegative
dimension. Then `l` is a good cycle with singularity numbers zero, indexed by its support, and its
images are embedded. -/
theorem isGoodCycle_and_forall_isEmbeddedPseudoholomorphicImage_of_isGoodClass
    (hs : ↑l.support ⊆ regularImmersedImages J G' hE)
    (hind : ∀ C : SimplePseudoholomorphicCurve J, range C.toFun ∈ l.support →
      2 * ({p | y p ∈ range C.toFun}.ncard : ℤ) ≤
        2 * RiemannSurface.genus C.carrier - 2 - 2 * BJ (J.canonicalClass G' hE) C.homologyClass)
    (hA : IsGoodClass J BJ A) (hl : Finsupp.linearCombination ℕ (simpleCurveClass J) l = A)
    (hcov : ∀ p, ∃ T ∈ l.support, y p ∈ T)
    (hdim : BJ A A - BJ (J.canonicalClass G' hE) A = 2 * Fintype.card P) :
    IsGoodCycle BJ (J.canonicalClass G' hE) A (fun T : l.support ↦ simpleCurveClass J T)
        (fun T ↦ l T) 0 (fun T ↦ (toFinite {p | y p ∈ (T : Set X)}).toFinset) ∧
      ∀ T ∈ l.support, IsEmbeddedPseudoholomorphicImage J T := by
  obtain ⟨g, δ, h⟩ := exists_forall_isRegularSimpleCurve J G' hE
  obtain ⟨hpts, hneg⟩ := forall_card_le_and_forall_neg_one_le h hs hind hA
  have hgood := isGoodCycle_of_linearCombination_eq (s := ↑l.support) (B := BJ) (g := g) (δ := δ)
    (fun _ hc _ hd ↦
      intersectionForm_simpleCurveClass_nonneg_of_mem_regularImmersedImages (hs hc) (hs hd))
    (fun T hT ↦ (h T (hs hT)).1) hpts hneg subset_rfl hl (by simpa using hcov) hdim
  have hδ : (fun T : l.support ↦ δ T) = 0 := funext hgood.singularity_eq_zero
  rw [hδ] at hgood
  exact ⟨hgood, fun T hT ↦ (h T (hs hT)).2.1.1 (congrFun hδ ⟨T, hT⟩)⟩

/-- **A cycle of images in a good class through the points is a point configuration.** Under the
hypotheses of
`TauCeti.isGoodCycle_and_forall_isEmbeddedPseudoholomorphicImage_of_isGoodClass`, the images of `l`
are embedded and pairwise disjoint, and `l` is one of the point configurations of embedded curves in
the class `A` over which Taubes's count (`TauCeti.SmoothAlmostComplexStructure.taubesCount`)
runs. -/
theorem mem_pointConfigurations_of_isGoodClass
    (hs : ↑l.support ⊆ regularImmersedImages J G' hE)
    (hind : ∀ C : SimplePseudoholomorphicCurve J, range C.toFun ∈ l.support →
      2 * ({p | y p ∈ range C.toFun}.ncard : ℤ) ≤
        2 * RiemannSurface.genus C.carrier - 2 - 2 * BJ (J.canonicalClass G' hE) C.homologyClass)
    (hA : IsGoodClass J BJ A) (hl : Finsupp.linearCombination ℕ (simpleCurveClass J) l = A)
    (hcov : ∀ p, ∃ T ∈ l.support, y p ∈ T)
    (hdim : BJ A A - BJ (J.canonicalClass G' hE) A = 2 * Fintype.card P) :
    l ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun T ↦ (toFinite {p | y p ∈ T}).toFinset) {T | IsEmbeddedPseudoholomorphicImage J T} A := by
  obtain ⟨g, δ, h⟩ := exists_forall_isRegularSimpleCurve J G' hE
  obtain ⟨hpts, hneg⟩ := forall_card_le_and_forall_neg_one_le h hs hind hA
  have hmem := mem_pointConfigurations_of_linearCombination_eq (s := ↑l.support) (B := BJ)
    (g := g) (δ := δ)
    (fun _ hc _ hd ↦
      intersectionForm_simpleCurveClass_nonneg_of_mem_regularImmersedImages (hs hc) (hs hd))
    (fun T hT ↦ (h T (hs hT)).1) hpts hneg subset_rfl hl (by simpa using hcov) hdim
    (HomologicalOrientation.isSymm_intersectionForm _ hE rfl) (r := Disjoint)
    fun _ hc _ hd hcd ↦
      (intersectionForm_simpleCurveClass_eq_zero_iff_of_mem_regularImmersedImages (hs hc) (hs hd)
        hcd).1
  have hδ (T : Set X) (hT : T ∈ l.support) := (h T (hs hT)).2.1
  refine (mem_pointConfigurations_congr (fun T hT ↦ ?_) fun T hT ↦ ?_).2 hmem
  · exact (simpleCurveClass_eq_embeddedCurveClass ((hδ T hT).1
      ((mem_compatibleConfigurations.1 (pointConfigurations_subset hmem)).1 hT).2)).symm
  · exact ⟨fun he ↦ ⟨hT, (hδ T hT).2 he⟩, fun hc ↦ (hδ T hT).1 hc.2⟩

/-- **Repeated components in a good class are square-zero tori.** Under the hypotheses of
`TauCeti.isGoodCycle_and_forall_isEmbeddedPseudoholomorphicImage_of_isGoodClass`, an image
occurring with multiplicity at least two is an embedded torus of square zero. -/
theorem mem_squareZeroTorusImages_of_one_lt_of_isGoodClass
    (hs : ↑l.support ⊆ regularImmersedImages J G' hE)
    (hind : ∀ C : SimplePseudoholomorphicCurve J, range C.toFun ∈ l.support →
      2 * ({p | y p ∈ range C.toFun}.ncard : ℤ) ≤
        2 * RiemannSurface.genus C.carrier - 2 - 2 * BJ (J.canonicalClass G' hE) C.homologyClass)
    (hA : IsGoodClass J BJ A) (hl : Finsupp.linearCombination ℕ (simpleCurveClass J) l = A)
    (hcov : ∀ p, ∃ T ∈ l.support, y p ∈ T)
    (hdim : BJ A A - BJ (J.canonicalClass G' hE) A = 2 * Fintype.card P)
    (hT : 1 < l T) : T ∈ squareZeroTorusImages J BJ := by
  obtain ⟨hgood, hemb⟩ :=
    isGoodCycle_and_forall_isEmbeddedPseudoholomorphicImage_of_isGoodClass hs hind hA hl hcov hdim
  have hTl : T ∈ l.support := Finsupp.mem_support_iff.2 (by omega)
  have hcl := simpleCurveClass_eq_embeddedCurveClass (hemb T hTl)
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 (hemb T hTl)
  exact hgood.range_mem_squareZeroTorusImages_of_one_lt_mult G' hE C (i := ⟨_, hTl⟩)
    (by rw [hcl, embeddedCurveClass_range]) hT

end Images

/-- **A cycle of closed curves in a good class through the points is a point configuration.** On a
closed connected four-manifold oriented by its almost complex structure, let `u i` be a finite
family of closed pseudoholomorphic curves with multiplicities `m i`, representing a good class `A`.
The curves may be constant or multiply covered, and several of them may have the same image, but the
images of the nonconstant ones of nonzero multiplicity are regular immersed images. Let `y p` be
`d(A) / 2` points, each on one of these images, such that the points on each image cut its
index down to a nonnegative dimension. Then the cycle of images of the family is one of the point
configurations of embedded curves in the class `A` over which Taubes's count
(`TauCeti.SmoothAlmostComplexStructure.taubesCount`) runs. -/
theorem simpleImageCycle_mem_pointConfigurations_of_isGoodClass {ι : Type*} [Fintype ι]
    {S : ι → Type} [∀ i, TopologicalSpace (S i)] [∀ i, T2Space (S i)] [∀ i, ChartedSpace ℂ (S i)]
    [∀ i, IsManifold 𝓘(ℂ) ∞ (S i)] [∀ i, CompactSpace (S i)] [∀ i, PreconnectedSpace (S i)]
    {u : ∀ i, C(S i, X)} {m : ι → ℕ} (hu : ∀ i, ContMDiff 𝓘(ℝ, ℂ) I 1 (u i))
    (hJu : ∀ i, IsPseudoholomorphic (ofComplexManifold ℂ (S i)) J (u i))
    (hreg : ↑(simpleImageCycle J u m).support ⊆ regularImmersedImages J G' hE)
    (hind : ∀ C : SimplePseudoholomorphicCurve J, range C.toFun ∈ (simpleImageCycle J u m).support →
      2 * ({p | y p ∈ range C.toFun}.ncard : ℤ) ≤
        2 * RiemannSurface.genus C.carrier - 2 - 2 * BJ (J.canonicalClass G' hE) C.homologyClass)
    (hA : IsGoodClass J BJ A) (hsum : ∑ i, m i • cl (u i) = A)
    (hcov : ∀ p, ∃ i, m i ≠ 0 ∧ (∃ x x', u i x ≠ u i x') ∧ y p ∈ range (u i))
    (hdim : BJ A A - BJ (J.canonicalClass G' hE) A = 2 * Fintype.card P) :
    simpleImageCycle J u m ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun T ↦ (toFinite {p | y p ∈ T}).toFinset) {T | IsEmbeddedPseudoholomorphicImage J T} A :=
  mem_pointConfigurations_of_isGoodClass hreg hind hA
    ((linearCombination_simpleCurveClass_simpleImageCycle hu hJu).trans hsum)
    (fun p ↦ let ⟨i, hm, hne, hp⟩ := hcov p
      ⟨_, (mem_support_simpleImageCycle hu hJu).2 ⟨i, hm, hne, rfl⟩, hp⟩) hdim

end GoodClass

end TauCeti
