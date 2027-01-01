/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CanonicalClass
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Adjunction
public import TauCeti.Geometry.Symplectic.Manifold.ExceptionalImage
import TauCeti.Analysis.Complex.RiemannSurface.Genus
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Intersection
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Embedded pseudoholomorphic curves and the canonical class

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, with its
intersection form and its canonical class `κ`, the Poincaré dual of `-c₁(TX, J)`
(`TauCeti.SmoothAlmostComplexStructure.canonicalClass`). The numerical theory of Taubes's count of
embedded curves takes adjunction and the positivity of intersections as hypotheses on a bilinear
form and a class. This file proves adjunction for the intersection form and the class `κ` and,
with the positivity of intersections for images
(`TauCeti.SmoothAlmostComplexStructure.intersectionForm_embeddedCurveClass_nonneg`), restates the
results that used them.

* **One curve.** An embedded `J`-holomorphic curve of genus `g` in the class `A` satisfies
  `2 g - 2 = A · A + κ · A`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_genus_sub_two_eq_add_canonicalClass`), so its
  index `2 g - 2 - 2 κ · A` is `d(A) = A · A - κ · A`. In terms of the normal Chern number,
  `d(A) = χ(Σ) + 2 ⟨c₁(N_C), [Σ]⟩`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.eulerChar_add_two_mul_normalChernNumber_eq_sub`). If
  `d(A) ≥ 0`, as holds for the curves of a regular `J`, it is a regular simple curve without
  singularities in the sense of `TauCeti.IsRegularSimpleCurve`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.isRegularSimpleCurve_homologyClass`). If moreover
  `A · A < 0`, it is an embedded sphere of square `-1`: its image is exceptional
  (`TauCeti.EmbeddedPseudoholomorphicCurve.range_mem_exceptionalImages_of_apply_self_neg`). So an
  embedded component of negative square of a good cycle is an exceptional sphere, and it has
  multiplicity one
  (`TauCeti.IsGoodCycle.range_mem_exceptionalImages_and_mult_eq_one_of_apply_self_neg`).
* **Exceptional images.** Every exceptional image has `κ · [S] = -1`
  (`TauCeti.SmoothAlmostComplexStructure.`
  `intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages`), so `κ` is a good class
  (`TauCeti.SmoothAlmostComplexStructure.isGoodClass_canonicalClass`), and if `κ` is the class of
  a canonical cycle of images, every exceptional image is one of its components and there are
  finitely many of them
  (`TauCeti.SmoothAlmostComplexStructure.exists_eq_of_isCanonicalCycle_of_mem_exceptionalImages`,
  `TauCeti.SmoothAlmostComplexStructure.finite_exceptionalImages_of_isCanonicalCycle`).
* **Good classes.** If the points on each candidate curve cut its index down to a nonnegative
  dimension, `2 |pts c| ≤ d(c)`, the components of a point configuration in a good class `A`
  through `d(A) / 2` points form a good cycle
  (`TauCeti.SmoothAlmostComplexStructure.`
  `isGoodCycle_of_mem_pointConfigurations_of_isGoodClass`).

The nonnegativity of the indices is the transversality input of the count, which holds for a
generic `J`; it is the only hypothesis on the candidate curves left in the last statement.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections and the adjunction
  formula).
-/

public section

open Set Module
open scoped Manifold ContDiff

namespace TauCeti

namespace EmbeddedPseudoholomorphicCurve

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (C : EmbeddedPseudoholomorphicCurve J)
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')] (hE : finrank ℝ E = 4)

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- **The adjunction formula with the canonical class.** An embedded pseudoholomorphic curve of
genus `g` in the class `A` of a closed four-manifold oriented by its almost complex structure
satisfies `2 g - 2 = A · A + κ · A`. -/
theorem two_mul_genus_sub_two_eq_add_canonicalClass :
    2 * (RiemannSurface.genus C.carrier : ℤ) - 2 =
      BJ C.homologyClass C.homologyClass + BJ (J.canonicalClass G' hE) C.homologyClass := by
  rw [J.intersectionForm_canonicalClass_left G' hE, C.two_mul_genus_sub_two_eq G' hE,
    sub_eq_add_neg]

/-- **The adjunction formula with the normal Chern number.** For an embedded pseudoholomorphic
curve `C` in a closed four-manifold oriented by its almost complex structure,
`χ(Σ) + 2 ⟨c₁(N_C), [Σ]⟩ = [C] · [C] - κ · [C]`, for the canonical class `κ`. -/
theorem eulerChar_add_two_mul_normalChernNumber_eq_sub :
    eulerChar C.carrier + 2 * C.normalChernNumber hE =
      BJ C.homologyClass C.homologyClass - BJ (J.canonicalClass G' hE) C.homologyClass := by
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  have hadj := C.two_mul_genus_sub_two_eq_add_canonicalClass G' hE
  have hχ := RiemannSurface.eulerChar_eq_two_sub_two_mul_genus C.carrier
  have hself := C.intersectionForm_homologyClass_self_eq_normalChernNumber hE
  linarith

/-- **Embedded curves of nonnegative index are regular simple curves.** If an embedded
pseudoholomorphic curve in the class `A` has nonnegative index `d(A) = A · A - κ · A`, then `A`,
its genus and the singularity number `0` satisfy the numerical conditions of
`TauCeti.IsRegularSimpleCurve`. -/
theorem isRegularSimpleCurve_homologyClass
    (hind : 0 ≤ BJ C.homologyClass C.homologyClass - BJ (J.canonicalClass G' hE) C.homologyClass) :
    IsRegularSimpleCurve BJ (J.canonicalClass G' hE) C.homologyClass
      (RiemannSurface.genus C.carrier) 0 := by
  have h := C.two_mul_genus_sub_two_eq_add_canonicalClass G' hE
  exact ⟨by rw [h]; simp, by linarith⟩

/-- **Embedded curves of negative square and nonnegative index are exceptional spheres.** If an
embedded pseudoholomorphic curve in the class `A` has `d(A) = A · A - κ · A ≥ 0` and `A · A < 0`,
then it has genus zero and `A · A = -1`, so its image is exceptional. -/
theorem range_mem_exceptionalImages_of_apply_self_neg
    (hind : 0 ≤ BJ C.homologyClass C.homologyClass - BJ (J.canonicalClass G' hE) C.homologyClass)
    (hneg : BJ C.homologyClass C.homologyClass < 0) :
    range C.toFun ∈ exceptionalImages J BJ := by
  have hreg := C.isRegularSimpleCurve_homologyClass G' hE hind
  have : IsManifold 𝓘(ℂ) 1 C.carrier := .of_le (n := ∞) (by simp)
  obtain ⟨φ⟩ := RiemannSurface.genus_eq_zero_iff_nonempty_diffeomorph_onePoint.1
    (hreg.genus_eq_zero_of_apply_self_neg hneg)
  exact C.range_mem_exceptionalImages_iff.2
    ⟨⟨φ.toHomeomorph.trans (onePointEquivSphereOfFinrankEq (by simp))⟩,
      hreg.apply_self_eq_neg_one_of_apply_self_neg hneg⟩

end EmbeddedPseudoholomorphicCurve

namespace IsGoodCycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')] (hE : finrank ℝ E = 4)
  {ι P : Type*} [Fintype ι] [Fintype P] {A : secondHomology X} {c : ι → secondHomology X}
  {m δ : ι → ℕ} {pts : ι → Finset P}

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- **Components of negative square are exceptional spheres of multiplicity one.** If the class
`c i` of a component of a good cycle is the class of an embedded pseudoholomorphic curve `C`, and
`c i · c i < 0`, then the image of `C` is an exceptional image and `m i = 1`. -/
theorem range_mem_exceptionalImages_and_mult_eq_one_of_apply_self_neg
    (h : IsGoodCycle BJ (J.canonicalClass G' hE) A c m δ pts) {i : ι}
    (C : EmbeddedPseudoholomorphicCurve J) (hC : C.homologyClass = c i)
    (hneg : BJ (c i) (c i) < 0) : range C.toFun ∈ exceptionalImages J BJ ∧ m i = 1 := by
  have hd : 0 ≤ BJ (c i) (c i) - BJ (J.canonicalClass G' hE) (c i) := by
    rw [h.apply_self_sub_apply_canonical_eq i]
    positivity
  exact ⟨C.range_mem_exceptionalImages_of_apply_self_neg G' hE (hC ▸ hd) (hC ▸ hneg),
    h.mult_eq_one_of_apply_self_neg (HomologicalOrientation.isSymm_intersectionForm _ hE rfl) hneg⟩

end IsGoodCycle

namespace SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] (J : SmoothAlmostComplexStructure I X)
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')] (hE : finrank ℝ E = 4)

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

section ExceptionalImages

variable {S : Set X}

/-- **Exceptional images pair to `-1` with the canonical class**, by the adjunction formula for an
embedded sphere of square `-1`. -/
theorem intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages
    (hS : S ∈ exceptionalImages J BJ) :
    BJ (J.canonicalClass G' hE) (embeddedCurveClass J S) = -1 := by
  obtain ⟨⟨C, rfl, ⟨e⟩⟩, hsq⟩ := mem_exceptionalImages.1 hS
  have h := C.two_mul_genus_sub_two_eq_add_canonicalClass G' hE
  rw [e.toHomotopyEquiv.genus_eq_zero] at h
  rw [embeddedCurveClass_range] at hsq ⊢
  omega

/-- **The canonical class is good** for the intersection form of a closed four-manifold oriented
by its almost complex structure. -/
theorem isGoodClass_canonicalClass : IsGoodClass J BJ (J.canonicalClass G' hE) :=
  isGoodClass_iff.2 fun _ hS ↦
    (J.intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages G' hE hS).ge

/-- An exceptional image satisfies the adjunction formula `[S] · [S] + κ · [S] = -2`. -/
private theorem apply_self_add_apply_canonicalClass (hS : S ∈ exceptionalImages J BJ) :
    BJ (embeddedCurveClass J S) (embeddedCurveClass J S) +
      BJ (J.canonicalClass G' hE) (embeddedCurveClass J S) = -2 := by
  rw [apply_self_eq_neg_one_of_mem_exceptionalImages hS,
    J.intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages G' hE hS]
  norm_num

variable {ι : Type*} [Fintype ι] {C : ι → Set X} {m : ι → ℕ}

/-- **Every exceptional image is a component of a canonical cycle.** If a cycle `∑ m i • [C i]` of
images is a canonical cycle for the canonical class of `J`, every exceptional image is one of the
`C i`. -/
theorem exists_eq_of_isCanonicalCycle_of_mem_exceptionalImages
    (h : IsCanonicalCycle BJ (J.canonicalClass G' hE) (embeddedCurveClass J ∘ C) m)
    (hS : S ∈ exceptionalImages J BJ) : ∃ i, C i = S :=
  h.exists_eq_of_mem_exceptionalImages
    (fun _ hi ↦ J.intersectionForm_embeddedCurveClass_nonneg hE hi) hS
    (J.apply_self_add_apply_canonicalClass G' hE hS)

/-- **Finiteness of the exceptional images.** If the canonical class of `J` has a canonical cycle
of images, there are finitely many exceptional images. -/
theorem finite_exceptionalImages_of_isCanonicalCycle
    (h : IsCanonicalCycle BJ (J.canonicalClass G' hE) (embeddedCurveClass J ∘ C) m) :
    (exceptionalImages J BJ).Finite :=
  h.finite_exceptionalImages (fun _ _ _ hi ↦ J.intersectionForm_embeddedCurveClass_nonneg hE hi)
    fun _ hS ↦ J.apply_self_add_apply_canonicalClass G' hE hS

/-- **Subcycles of a canonical cycle of images are good classes** for the canonical class of
`J`. -/
theorem isGoodClass_sum_of_isCanonicalCycle
    (h : IsCanonicalCycle BJ (J.canonicalClass G' hE) (embeddedCurveClass J ∘ C) m)
    {a : ι → ℕ} (ha : ∀ i, a i ≤ m i) :
    IsGoodClass J BJ (∑ i, a i • embeddedCurveClass J (C i)) :=
  h.isGoodClass_sum (HomologicalOrientation.isSymm_intersectionForm _ hE rfl)
    (fun _ _ _ hi ↦ J.intersectionForm_embeddedCurveClass_nonneg hE hi)
    (fun _ hS ↦ J.apply_self_add_apply_canonicalClass G' hE hS) ha

end ExceptionalImages

section Counts

variable {s : Set (Set X)} {A : secondHomology X}

/-- **Point configurations in a good class are good cycles.** On a closed four-manifold oriented
by its almost complex structure, let `s` be a set of embedded pseudoholomorphic images such that
the points on each `c ∈ s` cut its index `d(c) = c · c - κ · c` down to a nonnegative dimension,
`2 |pts c| ≤ d(c)`. If `A` is good and there are `d(A) / 2` points, the components of a
configuration of pairwise disjoint images of `s` in class `A` through the points form a good
cycle. -/
theorem isGoodCycle_of_mem_pointConfigurations_of_isGoodClass {P : Type*} [Fintype P]
    {pts : Set X → Finset P} {l : Set X →₀ ℕ}
    (hs : ∀ c ∈ s, IsEmbeddedPseudoholomorphicImage J c)
    (hind : ∀ c ∈ s, 2 * ((pts c).card : ℤ) ≤
      BJ (embeddedCurveClass J c) (embeddedCurveClass J c) -
        BJ (J.canonicalClass G' hE) (embeddedCurveClass J c))
    (hA : IsGoodClass J BJ A)
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J) pts s A)
    (hdim : BJ A A - BJ (J.canonicalClass G' hE) A = 2 * Fintype.card P) :
    IsGoodCycle BJ (J.canonicalClass G' hE) A (fun c : l.support ↦ embeddedCurveClass J c)
      (fun c ↦ l c) 0 (fun c ↦ pts c) := by
  refine HomologicalOrientation.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass _ hE rfl
    hind (fun c hc hneg ↦ ?_) hA hl hdim
  have hc₀ := (by positivity : (0 : ℤ) ≤ 2 * ((pts c).card : ℤ)).trans (hind c hc)
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 (hs c hc)
  rw [embeddedCurveClass_range] at hneg hc₀
  exact C.range_mem_exceptionalImages_of_apply_self_neg G' hE hc₀ hneg

end Counts

end SmoothAlmostComplexStructure

end TauCeti
