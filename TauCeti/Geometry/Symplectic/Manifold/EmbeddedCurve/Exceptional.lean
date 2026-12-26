/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Genus
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Adjunction

/-!
# Exceptional spheres satisfying adjunction meet curves positively; bad classes have count zero

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by a homological
orientation, with its intersection form. An exceptional image `S` (`TauCeti.exceptionalImages`) is
the image of an embedded `J`-holomorphic sphere with `[S] · [S] = -1`. The adjunction formula for
such a sphere is `κ · [S] = -1` for the canonical class `κ = -c₁(TX, J)`, that is
`⟨c₁(TX, J), [S]⟩ = 1`. This file shows that this condition makes the positivity of intersections
of `S` with the other embedded curves come with the sign `+`, and deduces that Taubes's count of
embedded curves vanishes in every class which is not good, with no positivity hypothesis left.

* **Exceptional images satisfying the adjunction formula meet the other curves nonnegatively.**
  An embedded sphere `C` with `[C] · [C] = -1` and `⟨c₁(TX, J), [C]⟩ = 1` satisfies the
  adjunction formula `⟨c₁(TX, J), [C]⟩ = 2 - 2g + [C] · [C]` with `g = 0`, so it meets every
  embedded curve `D` with another image in at most `[C] · [D]` points
  (`TauCeti.EmbeddedPseudoholomorphicCurve.`
  `ncard_range_inter_range_le_intersectionForm_homologyClass_of_adjunction`). For images,
  `0 ≤ [T] · [S]` for every exceptional image `S` with `⟨c₁(TX, J), [S]⟩ = 1` and every subset
  `T ≠ S` (`TauCeti.HomologicalOrientation.`
  `intersectionForm_embeddedCurveClass_nonneg_of_mem_exceptionalImages`).
* **The count vanishes in a bad class.** If every exceptional image `S` has
  `⟨c₁(TX, J), [S]⟩ = 1` and is counted with multiplicity one only, the weighted count of
  configurations of embedded curves in a class `A` which is not good vanishes, with or without
  point constraints (`TauCeti.HomologicalOrientation.configurationCount_eq_zero_of_not_isGoodClass`,
  `TauCeti.HomologicalOrientation.pointConfigurationCount_eq_zero_of_not_isGoodClass`). These are
  `TauCeti.configurationCount_eq_zero_of_not_isGoodClass` and
  `TauCeti.pointConfigurationCount_eq_zero_of_not_isGoodClass` with their positivity hypothesis
  discharged.

* **For the complex orientation, bad classes have count zero.** If `X` is oriented by `J`, every
  embedded image meets the others nonnegatively, so it suffices that exceptional images are counted
  with multiplicity one only
  (`TauCeti.SmoothAlmostComplexStructure.configurationCount_eq_zero_of_not_isGoodClass`,
  `TauCeti.SmoothAlmostComplexStructure.pointConfigurationCount_eq_zero_of_not_isGoodClass`).

The results for a homological orientation take `⟨c₁(TX, J), [S]⟩ = 1` as a hypothesis on the
exceptional images. For the complex orientation of `X` it holds by the adjunction formula for `S`
(`TauCeti.singularKronecker_firstChernClass_eq_one_of_mem_exceptionalImages`, and
`TauCeti.SmoothAlmostComplexStructure.`
`intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages` in terms of the canonical
class); for an arbitrary orientation the adjunction identity only gives
`2 g - 2 = ±([S] · [S]) + κ · [S]`
(`TauCeti.EmbeddedPseudoholomorphicCurve.two_mul_genus_sub_two_eq_or_eq`), so for a sphere of
square `-1` the hypothesis says that the sign is `+`. The hypothesis cannot be dropped: for the
orientation of `CP²` opposite to the complex one, a line `L` has square `-1`, so it is an
exceptional image, while `⟨c₁(TX, J), [L]⟩ = 3`; the lines are then exactly the exceptional images
(`TauCeti.ComplexProjectiveSpace.`
`exceptionalImages_eq_of_intersectionForm_lineHomologyClass_self_eq_neg_one`). The class `2H` of
the conics then has `2H · [L] = -2`, so it is not good
(`TauCeti.ComplexProjectiveSpace.`
`isGoodClass_iff_of_intersectionForm_lineHomologyClass_self_eq_neg_one`),
but a smooth conic is an embedded curve in that class and meets every line.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.6 (positivity of intersections and the
  adjunction formula).
-/

public section

open Set Module
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')]
  (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4)

variable {hE} in
/-- **The adjunction formula for exceptional images.** On a closed almost complex four-manifold,
oriented by its almost complex structure, every exceptional image `S` has `⟨c₁(TX, J), [S]⟩ = 1`,
that is `κ · [S] = -1` for the canonical class `κ = -c₁(TX, J)`. This is the hypothesis on the
exceptional images in
`TauCeti.HomologicalOrientation.configurationCount_eq_zero_of_not_isGoodClass` and the results
around it, which hold for every orientation. -/
theorem singularKronecker_firstChernClass_eq_one_of_mem_exceptionalImages {S : Set X}
    (hS : S ∈ exceptionalImages J
      (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl)) :
    (((TopCat.of X).singularKronecker ℤ 2
      (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
        (embeddedCurveClass J S)).down = 1 := by
  obtain ⟨⟨C, rfl, ⟨e⟩⟩, hsq⟩ := mem_exceptionalImages.1 hS
  have h := C.two_mul_genus_sub_two_eq G' hE
  rw [embeddedCurveClass_range] at hsq ⊢
  rw [hsq, e.toHomotopyEquiv.genus_eq_zero] at h
  push_cast at h
  linarith

namespace HomologicalOrientation

/-- **Classes meet an exceptional image satisfying the adjunction formula nonnegatively.** On a
closed oriented four-manifold with an almost complex structure, let `S` be an exceptional image
with `⟨c₁(TX, J), [S]⟩ = 1`, that is `κ · [S] = -1`. Then `0 ≤ [T] · [S]` for every subset
`T ≠ S`: an embedded pseudoholomorphic image `T` meets `S` in at most `[S] · [T]` points, and
any other subset has class `0`. -/
theorem intersectionForm_embeddedCurveClass_nonneg_of_mem_exceptionalImages {S T : Set X}
    (hS : S ∈ exceptionalImages J (o.intersectionForm hE rfl))
    (hc₁ : (((TopCat.of X).singularKronecker ℤ 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
          (embeddedCurveClass J S)).down = 1)
    (hTS : T ≠ S) :
    0 ≤ o.intersectionForm hE rfl (embeddedCurveClass J T) (embeddedCurveClass J S) := by
  by_cases hT : IsEmbeddedPseudoholomorphicImage J T
  · obtain ⟨⟨C, rfl, hC⟩, hsq⟩ := mem_exceptionalImages.1 hS
    obtain ⟨D, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hT
    rw [embeddedCurveClass_range] at hsq hc₁ ⊢
    rw [embeddedCurveClass_range]
    obtain ⟨e⟩ := hC
    -- The intersection form is symmetric for the `ℤ`-module structure `AddCommGroup.toIntModule`.
    let := AddCommGroup.toIntModule (secondHomology X)
    exact ((Nat.cast_nonneg _).trans
      (C.ncard_range_inter_range_le_intersectionForm_homologyClass_of_adjunction G' o hE
        (by rw [hc₁, hsq, e.toHomotopyEquiv.genus_eq_zero]; rfl)
        (by rw [hsq]; decide) D hTS.symm)).trans_eq ((o.isSymm_intersectionForm hE rfl).eq _ _)
  · rw [embeddedCurveClass_of_not hT]
    exact (o.intersectionForm_eq_zero_of_isOfFinAddOrder_left hE rfl IsOfFinAddOrder.zero).ge

variable {R : Type*} [CommSemiring R] {r : Set X → Set X → Prop} {w : Set X → ℕ → R}
  {s : Set (Set X)} {A : secondHomology X}

/-- **The count vanishes in a bad class.** On a closed oriented four-manifold with an almost
complex structure, suppose that every exceptional image `S` satisfies the adjunction formula
`⟨c₁(TX, J), [S]⟩ = 1`, that is `κ · [S] = -1`, and is counted with multiplicity one only,
`w S k = 0` for `k ≥ 2`. If `A` is not good, the weighted count of configurations in class `A`
vanishes. -/
theorem configurationCount_eq_zero_of_not_isGoodClass
    (hc₁ : ∀ S ∈ exceptionalImages J (o.intersectionForm hE rfl),
      (((TopCat.of X).singularKronecker ℤ 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
          (embeddedCurveClass J S)).down = 1)
    (hw : ∀ S ∈ exceptionalImages J (o.intersectionForm hE rfl), ∀ k, 2 ≤ k → w S k = 0)
    (hA : ¬IsGoodClass J (o.intersectionForm hE rfl) A) :
    configurationCount r (embeddedCurveClass J) w s A = 0 :=
  _root_.TauCeti.configurationCount_eq_zero_of_not_isGoodClass
    (fun S hS _ _ hcS ↦
      o.intersectionForm_embeddedCurveClass_nonneg_of_mem_exceptionalImages G' hE hS (hc₁ S hS)
        hcS)
    hw hA

/-- **The count through points vanishes in a bad class**, under the hypotheses of
`TauCeti.HomologicalOrientation.configurationCount_eq_zero_of_not_isGoodClass`. -/
theorem pointConfigurationCount_eq_zero_of_not_isGoodClass {P : Type*} {pts : Set X → Finset P}
    (hc₁ : ∀ S ∈ exceptionalImages J (o.intersectionForm hE rfl),
      (((TopCat.of X).singularKronecker ℤ 2
        (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom
          (embeddedCurveClass J S)).down = 1)
    (hw : ∀ S ∈ exceptionalImages J (o.intersectionForm hE rfl), ∀ k, 2 ≤ k → w S k = 0)
    (hA : ¬IsGoodClass J (o.intersectionForm hE rfl) A) :
    pointConfigurationCount r (embeddedCurveClass J) pts w s A = 0 :=
  _root_.TauCeti.pointConfigurationCount_eq_zero_of_not_isGoodClass
    (fun S hS _ _ hcS ↦
      o.intersectionForm_embeddedCurveClass_nonneg_of_mem_exceptionalImages G' hE hS (hc₁ S hS)
        hcS)
    hw hA

end HomologicalOrientation

namespace SmoothAlmostComplexStructure

variable (J) {R : Type*} [CommSemiring R] {r : Set X → Set X → Prop} {w : Set X → ℕ → R}
  {s : Set (Set X)} {A : secondHomology X}

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

/-- **The count vanishes in a bad class.** On a closed four-manifold oriented by its almost
complex structure, suppose that exceptional images are counted with multiplicity one only,
`w S k = 0` for `k ≥ 2`. If `A` is not good, the weighted count of configurations in class `A`
vanishes. -/
theorem configurationCount_eq_zero_of_not_isGoodClass
    (hw : ∀ S ∈ exceptionalImages J BJ, ∀ k, 2 ≤ k → w S k = 0) (hA : ¬IsGoodClass J BJ A) :
    configurationCount r (embeddedCurveClass J) w s A = 0 :=
  TauCeti.configurationCount_eq_zero_of_not_isGoodClass
    (fun _ _ _ _ hc ↦ J.intersectionForm_embeddedCurveClass_nonneg hE hc) hw hA

/-- **The count through points vanishes in a bad class**, under the hypothesis of
`TauCeti.SmoothAlmostComplexStructure.configurationCount_eq_zero_of_not_isGoodClass`. -/
theorem pointConfigurationCount_eq_zero_of_not_isGoodClass {P : Type*} {pts : Set X → Finset P}
    (hw : ∀ S ∈ exceptionalImages J BJ, ∀ k, 2 ≤ k → w S k = 0) (hA : ¬IsGoodClass J BJ A) :
    pointConfigurationCount r (embeddedCurveClass J) pts w s A = 0 :=
  TauCeti.pointConfigurationCount_eq_zero_of_not_isGoodClass
    (fun _ _ _ _ hc ↦ J.intersectionForm_embeddedCurveClass_nonneg hE hc) hw hA

end SmoothAlmostComplexStructure

end TauCeti
