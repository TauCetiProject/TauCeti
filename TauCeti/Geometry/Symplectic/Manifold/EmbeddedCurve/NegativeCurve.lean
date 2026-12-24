/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.ExceptionalImage
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Finiteness
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.SelfIntersection
public import TauCeti.Geometry.Symplectic.Manifold.Orientation
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount.Rigid
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Adjunction
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Positivity
import TauCeti.GroupTheory.Finiteness

/-!
# Embedded pseudoholomorphic curves of negative square are rigid

Let `X` be a closed four-manifold with an almost complex structure `J`. An embedded
pseudoholomorphic curve `C` whose normal bundle has negative first Chern number
(`TauCeti.EmbeddedPseudoholomorphicCurve.normalChernNumber`), that is, of negative square for the
orientation of `X` by `J`, cannot be moved in its homology class: another embedded curve `D` in the
class `[C]` would meet it in at most `[C] · [D] = [C] · [C] < 0` points. This file draws the
consequences for the embedded curves of `X`.

* **Uniqueness.** `C` is the only embedded curve in the classes `k • [C]` with `k ≠ 0`
  (`TauCeti.EmbeddedPseudoholomorphicCurve.range_eq_of_homologyClass_eq_nsmul`). The sign in the
  positivity of intersections is that of the normal Chern number, so no orientation of `X` has to be
  chosen: up to sign, the intersection number with `[C]` is an additive functional on `H₂(X; ℤ)`
  that is negative on `[C]` and nonnegative on the class of every other embedded curve
  (`TauCeti.EmbeddedPseudoholomorphicCurve.exists_addMonoidHom_homologyClass_neg`).
* **Countability.** The images of these curves (`TauCeti.negativeCurveImages`) are determined by
  their classes, so there are countably many of them (`TauCeti.countable_negativeCurveImages`). If a
  closed two-form tames `J`, finitely many lie below each area bound (`TauCeti.SmoothTwoForm.Tames.`
  `finite_sep_negativeCurveImages_abs_closedFormHomologyPeriod_le`).
* **The count in the multiples of `[C]`.** If a closed two-form tames `J`, the only configuration of
  embedded curves in the class `k • [C]` is `C` with multiplicity `k`, so the weighted count in this
  class is the weight of `C` with multiplicity `k` (`TauCeti.SmoothTwoForm.Tames.`
  `configurationCount_nsmul_eq_of_mem_negativeCurveImages`). For an exceptional sphere this is the
  computation of Taubes's count in its class.
* **Exceptional images.** For the orientation of `X` by `J`, these images are the embedded
  pseudoholomorphic images `S` with `[S] · [S] < 0`
  (`TauCeti.mem_negativeCurveImages_iff_intersectionForm_self_neg`), so all of the above applies to
  the exceptional images (`TauCeti.exceptionalImages`), the embedded spheres of square `-1`: they
  are determined by their classes, and there are countably many of them
  (`TauCeti.countable_exceptionalImages`). The adjunction formula gives `⟨c₁(TX, J), [S]⟩ = 1` for
  each of them
  (`TauCeti.singularKronecker_firstChernClass_eq_one_of_mem_exceptionalImages`).

## Main definitions

* `TauCeti.negativeCurveImages`: the images of the embedded pseudoholomorphic curves of negative
  normal Chern number.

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
  {hE : finrank ℝ E = 4}

namespace EmbeddedPseudoholomorphicCurve

variable {C D : EmbeddedPseudoholomorphicCurve J}

/-- **The normal Chern number of an embedded curve depends only on its image.** -/
theorem normalChernNumber_eq_of_range_eq (h : range C.toFun = range D.toFun) :
    C.normalChernNumber hE = D.normalChernNumber hE := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (ℂ × ℂ)) := ⟨by simp [hE]⟩
  -- By the adjunction identity it is determined by the class and the genus.
  have hC := C.singularKronecker_firstChernClass_homologyClass_eq (ℂ × ℂ) hE
  have hD := D.singularKronecker_firstChernClass_homologyClass_eq (ℂ × ℂ) hE
  rw [homologyClass_eq_of_range_eq C D h,
    (reparam C D h).toHomeomorph.toHomotopyEquiv.genus_eq] at hC
  linarith

/-- **An embedded curve of negative square is separated from the other embedded curves.** Let `C`
be an embedded pseudoholomorphic curve with negative normal Chern number in a closed almost complex
four-manifold. Some additive functional on `H₂(X; ℤ)`, the intersection number with `[C]` up to
sign, is negative on `[C]` and nonnegative on the class of every embedded pseudoholomorphic curve
with another image. -/
theorem exists_addMonoidHom_homologyClass_neg (hC : C.normalChernNumber hE < 0) :
    ∃ f : secondHomology X →+ ℤ, f C.homologyClass < 0 ∧
      ∀ D : EmbeddedPseudoholomorphicCurve J, range D.toFun ≠ range C.toFun →
        0 ≤ f D.homologyClass := by
  let o : HomologicalOrientation X E 4 := (J.orientation hE).toHomologicalOrientation hE
  obtain ⟨ε, hε, hD, hself⟩ :=
    C.exists_forall_ncard_range_inter_range_le_mul_and_intersectionForm_homologyClass_self_eq_mul o
      hE
  let := AddCommGroup.toIntModule (secondHomology X)
  refine ⟨(ε • o.intersectionForm hE rfl C.homologyClass).toAddMonoidHom, ?_, fun D h ↦ ?_⟩
  · simp only [LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, smul_eq_mul, hself]
    rcases hε with rfl | rfl <;> simpa using hC
  · exact (Nat.cast_nonneg _).trans (hD D h.symm)

/-- **An embedded curve of negative square is the only embedded curve in the positive multiples of
its class.** If an embedded pseudoholomorphic curve `C` in a closed almost complex four-manifold
has negative normal Chern number, then every embedded pseudoholomorphic curve in a class `k • [C]`
with `k ≠ 0` has the image of `C`. -/
theorem range_eq_of_homologyClass_eq_nsmul (hC : C.normalChernNumber hE < 0) {k : ℕ} (hk : k ≠ 0)
    (h : D.homologyClass = k • C.homologyClass) : range D.toFun = range C.toFun := by
  obtain ⟨f, hfC, hf⟩ := exists_addMonoidHom_homologyClass_neg hC
  by_contra hne
  have := hf D hne
  rw [h, map_nsmul] at this
  exact this.not_gt (nsmul_neg hfC hk)

/-- **An embedded curve of negative square is the only embedded curve in its class.** -/
theorem range_eq_of_homologyClass_eq (hC : C.normalChernNumber hE < 0)
    (h : D.homologyClass = C.homologyClass) : range D.toFun = range C.toFun :=
  range_eq_of_homologyClass_eq_nsmul hC one_ne_zero (by rw [h, one_nsmul])

end EmbeddedPseudoholomorphicCurve

/-! ### The images of negative square -/

variable (X) in
omit [FiniteDimensional ℝ E] in
include I in
/-- The second integral homology of a closed manifold is countable. -/
private theorem countable_secondHomology_of_isManifold : Countable (secondHomology X) := by
  have := addGroup_fg_singularHomology_of_isManifold I (X := X) 2
  have hc := IsAddFG.countable (((AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))
  exact @Function.Injective.countable _ _ hc _
    (uliftIntHomologyIso (TopCat.of X) 2).toLinearEquiv.injective

section NegativeCurveImages

variable (J hE) in
/-- The **images of negative square** of an almost complex four-manifold: the images of the
embedded pseudoholomorphic curves whose normal bundle has negative first Chern number. This number
is the self-intersection of the curve for the orientation of the manifold by `J`
(`TauCeti.mem_negativeCurveImages_iff_intersectionForm_self_neg`); defined through it, the set does
not refer to an orientation. -/
def negativeCurveImages : Set (Set X) :=
  {S | ∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S ∧ C.normalChernNumber hE < 0}

variable {S T : Set X}

omit [CompactSpace X] in
theorem mem_negativeCurveImages :
    S ∈ negativeCurveImages J hE ↔ ∃ C : EmbeddedPseudoholomorphicCurve J, range C.toFun = S ∧
      C.normalChernNumber hE < 0 :=
  Iff.rfl

/-- The image of a curve has negative square exactly when the normal Chern number of the curve is
negative. -/
@[simp]
theorem EmbeddedPseudoholomorphicCurve.range_mem_negativeCurveImages_iff
    {C : EmbeddedPseudoholomorphicCurve J} :
    range C.toFun ∈ negativeCurveImages J hE ↔ C.normalChernNumber hE < 0 :=
  ⟨fun ⟨_, h, hD⟩ ↦ (normalChernNumber_eq_of_range_eq h).symm.trans_lt hD, fun h ↦ ⟨C, rfl, h⟩⟩

omit [CompactSpace X] in
/-- An image of negative square is an embedded pseudoholomorphic image. -/
theorem isEmbeddedPseudoholomorphicImage_of_mem_negativeCurveImages
    (hS : S ∈ negativeCurveImages J hE) : IsEmbeddedPseudoholomorphicImage J S :=
  let ⟨C, hC, _⟩ := hS
  isEmbeddedPseudoholomorphicImage_iff.2 ⟨C, hC⟩

/-- **An image of negative square is separated from the other embedded images** by an additive
functional on `H₂(X; ℤ)`, negative on its class and nonnegative on those of the others: the form for
images of
`TauCeti.EmbeddedPseudoholomorphicCurve.exists_addMonoidHom_homologyClass_neg`. -/
theorem exists_addMonoidHom_embeddedCurveClass_neg (hS : S ∈ negativeCurveImages J hE) :
    ∃ f : secondHomology X →+ ℤ, f (embeddedCurveClass J S) < 0 ∧
      ∀ T, IsEmbeddedPseudoholomorphicImage J T → T ≠ S → 0 ≤ f (embeddedCurveClass J T) := by
  obtain ⟨C, rfl, hC⟩ := hS
  obtain ⟨f, hfC, hf⟩ := EmbeddedPseudoholomorphicCurve.exists_addMonoidHom_homologyClass_neg hC
  refine ⟨f, by rwa [embeddedCurveClass_range], fun T hT hTC ↦ ?_⟩
  obtain ⟨D, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hT
  rw [embeddedCurveClass_range]
  exact hf D hTC

/-- **An image of negative square is the only embedded image in its class.** -/
theorem eq_of_embeddedCurveClass_eq_of_mem_negativeCurveImages
    (hS : S ∈ negativeCurveImages J hE) (hT : IsEmbeddedPseudoholomorphicImage J T)
    (h : embeddedCurveClass J T = embeddedCurveClass J S) : T = S := by
  obtain ⟨C, rfl, hC⟩ := hS
  obtain ⟨D, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hT
  rw [embeddedCurveClass_range, embeddedCurveClass_range] at h
  exact EmbeddedPseudoholomorphicCurve.range_eq_of_homologyClass_eq hC h

variable (J hE) in
/-- The images of negative square are determined by their homology classes. -/
theorem injOn_embeddedCurveClass_negativeCurveImages :
    InjOn (embeddedCurveClass J) (negativeCurveImages J hE) := fun _ hS _ hT h ↦
  eq_of_embeddedCurveClass_eq_of_mem_negativeCurveImages hT
    (isEmbeddedPseudoholomorphicImage_of_mem_negativeCurveImages hS) h

variable (J hE) in
/-- **A closed almost complex four-manifold has only countably many embedded curves of negative
square**, since they are determined by their classes and `H₂(X; ℤ)` is finitely generated. -/
theorem countable_negativeCurveImages : (negativeCurveImages J hE).Countable := by
  have := countable_secondHomology_of_isManifold (I := I) X
  exact countable_of_injective_of_countable_image
    (injOn_embeddedCurveClass_negativeCurveImages J hE) (to_countable _)

end NegativeCurveImages

/-! ### Tamed almost complex structures -/

namespace SmoothTwoForm.Tames

variable {σ : closedForms I X 2} {S : Set X}

variable (hE) in
/-- **Finitely many curves of negative square below an area bound.** On a closed almost complex
four-manifold, let the closed two-form `σ` tame `J`. Only finitely many images `S` of negative
square have area `|⟨[σ], [S]⟩| ≤ R`. -/
theorem finite_sep_negativeCurveImages_abs_closedFormHomologyPeriod_le
    (hσ : SmoothTwoForm.Tames σ.val J) (R : ℝ) :
    {S ∈ negativeCurveImages J hE | |closedFormHomologyPeriod σ
      ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| ≤ R}.Finite :=
  finite_sep_abs_closedFormHomologyPeriod_embeddedCurveClass_le hσ
    (fun _ ↦ isEmbeddedPseudoholomorphicImage_of_mem_negativeCurveImages)
    (fun _ ↦ Set.Subsingleton.finite fun _ hS _ hT ↦
      injOn_embeddedCurveClass_negativeCurveImages J hE hS.1 hT.1 (hS.2.trans hT.2.symm)) R

variable {r : Set X → Set X → Prop} {s : Set (Set X)}

/-- **Configurations in the multiples of the class of a curve of negative square.** On a closed
almost complex four-manifold, let the closed two-form `σ` tame `J`. Among embedded
pseudoholomorphic candidates containing an image `S` of negative square, the only configuration in
the class `k • [S]` is `S` with multiplicity `k`. -/
theorem compatibleConfigurations_nsmul_eq_singleton_of_mem_negativeCurveImages
    (hσ : SmoothTwoForm.Tames σ.val J) (hS : S ∈ negativeCurveImages J hE)
    (hs : ∀ T ∈ s, IsEmbeddedPseudoholomorphicImage J T) (hSs : S ∈ s) (k : ℕ) :
    compatibleConfigurations r (embeddedCurveClass J) s (k • embeddedCurveClass J S) =
      {Finsupp.single S k} := by
  obtain ⟨area, harea⟩ := exists_addMonoidHom_eq_abs hσ
  obtain ⟨f, hfS, hf⟩ := exists_addMonoidHom_embeddedCurveClass_neg hS
  exact compatibleConfigurations_nsmul_eq_singleton (fun T hT ↦ (harea T (hs T hT)).2) hSs hfS
    (fun T hT hTS ↦ hf T (hs T hT) hTS) k

/-- **The count in the multiples of the class of a curve of negative square.** On a closed almost
complex four-manifold, let the closed two-form `σ` tame `J`. Among embedded pseudoholomorphic
candidates containing an image `S` of negative square, the weighted count in the class `k • [S]`,
for `k ≠ 0`, is the weight of `S` with multiplicity `k`. -/
theorem configurationCount_nsmul_eq_of_mem_negativeCurveImages {R : Type*} [CommSemiring R]
    {w : Set X → ℕ → R} (hσ : SmoothTwoForm.Tames σ.val J) (hS : S ∈ negativeCurveImages J hE)
    (hs : ∀ T ∈ s, IsEmbeddedPseudoholomorphicImage J T) (hSs : S ∈ s) {k : ℕ} (hk : k ≠ 0) :
    configurationCount r (embeddedCurveClass J) w s (k • embeddedCurveClass J S) = w S k := by
  obtain ⟨area, harea⟩ := exists_addMonoidHom_eq_abs hσ
  obtain ⟨f, hfS, hf⟩ := exists_addMonoidHom_embeddedCurveClass_neg hS
  exact configurationCount_nsmul_eq (fun T hT ↦ (harea T (hs T hT)).2) hSs hfS
    (fun T hT hTS ↦ hf T (hs T hT) hTS) hk

end SmoothTwoForm.Tames

/-! ### Negative square for the orientation by the almost complex structure -/

section Orientation

variable {S : Set X}

/-- **The images of negative square** are the embedded pseudoholomorphic images `S` with
`[S] · [S] < 0`, for the orientation of the four-manifold by its almost complex structure. -/
theorem mem_negativeCurveImages_iff_intersectionForm_self_neg :
    S ∈ negativeCurveImages J hE ↔ IsEmbeddedPseudoholomorphicImage J S ∧
      ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl
        (embeddedCurveClass J S) (embeddedCurveClass J S) < 0 := by
  refine ⟨fun hS ↦ ⟨isEmbeddedPseudoholomorphicImage_of_mem_negativeCurveImages hS, ?_⟩,
    fun ⟨hS, h⟩ ↦ ?_⟩
  · obtain ⟨C, rfl, hC⟩ := hS
    rwa [embeddedCurveClass_range, C.intersectionForm_homologyClass_self_eq_normalChernNumber hE]
  · obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
    rw [embeddedCurveClass_range,
      C.intersectionForm_homologyClass_self_eq_normalChernNumber hE] at h
    exact ⟨C, rfl, h⟩

variable (J hE) in
/-- **Exceptional images have negative square**, for the orientation of the four-manifold by its
almost complex structure. -/
theorem exceptionalImages_subset_negativeCurveImages :
    exceptionalImages J (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl) ⊆
      negativeCurveImages J hE := fun S hS ↦
  mem_negativeCurveImages_iff_intersectionForm_self_neg.2
    ⟨isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hS, by
      rw [apply_self_eq_neg_one_of_mem_exceptionalImages hS]
      decide⟩

variable (J hE) in
/-- **A closed almost complex four-manifold, oriented by its almost complex structure, has only
countably many exceptional images.** -/
theorem countable_exceptionalImages :
    (exceptionalImages J
      (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl)).Countable :=
  (countable_negativeCurveImages J hE).mono (exceptionalImages_subset_negativeCurveImages J hE)

/-- **The adjunction formula for exceptional images.** On a closed almost complex four-manifold,
oriented by its almost complex structure, every exceptional image `S` has `⟨c₁(TX, J), [S]⟩ = 1`,
that is `κ · [S] = -1` for the canonical class `κ = -c₁(TX, J)`. This is the hypothesis on the
exceptional images in
`TauCeti.HomologicalOrientation.configurationCount_eq_zero_of_not_isGoodClass` and the results
around it, which hold for every orientation. -/
theorem singularKronecker_firstChernClass_eq_one_of_mem_exceptionalImages (G' : Type)
    [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ E = 2 * finrank ℂ G')]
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

end Orientation

end TauCeti
