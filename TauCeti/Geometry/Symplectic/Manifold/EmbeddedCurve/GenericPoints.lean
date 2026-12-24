/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.NegativeCurve
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Intersection
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Sard.Meagre
import TauCeti.Topology.Baire.Pi

/-!
# Generic points avoid the embedded curves of negative square

Taubes counts the embedded pseudoholomorphic curves in a class `A` of a symplectic four-manifold
through `d(A) / 2` points, and the points are chosen off the exceptional spheres. This file shows
that a generic choice of points has this property. The spaces of families `x : ι → X` of points
carry the product topology, and "generic" means for all `x` in a residual set, which is dense when
`X` is compact and Hausdorff, by the Baire category theorem.

* **Embedded curves are nowhere dense.** The parametrization of an embedded pseudoholomorphic curve
  has rank two, so by Sard's theorem its image is nowhere dense in an almost complex manifold of
  dimension at least four (`TauCeti.IsEmbeddedPseudoholomorphicImage.isNowhereDense`). Hence a
  generic countable family of points consists of distinct points lying on no member of a given
  countable set of embedded curves
  (`TauCeti.eventually_residual_injective_and_forall_notMem_of_countable`).
* **Generic points avoid the curves of negative square.** A closed almost complex four-manifold has
  only countably many embedded curves of negative square
  (`TauCeti.countable_negativeCurveImages`), so generic points avoid all of them
  (`TauCeti.eventually_residual_injective_and_forall_notMem_negativeCurveImages`), in particular the
  exceptional images for the orientation by the almost complex structure
  (`TauCeti.eventually_residual_injective_and_forall_notMem_exceptionalImages`). If `J` is tamed by
  a closed two-form, only finitely many of these curves lie below an area bound, and the finite
  families of points avoiding them form an open dense set
  (`TauCeti.SmoothTwoForm.Tames.isOpen_and_dense_setOf_forall_notMem_negativeCurveImages_of_`
  `abs_closedFormHomologyPeriod_le`).
* **Good cycles through such points.** The structure theorem for good cycles
  (`TauCeti.IsGoodCycle`) applies to the configurations of curves in a good class `A` through
  `d(A) / 2` points if each curve `S` contains at most `d(S) / 2` of them. An exceptional image has
  `d(S) = 0`, so this asks that it contains none of the points. For points off the exceptional
  images the bound is therefore only needed for the curves of nonnegative square
  (`TauCeti.HomologicalOrientation.isGoodCycle_of_mem_pointConfigurations_of_forall_notMem`), and
  generic points have this property
  (`TauCeti.eventually_residual_injective_and_forall_isGoodCycle`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

open Filter Function Set Module
open scoped Manifold ContDiff

namespace TauCeti

section Images

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ModelWithCorners ℝ E E}
  [I.Boundaryless] {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold I ∞ X]
  {J : SmoothAlmostComplexStructure I X} {S : Set X}

/-- An embedded pseudoholomorphic image is meagre in an almost complex manifold of dimension greater
than two, by Sard's theorem. -/
theorem IsEmbeddedPseudoholomorphicImage.isMeagre (hS : IsEmbeddedPseudoholomorphicImage J S)
    (hE : 2 < finrank ℝ E) : IsMeagre S := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hS
  have : IsManifold 𝓘(ℝ, ℂ) ∞ C.carrier := .restrictScalars ℝ C.isManifold
  refine C.contMDiff.isMeagre_range_of_finrank_mfderiv_lt le_rfl fun x ↦ ?_
  exact (LinearMap.finrank_range_le _).trans_lt (Complex.finrank_real_complex.trans_lt hE)

/-- **An embedded pseudoholomorphic image is nowhere dense** in a Hausdorff almost complex
manifold of dimension greater than two. -/
theorem IsEmbeddedPseudoholomorphicImage.isNowhereDense [T2Space X]
    (hS : IsEmbeddedPseudoholomorphicImage J S) (hE : 2 < finrank ℝ E) : IsNowhereDense S := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  rw [hS.isClosed.isNowhereDense_iff]
  by_contra hne
  exact not_isMeagre_of_isOpen isOpen_interior (ne_empty_iff_nonempty.1 hne)
    ((hS.isMeagre hE).mono interior_subset)

/-- **Generic points avoid a countable family of embedded curves.** Let `s` be a countable set of
embedded pseudoholomorphic images in an almost complex manifold of dimension greater than two. A
generic countable family of points consists of distinct points, none of which lies on a member of
`s`. -/
theorem eventually_residual_injective_and_forall_notMem_of_countable [T2Space X]
    {s : Set (Set X)} (hs : s.Countable) (hsJ : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S)
    (hE : 2 < finrank ℝ E) {ι : Type*} [Countable ι] :
    ∀ᶠ x : ι → X in residual (ι → X), Injective x ∧ ∀ S ∈ s, ∀ i, x i ∉ S := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have : PerfectSpace E := inferInstance
  have : PerfectSpace X := ChartedSpace.perfectSpace (H := E)
  have h := setOf_forall_notMem_mem_residual (ι := ι) (X := fun _ ↦ X)
    fun _ ↦ isMeagre_biUnion hs fun S hS ↦ (hsJ S hS).isMeagre hE
  filter_upwards [setOf_injective_mem_residual, h] with x hx hxs
  exact ⟨hx, fun S hS i hi ↦ hxs i (mem_biUnion hS hi)⟩

end Images

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {ι : Type*}

variable (J) in
/-- **Generic points avoid the embedded curves of negative square.** On a closed almost complex
four-manifold, a generic countable family of points consists of distinct points, none of which lies
on an embedded pseudoholomorphic curve of negative square. -/
theorem eventually_residual_injective_and_forall_notMem_negativeCurveImages [Countable ι]
    (hE : finrank ℝ E = 4) :
    ∀ᶠ x : ι → X in residual (ι → X), Injective x ∧ ∀ S ∈ negativeCurveImages J hE, ∀ i, x i ∉ S :=
  eventually_residual_injective_and_forall_notMem_of_countable (countable_negativeCurveImages J hE)
    (fun _ ↦ isEmbeddedPseudoholomorphicImage_of_mem_negativeCurveImages) (by omega)

namespace SmoothTwoForm.Tames

/-- **Below an area bound, avoiding the embedded curves of negative square is an open dense
condition.** On a closed almost complex four-manifold, let the closed two-form `σ` tame `J`. The
finite families of points, none of which lies on an embedded pseudoholomorphic curve `S` of
negative square with area `|⟨[σ], [S]⟩| ≤ R`, form an open dense set. -/
theorem isOpen_and_dense_setOf_forall_notMem_negativeCurveImages_of_abs_closedFormHomologyPeriod_le
    [Finite ι] {σ : closedForms I X 2} (hσ : SmoothTwoForm.Tames σ.val J) (hE : finrank ℝ E = 4)
    (R : ℝ) :
    IsOpen {x : ι → X | ∀ S ∈ negativeCurveImages J hE, |closedFormHomologyPeriod σ
      ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| ≤ R →
        ∀ i, x i ∉ S} ∧
    Dense {x : ι → X | ∀ S ∈ negativeCurveImages J hE, |closedFormHomologyPeriod σ
      ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| ≤ R →
        ∀ i, x i ∉ S} := by
  have hfin := finite_sep_negativeCurveImages_abs_closedFormHomologyPeriod_le hE hσ R
  set s := {S ∈ negativeCurveImages J hE | |closedFormHomologyPeriod σ
    ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| ≤ R}
  have hs : ∀ S ∈ s, IsEmbeddedPseudoholomorphicImage J S := fun S hS ↦
    isEmbeddedPseudoholomorphicImage_of_mem_negativeCurveImages hS.1
  -- These families are the product of copies of the complement of a finite union of images.
  have heq : {x : ι → X | ∀ S ∈ negativeCurveImages J hE, |closedFormHomologyPeriod σ
      ((uliftIntHomologyIso (TopCat.of X) 2).hom.hom (embeddedCurveClass J S))| ≤ R →
        ∀ i, x i ∉ S} = univ.pi fun _ ↦ (⋃ S ∈ s, S)ᶜ := by
    ext x
    simp only [s, mem_ofPred_eq, mem_univ_pi, mem_compl_iff, mem_iUnion, not_exists, and_imp]
    exact ⟨fun h i S hS hR ↦ h S hS hR i, fun h S hS hR i ↦ h i S hS hR⟩
  rw [heq]
  refine ⟨isOpen_set_pi finite_univ fun _ _ ↦
    (hfin.isClosed_biUnion fun S hS ↦ (hs S hS).isClosed).isOpen_compl, ?_⟩
  refine dense_pi _ fun _ _ ↦ dense_of_mem_residual ?_
  exact isMeagre_biUnion hfin.countable fun S hS ↦ (hs S hS).isMeagre (by omega)

end SmoothTwoForm.Tames

variable (J) in
/-- **Generic points avoid the exceptional images.** On a closed almost complex four-manifold,
oriented by its almost complex structure, a generic countable family of points consists of distinct
points, none of which lies on an exceptional image. -/
theorem eventually_residual_injective_and_forall_notMem_exceptionalImages [Countable ι]
    (hE : finrank ℝ E = 4) :
    ∀ᶠ x : ι → X in residual (ι → X), Injective x ∧ ∀ S ∈ exceptionalImages J
      (((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl), ∀ i, x i ∉ S :=
  (eventually_residual_injective_and_forall_notMem_negativeCurveImages J hE).mono
    fun _ hx ↦ ⟨hx.1, fun S hS ↦ hx.2 S (exceptionalImages_subset_negativeCurveImages J hE hS)⟩

/-! ### Good cycles through generic points -/

omit [I.Boundaryless] in
/-- **Configurations in a good class through points off the exceptional images are good cycles.** On
a closed oriented four-manifold with an almost complex structure `J` and a class `κ` with
`κ · [S] = -1` for every exceptional image `S`, let `x` be a finite family of points off the
exceptional images, as generic points are (`TauCeti.`
`eventually_residual_injective_and_forall_notMem_exceptionalImages`). Suppose that every candidate
`S` of nonnegative square contains at most `d(S) / 2` of the points, where
`d(S) = [S] · [S] - κ · [S]`, and that every candidate of negative square is exceptional. If `A` is
good and the number of points is `d(A) / 2`, the components of a configuration of pairwise disjoint
candidates in class `A` through the points form a good cycle. This is
`TauCeti.HomologicalOrientation.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass` with its
bound on the number of points discharged for the candidates of negative square. -/
theorem HomologicalOrientation.isGoodCycle_of_mem_pointConfigurations_of_forall_notMem
    {P : Type*} [Fintype P] (o : HomologicalOrientation X E 4) (hE : finrank ℝ E = 4) {x : P → X}
    (hx : ∀ S ∈ exceptionalImages J (o.intersectionForm hE rfl), ∀ p, x p ∉ S)
    {pts : Set X → Finset P} (hpts : ∀ S p, p ∈ pts S → x p ∈ S) {s : Set (Set X)}
    {A κ : secondHomology X} {l : Set X →₀ ℕ}
    (hκ : ∀ S ∈ exceptionalImages J (o.intersectionForm hE rfl),
      o.intersectionForm hE rfl κ (embeddedCurveClass J S) = -1)
    (hind : ∀ S ∈ s,
      0 ≤ o.intersectionForm hE rfl (embeddedCurveClass J S) (embeddedCurveClass J S) →
        2 * ((pts S).card : ℤ) ≤
          o.intersectionForm hE rfl (embeddedCurveClass J S) (embeddedCurveClass J S) -
            o.intersectionForm hE rfl κ (embeddedCurveClass J S))
    (hexc : ∀ S ∈ s,
      o.intersectionForm hE rfl (embeddedCurveClass J S) (embeddedCurveClass J S) < 0 →
        S ∈ exceptionalImages J (o.intersectionForm hE rfl))
    (hA : IsGoodClass J (o.intersectionForm hE rfl) A)
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J) pts s A)
    (hdim : o.intersectionForm hE rfl A A - o.intersectionForm hE rfl κ A = 2 * Fintype.card P) :
    IsGoodCycle (o.intersectionForm hE rfl) κ A (fun S : l.support ↦ embeddedCurveClass J S)
      (fun S ↦ l S) 0 (fun S ↦ pts S) := by
  refine o.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass hE rfl (fun S hS ↦ ?_) hexc hA hl
    hdim
  rcases le_or_gt 0 (o.intersectionForm hE rfl (embeddedCurveClass J S) (embeddedCurveClass J S))
    with h | h
  · exact hind S hS h
  · -- An exceptional image has index zero and contains none of the points.
    have hSe := hexc S hS h
    have : pts S = ∅ := Finset.eq_empty_of_forall_notMem fun p hp ↦ hx S hSe p (hpts S p hp)
    rw [this, hκ S hSe, apply_self_eq_neg_one_of_mem_exceptionalImages hSe]
    simp

/-- **Configurations in a good class through generic points are good cycles.** Let `X` be a closed
almost complex four-manifold, oriented by its almost complex structure `J`, with canonical class
`κ`, the class with `κ · y = -⟨c₁(TX, J), y⟩` for all `y`. A generic finite family `x` of points
consists of distinct points and has the following property. Let `A` be a good class with
`d(A) = A · A - κ · A` twice the number of points, and let `s` be a set of candidate images such
that every candidate `S` of nonnegative square contains at most `d(S) / 2` of the points and every
candidate of negative square is exceptional. Then the components of every configuration of pairwise
disjoint candidates in class `A` through the points form a good cycle. -/
theorem eventually_residual_injective_and_forall_isGoodCycle (G' : Type) [NormedAddCommGroup G']
    [NormedSpace ℂ G'] [FiniteDimensional ℂ G'] [Fact (finrank ℝ E = 2 * finrank ℂ G')]
    (hE : finrank ℝ E = 4) {P : Type*} [Fintype P] {κ : secondHomology X} {B : IntersectionForm X}
    (hB : B = ((J.orientation hE).toHomologicalOrientation hE).intersectionForm hE rfl)
    (hκ : ∀ y, B κ y = -(((TopCat.of X).singularKronecker ℤ 2
      (firstChernClass G' (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).hom y).down) :
    ∀ᶠ x : P → X in residual (P → X), Injective x ∧
      ∀ (pts : Set X → Finset P) (s : Set (Set X)) (A : secondHomology X) (l : Set X →₀ ℕ),
        (∀ S p, p ∈ pts S → x p ∈ S) →
        (∀ S ∈ s, 0 ≤ B (embeddedCurveClass J S) (embeddedCurveClass J S) →
          2 * ((pts S).card : ℤ) ≤ B (embeddedCurveClass J S) (embeddedCurveClass J S) -
            B κ (embeddedCurveClass J S)) →
        (∀ S ∈ s, B (embeddedCurveClass J S) (embeddedCurveClass J S) < 0 →
          S ∈ exceptionalImages J B) →
        IsGoodClass J B A → l ∈ pointConfigurations Disjoint (embeddedCurveClass J) pts s A →
        B A A - B κ A = 2 * Fintype.card P →
        IsGoodCycle B κ A (fun S : l.support ↦ embeddedCurveClass J S) (fun S ↦ l S) 0
          (fun S ↦ pts S) := by
  subst hB
  filter_upwards [eventually_residual_injective_and_forall_notMem_exceptionalImages J hE]
    with x ⟨hx, hxS⟩
  refine ⟨hx, fun pts s A l hpts hind hexc hA hl hdim ↦
    HomologicalOrientation.isGoodCycle_of_mem_pointConfigurations_of_forall_notMem _ hE hxS hpts
      (fun S hS ↦ ?_) hind hexc hA hl hdim⟩
  rw [hκ, singularKronecker_firstChernClass_eq_one_of_mem_exceptionalImages G' hS]

end TauCeti
