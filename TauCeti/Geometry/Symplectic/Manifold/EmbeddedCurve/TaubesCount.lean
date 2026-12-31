/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.CanonicalClass
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.IncidenceSign
public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Weight
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.Normal.Index

/-!
# Taubes's weighted count of embedded curves through points

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`, with its
intersection form and canonical class `κ`, and let `d(A) = A · A - κ · A`. Taubes's count of a class
`A ∈ H₂(X; ℤ)` through finitely many points `y i` of `X` is the sum, over the finite sets of
pairwise disjoint embedded pseudoholomorphic images `S` with multiplicities `m_S ≥ 1` which satisfy
`∑ m_S [S] = A` and together contain all the points, of the products of the contributions of the
components:

* a torus of square zero contributes the weight `w_(σ, i)(m_S)` of its label `(σ, i)`, read off its
  twisted normal operators (`TauCeti.embeddedTorusWeight`);
* every other image contributes only with multiplicity one, by its incidence sign through those of
  the points which lie on it (`TauCeti.SmoothAlmostComplexStructure.pointIncidenceSign`).

This file defines the count, `TauCeti.SmoothAlmostComplexStructure.taubesCount`, with these weights
computed from the curves themselves, and proves the properties that hold for every `J`.

* **Choices.** The count depends neither on the labelling of the points
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_comp_equiv`), so there is no division by the
  number of orderings, nor on the metric used to define the normal operators
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_congr_riemannianBundle`).
* **Class zero and classes of nonpositive area.** If a closed two-form tames `J`, the count of the
  class `0` without points is `1`, from the empty configuration
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_zero_of_isEmpty`), and the count of a nonzero
  class of nonpositive area is `0`
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_eq_zero_of_areaHom_nonpos`), in particular that
  of a nonzero torsion class
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_eq_zero_of_isOfFinAddOrder`).
* **Bad classes.** The count vanishes in a class that is not good
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_eq_zero_of_not_isGoodClass`).
* **Dimension.** The incidence sign of an image `S` is nonzero only if the normal operator augmented
  by the evaluation at the points on `S` is bijective, and then `d([S])` is twice the number of
  points on `S`
  (`TauCeti.SmoothAlmostComplexStructure.two_mul_ncard_eq_of_pointIncidenceSign_ne_zero`).
  Exceptional spheres have `d([S]) = 0`, so one through one of the points has sign `0`
  (`TauCeti.SmoothAlmostComplexStructure.pointIncidenceSign_eq_zero_of_mem_exceptionalImages`),
  and the only images of negative square with nonzero weight are the exceptional spheres, with
  multiplicity one
  (`TauCeti.SmoothAlmostComplexStructure.mem_exceptionalImages_of_embeddedCurveWeight_ne_zero`).
  Square-zero tori have `d([S]) = 0`. So a configuration in the class `A` with nonzero weight has
  `d(A) ≤ 2 k` for the number `k` of points, with equality if no point lies on a square-zero
  torus. Hence the count vanishes if `d(A) > 2 k`
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_eq_zero_of_two_mul_card_lt`), and, for points
  off the square-zero tori, whenever `d(A) ≠ 2 k`
  (`TauCeti.SmoothAlmostComplexStructure.`
  `taubesCount_eq_zero_of_apply_self_sub_apply_canonicalClass_ne`). Without points, there
  is no condition on the tori, and the count vanishes unless `d(A) = 0`; in particular it vanishes
  in classes of negative index.
* **Structure.** For points off the square-zero tori, the components of a configuration with nonzero
  weight form a good cycle
  (`TauCeti.SmoothAlmostComplexStructure.isGoodCycle_of_prod_ne_zero`), so the structure theorem for
  `TauCeti.IsGoodCycle` applies to every configuration that contributes to the count.

No transversality is assumed in these statements: a curve which is not cut out transversally by its
points has incidence sign zero. What a generic `J` adds is that there are finitely many
configurations, that the labels of the tori are nondegenerate, and that generic points avoid the
square-zero tori. The definition makes sense for every `J` and all points, but it is Taubes's
invariant count only under those conditions: the sum over infinitely many configurations with
nonzero weight is `0` by convention, and a square-zero torus is given its torus weight even if some
of the points lie on it.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005, §5.
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] (J : SmoothAlmostComplexStructure I X)
  (hE : finrank ℝ E = 4) {P Q : Type*} [Finite P] [Finite Q]

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

section Metric

variable [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]

section Defs

variable (y : P → X)

omit [CompactSpace X] in
/-- The **sign of a component** `S` of a configuration through the points `y i`: its incidence
sign (`TauCeti.embeddedCurveIncidenceSign`) through those of the points which lie on it. -/
def pointIncidenceSign (S : Set X) : SignType :=
  embeddedCurveIncidenceSign J hE S fun i : {i // y i ∈ S} ↦ y i

omit [CompactSpace X] in
theorem pointIncidenceSign_def (S : Set X) :
    J.pointIncidenceSign hE y S = embeddedCurveIncidenceSign J hE S fun i : {i // y i ∈ S} ↦ y i :=
  (rfl)

omit [CompactSpace X] in
/-- The sign of a component does not depend on the labelling of the points. -/
@[simp]
theorem pointIncidenceSign_comp_equiv (σ : Q ≃ P) (S : Set X) :
    J.pointIncidenceSign hE (y ∘ σ) S = J.pointIncidenceSign hE y S :=
  embeddedCurveIncidenceSign_comp_equiv hE S (fun i : {i // y i ∈ S} ↦ y i)
    (σ.subtypeEquiv fun _ ↦ Iff.rfl)

/-- **Taubes's weighted count** of the class `A` through the points `y i`, on a closed four-manifold
oriented by its almost complex structure `J`: the sum, over the configurations of pairwise disjoint
embedded pseudoholomorphic images with multiplicities in the class `A` whose images contain all the
points, of the products of the weights of the components. A square-zero torus has the torus weight
of its label, and every other image has its incidence sign through the points on it, in
multiplicity one only (`TauCeti.embeddedCurveWeight`).

The points are not divided among the components in advance, and nothing is divided by the number of
orderings of the points. As for `TauCeti.pointConfigurationCount`, the sum is `0` by convention if
infinitely many configurations have nonzero weight. -/
def taubesCount (A : secondHomology X) : ℤ :=
  pointConfigurationCount Disjoint (embeddedCurveClass J)
    (fun S ↦ (toFinite {i | y i ∈ S}).toFinset)
    (embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S)
    {S | IsEmbeddedPseudoholomorphicImage J S} A

theorem taubesCount_def (A : secondHomology X) :
    J.taubesCount hE y A = pointConfigurationCount Disjoint (embeddedCurveClass J)
      (fun S ↦ (toFinite {i | y i ∈ S}).toFinset)
      (embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S)
      {S | IsEmbeddedPseudoholomorphicImage J S} A :=
  (rfl)

/-- Without points, the count is the weighted count of all configurations in the class. -/
theorem taubesCount_of_isEmpty [IsEmpty P] (A : secondHomology X) :
    J.taubesCount hE y A = configurationCount Disjoint (embeddedCurveClass J)
      (embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S)
      {S | IsEmbeddedPseudoholomorphicImage J S} A := by
  rw [taubesCount_def, pointConfigurationCount_of_isEmpty]

/-- **The count does not depend on the labelling of the points.** -/
@[simp]
theorem taubesCount_comp_equiv (σ : Q ≃ P) (A : secondHomology X) :
    J.taubesCount hE (y ∘ σ) A = J.taubesCount hE y A := by
  have hpts : (fun S : Set X ↦ (toFinite {i | (y ∘ σ) i ∈ S}).toFinset) =
      fun S ↦ ((toFinite {i | y i ∈ S}).toFinset).map σ.symm.toEmbedding := by
    ext S i
    simp [Finset.mem_map_equiv]
  rw [taubesCount_def, taubesCount_def, hpts, pointConfigurationCount_map_equiv]
  simp only [pointIncidenceSign_comp_equiv]

end Defs

section Vanishing

variable {J hE} {y : P → X} {A : secondHomology X} {σ : closedForms I X 2}

/-- **The count of the class zero without points is `1`**, from the empty configuration, if a closed
two-form tames `J`. -/
theorem taubesCount_zero_of_isEmpty [IsEmpty P] (hσ : SmoothTwoForm.Tames σ.val J) :
    J.taubesCount hE y 0 = 1 := by
  rw [taubesCount_of_isEmpty]
  exact configurationCount_embeddedCurveClass_zero hσ fun _ hS ↦ hS

/-- With at least one point, the count of the class zero is `0`, if a closed two-form tames `J`: the
only configuration in the class zero is empty, and contains no point. -/
theorem taubesCount_zero_of_nonempty [Nonempty P] (hσ : SmoothTwoForm.Tames σ.val J) :
    J.taubesCount hE y 0 = 0 := by
  obtain ⟨area, -, hpos⟩ := exists_addMonoidHom_forall_pos_embeddedCurveClass hσ
  exact pointConfigurationCount_zero hpos

/-- **The count vanishes in nonzero classes of nonpositive area**, if the closed two-form `σ` tames
`J` and the area is that of `σ`: every pseudoholomorphic curve has positive area, so these classes
contain no configuration. -/
theorem taubesCount_eq_zero_of_areaHom_nonpos (hσ : SmoothTwoForm.Tames σ.val J)
    (hA : areaHom σ A ≤ 0) (hA₀ : A ≠ 0) : J.taubesCount hE y A = 0 := by
  have hpos (S : Set X) (hS : S ∈ {S | IsEmbeddedPseudoholomorphicImage J S}) :
      0 < areaHom σ (embeddedCurveClass J S) := by
    rw [areaHom_apply]
    exact closedFormHomologyPeriod_embeddedCurveClass_pos hσ hS
  rw [taubesCount_def, pointConfigurationCount_def, pointConfigurations_eq_inter,
    compatibleConfigurations_eq_empty_of_area_nonpos hpos hA hA₀, empty_inter, finsum_mem_empty]

/-- **The count vanishes in nonzero torsion classes**, if a closed two-form tames `J`: they have
area zero, and so contain no configuration of pseudoholomorphic curves. -/
theorem taubesCount_eq_zero_of_isOfFinAddOrder (hσ : SmoothTwoForm.Tames σ.val J)
    (hA : IsOfFinAddOrder A) (hA₀ : A ≠ 0) : J.taubesCount hE y A = 0 :=
  taubesCount_eq_zero_of_areaHom_nonpos hσ ((areaHom σ).isOfFinAddOrder hA).eq_zero'.le hA₀

/-- **The count vanishes in a bad class**: if `A · [S] < -1` for some embedded pseudoholomorphic
sphere `S` of square `-1`, the count of `A` through any points is `0`. -/
theorem taubesCount_eq_zero_of_not_isGoodClass (hA : ¬IsGoodClass J BJ A) :
    J.taubesCount hE y A = 0 :=
  pointConfigurationCount_embeddedCurveWeight_eq_zero_of_not_isGoodClass hE hA

end Vanishing

section Dimension

variable (G' : Type) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  [Fact (finrank ℝ E = 2 * finrank ℂ G')] {J hE} {y : P → X} {A : secondHomology X}
  {l : Set X →₀ ℕ} {S : Set X}

/-- **An image with nonzero sign has index twice its number of points.** If the incidence sign of
`S` through the points on it is nonzero, then `[S] · [S] - κ · [S]` is twice the number of the
points on `S`. -/
theorem two_mul_ncard_eq_of_pointIncidenceSign_ne_zero (h : J.pointIncidenceSign hE y S ≠ 0) :
    2 * ({i | y i ∈ S}.ncard : ℤ) = BJ (embeddedCurveClass J S) (embeddedCurveClass J S) -
      BJ (J.canonicalClass G' hE) (embeddedCurveClass J S) := by
  rw [pointIncidenceSign_def] at h
  obtain ⟨C, x, rfl, -, hC⟩ :=
    (isEmbeddedPseudoholomorphicImage_of_embeddedCurveIncidenceSign_ne_zero
      h).exists_embeddedCurveIncidenceSign_eq hE (mem_of_embeddedCurveIncidenceSign_ne_zero h)
  rw [hC] at h
  rw [embeddedCurveClass_range, ← C.two_mul_card_eq_of_incidenceSign_ne_zero G' hE h,
    Set.ncard_ofPred]

/-- **The components that contribute to the count.** An image with nonzero weight in some
multiplicity `m ≠ 0` is a square-zero torus, or it has multiplicity one and contains exactly
`([S] · [S] - κ · [S]) / 2` of the points. -/
theorem mem_squareZeroTorusImages_or_of_embeddedCurveWeight_ne_zero {m : ℕ} (hm : m ≠ 0)
    (h : embeddedCurveWeight J hE BJ (fun S ↦ J.pointIncidenceSign hE y S) S m ≠ 0) :
    S ∈ squareZeroTorusImages J BJ ∨ m = 1 ∧
      2 * ({i | y i ∈ S}.ncard : ℤ) = BJ (embeddedCurveClass J S) (embeddedCurveClass J S) -
        BJ (J.canonicalClass G' hE) (embeddedCurveClass J S) := by
  refine (mem_squareZeroTorusImages_or_eq_one_and_ne_zero_of_embeddedCurveWeight_ne_zero
    hm h).imp_right fun ⟨hm1, hS⟩ ↦
      ⟨hm1, two_mul_ncard_eq_of_pointIncidenceSign_ne_zero G' fun h0 ↦ hS ?_⟩
  rw [h0, SignType.coe_zero]

/-- **An exceptional sphere through one of the points has sign `0`.** -/
theorem pointIncidenceSign_eq_zero_of_mem_exceptionalImages (hS : S ∈ exceptionalImages J BJ)
    {i : P} (hi : y i ∈ S) : J.pointIncidenceSign hE y S = 0 := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (Fin 2 → ℂ)) := ⟨by rw [finrank_fin_fun, hE]⟩
  -- The index of an exceptional sphere is zero, while an image with nonzero sign has index twice
  -- its number of points.
  by_contra h
  have h2 := two_mul_ncard_eq_of_pointIncidenceSign_ne_zero (Fin 2 → ℂ) h
  rw [apply_self_eq_neg_one_of_mem_exceptionalImages hS,
    J.intersectionForm_canonicalClass_eq_neg_one_of_mem_exceptionalImages (Fin 2 → ℂ) hE hS] at h2
  have : {i | y i ∈ S}.ncard = 0 := by omega
  exact ((ncard_eq_zero (toFinite _)).1 this).subset hi

/-- **The only images of negative square that contribute are the exceptional spheres.** An image of
negative square with nonzero weight in some multiplicity `m ≠ 0` is an exceptional image, and
`m = 1`. -/
theorem mem_exceptionalImages_of_embeddedCurveWeight_ne_zero {m : ℕ} (hm : m ≠ 0)
    (h : embeddedCurveWeight J hE BJ (fun S ↦ J.pointIncidenceSign hE y S) S m ≠ 0)
    (hS : BJ (embeddedCurveClass J S) (embeddedCurveClass J S) < 0) :
    S ∈ exceptionalImages J BJ ∧ m = 1 := by
  have : Fact (finrank ℝ E = 2 * finrank ℂ (Fin 2 → ℂ)) := ⟨by rw [finrank_fin_fun, hE]⟩
  obtain hS₀ | ⟨rfl, hn⟩ :=
    mem_squareZeroTorusImages_or_of_embeddedCurveWeight_ne_zero (Fin 2 → ℂ) hm h
  · exact absurd (apply_self_eq_zero_of_mem_squareZeroTorusImages hS₀) hS.ne
  · have hSJ : IsEmbeddedPseudoholomorphicImage J S := by
      by_contra hSJ
      rw [embeddedCurveClass_of_not hSJ, map_zero] at hS
      exact lt_irrefl _ hS
    obtain ⟨C, rfl⟩ := isEmbeddedPseudoholomorphicImage_iff.1 hSJ
    rw [embeddedCurveClass_range] at hS hn
    exact ⟨C.range_mem_exceptionalImages_of_apply_self_neg (Fin 2 → ℂ) hE (by omega) hS, rfl⟩

omit [T2Space X] [CompactSpace X] [I.Boundaryless] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)] in
/-- The components of a configuration of pairwise disjoint images through the points partition the
points, by `TauCeti.sum_card_eq_card_of_mem_pointConfigurations`. -/
private theorem sum_ncard_eq_card {s : Set (Set X)}
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun S ↦ (toFinite {i | y i ∈ S}).toFinset) s A) :
    ∑ S ∈ l.support, {i | y i ∈ S}.ncard = Nat.card P := by
  have := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card, ← sum_card_eq_card_of_mem_pointConfigurations
    (fun _ _ _ _ h ↦ Finite.disjoint_toFinset.2 (h.preimage y)) hl]
  exact Finset.sum_congr rfl fun S _ ↦ ncard_eq_toFinset_card _ (toFinite _)

open Classical in
/-- The index of the class of a configuration with nonzero weight is twice the sum of the numbers of
points on its components other than the square-zero tori. -/
private theorem apply_self_sub_apply_canonicalClass_eq_sum
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun S ↦ (toFinite {i | y i ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J S} A)
    (hw : l.prod (embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S) ≠ 0) :
    BJ A A - BJ (J.canonicalClass G' hE) A = 2 * ∑ S ∈ l.support,
      if S ∈ squareZeroTorusImages J BJ then 0 else ({i | y i ∈ S}.ncard : ℤ) := by
  rw [apply_self_sub_apply_canonical_eq_sum_of_mem_compatibleConfigurations (fun _ _ _ _ _ hab ↦
    HomologicalOrientation.intersectionForm_embeddedCurveClass_eq_zero_of_disjoint _ hE rfl hab)
    (pointConfigurations_subset hl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  split_ifs with h
  · simp [apply_self_eq_zero_of_mem_squareZeroTorusImages h,
      intersectionForm_canonicalClass_eq_zero_of_mem_squareZeroTorusImages G' hE h]
  · obtain ⟨h1, h2⟩ := (mem_squareZeroTorusImages_or_of_embeddedCurveWeight_ne_zero G'
      (Finsupp.mem_support_iff.1 hS) (Finset.prod_ne_zero_iff.1 hw S hS)).resolve_left h
    rw [h2, h1]
    ring

/-- **Index bound for the configurations that contribute.** If a configuration in the class `A`
through the points has nonzero weight, then `A · A - κ · A` is at most twice the number of
points. -/
theorem apply_self_sub_apply_canonicalClass_le_of_prod_ne_zero
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun S ↦ (toFinite {i | y i ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J S} A)
    (hw : l.prod (embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S) ≠ 0) :
    BJ A A - BJ (J.canonicalClass G' hE) A ≤ 2 * Nat.card P := by
  classical
  rw [apply_self_sub_apply_canonicalClass_eq_sum G' hl hw, ← sum_ncard_eq_card hl, Nat.cast_sum]
  gcongr with S
  split_ifs <;> simp

/-- **Index of the configurations that contribute.** If no point lies on a square-zero torus and a
configuration in the class `A` through the points has nonzero weight, then `A · A - κ · A` is twice
the number of points. -/
theorem apply_self_sub_apply_canonicalClass_eq_of_prod_ne_zero
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun S ↦ (toFinite {i | y i ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J S} A)
    (hw : l.prod (embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S) ≠ 0)
    (hy : ∀ S ∈ squareZeroTorusImages J BJ, ∀ i, y i ∉ S) :
    BJ A A - BJ (J.canonicalClass G' hE) A = 2 * Nat.card P := by
  classical
  rw [apply_self_sub_apply_canonicalClass_eq_sum G' hl hw, ← sum_ncard_eq_card hl, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with h
  · simp [hy S h]
  · rfl

/-- **The configurations that contribute are good cycles.** If no point lies on a square-zero torus,
the components of a configuration of nonzero weight, with their multiplicities and the points on
them, form a good cycle (`TauCeti.IsGoodCycle`). No transversality, and no condition on the class,
is assumed. -/
theorem isGoodCycle_of_prod_ne_zero {P : Type*} [Fintype P] {y : P → X}
    (hl : l ∈ pointConfigurations Disjoint (embeddedCurveClass J)
      (fun S ↦ (toFinite {i | y i ∈ S}).toFinset) {S | IsEmbeddedPseudoholomorphicImage J S} A)
    (hw : l.prod (embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S) ≠ 0)
    (hy : ∀ S ∈ squareZeroTorusImages J BJ, ∀ i, y i ∉ S) :
    IsGoodCycle BJ (J.canonicalClass G' hE) A (fun S : l.support ↦ embeddedCurveClass J S)
      (fun S ↦ l S) 0 (fun S ↦ (toFinite {i | y i ∈ (S : Set X)}).toFinset) := by
  have hc := mem_compatibleConfigurations.1 (pointConfigurations_subset hl)
  refine J.isGoodCycle_of_mem_pointConfigurations_of_isGoodClass G' hE (s := ↑l.support)
    (pts := fun S ↦ (toFinite {i | y i ∈ S}).toFinset) (fun S hS ↦ hc.1 hS) (fun S hS ↦ ?_)
    (isGoodClass_of_prod_embeddedCurveWeight_ne_zero hE (pointConfigurations_subset hl) hw)
    (mem_pointConfigurations.2 ⟨mem_compatibleConfigurations.2 ⟨subset_rfl, hc.2⟩,
      (mem_pointConfigurations.1 hl).2⟩) ?_
  · rw [← ncard_eq_toFinset_card]
    rcases mem_squareZeroTorusImages_or_of_embeddedCurveWeight_ne_zero G'
      (Finsupp.mem_support_iff.1 hS) (Finset.prod_ne_zero_iff.1 hw S hS) with h | ⟨-, h⟩
    · simp [hy S h, apply_self_eq_zero_of_mem_squareZeroTorusImages h,
        intersectionForm_canonicalClass_eq_zero_of_mem_squareZeroTorusImages G' hE h]
    · exact h.le
  · rw [apply_self_sub_apply_canonicalClass_eq_of_prod_ne_zero G' hl hw hy,
      Nat.card_eq_fintype_card]

/-- **The count through too few points vanishes**: it is `0` if the index `A · A - κ · A` is larger
than twice the number of points. -/
theorem taubesCount_eq_zero_of_two_mul_card_lt
    (hA : 2 * (Nat.card P : ℤ) < BJ A A - BJ (J.canonicalClass G' hE) A) :
    J.taubesCount hE y A = 0 := by
  rw [taubesCount_def, pointConfigurationCount_def]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun l hl ↦ ?_
  by_contra hw
  exact hA.not_ge (apply_self_sub_apply_canonicalClass_le_of_prod_ne_zero G' hl hw)

/-- **The count vanishes in the wrong dimension.** If no point lies on a square-zero torus, the
count of `A` is `0` unless `A · A - κ · A` is twice the number of points. Without points
the first condition is empty, so the count without points vanishes unless `A · A - κ · A = 0`, and
in particular in every class of negative index. -/
theorem taubesCount_eq_zero_of_apply_self_sub_apply_canonicalClass_ne
    (hy : ∀ S ∈ squareZeroTorusImages J BJ, ∀ i, y i ∉ S)
    (hA : BJ A A - BJ (J.canonicalClass G' hE) A ≠ 2 * Nat.card P) :
    J.taubesCount hE y A = 0 := by
  rw [taubesCount_def, pointConfigurationCount_def]
  refine finsum_mem_eq_zero_of_forall_eq_zero fun l hl ↦ ?_
  by_contra hw
  exact hA (apply_self_sub_apply_canonicalClass_eq_of_prod_ne_zero G' hl hw hy)

end Dimension

end Metric

/-- **The count does not depend on the metric of `X`.** -/
theorem taubesCount_congr_riemannianBundle
    (g g' : RiemannianBundle (fun y : X ↦ TangentSpace I y))
    (hg : letI := g; IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y))
    (hg' : letI := g'; IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y))
    (y : P → X) (A : secondHomology X) :
    (letI := g; J.taubesCount hE y A) = (letI := g'; J.taubesCount hE y A) := by
  have hw : (letI := g; embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S) =
      (letI := g'; embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S) := by
    funext S m
    rw [embeddedCurveWeight_congr_riemannianBundle J hE _ _ g g' hg hg']
    simp only [pointIncidenceSign,
      embeddedCurveIncidenceSign_congr_riemannianBundle g g' hg hg' hE]
  simp only [taubesCount, hw]

end TauCeti.SmoothAlmostComplexStructure
