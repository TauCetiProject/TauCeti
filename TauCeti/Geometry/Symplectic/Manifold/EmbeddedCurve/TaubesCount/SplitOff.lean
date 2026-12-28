/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.TaubesCount
import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount.SplitOff
import TauCeti.Geometry.Symplectic.JHolomorphic.PointConfigurationCount.SplitOff
import TauCeti.Geometry.Symplectic.Manifold.EmbeddedCurve.SphereCount

/-!
# Exceptional spheres split off Taubes's count

Let `X` be a closed four-manifold with an almost complex structure `J`, oriented by `J`. This file
describes how the exceptional images `S` of `J` (`TauCeti.exceptionalImages`), the embedded
pseudoholomorphic spheres of square `-1`, enter Taubes's count of embedded pseudoholomorphic curves
through given points (`TauCeti.SmoothAlmostComplexStructure.taubesCount`). No genericity of `J` or
of the points is assumed.

* **Splitting.** If `A · [S] = 0`, the counts of the classes `A + [S]` and `A` through the same
  points are equal (`TauCeti.SmoothAlmostComplexStructure.taubesCount_add_embeddedCurveClass`).
  Indeed, by positivity of intersections, the components of every configuration in the class `A` are
  disjoint from `S`, and those of every configuration in the class `A + [S]` are `S`, once, and a
  configuration in the class `A`. An exceptional sphere through none of the points has sign `1`
  (`TauCeti.SmoothAlmostComplexStructure.pointIncidenceSign_eq_one_of_mem_exceptionalImages`). If
  one of the points lies on `S`, both counts are `0`; the count of `A` vanishes for any subset `S`
  of nonzero square with `A · [S] = 0` containing one of the points
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_eq_zero_of_intersectionForm_self_ne_zero`).
  Adding
  the classes of finitely many disjoint exceptional spheres with `A · [S] = 0` does not change the
  count either
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_add_sum_embeddedCurveClass`). So, without
  points, the count of the class of a disjoint union of exceptional spheres is `1` if a closed
  two-form tames `J`
  (`TauCeti.SmoothAlmostComplexStructure.taubesCount_sum_embeddedCurveClass_eq_one`).
* **Which curves meet the class negatively.** Let `S` be a subset with `A · [S] < 0`. Then `S` is a
  component of every configuration in the class `A`. Suppose that there is such a configuration in
  which `S` has nonzero weight; the weights of the other components do not matter. Then `S` is an
  exceptional sphere, it occurs once in that configuration, and `A · [S] = -1`
  (`TauCeti.SmoothAlmostComplexStructure.mem_exceptionalImages_of_mem_embeddedCurveConfigurations`).
  In particular, `S` is an exceptional sphere and `A · [S] = -1` if the count of `A` is nonzero
  (`TauCeti.SmoothAlmostComplexStructure.mem_exceptionalImages_of_taubesCount_ne_zero`).
* **Reduction.** If the count of `A` is nonzero, there are finitely many exceptional spheres `S`
  with `A · [S] = -1`, and they are pairwise disjoint. Subtracting their classes from `A` does not
  change the count, and gives a class that meets every embedded pseudoholomorphic curve
  nonnegatively
  (`TauCeti.SmoothAlmostComplexStructure.exists_finset_taubesCount_sub_sum_eq`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005.
-/

public section

noncomputable section

open Bundle Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace E X] [IsManifold I ∞ X] {J : SmoothAlmostComplexStructure I X}
  {hE : finrank ℝ E = 4} {P : Type*} [Finite P] {y : P → X} {A : secondHomology X} {S T : Set X}

/-- The intersection form of `X` for its orientation by `J`. -/
local notation "BJ" => HomologicalOrientation.intersectionForm
  (TauCeti.Manifold.Orientation.toHomologicalOrientation hE
    (SmoothAlmostComplexStructure.orientation J hE)) hE rfl

variable [RiemannianBundle (fun y : X ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : X ↦ TangentSpace I y)]

/-! ### Splitting off exceptional spheres -/

/-- **A count through a point of a curve of nonzero square vanishes.** If the class `A` has
intersection number zero with a subset `S` of nonzero square, such as an exceptional image, and one
of the points lies on `S`, then the count of `A` through the points is `0`. Such an `S` is an
embedded pseudoholomorphic image, since any other subset has class `0`. -/
theorem taubesCount_eq_zero_of_intersectionForm_self_ne_zero
    (hS : BJ (embeddedCurveClass J S) (embeddedCurveClass J S) ≠ 0)
    (hA : BJ A (embeddedCurveClass J S) = 0) {i : P} (hi : y i ∈ S) :
    J.taubesCount hE y A = 0 := by
  have hSJ : IsEmbeddedPseudoholomorphicImage J S := by
    by_contra h
    simp [embeddedCurveClass_of_not h] at hS
  -- By positivity of intersections, the components of a configuration in the class `A` are
  -- disjoint from `S`, so none of them contains the point `y i`.
  rw [taubesCount_def, pointConfigurationCount_def,
    pointConfigurations_eq_empty_of_mem hS
      (fun T _ hTS ↦ J.intersectionForm_embeddedCurveClass_nonneg hE hTS)
      (fun T hT hTS ↦
        (HomologicalOrientation.intersectionForm_embeddedCurveClass_eq_zero_iff_disjoint _ hE hT
          hSJ hTS).symm)
      (fun T _ _ h ↦ Finite.disjoint_toFinset.2 (h.preimage y)) hA (p := i) (by simpa using hi),
    finsum_mem_empty]

/-- **An exceptional sphere splits off Taubes's count.** If the class `A` has intersection number
zero with the exceptional image `S`, then the counts of `A + [S]` and of `A` through the same points
are equal. If one of the points lies on `S`, the count of `A`, hence also that of `A + [S]`, is `0`
(`TauCeti.SmoothAlmostComplexStructure.taubesCount_eq_zero_of_intersectionForm_self_ne_zero`). -/
theorem taubesCount_add_embeddedCurveClass (hS : S ∈ exceptionalImages J BJ)
    (hA : BJ A (embeddedCurveClass J S) = 0) :
    J.taubesCount hE y (A + embeddedCurveClass J S) = J.taubesCount hE y A := by
  have hSJ := isEmbeddedPseudoholomorphicImage_of_mem_exceptionalImages hS
  have hS₀ := disjoint_left.1 disjoint_exceptionalImages_squareZeroTorusImages hS
  have hneg : BJ (embeddedCurveClass J S) (embeddedCurveClass J S) < 0 := by
    rw [apply_self_eq_neg_one_of_mem_exceptionalImages hS]
    norm_num
  have hpos : ∀ T ∈ {T | IsEmbeddedPseudoholomorphicImage J T}, T ≠ S →
      0 ≤ BJ (embeddedCurveClass J T) (embeddedCurveClass J S) := fun T _ hTS ↦
    J.intersectionForm_embeddedCurveClass_nonneg hE hTS
  have hr : ∀ T ∈ {T | IsEmbeddedPseudoholomorphicImage J T}, T ≠ S →
      (Disjoint T S ↔ BJ (embeddedCurveClass J T) (embeddedCurveClass J S) = 0) :=
    fun T hT hTS ↦
      (HomologicalOrientation.intersectionForm_embeddedCurveClass_eq_zero_iff_disjoint _ hE hT hSJ
        hTS).symm
  by_cases hy : ∃ i, y i ∈ S
  · -- Both counts vanish: the sphere occurs once in every configuration in the class `A + [S]`,
    -- with weight zero.
    obtain ⟨i, hi⟩ := hy
    rw [taubesCount_eq_zero_of_intersectionForm_self_ne_zero hneg.ne hA hi, taubesCount_def,
      pointConfigurationCount_def]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun l hl ↦ ?_
    have hlS : l S = 1 := apply_eq_of_mem_compatibleConfigurations_add_nsmul (k := 1) hneg hpos
      (fun T hT hTS ↦ (hr T hT hTS).1) hA (by simpa using pointConfigurations_subset hl)
    refine Finset.prod_eq_zero (i := S) (by simp [hlS]) ?_
    rw [hlS, embeddedCurveWeight_one_of_notMem hS₀,
      pointIncidenceSign_eq_zero_of_mem_exceptionalImages hS hi, SignType.coe_zero]
  · push Not at hy
    have h := pointConfigurationCount_add_nsmul_eq_mul
      (w := embeddedCurveWeight J hE BJ fun S ↦ J.pointIncidenceSign hE y S)
      (pts := fun S ↦ (toFinite {i | y i ∈ S}).toFinset) hSJ hneg hpos hr
      (by simpa [eq_empty_iff_forall_notMem] using hy) hA one_ne_zero
    rwa [one_nsmul, embeddedCurveWeight_one_of_notMem hS₀,
      pointIncidenceSign_eq_one_of_mem_exceptionalImages hS hy, SignType.coe_one, one_mul,
      ← taubesCount_def, ← taubesCount_def] at h

/-- **Disjoint exceptional spheres split off Taubes's count.** If the class `A` has intersection
number zero with each of finitely many pairwise disjoint exceptional images, then adding their
classes to `A` does not change the count. -/
theorem taubesCount_add_sum_embeddedCurveClass {F : Finset (Set X)}
    (hF : ∀ S ∈ F, S ∈ exceptionalImages J BJ) (hd : (F : Set (Set X)).Pairwise Disjoint)
    (hA : ∀ S ∈ F, BJ A (embeddedCurveClass J S) = 0) :
    J.taubesCount hE y (A + ∑ S ∈ F, embeddedCurveClass J S) = J.taubesCount hE y A := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert S F hSF ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hF hA
    rw [Finset.coe_insert, pairwise_insert_of_symm_of_notMem (by simpa using hSF)] at hd
    rw [Finset.sum_insert hSF, add_comm (embeddedCurveClass J S), ← add_assoc,
      taubesCount_add_embeddedCurveClass hF.1, ih hF.2 hd.1 hA.2]
    simp only [map_add, LinearMap.add_apply]
    rw [hA.1, zero_add, HomologicalOrientation.intersectionForm_sum_embeddedCurveClass_eq_zero _ hE
      rfl fun T hT ↦ (hd.2 T hT).symm]

/-- **Removing disjoint exceptional spheres.** If the class `A` has intersection number `-1` with
each of finitely many pairwise disjoint exceptional images, then subtracting their classes from `A`
does not change the count. -/
theorem taubesCount_sub_sum_embeddedCurveClass {F : Finset (Set X)}
    (hF : ∀ S ∈ F, S ∈ exceptionalImages J BJ) (hd : (F : Set (Set X)).Pairwise Disjoint)
    (hA : ∀ S ∈ F, BJ A (embeddedCurveClass J S) = -1) :
    J.taubesCount hE y (A - ∑ S ∈ F, embeddedCurveClass J S) = J.taubesCount hE y A := by
  rw [← taubesCount_add_sum_embeddedCurveClass hF hd fun S hS ↦ ?_, sub_add_cancel]
  simp only [map_sub, LinearMap.sub_apply]
  rw [hA S hS,
    HomologicalOrientation.intersectionForm_sum_embeddedCurveClass_eq_of_mem _ hE rfl hd hS,
    apply_self_eq_neg_one_of_mem_exceptionalImages (hF S hS), sub_self]

/-- **Disjoint exceptional spheres are counted once.** If a closed two-form tames `J`, the count
without points in the class of a union of finitely many pairwise disjoint exceptional images is
`1`. -/
theorem taubesCount_sum_embeddedCurveClass_eq_one [IsEmpty P] {σ : closedForms I X 2}
    (hσ : SmoothTwoForm.Tames σ.val J) {F : Finset (Set X)}
    (hF : ∀ S ∈ F, S ∈ exceptionalImages J BJ) (hd : (F : Set (Set X)).Pairwise Disjoint) :
    J.taubesCount hE y (∑ S ∈ F, embeddedCurveClass J S) = 1 := by
  rw [← zero_add (∑ S ∈ F, embeddedCurveClass J S),
    taubesCount_add_sum_embeddedCurveClass hF hd fun S _ ↦ by
      simp only [map_zero, LinearMap.zero_apply],
    taubesCount_zero_of_isEmpty hσ]

/-! ### Curves meeting the class negatively -/

/-- **Curves meeting a contributing configuration negatively.** Let `l` be a configuration of
embedded pseudoholomorphic curves in the class `A`, and let `A · [S] < 0`, so that `S` is a
component of `l`. If `S`, with its multiplicity in `l`, has nonzero weight in the count through the
points, then `S` is an exceptional image, its multiplicity is one, and `A · [S] = -1`. The weights
of the other components do not matter, nor whether the signed contributions of the configurations to
the count cancel. -/
theorem mem_exceptionalImages_of_mem_embeddedCurveConfigurations {l : Set X →₀ ℕ}
    (hl : l ∈ embeddedCurveConfigurations J A)
    (hw : S ∈ l.support →
      embeddedCurveWeight J hE BJ (fun S ↦ J.pointIncidenceSign hE y S) S (l S) ≠ 0)
    (hS : BJ A (embeddedCurveClass J S) < 0) :
    S ∈ exceptionalImages J BJ ∧ l S = 1 ∧ BJ A (embeddedCurveClass J S) = -1 := by
  have hlS : l S ≠ 0 := fun h0 ↦ hS.not_ge <| apply_nonneg_of_mem_compatibleConfigurations
    (fun T _ hTS ↦ J.intersectionForm_embeddedCurveClass_nonneg hE hTS)
    (embeddedCurveConfigurations_def (J := J) A ▸ hl) h0
  have hAS : BJ A (embeddedCurveClass J S) =
      l S * BJ (embeddedCurveClass J S) (embeddedCurveClass J S) :=
    HomologicalOrientation.intersectionForm_eq_mul_of_mem_embeddedCurveConfigurations _ hE rfl hl
      (Finsupp.mem_support_iff.2 hlS)
  obtain ⟨hSe, h1⟩ := mem_exceptionalImages_of_embeddedCurveWeight_ne_zero hlS
    (hw (Finsupp.mem_support_iff.2 hlS))
    (neg_of_mul_neg_right (hAS ▸ hS) (Int.natCast_nonneg _))
  refine ⟨hSe, h1, ?_⟩
  rw [hAS, h1, apply_self_eq_neg_one_of_mem_exceptionalImages hSe]
  norm_num

/-- **Only exceptional spheres meet a class of nonzero count negatively.** If the count of `A` is
nonzero and `A · [S] < 0`, then `S` is an exceptional image and `A · [S] = -1`. -/
theorem mem_exceptionalImages_of_taubesCount_ne_zero (h : J.taubesCount hE y A ≠ 0)
    (hS : BJ A (embeddedCurveClass J S) < 0) :
    S ∈ exceptionalImages J BJ ∧ BJ A (embeddedCurveClass J S) = -1 := by
  rw [taubesCount_def] at h
  obtain ⟨l, hl, hw⟩ := exists_mem_pointConfigurations_of_pointConfigurationCount_ne_zero h
  exact (mem_exceptionalImages_of_mem_embeddedCurveConfigurations
    (embeddedCurveConfigurations_def (J := J) A ▸ pointConfigurations_subset hl) (hw S)
    hS).imp_right And.right

/-- **Reduction to a class meeting every curve nonnegatively.** If the count of `A` is nonzero, then
finitely many exceptional images `S` satisfy `A · [S] = -1`, and they are pairwise disjoint.
Subtracting their classes from `A` does not change the count, and the resulting class has
nonnegative intersection number with every embedded pseudoholomorphic image. (The class of any other
subset is `0`.) -/
theorem exists_finset_taubesCount_sub_sum_eq (h : J.taubesCount hE y A ≠ 0) :
    ∃ F : Finset (Set X),
      (∀ S, S ∈ F ↔ S ∈ exceptionalImages J BJ ∧ BJ A (embeddedCurveClass J S) = -1) ∧
      (F : Set (Set X)).Pairwise Disjoint ∧
      J.taubesCount hE y (A - ∑ S ∈ F, embeddedCurveClass J S) = J.taubesCount hE y A ∧
      ∀ T, 0 ≤ BJ (A - ∑ S ∈ F, embeddedCurveClass J S) (embeddedCurveClass J T) := by
  classical
  obtain ⟨l, hl, hw⟩ := exists_mem_pointConfigurations_of_pointConfigurationCount_ne_zero
    ((taubesCount_def J hE y A).symm.trans_ne h)
  have hl' : l ∈ embeddedCurveConfigurations J A :=
    embeddedCurveConfigurations_def (J := J) A ▸ pointConfigurations_subset hl
  replace hl := pointConfigurations_subset hl
  have hneg (S : Set X) (hS : BJ A (embeddedCurveClass J S) < 0) :=
    mem_exceptionalImages_of_mem_embeddedCurveConfigurations hl' (hw S) hS
  -- The spheres to remove are the components of `l` which meet `A` negatively.
  let F := l.support.filter fun S ↦ BJ A (embeddedCurveClass J S) = -1
  have hF (S : Set X) :
      S ∈ F ↔ S ∈ exceptionalImages J BJ ∧ BJ A (embeddedCurveClass J S) = -1 := by
    refine ⟨fun hS ↦ ?_, fun hS ↦ Finset.mem_filter.2 ⟨?_, hS.2⟩⟩
    · have hS := (Finset.mem_filter.1 hS).2
      exact ⟨(hneg S (by omega)).1, hS⟩
    · simp [(hneg S (by omega)).2.1]
  have hFl : F ⊆ l.support := Finset.filter_subset _ _
  have hd : (F : Set (Set X)).Pairwise Disjoint :=
    (mem_compatibleConfigurations.1 hl).2.1.mono (mod_cast hFl)
  refine ⟨F, hF, hd, taubesCount_sub_sum_embeddedCurveClass (fun S hS ↦ ((hF S).1 hS).1) hd
    fun S hS ↦ ((hF S).1 hS).2, fun T ↦ ?_⟩
  -- The other components of `l` meet `T` nonnegatively.
  have hsum : BJ (A - ∑ S ∈ F, embeddedCurveClass J S) (embeddedCurveClass J T) =
      ∑ S ∈ l.support \ F, (l S : ℤ) * BJ (embeddedCurveClass J S) (embeddedCurveClass J T) := by
    simp only [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
    rw [apply_eq_sum_of_mem_compatibleConfigurations hl, ← Finset.sum_sdiff hFl, add_sub_assoc,
      add_eq_left, sub_eq_zero]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(hneg S (by have := ((hF S).1 hS).2; omega)).2.1, Nat.cast_one, one_mul]
  rw [hsum]
  refine Finset.sum_nonneg fun S hS ↦ mul_nonneg (Int.natCast_nonneg _) ?_
  obtain ⟨hSl, hSF⟩ := Finset.mem_sdiff.1 hS
  obtain rfl | hST := eq_or_ne S T
  · by_contra! hlt
    have hAS : BJ A (embeddedCurveClass J S) =
        l S * BJ (embeddedCurveClass J S) (embeddedCurveClass J S) :=
      HomologicalOrientation.intersectionForm_eq_mul_of_mem_embeddedCurveConfigurations _ hE rfl hl'
        hSl
    have := hneg S (hAS ▸ mul_neg_of_pos_of_neg
      (mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hSl)) hlt)
    exact hSF ((hF S).2 ⟨this.1, this.2.2⟩)
  · exact J.intersectionForm_embeddedCurveClass_nonneg hE hST

end TauCeti.SmoothAlmostComplexStructure
