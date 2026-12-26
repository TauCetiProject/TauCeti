/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Range
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.GeneralizedInverse.Core
import TauCeti.Analysis.Normed.Operator.GeneralizedInverse.Characterization

/-!
# Closed range for adjointable maps of Hilbert C⋆-modules

If an adjointable map has closed range, both its range and the range of its adjoint
split orthogonally.

The theorem `isClosed_range_adjoint_iff` transfers closedness between a map and its adjoint.
The bounded generalized inverse `moorePenroseInverse` gives the orthogonal projections
onto their ranges by composition in the two orders. Both products are star projections,
and `eq_moorePenroseInverse` gives uniqueness from the four Penrose equations.
The inverse commutes with adjoints (`adjoint_moorePenroseInverse`) and has the kernel
and range of the adjoint. Its range is closed (`isClosed_range_moorePenroseInverse`),
so taking the inverse twice recovers the original map
(`moorePenroseInverse_moorePenroseInverse`). The theorem `toContinuousLinearMap_moorePenroseInverse`
identifies its underlying map with the generalized inverse for the orthogonal splittings.
For right Hilbert modules, take the opposite algebra as coefficient algebra.

## References

* E. C. Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 3,
  Theorem 3.2.
-/

public section

namespace TauCeti.AdjointableMap

variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]

variable [StarOrderedRing A] [CompleteSpace E] [CompleteSpace F]
  {T : AdjointableMap A E F}

-- For S the restriction onto the range, S* (S S*)⁻¹ selects a preimage in the range of T*.
private theorem exists_range_section (hT : IsClosed (Set.range T)) :
    ∃ R : AdjointableMap A T.rangeSubmodule E,
      (∀ y : T.rangeSubmodule, T (R y) = y) ∧ ∀ y, R y ∈ T.adjoint.rangeSubmodule := by
  have hc : IsClosed (T.rangeSubmodule : Set F) := by rwa [coe_rangeSubmodule]
  let : CompleteSpace T.rangeSubmodule := hc.completeSpace_coe
  let S := T.rangeRestrict
  have hu := (isStrictlyPositive_self_comp_adjoint_iff_surjective.mpr
    T.surjective_rangeRestrict).isUnit
  obtain ⟨U, h⟩ := hu.exists_right_inv
  refine ⟨S.adjoint.comp U, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [mul_def, comp_assoc, one_def] at h
    simpa only [S, comp_apply, coe_rangeRestrict_apply, id_apply] using
      congrArg Subtype.val (DFunLike.congr_fun h y)
  · rw [comp_apply, mem_rangeSubmodule, adjoint_rangeRestrict_apply]
    exact Set.mem_range_self _

/-- For `T` of closed range, the range of `T*` splits orthogonally in the domain of `T`. -/
theorem isOrthogonallyComplemented_rangeSubmodule_adjoint_of_isClosed_range
    (hT : IsClosed (Set.range T)) : T.adjoint.rangeSubmodule.IsOrthogonallyComplemented := by
  obtain ⟨R, hR, hm⟩ := exists_range_section hT
  refine CStarSubmodule.isOrthogonallyComplemented_iff_exists_add.mpr fun x ↦
    ⟨_, hm (T.rangeRestrict x), x - R (T.rangeRestrict x), ?_, add_sub_cancel ..⟩
  rw [← kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint, mem_kerSubmodule, map_sub,
    hR, coe_rangeRestrict_apply, sub_self]

/-- The closed-range theorem for adjointable maps of Hilbert C⋆-modules. -/
theorem isClosed_range_adjoint_iff :
    IsClosed (Set.range T.adjoint) ↔ IsClosed (Set.range T) := by
  constructor
  · intro h
    simpa only [adjoint_adjoint, coe_rangeSubmodule] using
      (isOrthogonallyComplemented_rangeSubmodule_adjoint_of_isClosed_range h).isClosed
  · intro h
    rw [← coe_rangeSubmodule]
    exact (isOrthogonallyComplemented_rangeSubmodule_adjoint_of_isClosed_range h).isClosed

/-- A closed range of an adjointable operator splits orthogonally in the codomain. -/
theorem isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range
    (hT : IsClosed (Set.range T)) : T.rangeSubmodule.IsOrthogonallyComplemented := by
  simpa only [adjoint_adjoint] using
    isOrthogonallyComplemented_rangeSubmodule_adjoint_of_isClosed_range
      (isClosed_range_adjoint_iff.mpr hT)

/-- For closed range, the orthogonal complement of the kernel is exactly the range
of the adjoint. -/
theorem orthogonal_kerSubmodule_of_isClosed_range (hT : IsClosed (Set.range T)) :
    T.kerSubmodule.orthogonal = T.adjoint.rangeSubmodule := by
  rw [kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint]
  have hc := isOrthogonallyComplemented_rangeSubmodule_adjoint_of_isClosed_range hT
  exact hc.orthogonal_orthogonal

/-- For closed range, the range is the orthogonal complement of the adjoint kernel. -/
theorem orthogonal_kerSubmodule_adjoint_of_isClosed_range (hT : IsClosed (Set.range T)) :
    T.adjoint.kerSubmodule.orthogonal = T.rangeSubmodule := by
  simpa only [adjoint_adjoint] using
    orthogonal_kerSubmodule_of_isClosed_range (isClosed_range_adjoint_iff.mpr hT)

section GeneralizedInverse

variable (T) (hT : IsClosed (Set.range T))

private theorem exists_moorePenroseInverse :
    ∃ G : AdjointableMap A F E, ∀ y,
      T (G y) = (isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range hT).starProjection y ∧
        G y ∈ T.adjoint.rangeSubmodule := by
  obtain ⟨R, hR, hm⟩ := exists_range_section hT
  have hc := isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range hT
  let i : AdjointableMap A T.rangeSubmodule F :=
    ⟨T.rangeSubmodule.subtypeL, hc.orthogonalProjectionOnto,
      CStarModule.isAdjointPair_inner_iff.mp hc.isAdjointPair_subtypeL_orthogonalProjectionOnto⟩
  refine ⟨R.comp i.adjoint, fun y ↦ ?_⟩
  rw [comp_apply]
  refine ⟨?_, hm _⟩
  rw [hR]
  simp only [i, adjoint_mk_apply, hc.coe_orthogonalProjectionOnto_apply]

/-- The Moore–Penrose inverse of a closed-range adjointable map. It inverts `T` on the
orthogonal complement of its kernel and vanishes on the orthogonal complement of its range. -/
noncomputable def moorePenroseInverse : AdjointableMap A F E :=
  (T.exists_moorePenroseInverse hT).choose

include hT in
/-- The adjoint range complements the kernel of the underlying continuous linear map. -/
theorem isTopCompl_ker_rangeSubmodule_adjoint_of_isClosed_range :
    T.toContinuousLinearMap.ker.IsTopCompl T.adjoint.rangeSubmodule.toSubmodule := by
  rw [← toSubmodule_kerSubmodule, kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint]
  exact (isOrthogonallyComplemented_rangeSubmodule_adjoint_of_isClosed_range hT).isTopCompl.symm

include hT in
/-- The range of the underlying continuous linear map splits along its orthogonal complement. -/
theorem isTopCompl_range_orthogonal_of_isClosed_range :
    T.toContinuousLinearMap.range.IsTopCompl T.rangeSubmodule.orthogonal.toSubmodule := by
  rw [← toSubmodule_rangeSubmodule]
  exact (isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range hT).isTopCompl

include hT in
/-- The orthogonal splittings give a continuous generalized inverse. -/
theorem hasGeneralizedInverse_of_isClosed_range :
    T.toContinuousLinearMap.HasGeneralizedInverse :=
  ContinuousLinearMap.hasGeneralizedInverse_iff_closedComplemented.mpr
    ⟨(T.isTopCompl_ker_rangeSubmodule_adjoint_of_isClosed_range hT).closedComplemented,
      (T.isTopCompl_range_orthogonal_of_isClosed_range hT).closedComplemented⟩

/-- Forgetting adjointability gives the generalized inverse for the orthogonal splittings. -/
theorem toContinuousLinearMap_moorePenroseInverse :
    (T.moorePenroseInverse hT).toContinuousLinearMap =
      (T.hasGeneralizedInverse_of_isClosed_range hT).generalizedInverse
        (T.isTopCompl_ker_rangeSubmodule_adjoint_of_isClosed_range hT)
        (T.isTopCompl_range_orthogonal_of_isClosed_range hT).symm := by
  ext y
  obtain ⟨hy, hm⟩ := (T.exists_moorePenroseInverse hT).choose_spec y
  apply LinearMap.injOn_of_disjoint_ker Set.Subset.rfl
    (T.isTopCompl_ker_rangeSubmodule_adjoint_of_isClosed_range hT).symm.isCompl.disjoint hm
    (ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse_apply_mem _ _ _ _)
  rw [ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.HasGeneralizedInverse.apply_generalizedInverse_apply,
    toContinuousLinearMap_apply]
  simpa only [CStarSubmodule.IsOrthogonallyComplemented.starProjection_eq_projectionL,
    toSubmodule_rangeSubmodule] using hy

/-- The product of `T` and its generalized inverse projects onto the range of `T`. -/
@[simp]
theorem apply_moorePenroseInverse_apply (y : F) :
    T (T.moorePenroseInverse hT y) =
      (isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range hT).starProjection y :=
  ((T.exists_moorePenroseInverse hT).choose_spec y).1

/-- In the reverse order the product projects onto the range of the adjoint. -/
@[simp]
theorem moorePenroseInverse_apply_apply (x : E) :
    T.moorePenroseInverse hT (T x) =
    (isOrthogonallyComplemented_rangeSubmodule_adjoint_of_isClosed_range hT).starProjection x := by
  rw [← toContinuousLinearMap_apply, ← toContinuousLinearMap_apply T,
    toContinuousLinearMap_moorePenroseInverse,
    ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse_apply_apply,
    CStarSubmodule.IsOrthogonallyComplemented.starProjection_eq_projectionL]
  simp only [← toSubmodule_kerSubmodule, kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint]

/-- The first Penrose equation for the Moore–Penrose inverse `G` of `T` is `T G T = T`. -/
@[simp]
theorem comp_moorePenroseInverse_comp_self :
    T.comp ((T.moorePenroseInverse hT).comp T) = T := by
  apply toContinuousLinearMap_injective
  rw [toContinuousLinearMap_comp, toContinuousLinearMap_comp,
    toContinuousLinearMap_moorePenroseInverse]
  exact (ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse_spec _ _ _).1

/-- The second Penrose equation for the Moore–Penrose inverse `G` of `T` is `G T G = G`. -/
@[simp]
theorem moorePenroseInverse_comp_self_comp :
    (T.moorePenroseInverse hT).comp (T.comp (T.moorePenroseInverse hT)) =
      T.moorePenroseInverse hT := by
  apply toContinuousLinearMap_injective
  rw [toContinuousLinearMap_comp, toContinuousLinearMap_comp,
    toContinuousLinearMap_moorePenroseInverse]
  exact (ContinuousLinearMap.HasGeneralizedInverse.generalizedInverse_spec _ _ _).2.1

/-- The inverse has the same range as the adjoint. -/
@[simp]
theorem rangeSubmodule_moorePenroseInverse :
    (T.moorePenroseInverse hT).rangeSubmodule = T.adjoint.rangeSubmodule := by
  apply CStarSubmodule.toSubmodule_injective
  rw [toSubmodule_rangeSubmodule, toContinuousLinearMap_moorePenroseInverse]
  exact ContinuousLinearMap.HasGeneralizedInverse.range_generalizedInverse _ _ _

/-- The Moore–Penrose inverse has closed range. -/
theorem isClosed_range_moorePenroseInverse :
    IsClosed (Set.range (T.moorePenroseInverse hT)) := by
  rw [← coe_rangeSubmodule, rangeSubmodule_moorePenroseInverse, coe_rangeSubmodule]
  exact isClosed_range_adjoint_iff.mpr hT

theorem moorePenroseInverse_apply_mem (y : F) :
    T.moorePenroseInverse hT y ∈ T.adjoint.rangeSubmodule :=
  ((T.exists_moorePenroseInverse hT).choose_spec y).2

/-- The inverse has the same kernel as the adjoint. -/
@[simp]
theorem kerSubmodule_moorePenroseInverse :
    (T.moorePenroseInverse hT).kerSubmodule = T.adjoint.kerSubmodule := by
  apply CStarSubmodule.toSubmodule_injective
  rw [toSubmodule_kerSubmodule, toContinuousLinearMap_moorePenroseInverse,
    kerSubmodule_adjoint_eq_orthogonal_rangeSubmodule]
  exact ContinuousLinearMap.HasGeneralizedInverse.ker_generalizedInverse _ _ _

/-- The product with the inverse on the right is a star projection onto the range. -/
theorem isStarProjection_comp_moorePenroseInverse :
    IsStarProjection (T.comp (T.moorePenroseInverse hT)) :=
  CStarSubmodule.IsOrthogonallyComplemented.isStarProjection_of_forall_apply_eq
    (isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range hT)
    (fun y ↦ by rw [comp_apply, apply_moorePenroseInverse_apply])

/-- The product with the inverse on the left is a star projection onto the adjoint range. -/
theorem isStarProjection_moorePenroseInverse_comp :
    IsStarProjection ((T.moorePenroseInverse hT).comp T) :=
  CStarSubmodule.IsOrthogonallyComplemented.isStarProjection_of_forall_apply_eq
    (isOrthogonallyComplemented_rangeSubmodule_adjoint_of_isClosed_range hT)
    (fun x ↦ by rw [comp_apply, moorePenroseInverse_apply_apply])

/-- The generalized inverse sends `y` to the unique vector in the range of the adjoint
whose image is the orthogonal projection of `y` onto the range. -/
theorem moorePenroseInverse_apply_eq_iff {y : F} {x : E} :
    T.moorePenroseInverse hT y = x ↔
      T x = (isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range hT).starProjection y ∧
        x ∈ T.adjoint.rangeSubmodule := by
  constructor
  · rintro rfl
    exact ⟨T.apply_moorePenroseInverse_apply hT y, T.moorePenroseInverse_apply_mem hT y⟩
  rintro ⟨hx, hm⟩
  have he := DFunLike.congr_fun (T.moorePenroseInverse_comp_self_comp hT) y
  simp only [comp_apply, apply_moorePenroseInverse_apply, ← hx] at he
  rw [moorePenroseInverse_apply_apply] at he
  exact he.symm.trans (CStarSubmodule.IsOrthogonallyComplemented.starProjection_apply_of_mem _ hm)

/-- The four Penrose equations uniquely determine the Moore–Penrose inverse. -/
theorem eq_moorePenroseInverse {G : AdjointableMap A F E}
    (hTGT : T.comp (G.comp T) = T) (hGTG : G.comp (T.comp G) = G)
    (hTG : IsSelfAdjoint (T.comp G)) (hGT : IsSelfAdjoint (G.comp T)) :
    G = T.moorePenroseInverse hT := by
  ext y
  symm
  apply (T.moorePenroseInverse_apply_eq_iff hT).mpr
  constructor
  · symm
    apply CStarSubmodule.IsOrthogonallyComplemented.eq_starProjection_of_mem_orthogonal
      _ (mem_rangeSubmodule.mpr (Set.mem_range_self _))
    rw [← kerSubmodule_adjoint_eq_orthogonal_rangeSubmodule, mem_kerSubmodule, map_sub,
      sub_eq_zero, ← comp_apply T G, ← comp_apply, ← isSelfAdjoint_iff_adjoint_eq.mp hTG,
      ← adjoint_comp, comp_assoc, hTGT]
  · rw [mem_rangeSubmodule]
    refine ⟨G.adjoint (G y), ?_⟩
    rw [← comp_apply, ← adjoint_comp, isSelfAdjoint_iff_adjoint_eq.mp hGT, ← comp_apply,
      comp_assoc, hGTG]

/-- Taking the Moore–Penrose inverse twice recovers the original map. -/
@[simp]
theorem moorePenroseInverse_moorePenroseInverse :
    (T.moorePenroseInverse hT).moorePenroseInverse
      (T.isClosed_range_moorePenroseInverse hT) = T := by
  symm
  exact eq_moorePenroseInverse _ _ (T.moorePenroseInverse_comp_self_comp hT)
    (T.comp_moorePenroseInverse_comp_self hT)
    (T.isStarProjection_moorePenroseInverse_comp hT).isSelfAdjoint
    (T.isStarProjection_comp_moorePenroseInverse hT).isSelfAdjoint

/-- The generalized inverse vanishes precisely on the kernel of the adjoint. -/
@[simp]
theorem moorePenroseInverse_apply_eq_zero_iff {y : F} :
    T.moorePenroseInverse hT y = 0 ↔ T.adjoint y = 0 := by
  rw [← mem_kerSubmodule, kerSubmodule_moorePenroseInverse, mem_kerSubmodule]

/-- Taking the Moore–Penrose inverse commutes with taking adjoints. -/
@[simp]
theorem adjoint_moorePenroseInverse :
    (T.moorePenroseInverse hT).adjoint =
      T.adjoint.moorePenroseInverse (isClosed_range_adjoint_iff.mpr hT) := by
  apply eq_moorePenroseInverse
  · simpa only [adjoint_comp, comp_assoc] using
      congrArg adjoint (T.comp_moorePenroseInverse_comp_self hT)
  · simpa only [adjoint_comp, comp_assoc] using
      congrArg adjoint (T.moorePenroseInverse_comp_self_comp hT)
  · rw [← adjoint_comp, ← star_eq_adjoint, IsSelfAdjoint.star_iff]
    exact (T.isStarProjection_moorePenroseInverse_comp hT).isSelfAdjoint
  · rw [← adjoint_comp, ← star_eq_adjoint, IsSelfAdjoint.star_iff]
    exact (T.isStarProjection_comp_moorePenroseInverse hT).isSelfAdjoint

end GeneralizedInverse

end TauCeti.AdjointableMap
