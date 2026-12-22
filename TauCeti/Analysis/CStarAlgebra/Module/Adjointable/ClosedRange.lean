/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Range
public import TauCeti.Analysis.CStarAlgebra.Module.Complemented.Basic

/-!
# Closed range for adjointable maps of Hilbert C⋆-modules

If an adjointable map has closed range, both its range and the range of its adjoint
split orthogonally. Restricting the codomain to the range preserves adjointability
even before we know that the range inclusion has an adjoint.

The theorem `isClosed_range_adjoint_iff` transfers closedness between a map and its adjoint.
The bounded generalized inverse `moorePenroseInverse` gives the orthogonal projections
onto their ranges by composition in the two orders. Both products are star projections,
and `eq_moorePenroseInverse` gives uniqueness from the four Penrose equations.
For right Hilbert modules, take
the opposite algebra as coefficient algebra.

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
  let U : AdjointableMap A T.rangeSubmodule T.rangeSubmodule := ↑hu.unit⁻¹
  refine ⟨S.adjoint.comp U, fun y ↦ ?_, fun y ↦ ?_⟩
  · have h : S.comp (S.adjoint.comp U) = .id A T.rangeSubmodule := by
      rw [← comp_assoc, ← mul_def, IsUnit.mul_val_inv, one_def]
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

/-- The product of `T` and its generalized inverse projects onto the range of `T`. -/
theorem apply_moorePenroseInverse_apply (y : F) :
    T (T.moorePenroseInverse hT y) =
      (isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range hT).starProjection y :=
  ((T.exists_moorePenroseInverse hT).choose_spec y).1

theorem moorePenroseInverse_apply_mem (y : F) :
    T.moorePenroseInverse hT y ∈ T.adjoint.rangeSubmodule :=
  ((T.exists_moorePenroseInverse hT).choose_spec y).2

@[simp]
theorem comp_moorePenroseInverse_comp_self :
    T.comp ((T.moorePenroseInverse hT).comp T) = T := by
  ext x
  rw [comp_apply, comp_apply, apply_moorePenroseInverse_apply]
  exact CStarSubmodule.IsOrthogonallyComplemented.starProjection_apply_of_mem _
    (mem_rangeSubmodule.mpr (Set.mem_range_self x))

/-- In the reverse order the product projects onto the range of the adjoint. -/
theorem moorePenroseInverse_apply_apply (x : E) :
    T.moorePenroseInverse hT (T x) =
    (isOrthogonallyComplemented_rangeSubmodule_adjoint_of_isClosed_range hT).starProjection x := by
  symm
  apply CStarSubmodule.IsOrthogonallyComplemented.eq_starProjection_of_mem_orthogonal
    _ (T.moorePenroseInverse_apply_mem hT _)
  rw [← kerSubmodule_eq_orthogonal_rangeSubmodule_adjoint, mem_kerSubmodule, map_sub,
    sub_eq_zero]
  simpa only [comp_apply] using (DFunLike.congr_fun
    (T.comp_moorePenroseInverse_comp_self hT) x).symm

@[simp]
theorem moorePenroseInverse_comp_self_comp :
    (T.moorePenroseInverse hT).comp (T.comp (T.moorePenroseInverse hT)) =
      T.moorePenroseInverse hT := by
  ext y
  rw [comp_apply, comp_apply, moorePenroseInverse_apply_apply]
  exact CStarSubmodule.IsOrthogonallyComplemented.starProjection_apply_of_mem _
    (T.moorePenroseInverse_apply_mem hT y)

omit [CompleteSpace E] in
private theorem isStarProjection_of_apply_eq_starProjection {P : AdjointableMap A E E}
    {M : CStarSubmodule A E} (hM : M.IsOrthogonallyComplemented)
    (h : ∀ x, P x = hM.starProjection x) : IsStarProjection P := by
  apply isStarProjection_iff_forall_inner.mpr
  intro x y
  rw [h, h, ← sub_eq_zero, ← CStarModule.inner_sub_right]
  exact CStarSubmodule.inner_right_of_mem_orthogonal (hM.starProjection_apply_mem x)
    (hM.sub_starProjection_mem_orthogonal y)

/-- The product with the inverse on the right is a star projection onto the range. -/
theorem isStarProjection_comp_moorePenroseInverse :
    IsStarProjection (T.comp (T.moorePenroseInverse hT)) :=
  isStarProjection_of_apply_eq_starProjection
    (isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range hT)
    (fun y ↦ by rw [comp_apply, apply_moorePenroseInverse_apply])

/-- The product with the inverse on the left is a star projection onto the adjoint range. -/
theorem isStarProjection_moorePenroseInverse_comp :
    IsStarProjection ((T.moorePenroseInverse hT).comp T) :=
  isStarProjection_of_apply_eq_starProjection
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

/-- The generalized inverse vanishes precisely on the kernel of the adjoint. -/
@[simp]
theorem moorePenroseInverse_apply_eq_zero_iff {y : F} :
    T.moorePenroseInverse hT y = 0 ↔ T.adjoint y = 0 := by
  have hc := isOrthogonallyComplemented_rangeSubmodule_of_isClosed_range hT
  rw [moorePenroseInverse_apply_eq_iff, map_zero, eq_comm, hc.starProjection_apply_eq_zero_iff,
    ← kerSubmodule_adjoint_eq_orthogonal_rangeSubmodule, mem_kerSubmodule]
  exact and_iff_left T.adjoint.rangeSubmodule.zero_mem

end GeneralizedInverse

end TauCeti.AdjointableMap
