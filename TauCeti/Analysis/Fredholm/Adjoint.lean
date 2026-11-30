/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Adjoints of Fredholm operators

This file proves the closed-range theorem for adjoints on Hilbert spaces and applies it to
Fredholm operators. If a continuous linear map has closed range, then its adjoint has range
equal to the orthogonal complement of the original kernel. Consequently, an operator and its
adjoint have rank at most `n` together, and taking adjoints preserves Fredholm operators and
negates their index.

The proof restricts an operator with closed range to a continuous linear equivalence from the
orthogonal complement of its kernel onto its range. The adjoint of this equivalence is
surjective, which removes the closure from Mathlib's general identity
`T.orthogonal_ker : T.kerᗮ = T†.range.topologicalClosure`.

## Main declarations

* `ContinuousLinearMap.orthogonalKerEquivRange`: the restriction of a closed-range
  operator to the orthogonal complement of its kernel.
* `ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range`: the
  closed-range theorem for adjoints.
* `ContinuousLinearMap.range_eq_orthogonal_ker_adjoint_of_isClosed_range`: a closed range is the
  orthogonal complement of the adjoint kernel.
* `ContinuousLinearMap.orthogonalQuasiInverse`,
  `ContinuousLinearMap.orthogonalQuasiInverse_comp_self`,
  `ContinuousLinearMap.self_comp_orthogonalQuasiInverse`,
  `ContinuousLinearMap.isMoorePenroseInverse_orthogonalQuasiInverse`, and
  `ContinuousLinearMap.adjoint_orthogonalQuasiInverse`: the canonical orthogonal quasi-inverse
  of a closed-range operator, its orthogonal-projection products, its Moore–Penrose
  characterization, and adjoint compatibility.
* `ContinuousLinearMap.isClosed_range_of_forall_exists_mem_ker_norm_sub_le`: an operator has
  closed range if every vector lies within `C ‖T x‖` of its kernel.
* `ContinuousLinearMap.isClosed_range_adjoint_iff`: an operator has closed range if and
  only if its adjoint does.
* `ContinuousLinearMap.range_adjoint_comp_self_of_isClosed_range` and
  `ContinuousLinearMap.range_adjoint_comp_self_eq_orthogonal_ker_of_isClosed_range`: for a
  closed-range operator, `range (T† ∘L T) = range (T†) = (ker T)ᗮ`.
* `ContinuousLinearMap.isClosed_range_adjoint_comp_self_iff` and
  `ContinuousLinearMap.isClosed_range_self_comp_adjoint_iff`: `T† ∘L T` (or `T ∘L T†`) has closed
  range if and only if `T` does.
* `ContinuousLinearMap.isTopCompl_range_ker_adjoint`,
  `ContinuousLinearMap.projectionOntoL_range_ker_adjoint_eq_orthogonalProjectionOnto`, and
  `ContinuousLinearMap.projectionOntoL_ker_adjoint_range_eq_orthogonalProjectionOnto`: the range of
  a closed-range operator and the kernel of its adjoint are topological complements whose
  associated projections agree with the Hilbert-space orthogonal projections.
* `ContinuousLinearMap.rank_adjoint_le_iff`: an operator has rank at most `n` if and only if
  its adjoint does.
* `ContinuousLinearMap.IsFredholm.adjoint`: the adjoint of a Fredholm operator is Fredholm.
* `ContinuousLinearMap.index_adjoint`: taking the adjoint negates the Fredholm index.
* `ContinuousLinearMap.IsFredholm.isInvertible_of_index_eq_zero`: a Fredholm operator of index
  zero is invertible as soon as it or its adjoint has trivial kernel.

The argument and index convention follow McDuff--Salamon,
*J-holomorphic Curves and Symplectic Topology*, Appendix A.1.
-/

public section

namespace TauCeti

open Module
open scoped InnerProduct

variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable [NormedAddCommGroup F]

section

section Restriction

variable [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The restriction of a closed-range operator to the orthogonal complement of its kernel is a
continuous linear equivalence onto its range. -/
noncomputable def _root_.ContinuousLinearMap.orthogonalKerEquivRange (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ ≃L[𝕜]
      LinearMap.range (T : E →ₗ[𝕜] F) := by
  let K := LinearMap.ker (T : E →ₗ[𝕜] F)
  let R := LinearMap.range (T : E →ₗ[𝕜] F)
  letI : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  letI : CompleteSpace R := hT.completeSpace_coe
  exact (LinearMap.kerComplementEquivRange (T : E →ₗ[𝕜] F)
    K.isCompl_orthogonal.symm).toContinuousLinearEquivOfContinuous
      ((T.continuous.comp continuous_subtypeVal).subtype_mk _)

/-- The closed-range restriction equivalence acts by the original operator. -/
@[simp]
theorem _root_.ContinuousLinearMap.orthogonalKerEquivRange_apply (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    (x : (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ) : (ContinuousLinearMap.orthogonalKerEquivRange T hT x :
      F) = T x := by
  let : CompleteSpace (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ :=
    (LinearMap.ker (T : E →ₗ[𝕜] F)).isClosed_orthogonal.completeSpace_coe
  let : CompleteSpace (LinearMap.range (T : E →ₗ[𝕜] F)) :=
    hT.completeSpace_coe
  let e := LinearMap.kerComplementEquivRange (T : E →ₗ[𝕜] F)
    (LinearMap.ker (T : E →ₗ[𝕜] F)).isCompl_orthogonal.symm
  let he : Continuous e :=
    (T.continuous.comp continuous_subtypeVal).subtype_mk _
  -- Expose the `LinearEquiv` underlying the continuous wrapper so its application lemma applies.
  change ((e.toContinuousLinearEquivOfContinuous he x :
    LinearMap.range (T : E →ₗ[𝕜] F)) : F) = T x
  rw [LinearEquiv.coeFn_toContinuousLinearEquivOfContinuous]
  exact LinearMap.kerComplementEquivRange_apply_coe _ _ x

/-- Applying a closed-range operator to the inverse of its orthogonal-kernel restriction
recovers the given range element. -/
@[simp]
theorem _root_.ContinuousLinearMap.orthogonalKerEquivRange_symm_apply (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    (y : LinearMap.range (T : E →ₗ[𝕜] F)) :
    T ((ContinuousLinearMap.orthogonalKerEquivRange T hT).symm y) = (y : F) :=
  (ContinuousLinearMap.orthogonalKerEquivRange_apply T hT _).symm.trans <|
    congr_arg Subtype.val ((ContinuousLinearMap.orthogonalKerEquivRange T hT).apply_symm_apply y)

omit [CompleteSpace F] in
/-- A continuous linear map out of a Hilbert space has closed range as soon as every vector lies
within `C ‖T x‖` of the kernel. -/
theorem _root_.ContinuousLinearMap.isClosed_range_of_forall_exists_mem_ker_norm_sub_le
    (T : E →L[𝕜] F) {C : ℝ}
    (h : ∀ x, ∃ k ∈ LinearMap.ker (T : E →ₗ[𝕜] F), ‖x - k‖ ≤ C * ‖T x‖) :
    IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F) := by
  set K := LinearMap.ker (T : E →ₗ[𝕜] F)
  have : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  -- On `(ker T)ᗮ` the distance to the kernel is the norm, so `T` is bounded below there.
  have hbound (x : Kᗮ) : ‖x‖ ≤ C.toNNReal * ‖(T ∘L Kᗮ.subtypeL) x‖ := by
    obtain ⟨k, hk, hxk⟩ := h x
    have hsq := norm_sub_sq (𝕜 := 𝕜) (x : E) k
    rw [Submodule.inner_left_of_mem_orthogonal hk x.property, map_zero, mul_zero, sub_zero] at hsq
    have hx : ‖(x : E)‖ ≤ ‖(x : E) - k‖ := by
      nlinarith [norm_nonneg (x : E), norm_nonneg k, norm_nonneg ((x : E) - k)]
    exact hx.trans (hxk.trans (mul_le_mul_of_nonneg_right C.le_coe_toNNReal (norm_nonneg _)))
  have hclosed := ((T ∘L Kᗮ.subtypeL).antilipschitz_of_bound hbound).isClosed_range
    (T ∘L Kᗮ.subtypeL).uniformContinuous
  -- `T` and its restriction to `(ker T)ᗮ` have the same range, since `T x = T (Πᗮ x)`.
  convert hclosed using 1
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨Kᗮ.orthogonalProjectionOnto x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [← hx, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ← Submodule.starProjection_apply, ContinuousLinearMap.coe_coe]
  exact congr($(T.comp_starProjection_orthogonal_ker) x)

end Restriction

end

section HilbertCodomain

variable [InnerProductSpace 𝕜 F] [CompleteSpace F]



/-- The adjoint of `T`, restricted to the range of `T` and corestricted to `(ker T)ᗮ`, is
surjective: it *is* the adjoint of the isomorphism `(ker T)ᗮ ≃L range T`, and the adjoint of an
isomorphism is bijective. -/
private theorem _root_.ContinuousLinearMap.codRestrict_domRestrict_adjoint_surjective
    (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    Function.Surjective
      (((T†).domRestrict (LinearMap.range (T : E →ₗ[𝕜] F))).codRestrict
        (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ fun y => T.adjoint_apply_mem_orthogonal_ker y) := by
  set K := LinearMap.ker (T : E →ₗ[𝕜] F) with _
  set R := LinearMap.range (T : E →ₗ[𝕜] F) with _
  set e : Kᗮ ≃L[𝕜] R := ContinuousLinearMap.orthogonalKerEquivRange T hT with he
  have he_apply (x : Kᗮ) : (e x : F) = T (x : E) := by
    simpa only [he] using ContinuousLinearMap.orthogonalKerEquivRange_apply T hT x
  -- Peeling both restriction wrappers off the corestricted adjoint, once and by name.
  have hcoe (y : R) :
      ((((T†).domRestrict R).codRestrict Kᗮ
          (fun y => T.adjoint_apply_mem_orthogonal_ker y)) y : E)
        = (T†) (y : F) :=
    (ContinuousLinearMap.coe_codRestrict_apply _ _ _ y).trans
      (congrFun (ContinuousLinearMap.coe_domRestrict (T†) R) y)
  have hB : ((T†).domRestrict R).codRestrict Kᗮ
    (fun y => T.adjoint_apply_mem_orthogonal_ker y)
      = ((e : Kᗮ →L[𝕜] R)†) :=
    (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun y x => by
      rw [Submodule.coe_inner, hcoe, Submodule.coe_inner, T.adjoint_inner_left,
        ContinuousLinearEquiv.coe_coe, he_apply]
  rw [hB]
  exact e.adjoint_bijective.2

/-- A continuous linear map with closed range has adjoint range equal to the orthogonal
complement of its kernel. -/
theorem _root_.ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    LinearMap.range (T† : F →ₗ[𝕜] E) =
      (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩
    exact T.adjoint_apply_mem_orthogonal_ker y
  · obtain ⟨y, hy⟩ := ContinuousLinearMap.codRestrict_domRestrict_adjoint_surjective T hT ⟨x, hx⟩
    exact ⟨(y : F), congr_arg Subtype.val hy⟩

/-- A continuous linear map with closed range has range equal to the orthogonal complement of
the kernel of its adjoint. -/
theorem _root_.ContinuousLinearMap.range_eq_orthogonal_ker_adjoint_of_isClosed_range
    (T : E →L[𝕜] F) (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    LinearMap.range (T : E →ₗ[𝕜] F) = (LinearMap.ker (T† : F →ₗ[𝕜] E))ᗮ := by
  have : CompleteSpace (LinearMap.range (T : E →ₗ[𝕜] F)) := hT.completeSpace_coe
  rw [← T.orthogonal_range, Submodule.orthogonal_orthogonal]

/-- If a continuous linear map between Hilbert spaces has closed range, then so does its
adjoint. -/
theorem _root_.ContinuousLinearMap.isClosed_range_adjoint_of_isClosed_range (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    IsClosed (LinearMap.range (T† : F →ₗ[𝕜] E) : Set E) := by
  rw [ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range T hT]
  exact (LinearMap.ker (T : E →ₗ[𝕜] F)).isClosed_orthogonal

/-- A continuous linear map between Hilbert spaces has closed range if and only if its adjoint
does. -/
@[simp]
theorem _root_.ContinuousLinearMap.isClosed_range_adjoint_iff (T : E →L[𝕜] F) :
    IsClosed (LinearMap.range (T† : F →ₗ[𝕜] E) : Set E) ↔
      IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F) := by
  constructor
  · intro hT
    simpa using ContinuousLinearMap.isClosed_range_adjoint_of_isClosed_range (T†) hT
  · exact ContinuousLinearMap.isClosed_range_adjoint_of_isClosed_range T

/-- For a closed-range operator between Hilbert spaces, the Gram operator `T† ∘L T` has the same
range as `T†`. -/
theorem _root_.ContinuousLinearMap.range_adjoint_comp_self_of_isClosed_range (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    LinearMap.range ((T† ∘L T : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      LinearMap.range (T† : F →ₗ[𝕜] E) := by
  have : CompleteSpace (LinearMap.range (T : E →ₗ[𝕜] F)) := hT.completeSpace_coe
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    ← (LinearMap.range (T : E →ₗ[𝕜] F)).orthogonal_orthogonal, T.orthogonal_range]
  exact LinearMap.map_orthogonal_ker_eq_range (T† : F →ₗ[𝕜] E)

/-- For a closed-range operator between Hilbert spaces, the range of the Gram operator `T† ∘L T`
is the orthogonal complement of the kernel of `T`. -/
theorem _root_.ContinuousLinearMap.range_adjoint_comp_self_eq_orthogonal_ker_of_isClosed_range
    (T : E →L[𝕜] F) (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    LinearMap.range ((T† ∘L T : E →L[𝕜] E) : E →ₗ[𝕜] E) =
      (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ := by
  rw [T.range_adjoint_comp_self_of_isClosed_range hT,
    T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hT]

/-- For a continuous linear map between Hilbert spaces, the Gram operator `T† ∘L T` has closed
range if and only if `T` does. -/
theorem _root_.ContinuousLinearMap.isClosed_range_adjoint_comp_self_iff (T : E →L[𝕜] F) :
    IsClosed (LinearMap.range ((T† ∘L T : E →L[𝕜] E) : E →ₗ[𝕜] E) : Set E) ↔
      IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F) := by
  refine ⟨fun h ↦ ?_, fun hT ↦ ?_⟩
  · have hadj : (T† ∘L T)† = T† ∘L T := by simp
    have hrange := ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range (T† ∘L T) h
    rw [hadj, ContinuousLinearMap.ker_adjoint_comp_self] at hrange
    have hTadj : LinearMap.range (T† : F →ₗ[𝕜] E) = (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ := by
      refine le_antisymm ?_ (hrange ▸ LinearMap.range_comp_le_range _ _)
      rintro _ ⟨y, rfl⟩
      exact T.adjoint_apply_mem_orthogonal_ker y
    rw [← T.isClosed_range_adjoint_iff, hTadj]
    exact (LinearMap.ker (T : E →ₗ[𝕜] F)).isClosed_orthogonal
  · rw [T.range_adjoint_comp_self_eq_orthogonal_ker_of_isClosed_range hT]
    exact (LinearMap.ker (T : E →ₗ[𝕜] F)).isClosed_orthogonal

/-- For a closed-range operator between Hilbert spaces, `T ∘L T†` has the same range as `T`. -/
theorem _root_.ContinuousLinearMap.range_self_comp_adjoint_of_isClosed_range (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    LinearMap.range ((T ∘L T† : F →L[𝕜] F) : F →ₗ[𝕜] F) =
      LinearMap.range (T : E →ₗ[𝕜] F) := by
  let R := LinearMap.range (T : E →ₗ[𝕜] F)
  have : CompleteSpace R := hT.completeSpace_coe
  simpa [← T.orthogonal_range, R.orthogonal_orthogonal] using
    (T†).range_adjoint_comp_self_eq_orthogonal_ker_of_isClosed_range
      (T.isClosed_range_adjoint_of_isClosed_range hT)

/-- For a continuous linear map between Hilbert spaces, `T ∘L T†` has closed range if and only if
`T` does. -/
theorem _root_.ContinuousLinearMap.isClosed_range_self_comp_adjoint_iff (T : E →L[𝕜] F) :
    IsClosed (LinearMap.range ((T ∘L T† : F →L[𝕜] F) : F →ₗ[𝕜] F) : Set F) ↔
      IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F) := by
  simpa using (T†).isClosed_range_adjoint_comp_self_iff.trans T.isClosed_range_adjoint_iff

/-- The range of a closed-range operator between Hilbert spaces and the kernel of its adjoint are
topological complements. -/
theorem _root_.ContinuousLinearMap.isTopCompl_range_ker_adjoint {T : E →L[𝕜] F}
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    (LinearMap.range (T : E →ₗ[𝕜] F)).IsTopCompl (LinearMap.ker (T† : F →ₗ[𝕜] E)) := by
  let R := LinearMap.range (T : E →ₗ[𝕜] F)
  have : CompleteSpace R := hT.completeSpace_coe
  exact T.orthogonal_range ▸ R.isTopCompl_orthogonal

/-- For a closed-range operator between Hilbert spaces, the topological projection onto `range T`
along `ker T†` agrees with the orthogonal projection onto `range T`. -/
theorem _root_.ContinuousLinearMap.projectionOntoL_range_ker_adjoint_eq_orthogonalProjectionOnto
    {T : E →L[𝕜] F} (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    [(LinearMap.range (T : E →ₗ[𝕜] F)).HasOrthogonalProjection] :
    (LinearMap.range (T : E →ₗ[𝕜] F)).projectionOntoL (LinearMap.ker (T† : F →ₗ[𝕜] E))
        (T.isTopCompl_range_ker_adjoint hT) =
      (LinearMap.range (T : E →ₗ[𝕜] F)).orthogonalProjectionOnto := by
  simp only [Submodule.orthogonalProjectionOnto, ← T.orthogonal_range]

/-- For a closed-range operator between Hilbert spaces, the topological projection onto `ker T†`
along `range T` agrees with the orthogonal projection onto `ker T†`. -/
theorem _root_.ContinuousLinearMap.projectionOntoL_ker_adjoint_range_eq_orthogonalProjectionOnto
    {T : E →L[𝕜] F} (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    (LinearMap.ker (T† : F →ₗ[𝕜] E)).projectionOntoL (LinearMap.range (T : E →ₗ[𝕜] F))
        (T.isTopCompl_range_ker_adjoint hT).symm =
      (LinearMap.ker (T† : F →ₗ[𝕜] E)).orthogonalProjectionOnto := by
  have : CompleteSpace (LinearMap.range (T : E →ₗ[𝕜] F)) := hT.completeSpace_coe
  simp only [Submodule.orthogonalProjectionOnto,
    ← T.range_eq_orthogonal_ker_adjoint_of_isClosed_range hT]

/-- An operator of rank at most `n` has an adjoint of rank at most `n`: its range is closed, so
the range of `T†` is `(ker T)ᗮ`, which `T` maps isomorphically onto the range of `T`. -/
private theorem _root_.ContinuousLinearMap.rank_adjoint_le_of_rank_le {T : E →L[𝕜] F} {n : ℕ}
    (hT : (T : E →ₗ[𝕜] F).rank ≤ n) : (T† : F →ₗ[𝕜] E).rank ≤ n := by
  have : FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] F)) :=
    Module.rank_lt_aleph0_iff.mp (hT.trans_lt (Cardinal.natCast_lt_aleph0))
  have hT' := Submodule.isClosed_of_finiteDimensional (LinearMap.range (T : E →ₗ[𝕜] F))
  rw [LinearMap.rank, T.range_adjoint_eq_orthogonal_ker_of_isClosed_range hT',
    ← Cardinal.lift_le_nat_iff, (T.orthogonalKerEquivRange hT').toLinearEquiv.lift_rank_eq,
    Cardinal.lift_le_nat_iff]
  exact hT

/-- A continuous linear map between Hilbert spaces has rank at most `n` if and only if its
adjoint does. -/
@[simp]
theorem _root_.ContinuousLinearMap.rank_adjoint_le_iff (T : E →L[𝕜] F) {n : ℕ} :
    (T† : F →ₗ[𝕜] E).rank ≤ n ↔ (T : E →ₗ[𝕜] F).rank ≤ n :=
  ⟨fun h ↦ by simpa using ContinuousLinearMap.rank_adjoint_le_of_rank_le h,
    ContinuousLinearMap.rank_adjoint_le_of_rank_le⟩



/-- The canonical orthogonal quasi-inverse of a closed-range operator `T : E →L[𝕜] F` between
Hilbert spaces: orthogonal projection onto `range T`, followed by the inverse of
`T.orthogonalKerEquivRange`, followed by inclusion of `(ker T)ᗮ` into `E`. -/
noncomputable def _root_.ContinuousLinearMap.orthogonalQuasiInverse (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) : F →L[𝕜] E :=
  letI : CompleteSpace (LinearMap.range (T : E →ₗ[𝕜] F)) := hT.completeSpace_coe
  (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.subtypeL ∘L
    ((T.orthogonalKerEquivRange hT).symm :
      LinearMap.range (T : E →ₗ[𝕜] F) →L[𝕜] (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ) ∘L
      (LinearMap.range (T : E →ₗ[𝕜] F)).orthogonalProjectionOnto

/-- Pointwise formula for `ContinuousLinearMap.orthogonalQuasiInverse`. -/
theorem _root_.ContinuousLinearMap.orthogonalQuasiInverse_apply (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    [(LinearMap.range (T : E →ₗ[𝕜] F)).HasOrthogonalProjection] (y : F) :
    T.orthogonalQuasiInverse hT y =
      ((T.orthogonalKerEquivRange hT).symm
        ((LinearMap.range (T : E →ₗ[𝕜] F)).orthogonalProjectionOnto y) : E) := by
  simp [ContinuousLinearMap.orthogonalQuasiInverse]

/-- Every value of the canonical orthogonal quasi-inverse lies in `(ker T)ᗮ`. -/
@[simp]
theorem _root_.ContinuousLinearMap.orthogonalQuasiInverse_apply_mem_orthogonal_ker (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) (y : F) :
    T.orthogonalQuasiInverse hT y ∈ (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ := by
  simp only [ContinuousLinearMap.orthogonalQuasiInverse, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  exact Submodule.coe_mem _

/-- The canonical orthogonal quasi-inverse vanishes on `ker T†`. -/
@[simp]
theorem _root_.ContinuousLinearMap.orthogonalQuasiInverse_apply_of_mem_ker_adjoint (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    {y : F} (hy : y ∈ LinearMap.ker (T† : F →ₗ[𝕜] E)) :
    T.orthogonalQuasiInverse hT y = 0 := by
  have : CompleteSpace (LinearMap.range (T : E →ₗ[𝕜] F)) := hT.completeSpace_coe
  have hy' : y ∈ (LinearMap.range (T : E →ₗ[𝕜] F))ᗮ := T.orthogonal_range.symm ▸ hy
  simp [ContinuousLinearMap.orthogonalQuasiInverse,
    (LinearMap.range (T : E →ₗ[𝕜] F)).orthogonalProjectionOnto_eq_zero_iff.mpr hy']

/-- Restricting the canonical orthogonal quasi-inverse to `ker T†` gives the zero operator. -/
@[simp]
theorem _root_.ContinuousLinearMap.orthogonalQuasiInverse_comp_subtypeL_ker_adjoint (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    T.orthogonalQuasiInverse hT ∘L (LinearMap.ker (T† : F →ₗ[𝕜] E)).subtypeL = 0 := by
  ext y
  simp [T.orthogonalQuasiInverse_apply_of_mem_ker_adjoint hT y.property]

/-- Precomposing the canonical orthogonal quasi-inverse of a closed-range operator with `T` gives
the orthogonal projection onto `(ker T)ᗮ`. -/
@[simp]
theorem _root_.ContinuousLinearMap.orthogonalQuasiInverse_comp_self (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    T.orthogonalQuasiInverse hT ∘L T = (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.starProjection := by
  let K := LinearMap.ker (T : E →ₗ[𝕜] F)
  let range := LinearMap.range (T : E →ₗ[𝕜] F)
  have : CompleteSpace range := hT.completeSpace_coe
  refine ContinuousLinearMap.ext fun x ↦ ?_
  -- `T x = T (Πᗮ x)`, since `T` vanishes on `ker T`.
  have hTx : T (Kᗮ.starProjection x) = T x := congr($(T.comp_starProjection_orthogonal_ker) x)
  have hx : (T.orthogonalKerEquivRange hT).symm ⟨T x, x, rfl⟩ = Kᗮ.orthogonalProjectionOnto x := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    ext
    rw [ContinuousLinearMap.orthogonalKerEquivRange_apply, ← Submodule.starProjection_apply, hTx]
  simp only [ContinuousLinearMap.orthogonalQuasiInverse, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  rw [range.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, x, rfl⟩,
    ContinuousLinearEquiv.coe_coe, hx, Submodule.subtypeL_apply, Submodule.starProjection_apply]

/-- Postcomposing the canonical orthogonal quasi-inverse of a closed-range operator with `T` gives
the orthogonal projection onto `range T`. -/
@[simp]
theorem _root_.ContinuousLinearMap.self_comp_orthogonalQuasiInverse (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    [(LinearMap.range (T : E →ₗ[𝕜] F)).HasOrthogonalProjection] :
    T ∘L T.orthogonalQuasiInverse hT = (LinearMap.range (T : E →ₗ[𝕜] F)).starProjection := by
  ext y
  rw [ContinuousLinearMap.comp_apply, T.orthogonalQuasiInverse_apply hT,
    T.orthogonalKerEquivRange_symm_apply hT, Submodule.starProjection_apply]

/-- Pointwise form of `ContinuousLinearMap.self_comp_orthogonalQuasiInverse`. -/
@[simp]
theorem _root_.ContinuousLinearMap.apply_orthogonalQuasiInverse (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F))
    [(LinearMap.range (T : E →ₗ[𝕜] F)).HasOrthogonalProjection] (y : F) :
    T (T.orthogonalQuasiInverse hT y) = (LinearMap.range (T : E →ₗ[𝕜] F)).starProjection y := by
  rw [← ContinuousLinearMap.comp_apply, T.self_comp_orthogonalQuasiInverse hT]

/-- **Moore–Penrose characterization of the orthogonal quasi-inverse.** For any closed-range
operator `T : E →L[𝕜] F` between Hilbert spaces, `T.orthogonalQuasiInverse hT` satisfies all four
Penrose equations for `T`. -/
theorem _root_.ContinuousLinearMap.isMoorePenroseInverse_orthogonalQuasiInverse (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    LinearMap.IsMoorePenroseInverse (T : E →ₗ[𝕜] F) (T.orthogonalQuasiInverse hT : F →ₗ[𝕜] E) := by
  have : CompleteSpace (LinearMap.range (T : E →ₗ[𝕜] F)) := hT.completeSpace_coe
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.toLinearMap_comp,
      T.orthogonalQuasiInverse_comp_self hT, T.comp_starProjection_orthogonal_ker]
  · refine LinearMap.ext fun y ↦ ?_
    exact congr($(T.orthogonalQuasiInverse_comp_self hT)
        (T.orthogonalQuasiInverse hT y)).trans
      (Submodule.starProjection_eq_self_iff.mpr
        (T.orthogonalQuasiInverse_apply_mem_orthogonal_ker hT y))
  · rw [← ContinuousLinearMap.toLinearMap_comp, T.self_comp_orthogonalQuasiInverse hT]
    exact (LinearMap.range (T : E →ₗ[𝕜] F)).starProjection_isSymmetric
  · rw [← ContinuousLinearMap.toLinearMap_comp, T.orthogonalQuasiInverse_comp_self hT]
    exact (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.starProjection_isSymmetric

/-- Taking the Hilbert adjoint commutes with forming the canonical orthogonal quasi-inverse of a
closed-range operator. -/
@[simp]
theorem _root_.ContinuousLinearMap.adjoint_orthogonalQuasiInverse (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    (T.orthogonalQuasiInverse hT)† =
      (T†).orthogonalQuasiInverse (T.isClosed_range_adjoint_of_isClosed_range hT) :=
  ContinuousLinearMap.coe_inj.mp <|
    (ContinuousLinearMap.isMoorePenroseInverse_adjoint
      (T.isMoorePenroseInverse_orthogonalQuasiInverse hT)).unique
        ((T†).isMoorePenroseInverse_orthogonalQuasiInverse
          (T.isClosed_range_adjoint_of_isClosed_range hT))

/-- The cokernel of a closed-range operator is continuously linearly equivalent to the kernel of
its adjoint. -/
noncomputable def _root_.ContinuousLinearMap.cokerEquivKerAdjoint (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) ≃L[𝕜]
      LinearMap.ker (T† : F →ₗ[𝕜] E) := by
  let range := LinearMap.range (T : E →ₗ[𝕜] F)
  letI : CompleteSpace range := hT.completeSpace_coe
  exact range.quotientEquivOrthogonal.toContinuousLinearEquiv.trans
    (LinearIsometryEquiv.ofEq _ _ T.orthogonal_range).toContinuousLinearEquiv

/-- On quotient representatives, the cokernel--adjoint-kernel equivalence is orthogonal
projection onto the orthogonal complement of the range. -/
@[simp]
theorem _root_.ContinuousLinearMap.coe_cokerEquivKerAdjoint_apply_mk (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) (y : F) :
    (ContinuousLinearMap.cokerEquivKerAdjoint T hT (Submodule.Quotient.mk y) : F) =
      ((LinearMap.range (T : E →ₗ[𝕜] F))ᗮ.orthogonalProjectionOnto y : F) := by
  simp [ContinuousLinearMap.cokerEquivKerAdjoint,
    Submodule.orthogonalProjectionOnto_apply_eq_projectionOnto]

/-- The inverse cokernel--adjoint-kernel equivalence sends a kernel vector to its quotient
class. -/
@[simp]
theorem _root_.ContinuousLinearMap.cokerEquivKerAdjoint_symm_apply (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) (y : LinearMap.ker (T† : F →ₗ[𝕜] E)) :
    (ContinuousLinearMap.cokerEquivKerAdjoint T hT).symm y = Submodule.Quotient.mk (y : F) := by
  let range := LinearMap.range (T : E →ₗ[𝕜] F)
  let : CompleteSpace range := hT.completeSpace_coe
  simp [ContinuousLinearMap.cokerEquivKerAdjoint]

/-- The cokernel of the adjoint of a closed-range operator is continuously linearly equivalent to
the original kernel. -/
noncomputable def _root_.ContinuousLinearMap.cokerAdjointEquivKer (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) :
    (E ⧸ LinearMap.range (T† : F →ₗ[𝕜] E)) ≃L[𝕜]
      LinearMap.ker (T : E →ₗ[𝕜] F) :=
  (ContinuousLinearMap.cokerEquivKerAdjoint (T†)
      (ContinuousLinearMap.isClosed_range_adjoint_of_isClosed_range T hT)).trans
    (LinearIsometryEquiv.ofEq _ _ <| by simp).toContinuousLinearEquiv

/-- On quotient representatives, the adjoint-cokernel--kernel equivalence is orthogonal
projection onto the orthogonal complement of the adjoint range. -/
@[simp]
theorem _root_.ContinuousLinearMap.coe_cokerAdjointEquivKer_apply_mk (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) (x : E) :
    (ContinuousLinearMap.cokerAdjointEquivKer T hT (Submodule.Quotient.mk x) : E) =
      ((LinearMap.range (T† : F →ₗ[𝕜] E))ᗮ.orthogonalProjectionOnto x : E) := by
  simp [ContinuousLinearMap.cokerAdjointEquivKer,
    ContinuousLinearMap.coe_cokerEquivKerAdjoint_apply_mk]

/-- The inverse adjoint-cokernel--kernel equivalence sends a kernel vector to its quotient
class. -/
@[simp]
theorem _root_.ContinuousLinearMap.cokerAdjointEquivKer_symm_apply (T : E →L[𝕜] F)
    (hT : IsClosed (LinearMap.range (T : E →ₗ[𝕜] F) : Set F)) (x : LinearMap.ker (T : E →ₗ[𝕜] F)) :
    (ContinuousLinearMap.cokerAdjointEquivKer T hT).symm x = Submodule.Quotient.mk (x : E) := by
  simp [ContinuousLinearMap.cokerAdjointEquivKer]


/-- The adjoint of a Fredholm operator between Hilbert spaces is Fredholm. -/
theorem _root_.ContinuousLinearMap.IsFredholm.adjoint {T : E →L[𝕜] F}
    (hT : ContinuousLinearMap.IsFredholm T) :
    ContinuousLinearMap.IsFredholm (T†) := by
  have := hT.finite_coker
  have := hT.finite_ker
  apply ContinuousLinearMap.IsFredholm.of_finite_ker_coker
  · exact (ContinuousLinearMap.cokerEquivKerAdjoint T
      hT.isClosed_range).toLinearEquiv.finiteDimensional
  · exact (ContinuousLinearMap.cokerAdjointEquivKer T
      hT.isClosed_range).symm.toLinearEquiv.finiteDimensional

/-- A continuous linear map between Hilbert spaces is Fredholm if and only if its adjoint is
Fredholm. -/
@[simp]
theorem isFredholm_adjoint_iff (T : E →L[𝕜] F) :
    ContinuousLinearMap.IsFredholm (T†) ↔ ContinuousLinearMap.IsFredholm T := by
  constructor
  · intro hT
    simpa using hT.adjoint
  · exact ContinuousLinearMap.IsFredholm.adjoint


/-- Taking the adjoint of a Fredholm operator negates its index. -/
@[simp]
theorem _root_.ContinuousLinearMap.index_adjoint (T : E →L[𝕜] F)
    (hT : ContinuousLinearMap.IsFredholm T) :
    ContinuousLinearMap.index (T†) = -ContinuousLinearMap.index T := by
  rw [ContinuousLinearMap.index_eq_finrank_sub, ContinuousLinearMap.index_eq_finrank_sub,
    ← LinearEquiv.finrank_eq
      (ContinuousLinearMap.cokerEquivKerAdjoint T hT.isClosed_range).toLinearEquiv,
    LinearEquiv.finrank_eq
      (ContinuousLinearMap.cokerAdjointEquivKer T hT.isClosed_range).toLinearEquiv]
  omega

/-- A Fredholm operator of index zero between Hilbert spaces is invertible as soon as the operator
or its adjoint has trivial kernel. -/
theorem _root_.ContinuousLinearMap.IsFredholm.isInvertible_of_index_eq_zero {T : E →L[𝕜] F}
    (hT : ContinuousLinearMap.IsFredholm T) (h0 : ContinuousLinearMap.index T = 0)
    (hker : LinearMap.ker (T : E →ₗ[𝕜] F) = ⊥ ∨ LinearMap.ker (T† : F →ₗ[𝕜] E) = ⊥) :
    T.IsInvertible := by
  rcases hker with hker | hker
  · exact hT.isInvertible_of_injective_of_index_eq_zero (LinearMap.ker_eq_bot.mp hker) h0
  have := hT.finite_coker
  refine ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr ⟨hT, ?_⟩
  -- A trivial adjoint kernel means that the cokernel `F ⧸ range T` has dimension zero.
  have hcoker : finrank 𝕜 (F ⧸ LinearMap.range (T : E →ₗ[𝕜] F)) = 0 := by
    rw [LinearEquiv.finrank_eq
      (ContinuousLinearMap.cokerEquivKerAdjoint T hT.isClosed_range).toLinearEquiv, hker,
      finrank_bot]
  have hrange : LinearMap.range (T : E →ₗ[𝕜] F) = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp (finrank_zero_iff.mp hcoker)
  exact T.bijective_of_surjective_of_index_eq_zero hT.finite_ker (LinearMap.range_eq_top.mp hrange)
    h0

end HilbertCodomain

end TauCeti

end
