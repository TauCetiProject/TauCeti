/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.AdjointComp
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.GraphSpace
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
public import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# The form of a partial linear map

A partial linear map `T : H →ₗ.[𝕜] F` between inner product spaces over `ℝ` or `ℂ` and a real `γ`
define the semibounded form `⟪T u, T v⟫_𝕜 + γ * ⟪u, v⟫_𝕜` on the domain of `T`, with lower bound
`γ` (`TauCeti.SemiboundedForm.ofLinearPMap T γ`). Its form norm at the shift `1 - γ` is the graph
norm of `T`, so for Hilbert spaces the form is closed exactly when `T` is
(`TauCeti.SemiboundedForm.isClosed_ofLinearPMap_iff`). When `T` is densely defined, the form
represents the operator `T†T + γ` (`TauCeti.SemiboundedForm.operator_ofLinearPMap`).

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3.
-/

public section

noncomputable section

open RCLike
open scoped InnerProductSpace LinearPMap

namespace TauCeti

namespace SemiboundedForm

variable {𝕜 H F : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (T : H →ₗ.[𝕜] F) (γ : ℝ)

/-- The semibounded form `⟪T u, T v⟫_𝕜 + γ * ⟪u, v⟫_𝕜` on the domain of a partial linear map
`T`. -/
def ofLinearPMap : SemiboundedForm 𝕜 H where
  domain := T.domain
  form := ((innerₛₗ 𝕜).comp T.toFun).compl₂ T.toFun +
    (γ : 𝕜) • ((innerₛₗ 𝕜).comp T.domain.subtype).compl₂ T.domain.subtype
  form_apply_eq_star u v := by simp
  exists_lowerBound := ⟨γ, fun u ↦ by
    have h : re (⟪T u, T u⟫_𝕜 + (γ : 𝕜) * ⟪(u : H), (u : H)⟫_𝕜) =
        ‖T u‖ ^ 2 + γ * ‖(u : H)‖ ^ 2 := by
      rw [_root_.map_add, re_ofReal_mul, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq h.symm⟩

@[simp]
theorem ofLinearPMap_domain : (ofLinearPMap T γ).domain = T.domain :=
  (rfl)

/-- The domain of `T` as the form domain of the form of `T`. -/
def ofLinearPMapDomainEquiv : T.domain ≃ₗ[𝕜] (ofLinearPMap T γ).domain :=
  LinearEquiv.refl 𝕜 T.domain

@[simp]
theorem coe_ofLinearPMapDomainEquiv (u : T.domain) :
    (ofLinearPMapDomainEquiv T γ u : H) = u :=
  (rfl)

/-- The value of the form of `T` at `u` and `v` is `⟪T u, T v⟫_𝕜 + γ * ⟪u, v⟫_𝕜`. -/
@[simp]
theorem ofLinearPMap_form_apply (u v : (ofLinearPMap T γ).domain) :
    (ofLinearPMap T γ).form u v =
      ⟪T ⟨u, ofLinearPMap_domain T γ ▸ u.property⟩, T ⟨v, ofLinearPMap_domain T γ ▸ v.property⟩⟫_𝕜 +
        (γ : 𝕜) * ⟪(u : H), (v : H)⟫_𝕜 :=
  (rfl)

theorem ofLinearPMap_form_ofLinearPMapDomainEquiv (u v : T.domain) :
    (ofLinearPMap T γ).form (ofLinearPMapDomainEquiv T γ u) (ofLinearPMapDomainEquiv T γ v) =
      ⟪T u, T v⟫_𝕜 + (γ : 𝕜) * ⟪(u : H), (v : H)⟫_𝕜 :=
  (rfl)

/-- The quadratic form of `T` is `‖T u‖ ^ 2 + γ * ‖u‖ ^ 2`. -/
theorem re_ofLinearPMap_form_apply_self (u : (ofLinearPMap T γ).domain) :
    re ((ofLinearPMap T γ).form u u) =
      ‖T ⟨u, ofLinearPMap_domain T γ ▸ u.property⟩‖ ^ 2 + γ * ‖(u : H)‖ ^ 2 := by
  rw [ofLinearPMap_form_apply, _root_.map_add, re_ofReal_mul, inner_self_eq_norm_sq,
    inner_self_eq_norm_sq]

variable {T γ} in
/-- The values of a form `q` that equals the form of `T`. -/
theorem form_eq_of_eq_ofLinearPMap {q : SemiboundedForm 𝕜 H} (h : q = ofLinearPMap T γ)
    (u v : q.domain) (hu : (u : H) ∈ T.domain) (hv : (v : H) ∈ T.domain) :
    q.form u v = ⟪T ⟨u, hu⟩, T ⟨v, hv⟩⟫_𝕜 + (γ : 𝕜) * ⟪(u : H), (v : H)⟫_𝕜 := by
  subst h
  exact ofLinearPMap_form_apply T γ u v

variable {T γ} in
/-- The quadratic form of a form `q` that equals the form of `T`. -/
theorem re_form_self_of_eq_ofLinearPMap {q : SemiboundedForm 𝕜 H} (h : q = ofLinearPMap T γ)
    (u : q.domain) (hu : (u : H) ∈ T.domain) :
    re (q.form u u) = ‖T ⟨u, hu⟩‖ ^ 2 + γ * ‖(u : H)‖ ^ 2 := by
  subst h
  exact re_ofLinearPMap_form_apply_self T γ u

/-- `γ` is a lower bound of the form `⟪T u, T v⟫_𝕜 + γ * ⟪u, v⟫_𝕜`. -/
theorem isLowerBound_ofLinearPMap : (ofLinearPMap T γ).IsLowerBound γ :=
  (isLowerBound_iff _).2 fun u ↦ by
    rw [re_ofLinearPMap_form_apply_self]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- The shift `1 - γ` is admissible for the form of `T`. -/
theorem isAdmissibleShift_ofLinearPMap : (ofLinearPMap T γ).IsAdmissibleShift (1 - γ) :=
  (isAdmissibleShift_iff _).2 ⟨γ, isLowerBound_ofLinearPMap T γ, by linarith⟩

/-- The form space of `T` at the shift `1 - γ` is the graph space of `T`. -/
def ofLinearPMapFormSpaceEquiv :
    T.graphSpace ≃ₗᵢ[𝕜]
      (ofLinearPMap T γ).FormSpace (1 - γ) (isAdmissibleShift_ofLinearPMap T γ) :=
  LinearEquiv.isometryOfInner
    (T.toGraphSpace.symm ≪≫ₗ ofLinearPMapDomainEquiv T γ ≪≫ₗ
      (ofLinearPMap T γ).toFormSpace (isAdmissibleShift_ofLinearPMap T γ))
    fun x y ↦ by
      obtain ⟨u, rfl⟩ := T.toGraphSpace.surjective x
      obtain ⟨v, rfl⟩ := T.toGraphSpace.surjective y
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, T.inner_toGraphSpace,
        inner_toFormSpace, shiftedInner_def, ofLinearPMap_form_ofLinearPMapDomainEquiv,
        coe_ofLinearPMapDomainEquiv]
      push_cast
      ring

@[simp]
theorem ofLinearPMapFormSpaceEquiv_toGraphSpace (u : T.domain) :
    ofLinearPMapFormSpaceEquiv T γ (T.toGraphSpace u) =
      (ofLinearPMap T γ).toFormSpace (isAdmissibleShift_ofLinearPMap T γ)
        (ofLinearPMapDomainEquiv T γ u) := by
  rw [ofLinearPMapFormSpaceEquiv, LinearEquiv.coe_isometryOfInner, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- **The form of `T` is closed exactly when `T` is closed.** -/
theorem isClosed_ofLinearPMap_iff [CompleteSpace H] [CompleteSpace F] :
    (ofLinearPMap T γ).IsClosed ↔ T.IsClosed := by
  rw [isClosed_iff_completeSpace _ (isAdmissibleShift_ofLinearPMap T γ),
    ← (ofLinearPMapFormSpaceEquiv T γ).toIsometryEquiv.completeSpace_iff,
    T.isClosed_iff_completeSpace_graphSpace]

/-- **The operator of the form of `T`** is `T†T + γ`. -/
theorem operator_ofLinearPMap [CompleteSpace H] (hd : Dense (T.domain : Set H)) :
    (ofLinearPMap T γ).operator (by rwa [ofLinearPMap_domain]) =
      T.adjointComp.subScalar (-(γ : 𝕜)) := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext fun ⟨x, h⟩ ↦ ?_)
  -- Both sides say that `x ∈ D(T)` and `T† (T x) = h - γ x`.
  have key (u : T.domain) : (∀ v, (ofLinearPMap T γ).form (ofLinearPMapDomainEquiv T γ u) v =
      ⟪h, (v : H)⟫_𝕜) ↔ (T u, h - (γ : 𝕜) • (u : H)) ∈ T†.graph := by
    rw [LinearPMap.mem_graph_adjoint_iff hd, (ofLinearPMapDomainEquiv T γ).surjective.forall]
    refine forall_congr' fun v ↦ ?_
    rw [ofLinearPMap_form_ofLinearPMapDomainEquiv, coe_ofLinearPMapDomainEquiv, inner_sub_left,
      inner_smul_left, conj_ofReal, sub_eq_iff_eq_add, eq_comm]
  rw [mem_graph_operator_iff, (ofLinearPMapDomainEquiv T γ).surjective.exists]
  simp only [key, coe_ofLinearPMapDomainEquiv]
  have hsub : (x, h) ∈ (T.adjointComp.subScalar (-(γ : 𝕜))).graph ↔
      (x, h - (γ : 𝕜) • x) ∈ T.adjointComp.graph := by
    simp only [← LinearPMap.exists_apply_eq_iff_mem_graph, LinearPMap.subScalar_domain,
      LinearPMap.subScalar_apply, neg_smul, sub_neg_eq_add, eq_sub_iff_add_eq]
  rw [hsub, LinearPMap.mem_graph_adjointComp_iff]
  constructor
  · rintro ⟨u, rfl, hu⟩
    exact ⟨T u, T.mem_graph u, hu⟩
  · rintro ⟨y, hy, hy'⟩
    obtain ⟨u, rfl, rfl⟩ := T.mem_graph_iff.1 hy
    exact ⟨u, rfl, hy'⟩

end SemiboundedForm

end TauCeti
