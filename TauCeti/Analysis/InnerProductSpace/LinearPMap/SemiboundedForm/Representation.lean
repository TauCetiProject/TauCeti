/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.SemiboundedForm
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Closed forms and semibounded self-adjoint operators

Let `q` be a closed semibounded form on a dense subspace of a Hilbert space `H` over `ℝ` or `ℂ`,
and let `q.operator hd` be the self-adjoint operator it represents. The domain of the operator is
dense in every form space of `q`, that is, it is a form core
(`TauCeti.SemiboundedForm.dense_toFormSpace_domain_operator`). On the domain of the operator the
form is `⟪A u, v⟫_𝕜`, so the operator determines the form: two closed forms with the same operator
have the same form domain and the same values (`TauCeti.SemiboundedForm.operator_inj`), and the
form and its operator have the same lower bounds
(`TauCeti.SemiboundedForm.isLowerBound_iff_forall_operator`). Every self-adjoint operator with a
lower bound is the operator of a closed form, so it is the operator of exactly one
(`IsSelfAdjoint.existsUnique_semiboundedForm`).

Closedness is needed. The restriction of `q` to a proper form core containing the domain of the
operator is not closed and represents the same operator.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3,
  Theorem 2.13.
-/

public section

open RCLike Filter Topology TauCeti
open scoped InnerProductSpace

namespace TauCeti

namespace SemiboundedForm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {q q' : SemiboundedForm 𝕜 H}

/-- **The domain of the represented operator is a form core**: for a closed form `q`, the vectors
of the domain of `q.operator hd` are dense in the form space of every admissible shift. -/
theorem dense_toFormSpace_domain_operator (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) {α : ℝ} (hα : q.IsAdmissibleShift α) :
    DenseRange fun x : (q.operator hd).domain ↦
      q.toFormSpace hα ⟨x, q.domain_operator_le hd x.property⟩ := by
  let : CompleteSpace (q.FormSpace α hα) :=
    (q.isClosed_iff_completeSpace hα).1 hq
  let J : (q.operator hd).domain →ₗ[𝕜] q.FormSpace α hα :=
    (q.toFormSpace hα).toLinearMap ∘ₗ Submodule.inclusion (q.domain_operator_le hd)
  change Dense (J.range : Set (q.FormSpace α hα))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨u, rfl⟩ := (q.toFormSpace hα).surjective w
  -- Solve `(A + α) x = u`; then `0 = ⟪x, u⟫_α = ⟪(A + α) x, u⟫ = ‖u‖ ^ 2`.
  obtain ⟨x, hx⟩ : ∃ x : (q.operator hd).domain, q.operator hd x + (α : 𝕜) • (x : H) = u := by
    obtain ⟨x, hx⟩ := (LinearPMap.isResolventAt_resolvent
      (q.neg_ofReal_mem_continuousResolventSet_operator hα hd hq)).smul_sub_surjective (-(u : H))
    exact ⟨x, neg_injective (by simpa [neg_smul, sub_eq_add_neg, add_comm] using hx)⟩
  have h : ⟪J x, q.toFormSpace hα u⟫_𝕜 = 0 := hw (J x) (LinearMap.mem_range_self J x)
  change ⟪q.toFormSpace hα ⟨x, q.domain_operator_le hd x.property⟩, _⟫_𝕜 = 0 at h
  rw [inner_toFormSpace, shiftedInner_def, form_eq_inner_operator] at h
  have hu : ⟪(u : H), (u : H)⟫_𝕜 = 0 := by
    nth_rw 1 [← hx]
    rw [inner_add_left, inner_smul_left, conj_ofReal]
    exact h
  have hu0 : u = 0 := Subtype.ext (inner_self_eq_zero.1 hu)
  rw [hu0, _root_.map_zero]

/-- **Lower bounds of a closed form are those of its operator.** -/
theorem isLowerBound_iff_forall_operator (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) {γ : ℝ} :
    q.IsLowerBound γ ↔ ∀ x : (q.operator hd).domain,
      γ * ‖(x : H)‖ ^ 2 ≤ re ⟪q.operator hd x, (x : H)⟫_𝕜 := by
  refine ⟨fun h ↦ q.mul_norm_sq_le_re_inner_operator hd h, fun h ↦ (q.isLowerBound_iff).2 ?_⟩
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have hc : Continuous fun z : q.FormSpace α hα ↦ q.formCLM hα z z :=
    (q.formCLM hα).continuous.clm_apply continuous_id
  -- The inequality is closed in the form space and holds on the dense operator domain.
  have hcl : _root_.IsClosed {z : q.FormSpace α hα |
      γ * ‖q.inclusion hα z‖ ^ 2 ≤ re (q.formCLM hα z z)} :=
    isClosed_le (by fun_prop) (RCLike.continuous_re.comp hc)
  intro u
  have hu := (dense_toFormSpace_domain_operator hq hd hα).induction_on
    (p := fun z ↦ γ * ‖q.inclusion hα z‖ ^ 2 ≤ re (q.formCLM hα z z)) (q.toFormSpace hα u) hcl
    fun x ↦ by
      rw [formCLM_toFormSpace, inclusion_toFormSpace, form_eq_inner_operator]
      exact h x
  rwa [formCLM_toFormSpace, inclusion_toFormSpace] at hu

/-- A shift large enough for `q` and for `q'`. -/
private theorem exists_isAdmissibleShift_and :
    ∃ α, q.IsAdmissibleShift α ∧ q'.IsAdmissibleShift α := by
  obtain ⟨γ, hγ⟩ := q.exists_isLowerBound
  obtain ⟨γ', hγ'⟩ := q'.exists_isLowerBound
  refine ⟨1 + max (-γ) (-γ'), (q.isAdmissibleShift_iff).2 ⟨γ, hγ, ?_⟩,
    (q'.isAdmissibleShift_iff).2 ⟨γ', hγ', ?_⟩⟩
  · linarith [le_max_left (-γ) (-γ')]
  · linarith [le_max_right (-γ) (-γ')]

section

variable (hq : q.IsClosed) (hq' : q'.IsClosed)
  (hd : Dense (q.domain : Set H)) (hd' : Dense (q'.domain : Set H))
  (h : q.operator hd = q'.operator hd')

include hq hq' h in
/-- If `q` and `q'` represent the same operator, then a vector of the domain of `q` lies in that of
`q'`, and it is approximated for both forms by the same sequence of the operator domain. -/
private theorem exists_tendsto_toFormSpace {α : ℝ} (hα : q.IsAdmissibleShift α)
    (hα' : q'.IsAdmissibleShift α) (u : q.domain) :
    ∃ (s : ℕ → (q.operator hd).domain) (u' : q'.domain), (u' : H) = u ∧
      Tendsto (fun n ↦ q.toFormSpace hα ⟨s n, q.domain_operator_le hd (s n).property⟩) atTop
        (𝓝 (q.toFormSpace hα u)) ∧
      Tendsto (fun n ↦ q'.toFormSpace hα'
        ⟨s n, q'.domain_operator_le hd' (h ▸ (s n).property)⟩) atTop
        (𝓝 (q'.toFormSpace hα' u')) := by
  let : CompleteSpace (q'.FormSpace α hα') :=
    (q'.isClosed_iff_completeSpace hα').1 hq'
  have hle : (q.operator hd).domain ≤ q'.domain := h ▸ q'.domain_operator_le hd'
  let J : (q.operator hd).domain →ₗ[𝕜] q.FormSpace α hα :=
    (q.toFormSpace hα).toLinearMap ∘ₗ Submodule.inclusion (q.domain_operator_le hd)
  let J' : (q.operator hd).domain →ₗ[𝕜] q'.FormSpace α hα' :=
    (q'.toFormSpace hα').toLinearMap ∘ₗ Submodule.inclusion hle
  have hnorm (x : (q.operator hd).domain) : ‖J x‖ = ‖J' x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    change ‖q.toFormSpace hα ⟨x, _⟩‖ ^ 2 = ‖q'.toFormSpace hα' ⟨x, _⟩‖ ^ 2
    rw [norm_toFormSpace_sq, norm_toFormSpace_sq, q.form_eq_inner_operator hd x,
      q'.form_eq_inner_operator hd' ⟨x, h ▸ x.property⟩,
      LinearPMap.congr_fun h x.property (h ▸ x.property)]
  obtain ⟨y, hy, hyu⟩ := mem_closure_iff_seq_limit.1
    (dense_toFormSpace_domain_operator hq hd hα (q.toFormSpace hα u))
  choose s hs using hy
  have hs' : Tendsto (fun n ↦ J (s n)) atTop (𝓝 (q.toFormSpace hα u)) :=
    hyu.congr fun n ↦ (hs n).symm
  have hc : CauchySeq fun n ↦ J' (s n) := by
    have := cauchySeq_iff_tendsto_dist_atTop_0.1 hs'.cauchySeq
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (this.congr fun p ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, hnorm]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨u', rfl⟩ := (q'.toFormSpace hα').surjective w
  refine ⟨s, u', ?_, hs', hw⟩
  -- Both limits are the limit of `s n` in `H`.
  have h₁ : Tendsto (fun n ↦ (s n : H)) atTop (𝓝 u') := by
    have hi := ((q'.inclusion hα').continuous.tendsto _).comp hw
    rw [inclusion_toFormSpace] at hi
    exact hi.congr fun n ↦ q'.inclusion_toFormSpace hα' _
  have h₂ : Tendsto (fun n ↦ (s n : H)) atTop (𝓝 u) := by
    have hi := ((q.inclusion hα).continuous.tendsto _).comp hs'
    rw [inclusion_toFormSpace] at hi
    exact hi.congr fun n ↦ q.inclusion_toFormSpace hα _
  exact tendsto_nhds_unique h₁ h₂

include hq hq' h in
/-- A closed form is determined by the operator it represents. -/
theorem eq_of_operator_eq : q = q' := by
  obtain ⟨α, hα, hα'⟩ := exists_isAdmissibleShift_and (q := q) (q' := q')
  have hle : q.domain ≤ q'.domain := fun x hx ↦ by
    obtain ⟨-, u', hu', -⟩ := exists_tendsto_toFormSpace hq hq' hd hd' h hα hα' ⟨x, hx⟩
    have hx' := u'.property
    rwa [hu'] at hx'
  have hle' : q'.domain ≤ q.domain := fun x hx ↦ by
    obtain ⟨-, u', hu', -⟩ := exists_tendsto_toFormSpace hq' hq hd' hd h.symm hα' hα ⟨x, hx⟩
    have hx' := u'.property
    rwa [hu'] at hx'
  refine ext_of_form_eq (le_antisymm hle hle') fun u v u' v' hu hv ↦ ?_
  obtain ⟨s, u₁, hu₁, hs, hs'⟩ := exists_tendsto_toFormSpace hq hq' hd hd' h hα hα' u
  obtain ⟨t, v₁, hv₁, ht, ht'⟩ := exists_tendsto_toFormSpace hq hq' hd hd' h hα hα' v
  obtain rfl : u₁ = u' := Subtype.ext (hu₁.trans hu)
  obtain rfl : v₁ = v' := Subtype.ext (hv₁.trans hv)
  have hB (p : SemiboundedForm 𝕜 H) (hp : p.IsAdmissibleShift α) :
      Continuous fun z : p.FormSpace α hp × p.FormSpace α hp ↦ p.formCLM hp z.1 z.2 :=
    ((p.formCLM hp).continuous.comp continuous_fst).clm_apply continuous_snd
  rw [← q.formCLM_toFormSpace hα, ← q'.formCLM_toFormSpace hα']
  refine tendsto_nhds_unique (((hB q hα).tendsto (_, _)).comp (hs.prodMk_nhds ht))
    ((((hB q' hα').tendsto (_, _)).comp (hs'.prodMk_nhds ht')).congr fun n ↦ ?_)
  simp only [Function.comp_apply, formCLM_toFormSpace]
  rw [q.form_eq_inner_operator hd (s n), q'.form_eq_inner_operator hd' ⟨s n, h ▸ (s n).property⟩,
    LinearPMap.congr_fun h (s n).property (h ▸ (s n).property)]

include hq hq' in
/-- **A closed form is determined by its operator** (uniqueness in the representation theorem):
two closed semibounded forms with dense domains represent the same self-adjoint operator exactly
when they are equal. -/
theorem operator_inj : q.operator hd = q'.operator hd' ↔ q = q' :=
  ⟨eq_of_operator_eq hq hq' hd hd', fun h ↦ by subst h; rfl⟩

end

end SemiboundedForm

end TauCeti

/-! ### Every semibounded self-adjoint operator has a unique closed form -/

namespace LinearPMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {γ : ℝ}

/-- The closed form of a symmetric operator `S` with a lower bound represents its Friedrichs
extension. -/
theorem operator_friedrichsClosedForm {S : H →ₗ.[𝕜] H} (hS : S.IsSymmetricBoundedBelow γ)
    (hdense : Dense (S.domain : Set H)) :
    (friedrichsClosedForm hS).operator (dense_domain_friedrichsClosedForm hS hdense) =
      friedrichsExtension hS hdense := by
  rw [friedrichsExtension_eq_closedFormOperator]
  refine ContinuousLinearMap.eq_closedFormOperator_of_mem_graph_iff _ _ _ _ fun x h ↦ ?_
  simp only [SemiboundedForm.mem_graph_operator_iff,
    (friedrichsClosedFormDomainEquiv hS).surjective.exists,
    (friedrichsClosedFormDomainEquiv hS).surjective.forall, coe_friedrichsClosedFormDomainEquiv,
    friedrichsClosedForm_form_friedrichsClosedFormDomainEquiv]

/-- **The representation theorem for closed forms, converse.** A self-adjoint operator `A` with a
lower bound is the operator of exactly one closed semibounded form. -/
theorem _root_.IsSelfAdjoint.existsUnique_semiboundedForm {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_𝕜) :
    ∃! q : SemiboundedForm 𝕜 H, q.IsClosed ∧
      ∃ hd : Dense (q.domain : Set H), q.operator hd = A := by
  have hS : A.IsSymmetricBoundedBelow γ := ⟨hA.isFormalAdjoint, hγ⟩
  refine ⟨friedrichsClosedForm hS, ⟨isClosed_friedrichsClosedForm hS,
    dense_domain_friedrichsClosedForm hS hA.dense_domain, ?_⟩, fun q ⟨hq, hd, h⟩ ↦ ?_⟩
  · rw [operator_friedrichsClosedForm]
    exact (eq_friedrichsExtension_of_isSelfAdjoint hS hA.dense_domain hA le_rfl fun x ↦
      ⟨_, friedrichsInclusion_toFriedrichsSpace hS x⟩).symm
  · refine SemiboundedForm.eq_of_operator_eq hq (isClosed_friedrichsClosedForm hS) hd
      (dense_domain_friedrichsClosedForm hS hA.dense_domain) (h.trans ?_)
    rw [operator_friedrichsClosedForm]
    exact eq_friedrichsExtension_of_isSelfAdjoint hS hA.dense_domain hA le_rfl fun x ↦
      ⟨_, friedrichsInclusion_toFriedrichsSpace hS x⟩

end LinearPMap
