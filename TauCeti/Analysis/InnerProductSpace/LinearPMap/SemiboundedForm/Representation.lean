/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Friedrichs.SemiboundedForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing
import TauCeti.Analysis.InnerProductSpace.LinearPMap.RayleighBottom
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Closed forms and semibounded self-adjoint operators

Let `q` be a closed semibounded form on a dense subspace of a Hilbert space `H` over `ℝ` or `ℂ`,
and let `q.operator hd` be the self-adjoint operator it represents. The domain of the operator is
dense in every form space of `q`, that is, it is a form core
(`TauCeti.SemiboundedForm.denseRange_toFormSpace_domain_operator`). On the domain of the operator
the form is `⟪A u, v⟫_𝕜`, so the operator determines the form: two closed forms with the same
operator have the same form domain and the same values (`TauCeti.SemiboundedForm.operator_inj`),
and the form and its operator have the same lower bounds
(`TauCeti.SemiboundedForm.isLowerBound_iff_forall_operator`). Every self-adjoint operator with a
lower bound is the operator of a closed form, so it is the operator of exactly one
(`IsSelfAdjoint.existsUnique_semiboundedForm`).

The vectors of the operator domain approximate every vector `x` of the form domain together with the
form: `xₙ → x` and `⟪A xₙ, xₙ⟫_𝕜 → q(x, x)`
(`TauCeti.SemiboundedForm.exists_seq_tendsto_inner_operator`). The approximation can be kept inside
a closed subspace `U` that reduces `A`, such as `U = (ker A)ᗮ`: the orthogonal projection onto `U`
does not increase the form norm on the domain of `A`
(`TauCeti.SemiboundedForm.exists_seq_mem_tendsto_inner_operator`). So the form and its operator have
the same lower bounds on `U` (`TauCeti.SemiboundedForm.forall_mem_mul_norm_sq_le_re_form_iff`), and
their Rayleigh quotients on `U` have the same infimum
(`TauCeti.SemiboundedForm.isGLB_rayleigh_form_iff`); this is how a spectral gap above the
kernel, stated on the operator domain, extends to every vector of finite energy.

Closedness is needed. The restriction of `q` to a proper form core containing the domain of the
operator is not closed and represents the same operator.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.1,
  Theorems 2.1 and 2.7.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §2.3,
  Theorem 2.14.
-/

public section

open RCLike Filter Topology TauCeti
open scoped InnerProductSpace

namespace TauCeti

namespace SemiboundedForm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {q q' : SemiboundedForm 𝕜 H}

/-- The vectors of a subspace `D` of the form domain, as elements of a form space. -/
private noncomputable def toFormSpaceOfLE {D : Submodule 𝕜 H} (hD : D ≤ q.domain) {α : ℝ}
    (hα : q.IsAdmissibleShift α) : D →ₗ[𝕜] q.FormSpace α hα :=
  (q.toFormSpace hα).toLinearMap ∘ₗ Submodule.inclusion hD

private theorem toFormSpaceOfLE_apply {D : Submodule 𝕜 H} (hD : D ≤ q.domain) {α : ℝ}
    (hα : q.IsAdmissibleShift α) (x : D) :
    toFormSpaceOfLE hD hα x = q.toFormSpace hα ⟨x, hD x.property⟩ :=
  rfl

/-- **The domain of the represented operator is a form core** (Kato, Chapter VI, Theorem 2.1): for a
closed form `q`, the vectors of the domain of `q.operator hd` are dense in the form space of every
admissible shift. This is the semibounded case of
`ContinuousLinearMap.dense_preimage_closedFormDomain`. -/
theorem denseRange_toFormSpace_domain_operator (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) {α : ℝ} (hα : q.IsAdmissibleShift α) :
    DenseRange fun x : (q.operator hd).domain ↦
      q.toFormSpace hα ⟨x, q.domain_operator_le hd x.property⟩ := by
  let : CompleteSpace (q.FormSpace α hα) :=
    (q.isClosed_iff_completeSpace hα).1 hq
  have hunit := ContinuousLinearMap.isUnit_continuousLinearMapOfBilin_shiftedForm (q.inclusion hα)
    one_pos le_rfl (q.norm_sq_le_re_formCLM_add hα)
  rw [← ContinuousLinearMap.scalarShiftedForm_ofReal] at hunit
  refine (ContinuousLinearMap.dense_preimage_closedFormDomain (q.inclusion hα)
    (q.inclusion_injective hα) (q.formCLM hα) hunit).mono fun w hw ↦ ?_
  obtain ⟨u, rfl⟩ := (q.toFormSpace hα).surjective w
  rw [Set.mem_preimage, inclusion_toFormSpace, SetLike.mem_coe,
    ← ContinuousLinearMap.domain_closedFormOperator (q.inclusion hα) (q.inclusion_injective hα)
      (q.denseRange_inclusion hα hd), ← q.operator_eq_closedFormOperator hα hd] at hw
  exact ⟨⟨u, hw⟩, rfl⟩

/-- A shift large enough for `q` and for `q'`. -/
private theorem exists_isAdmissibleShift_and :
    ∃ α, q.IsAdmissibleShift α ∧ q'.IsAdmissibleShift α := by
  obtain ⟨γ, hγ⟩ := q.exists_isLowerBound
  obtain ⟨γ', hγ'⟩ := q'.exists_isLowerBound
  refine ⟨1 + max (-γ) (-γ'), (q.isAdmissibleShift_iff).2 ⟨γ, hγ, ?_⟩,
    (q'.isAdmissibleShift_iff).2 ⟨γ', hγ', ?_⟩⟩
  · linarith [le_max_left (-γ) (-γ')]
  · linarith [le_max_right (-γ) (-γ')]

/-- Every vector of the form domain of a closed form is the limit, in a form space, of vectors of
the domain of the operator. -/
private theorem exists_seq_tendsto_toFormSpace_operator (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) {α : ℝ} (hα : q.IsAdmissibleShift α) (u : q.domain) :
    ∃ s : ℕ → (q.operator hd).domain,
      Tendsto (fun n ↦ q.toFormSpace hα ⟨s n, q.domain_operator_le hd (s n).property⟩) atTop
        (𝓝 (q.toFormSpace hα u)) := by
  obtain ⟨y, hy, hyu⟩ := mem_closure_iff_seq_limit.1
    (denseRange_toFormSpace_domain_operator hq hd hα (q.toFormSpace hα u))
  choose s hs using hy
  exact ⟨s, hyu.congr fun n ↦ (hs n).symm⟩

/-- Convergence in a form space implies convergence of the underlying vectors. -/
private theorem tendsto_coe_of_tendsto_toFormSpace {ι : Type*} {l : Filter ι} {α : ℝ}
    (hα : q.IsAdmissibleShift α) {f : ι → q.domain} {u : q.domain}
    (hf : Tendsto (fun n ↦ q.toFormSpace hα (f n)) l (𝓝 (q.toFormSpace hα u))) :
    Tendsto (fun n ↦ (f n : H)) l (𝓝 (u : H)) := by
  have hi := ((q.inclusion hα).continuous.tendsto _).comp hf
  rw [inclusion_toFormSpace] at hi
  exact hi.congr fun n ↦ q.inclusion_toFormSpace hα _

/-! ### Approximation by the operator domain -/

/-- Vectors of the operator domain converging in a form space converge in `H`, and so do their
energies. -/
private theorem tendsto_inner_operator_of_tendsto_toFormSpace (hd : Dense (q.domain : Set H))
    {α : ℝ} (hα : q.IsAdmissibleShift α) {s : ℕ → (q.operator hd).domain} {x : q.domain}
    (hs : Tendsto (fun n ↦ q.toFormSpace hα ⟨s n, q.domain_operator_le hd (s n).property⟩) atTop
      (𝓝 (q.toFormSpace hα x))) :
    Tendsto (fun n ↦ (s n : H)) atTop (𝓝 x) ∧
      Tendsto (fun n ↦ ⟪q.operator hd (s n), (s n : H)⟫_𝕜) atTop (𝓝 (q.form x x)) := by
  have hc : Continuous fun z : q.FormSpace α hα ↦ q.formCLM hα z z :=
    (q.formCLM hα).continuous.clm_apply continuous_id
  refine ⟨tendsto_coe_of_tendsto_toFormSpace hα hs, ?_⟩
  rw [← q.formCLM_toFormSpace hα]
  refine ((hc.tendsto _).comp hs).congr fun n ↦ ?_
  rw [Function.comp_apply, formCLM_toFormSpace, form_eq_inner_operator]

/-- **The operator domain approximates the form domain together with the form.** For a closed form
`q` with operator `A`, every vector `x` of the form domain is the limit in `H` of vectors `xₙ` of
the domain of `A` with `⟪A xₙ, xₙ⟫_𝕜 → q(x, x)`. -/
theorem exists_seq_tendsto_inner_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (x : q.domain) :
    ∃ s : ℕ → (q.operator hd).domain, Tendsto (fun n ↦ (s n : H)) atTop (𝓝 x) ∧
      Tendsto (fun n ↦ ⟪q.operator hd (s n), (s n : H)⟫_𝕜) atTop (𝓝 (q.form x x)) := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  obtain ⟨s, hs⟩ := exists_seq_tendsto_toFormSpace_operator hq hd hα x
  exact ⟨s, tendsto_inner_operator_of_tendsto_toFormSpace hd hα hs⟩

/-- **Lower bounds of a closed form are those of its operator.** -/
theorem isLowerBound_iff_forall_operator (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) {γ : ℝ} :
    q.IsLowerBound γ ↔ ∀ x : (q.operator hd).domain,
      γ * ‖(x : H)‖ ^ 2 ≤ re ⟪q.operator hd x, (x : H)⟫_𝕜 := by
  refine ⟨fun h ↦ q.mul_norm_sq_le_re_inner_operator hd h,
    fun h ↦ (q.isLowerBound_iff).2 fun x ↦ ?_⟩
  obtain ⟨s, hs, hAs⟩ := exists_seq_tendsto_inner_operator hq hd x
  exact le_of_tendsto_of_tendsto' ((hs.norm.pow 2).const_mul γ)
    ((RCLike.continuous_re.tendsto _).comp hAs) fun n ↦ h (s n)

/-- **Projecting onto a reducing subspace does not increase the form norm.** If `U` reduces the
operator `A` of `q` and `x` lies in the domain of `A`, then the form norm of `P x` is at most that
of `x`, where `P` is the orthogonal projection onto `U`: the vectors `P x` and `x - P x` are
orthogonal for the shifted form, since `A (P x) ∈ U` and `x - P x ∈ Uᗮ`. -/
private theorem norm_toFormSpace_le_of_coe_eq_starProjection (hd : Dense (q.domain : Set H))
    {U : Submodule 𝕜 H} [U.HasOrthogonalProjection] (hU : (q.operator hd).IsReducing U) {α : ℝ}
    (hα : q.IsAdmissibleShift α) (x : (q.operator hd).domain) {w : q.domain}
    (hw : (w : H) = U.starProjection x) :
    ‖q.toFormSpace hα w‖ ≤ ‖q.toFormSpace hα ⟨x, q.domain_operator_le hd x.property⟩‖ := by
  let p : (q.operator hd).domain := ⟨_, hU.starProjection_mem_domain x.property⟩
  obtain rfl : w = ⟨p, q.domain_operator_le hd p.property⟩ := Subtype.ext hw
  let r : q.domain := ⟨_, q.domain_operator_le hd (hU.sub_starProjection_mem_domain x.property)⟩
  have hr : (r : H) ∈ Uᗮ := U.sub_starProjection_mem_orthogonal _
  have hxr : (⟨x, q.domain_operator_le hd x.property⟩ : q.domain) =
      ⟨p, q.domain_operator_le hd p.property⟩ + r :=
    Subtype.ext (add_sub_cancel _ _).symm
  have horth : ⟪q.toFormSpace hα ⟨p, q.domain_operator_le hd p.property⟩,
      q.toFormSpace hα r⟫_𝕜 = 0 := by
    rw [inner_toFormSpace, shiftedInner_def, form_eq_inner_operator,
      Submodule.inner_right_of_mem_orthogonal
        (hU.isInvariant.apply_mem p (U.starProjection_apply_mem _)) hr,
      Submodule.inner_right_of_mem_orthogonal (U.starProjection_apply_mem _) hr, mul_zero,
      add_zero]
  rw [hxr, map_add, mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _),
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- **Approximation inside a reducing subspace.** Let `U` be a closed subspace reducing the operator
`A` of a closed form `q`, for instance `U = (ker A)ᗮ`. Every vector `x` of `U` in the form domain is
the limit in `H` of vectors `xₙ` of `U` in the domain of `A` with `⟪A xₙ, xₙ⟫_𝕜 → q(x, x)`: project
onto `U` an approximation from the operator domain in the form norm, which the projection does not
increase. -/
theorem exists_seq_mem_tendsto_inner_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    {U : Submodule 𝕜 H} [U.HasOrthogonalProjection] (hU : (q.operator hd).IsReducing U)
    (x : q.domain) (hx : (x : H) ∈ U) :
    ∃ y : ℕ → (q.operator hd).domain, (∀ n, (y n : H) ∈ U) ∧
      Tendsto (fun n ↦ (y n : H)) atTop (𝓝 x) ∧
      Tendsto (fun n ↦ ⟪q.operator hd (y n), (y n : H)⟫_𝕜) atTop (𝓝 (q.form x x)) := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  let : CompleteSpace (q.FormSpace α hα) := (q.isClosed_iff_completeSpace hα).1 hq
  obtain ⟨s, hs⟩ := exists_seq_tendsto_toFormSpace_operator hq hd hα x
  let y (n : ℕ) : (q.operator hd).domain := ⟨_, hU.starProjection_mem_domain (s n).property⟩
  let f (n : ℕ) : q.FormSpace α hα := q.toFormSpace hα ⟨y n, q.domain_operator_le hd (y n).property⟩
  -- The projected sequence is Cauchy in the form space, since the projection is a contraction.
  have hf : CauchySeq f := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    exact norm_toFormSpace_le_of_coe_eq_starProjection hd hU hα (s m - s n)
      (by simp [y])
  -- Its limit is `x`, which is the limit in `H` of the projections of `s n`.
  have hy : Tendsto (fun n ↦ (y n : H)) atTop (𝓝 x) := by
    have hP := (U.starProjection.continuous.tendsto _).comp
      (tendsto_coe_of_tendsto_toFormSpace hα hs)
    rwa [Submodule.starProjection_eq_self_iff.2 hx] at hP
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hf
  obtain rfl : z = q.toFormSpace hα x := q.inclusion_injective hα <|
    (tendsto_nhds_unique (((q.inclusion hα).continuous.tendsto z).comp hz)
      (hy.congr fun n ↦ (q.inclusion_toFormSpace hα _).symm)).trans
      (q.inclusion_toFormSpace hα x).symm
  exact ⟨y, fun n ↦ U.starProjection_apply_mem _,
    tendsto_inner_operator_of_tendsto_toFormSpace hd hα hz⟩

/-- **Form bounds inside a reducing subspace.** Let `U` be a closed subspace reducing the operator
`A` of a closed form `q`. Then `c ‖x‖ ^ 2 ≤ re q(x, x)` for every `x` of `U` in the form domain
exactly when `c ‖y‖ ^ 2 ≤ re ⟪A y, y⟫_𝕜` for every `y` of `U` in the domain of `A`. -/
theorem forall_mem_mul_norm_sq_le_re_form_iff (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    {U : Submodule 𝕜 H} [U.HasOrthogonalProjection] (hU : (q.operator hd).IsReducing U) {c : ℝ} :
    (∀ x : q.domain, (x : H) ∈ U → c * ‖(x : H)‖ ^ 2 ≤ re (q.form x x)) ↔
      ∀ y : (q.operator hd).domain, (y : H) ∈ U →
        c * ‖(y : H)‖ ^ 2 ≤ re ⟪q.operator hd y, (y : H)⟫_𝕜 := by
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa only [form_eq_inner_operator] using h ⟨y, q.domain_operator_le hd y.property⟩ hy
  · obtain ⟨y, hyU, hy, hAy⟩ := exists_seq_mem_tendsto_inner_operator hq hd hU x hx
    exact le_of_tendsto_of_tendsto' ((hy.norm.pow 2).const_mul c)
      ((RCLike.continuous_re.tendsto _).comp hAy) fun n ↦ h (y n) (hyU n)

/-- **The Rayleigh infimum of a closed form inside a reducing subspace.** Let `U` be a closed
subspace reducing the operator `A` of a closed form `q`. The Rayleigh quotients
`re q(x, x) / ‖x‖ ^ 2` over the nonzero vectors of `U` in the form domain and the quotients
`re ⟪A y, y⟫_𝕜 / ‖y‖ ^ 2` over the nonzero vectors of `U` in the domain of `A` have the same
greatest lower bound. -/
theorem isGLB_rayleigh_form_iff (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    {U : Submodule 𝕜 H} [U.HasOrthogonalProjection] (hU : (q.operator hd).IsReducing U) {m : ℝ} :
    IsGLB ((fun x : q.domain ↦ re (q.form x x) / ‖(x : H)‖ ^ 2) ''
        {x | (x : H) ∈ U ∧ (x : H) ≠ 0}) m ↔
      IsGLB ((fun y : (q.operator hd).domain ↦
          re ⟪q.operator hd y, (y : H)⟫_𝕜 / ‖(y : H)‖ ^ 2) ''
        {y | (y : H) ∈ U ∧ (y : H) ≠ 0}) m := by
  refine isGLB_congr (Set.ext fun c ↦ ?_)
  rw [LinearPMap.mem_lowerBounds_rayleigh_iff, ← forall_mem_mul_norm_sq_le_re_form_iff hq hd hU]
  refine mem_lowerBounds_div_norm_sq_iff (S := (U : Set H)) fun x hx ↦ ?_
  obtain rfl : x = 0 := Subtype.ext hx
  simp

section

variable (hq : q.IsClosed) (hq' : q'.IsClosed)
  (hd : Dense (q.domain : Set H)) (hd' : Dense (q'.domain : Set H))
  (h : q.operator hd = q'.operator hd')

include h in
/-- Two forms representing the same operator agree on the domain of the operator. -/
private theorem form_eq_form_of_operator_eq (x : (q.operator hd).domain)
    (hx : (x : H) ∈ q'.domain) {v : q.domain} {v' : q'.domain} (hv : (v : H) = v') :
    q.form ⟨x, q.domain_operator_le hd x.property⟩ v = q'.form ⟨x, hx⟩ v' := by
  rw [q.form_eq_inner_operator hd x, q'.form_eq_inner_operator hd' ⟨x, h ▸ x.property⟩,
    LinearPMap.congr_fun h x.property (h ▸ x.property), hv]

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
  let J := toFormSpaceOfLE (q.domain_operator_le hd) hα
  let J' := toFormSpaceOfLE hle hα'
  have hnorm (x : (q.operator hd).domain) : ‖J x‖ = ‖J' x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [toFormSpaceOfLE_apply, toFormSpaceOfLE_apply, norm_toFormSpace_sq, norm_toFormSpace_sq,
      form_eq_form_of_operator_eq hd hd' h x (hle x.property)
        (v := ⟨x, q.domain_operator_le hd x.property⟩) (v' := ⟨x, hle x.property⟩) rfl]
  obtain ⟨s, hs₀⟩ := exists_seq_tendsto_toFormSpace_operator hq hd hα u
  have hs' : Tendsto (fun n ↦ J (s n)) atTop (𝓝 (q.toFormSpace hα u)) :=
    hs₀.congr fun n ↦ (toFormSpaceOfLE_apply _ hα (s n)).symm
  have hc : CauchySeq fun n ↦ J' (s n) := by
    have := cauchySeq_iff_tendsto_dist_atTop_0.1 hs'.cauchySeq
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (this.congr fun p ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, hnorm]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨u', rfl⟩ := (q'.toFormSpace hα').surjective w
  have hw' : Tendsto (fun n ↦ q'.toFormSpace hα' ⟨s n, hle (s n).property⟩) atTop
      (𝓝 (q'.toFormSpace hα' u')) :=
    hw.congr fun n ↦ toFormSpaceOfLE_apply hle hα' (s n)
  refine ⟨s, u', ?_, hs₀, hw'⟩
  -- Both limits are the limit of `s n` in `H`.
  exact tendsto_nhds_unique (tendsto_coe_of_tendsto_toFormSpace hα' hw')
    (tendsto_coe_of_tendsto_toFormSpace hα hs₀)

include hq hq' h in
/-- If `q` and `q'` represent the same operator, then the domain of `q` lies in that of `q'`. -/
private theorem domain_le_of_operator_eq : q.domain ≤ q'.domain := fun x hx ↦ by
  obtain ⟨α, hα, hα'⟩ := exists_isAdmissibleShift_and (q := q) (q' := q')
  obtain ⟨-, u', hu', -⟩ := exists_tendsto_toFormSpace hq hq' hd hd' h hα hα' ⟨x, hx⟩
  have hx' := u'.property
  rwa [hu'] at hx'

include hq hq' h in
/-- A closed form is determined by the operator it represents (Kato, Chapter VI, Theorem 2.7). -/
theorem eq_of_operator_eq : q = q' := by
  obtain ⟨α, hα, hα'⟩ := exists_isAdmissibleShift_and (q := q) (q' := q')
  refine ext_of_form_eq (le_antisymm (domain_le_of_operator_eq hq hq' hd hd' h)
    (domain_le_of_operator_eq hq' hq hd' hd h.symm)) fun u v u' v' hu hv ↦ ?_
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
  exact (form_eq_form_of_operator_eq hd hd' h (s n) _ rfl).symm

include hq hq' in
/-- **A closed form is determined by its operator** (uniqueness in the representation theorem; Kato,
Chapter VI, Theorem 2.7): two closed semibounded forms with dense domains represent the same
self-adjoint operator exactly when they are equal. -/
theorem operator_inj : q.operator hd = q'.operator hd' ↔ q = q' :=
  ⟨eq_of_operator_eq hq hq' hd hd', fun h ↦ by subst h; rfl⟩

end

end SemiboundedForm

end TauCeti

/-! ### Every semibounded self-adjoint operator has a unique closed form -/

namespace LinearPMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {γ : ℝ}

/-- **The representation theorem for closed forms, converse.** A self-adjoint operator `A` with a
lower bound is the operator of exactly one closed semibounded form. -/
theorem _root_.IsSelfAdjoint.existsUnique_semiboundedForm {A : H →ₗ.[𝕜] H} (hA : IsSelfAdjoint A)
    (hγ : ∀ x : A.domain, γ * ‖(x : H)‖ ^ 2 ≤ re ⟪A x, (x : H)⟫_𝕜) :
    ∃! q : SemiboundedForm 𝕜 H, q.IsClosed ∧
      ∃ hd : Dense (q.domain : Set H), q.operator hd = A := by
  have hS : A.IsSymmetricBoundedBelow γ := ⟨hA.isFormalAdjoint, hγ⟩
  -- The Friedrichs extension of the self-adjoint `A` is `A` itself.
  have hF : (friedrichsClosedForm hS).operator
      (dense_domain_friedrichsClosedForm hS hA.dense_domain) = A := by
    rw [operator_friedrichsClosedForm]
    exact (eq_friedrichsExtension_of_isSelfAdjoint hS hA.dense_domain hA le_rfl fun x ↦
      ⟨_, friedrichsInclusion_toFriedrichsSpace hS x⟩).symm
  exact ⟨friedrichsClosedForm hS, ⟨isClosed_friedrichsClosedForm hS,
    dense_domain_friedrichsClosedForm hS hA.dense_domain, hF⟩, fun q ⟨hq, hd, h⟩ ↦
    SemiboundedForm.eq_of_operator_eq hq (isClosed_friedrichsClosedForm hS) hd
      (dense_domain_friedrichsClosedForm hS hA.dense_domain) (h.trans hF.symm)⟩

end LinearPMap
