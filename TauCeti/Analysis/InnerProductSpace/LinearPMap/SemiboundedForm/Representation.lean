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
a closed subspace `U` whose orthogonal complement lies in the kernel of `A`, such as `U = (ker A)ᗮ`:
projecting onto `U` changes neither `A x` nor `⟪A x, x⟫_𝕜`
(`TauCeti.SemiboundedForm.exists_seq_mem_tendsto_inner_operator`). So a lower bound of the form on
`U` passes from the operator domain to the form domain
(`TauCeti.SemiboundedForm.mul_norm_sq_le_re_form_of_mem`); this is how a spectral gap above the
kernel, stated on the operator domain, extends to every vector of finite energy.

Closedness is needed. The restriction of `q` to a proper form core containing the domain of the
operator is not closed and represents the same operator.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.1,
  Theorems 2.1 and 2.7.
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
  have hu := (denseRange_toFormSpace_domain_operator hq hd hα).induction_on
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

/-- **The operator domain approximates the form domain together with the form.** For a closed form
`q` with operator `A`, every vector `x` of the form domain is the limit in `H` of vectors `xₙ` of
the domain of `A` with `⟪A xₙ, xₙ⟫_𝕜 → q(x, x)`. -/
theorem exists_seq_tendsto_inner_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (x : q.domain) :
    ∃ s : ℕ → (q.operator hd).domain, Tendsto (fun n ↦ (s n : H)) atTop (𝓝 x) ∧
      Tendsto (fun n ↦ ⟪q.operator hd (s n), (s n : H)⟫_𝕜) atTop (𝓝 (q.form x x)) := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  obtain ⟨s, hs⟩ := exists_seq_tendsto_toFormSpace_operator hq hd hα x
  have hc : Continuous fun z : q.FormSpace α hα ↦ q.formCLM hα z z :=
    (q.formCLM hα).continuous.clm_apply continuous_id
  refine ⟨s, tendsto_coe_of_tendsto_toFormSpace hα hs, ?_⟩
  rw [← q.formCLM_toFormSpace hα]
  refine ((hc.tendsto _).comp hs).congr fun n ↦ ?_
  rw [Function.comp_apply, formCLM_toFormSpace, form_eq_inner_operator]

/-- **Approximation inside a subspace.** Let `U` be a closed subspace whose orthogonal complement
lies in the kernel of the operator `A` of a closed form `q`, for instance `U = (ker A)ᗮ`. Every
vector `x` of `U` in the form domain is the limit in `H` of vectors `xₙ` of `U` in the domain of `A`
with `⟪A xₙ, xₙ⟫_𝕜 → q(x, x)`. -/
theorem exists_seq_mem_tendsto_inner_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    {U : Submodule 𝕜 H} [U.HasOrthogonalProjection] (hU : Uᗮ ≤ (q.operator hd).ker)
    (x : q.domain) (hx : (x : H) ∈ U) :
    ∃ y : ℕ → (q.operator hd).domain, (∀ n, (y n : H) ∈ U) ∧
      Tendsto (fun n ↦ (y n : H)) atTop (𝓝 x) ∧
      Tendsto (fun n ↦ ⟪q.operator hd (y n), (y n : H)⟫_𝕜) atTop (𝓝 (q.form x x)) := by
  obtain ⟨s, hsx, hsq⟩ := exists_seq_tendsto_inner_operator hq hd x
  -- The components of `s n` in `Uᗮ ≤ ker A` lie in the domain of `A`.
  have hk (n : ℕ) : (s n : H) - U.starProjection (s n) ∈ (q.operator hd).ker :=
    hU (U.sub_starProjection_mem_orthogonal _)
  let k (n : ℕ) : (q.operator hd).domain := ⟨_, LinearPMap.ker_le_domain (hk n)⟩
  have hAk (n : ℕ) : q.operator hd (k n) = 0 := LinearPMap.coe_mem_ker_iff.1 (hk n)
  -- `A (s n)` is orthogonal to the kernel component, since `q` is Hermitian.
  have horth (n : ℕ) : ⟪q.operator hd (s n), (k n : H)⟫_𝕜 = 0 := by
    have h := q.form_eq_inner_operator hd (k n) ⟨s n, q.domain_operator_le hd (s n).property⟩
    rw [hAk, inner_zero_left] at h
    calc ⟪q.operator hd (s n), (k n : H)⟫_𝕜
        = q.form ⟨s n, q.domain_operator_le hd (s n).property⟩
            ⟨k n, q.domain_operator_le hd (k n).property⟩ :=
          (q.form_eq_inner_operator hd (s n)
            ⟨k n, q.domain_operator_le hd (k n).property⟩).symm
      _ = 0 := by rw [q.form_apply_eq_star, h, star_zero]
  refine ⟨fun n ↦ s n - k n, fun n ↦ ?_, ?_, ?_⟩
  · simp [k]
  · -- The projections onto `U` of `s n` converge to the projection of `x`, which is `x`.
    have hP := (U.starProjection.continuous.tendsto _).comp hsx
    rw [Submodule.starProjection_eq_self_iff.2 hx] at hP
    simpa [k, Function.comp_def] using hP
  · -- Removing the kernel component changes neither `A (s n)` nor its pairing with `s n`.
    refine hsq.congr fun n ↦ ?_
    change _ = ⟪q.operator hd (s n - k n), ((s n - k n : (q.operator hd).domain) : H)⟫_𝕜
    rw [LinearPMap.map_sub, hAk, sub_zero, Submodule.coe_sub, inner_sub_right, horth, sub_zero]

/-- **Form bounds extend from the operator domain inside a subspace.** Let `U` be a closed subspace
whose orthogonal complement lies in the kernel of the operator `A` of a closed form `q`. If
`c ‖y‖ ^ 2 ≤ re ⟪A y, y⟫_𝕜` for every `y` of `U` in the domain of `A`, then
`c ‖x‖ ^ 2 ≤ re q(x, x)` for every `x` of `U` in the form domain. -/
theorem mul_norm_sq_le_re_form_of_mem (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    {U : Submodule 𝕜 H} [U.HasOrthogonalProjection] (hU : Uᗮ ≤ (q.operator hd).ker) {c : ℝ}
    (h : ∀ y : (q.operator hd).domain, (y : H) ∈ U →
      c * ‖(y : H)‖ ^ 2 ≤ re ⟪q.operator hd y, (y : H)⟫_𝕜)
    (x : q.domain) (hx : (x : H) ∈ U) :
    c * ‖(x : H)‖ ^ 2 ≤ re (q.form x x) := by
  obtain ⟨y, hyU, hy, hAy⟩ := exists_seq_mem_tendsto_inner_operator hq hd hU x hx
  exact le_of_tendsto_of_tendsto' ((hy.norm.pow 2).const_mul c)
    ((RCLike.continuous_re.tendsto _).comp hAy) fun n ↦ h (y n) (hyU n)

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
