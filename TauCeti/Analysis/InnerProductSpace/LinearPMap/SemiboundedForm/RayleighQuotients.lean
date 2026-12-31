/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.RayleighQuotients
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Rayleigh.Bottom
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom

/-!
# Rayleigh quotients of a closed form on a reducing subspace

Let `q` be a closed semibounded form on a dense subspace of an inner product space `H` over `ℝ` or
`ℂ`, let `A` be the operator it represents, and let `K` be a subspace of `H`. The Rayleigh quotients
`re (q u u) / ‖u‖ ^ 2` over the nonzero vectors `u` of the form domain that lie in `K` include the
Rayleigh quotients `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors of `dom A ∩ K`. If `K` reduces
`A`, the two sets have the same lower bounds
(`TauCeti.SemiboundedForm.lowerBounds_rayleighQuotients_eq`), hence the same infimum. Neither
statement needs `H` to be complete. This is how a spectral gap above the kernel, a lower bound of
`A` on `dom A ∩ (ker A)ᗮ`, extends to every vector of finite energy orthogonal to the kernel
(`TauCeti.SemiboundedForm.forall_mem_mul_norm_sq_le_re_form_iff`).

If `H` is a complex Hilbert space, then `A` is self-adjoint, and for `K ≠ 0` the infimum is the
bottom of the spectrum of the reduced part of `A`. Completeness is used only for these spectral
statements.

The statements are those for a bounded form on a Banach space, in
`TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.RayleighQuotients`, applied to a form
space of `q`, which is complete because `q` is closed: the two sets of Rayleigh quotients are equal
(`TauCeti.SemiboundedForm.rayleighQuotients_eq_formRayleighQuotients`).

Lower bounds on `K` and on `Kᗮ` combine to a bound on the whole form domain: if `K` reduces `A`,
`t * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on `dom A ∩ K` and `s * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on `dom A ∩ Kᗮ`, for
example with `s` a lower bound of `q`, then with the orthogonal projection `P` onto `K`

`t * ‖P u‖ ^ 2 + s * ‖u - P u‖ ^ 2 ≤ re (q u u)`

for every `u` of the form domain, since the form of `A` splits along `K ⊕ Kᗮ`.

Reduction is needed: `dom A ∩ K` can be zero for a line `K` spanned by a vector of the form domain.

## Main declarations

* `TauCeti.SemiboundedForm.rayleighQuotients`: the set of Rayleigh quotients of a form on `K`, with
  elements `TauCeti.SemiboundedForm.mem_rayleighQuotients_iff`.
* `TauCeti.SemiboundedForm.rayleighQuotients_eq_formRayleighQuotients`: they are the Rayleigh
  quotients of the form on a form space.
* `TauCeti.SemiboundedForm.lowerBounds_rayleighQuotients_eq`,
  `TauCeti.SemiboundedForm.isGLB_rayleighQuotients_iff`: on a reducing subspace, the Rayleigh
  quotients of the form and of its operator have the same lower bounds.
* `TauCeti.SemiboundedForm.forall_mem_mul_norm_sq_le_re_form_iff`: the same for the inequalities
  `t * ‖u‖ ^ 2 ≤ re (q u u)` on the subspace.
* `TauCeti.SemiboundedForm.mul_norm_starProjection_sq_add_le_re_form`: lower bounds on a reducing
  subspace and on its orthogonal complement combine to a bound on the whole form domain.
* `TauCeti.SemiboundedForm.sInf_rayleighQuotients_eq_rayleighBottom`: the two infima agree.
* `TauCeti.SemiboundedForm.isGLB_rayleighQuotients_top`,
  `TauCeti.SemiboundedForm.isGLB_rayleighQuotients_spectralBottom`,
  `TauCeti.SemiboundedForm.isLeast_realSpectrum_restrict_sInf_rayleighQuotients`,
  `TauCeti.SemiboundedForm.le_sInf_rayleighQuotients_iff_spectralPVM_proj_Iio_eq_zero`: over `ℂ`,
  the infimum is the least point of the spectrum of the reduced part, and its lower bounds through
  the spectral measure.
-/

public section

open RCLike TauCeti
open scoped InnerProductSpace

namespace TauCeti

namespace SemiboundedForm

section RCLike

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {q : SemiboundedForm 𝕜 H} {K : Submodule 𝕜 H} {γ : ℝ}

/-- The **Rayleigh quotients** of a semibounded form `q` on a subspace `K`: the values
`re (q u u) / ‖u‖ ^ 2` for the nonzero vectors `u` of the form domain that lie in `K`. -/
noncomputable def rayleighQuotients (q : SemiboundedForm 𝕜 H) (K : Submodule 𝕜 H) : Set ℝ :=
  (fun u : q.domain ↦ re (q.form u u) / ‖(u : H)‖ ^ 2) '' {u | (u : H) ∈ K ∧ (u : H) ≠ 0}

/-- The definition of `TauCeti.SemiboundedForm.rayleighQuotients`. -/
theorem rayleighQuotients_def (q : SemiboundedForm 𝕜 H) (K : Submodule 𝕜 H) :
    q.rayleighQuotients K =
      (fun u : q.domain ↦ re (q.form u u) / ‖(u : H)‖ ^ 2) '' {u | (u : H) ∈ K ∧ (u : H) ≠ 0} :=
  (rfl)

/-- The Rayleigh quotients of `q` on `K` are the numbers `re (q u u) / ‖u‖ ^ 2` for the nonzero
vectors `u` of the form domain in `K`. -/
theorem mem_rayleighQuotients_iff {r : ℝ} :
    r ∈ q.rayleighQuotients K ↔
      ∃ u : q.domain, (u : H) ∈ K ∧ (u : H) ≠ 0 ∧ re (q.form u u) / ‖(u : H)‖ ^ 2 = r := by
  simp only [rayleighQuotients_def, Set.mem_image, Set.mem_ofPred_eq, and_assoc]

/-- A nonzero vector of the form domain in `K` gives a Rayleigh quotient of `q` on `K`. -/
theorem div_mem_rayleighQuotients {u : q.domain} (hu : (u : H) ∈ K) (h0 : (u : H) ≠ 0) :
    re (q.form u u) / ‖(u : H)‖ ^ 2 ∈ q.rayleighQuotients K :=
  mem_rayleighQuotients_iff.2 ⟨u, hu, h0, rfl⟩

/-- **Rayleigh quotients on a form space.** For every admissible shift `α`, the Rayleigh quotients
of `q` are those of the bounded form `q.formCLM hα` along the inclusion of the form space. -/
theorem rayleighQuotients_eq_formRayleighQuotients (q : SemiboundedForm 𝕜 H) {α : ℝ}
    (hα : q.IsAdmissibleShift α) (K : Submodule 𝕜 H) :
    q.rayleighQuotients K =
      ContinuousLinearMap.formRayleighQuotients (q.inclusion hα) (q.formCLM hα) K := by
  ext r
  rw [mem_rayleighQuotients_iff, ContinuousLinearMap.mem_formRayleighQuotients_iff,
    ← (q.toFormSpace hα).toEquiv.exists_congr_right]
  simp only [LinearEquiv.coe_toEquiv, inclusion_toFormSpace, formCLM_toFormSpace]

/-- The set of Rayleigh quotients of `q` grows with the subspace. -/
@[gcongr]
theorem rayleighQuotients_mono {K' : Submodule 𝕜 H} (h : K ≤ K') :
    q.rayleighQuotients K ⊆ q.rayleighQuotients K' := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  simpa only [q.rayleighQuotients_eq_formRayleighQuotients hα] using
    ContinuousLinearMap.formRayleighQuotients_mono h

/-- There are no Rayleigh quotients on the zero subspace. -/
@[simp]
theorem rayleighQuotients_bot : q.rayleighQuotients ⊥ = ∅ := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  rw [q.rayleighQuotients_eq_formRayleighQuotients hα,
    ContinuousLinearMap.formRayleighQuotients_bot]

/-- A number `t` is a lower bound of the Rayleigh quotients of `q` on `K` exactly when
`t * ‖u‖ ^ 2 ≤ re (q u u)` for every `u` of the form domain in `K`. -/
theorem mem_lowerBounds_rayleighQuotients_iff {t : ℝ} :
    t ∈ lowerBounds (q.rayleighQuotients K) ↔
      ∀ u : q.domain, (u : H) ∈ K → t * ‖(u : H)‖ ^ 2 ≤ re (q.form u u) :=
  mem_lowerBounds_div_norm_sq_iff (S := (K : Set H)) fun u hu ↦ by
    obtain rfl : u = 0 := Subtype.ext hu
    simp

/-- A lower bound of a form is a lower bound of its Rayleigh quotients on every subspace. -/
theorem IsLowerBound.mem_lowerBounds_rayleighQuotients (hγ : q.IsLowerBound γ)
    (K : Submodule 𝕜 H) : γ ∈ lowerBounds (q.rayleighQuotients K) :=
  mem_lowerBounds_rayleighQuotients_iff.2 fun u _ ↦ q.isLowerBound_iff.1 hγ u

/-- The Rayleigh quotients of a semibounded form are bounded below. -/
theorem bddBelow_rayleighQuotients (q : SemiboundedForm 𝕜 H) (K : Submodule 𝕜 H) :
    BddBelow (q.rayleighQuotients K) :=
  let ⟨γ, hγ⟩ := q.exists_isLowerBound
  ⟨γ, hγ.mem_lowerBounds_rayleighQuotients K⟩

/-- The Rayleigh quotients of the represented operator are Rayleigh quotients of the form. -/
theorem rayleighQuotients_operator_subset (hd : Dense (q.domain : Set H)) (K : Submodule 𝕜 H) :
    (q.operator hd).rayleighQuotients K ⊆ q.rayleighQuotients K := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  rw [q.rayleighQuotients_eq_formRayleighQuotients hα, q.operator_eq_closedFormOperator hα hd]
  exact ContinuousLinearMap.rayleighQuotients_closedFormOperator_subset _ _ _ _ K

/-- The Rayleigh quotients of the represented operator on every subspace are bounded below. -/
theorem bddBelow_rayleighQuotients_operator (hd : Dense (q.domain : Set H))
    (K : Submodule 𝕜 H) : BddBelow ((q.operator hd).rayleighQuotients K) :=
  (q.bddBelow_rayleighQuotients K).mono (rayleighQuotients_operator_subset hd K)

variable [K.HasOrthogonalProjection]

/-- Let `K` reduce the operator `A` of a closed form `q`, and let `re ⟪A x, x⟫` be at least
`t * ‖x‖ ^ 2` on `dom A ∩ K` and at least `s * ‖x‖ ^ 2` on `dom A ∩ Kᗮ`. With `P` the orthogonal
projection onto `K`, `t * ‖P u‖ ^ 2 + s * ‖u - P u‖ ^ 2 ≤ re (q u u)` on the whole form domain. A
lower bound of `q` can serve as `s`, by `TauCeti.SemiboundedForm.mul_norm_sq_le_re_inner_operator`.
-/
theorem mul_norm_starProjection_sq_add_le_re_form (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) (hK : (q.operator hd).IsReducing K) {t s : ℝ}
    (ht : ∀ x : (q.operator hd).domain, (x : H) ∈ K →
      t * ‖(x : H)‖ ^ 2 ≤ re ⟪q.operator hd x, (x : H)⟫_𝕜)
    (hs : ∀ x : (q.operator hd).domain, (x : H) ∈ Kᗮ →
      s * ‖(x : H)‖ ^ 2 ≤ re ⟪q.operator hd x, (x : H)⟫_𝕜) (u : q.domain) :
    t * ‖K.starProjection (u : H)‖ ^ 2 + s * ‖(u : H) - K.starProjection (u : H)‖ ^ 2 ≤
      re (q.form u u) := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have := (q.isClosed_iff_completeSpace hα).1 hq
  rw [q.operator_eq_closedFormOperator hα hd] at hK ht hs
  simpa only [inclusion_toFormSpace, formCLM_toFormSpace] using
    ContinuousLinearMap.mul_norm_starProjection_sq_add_le_re_of_coercive (q.inclusion hα)
      (q.inclusion_injective hα) (q.denseRange_inclusion hα hd) one_pos
      (q.norm_sq_le_re_formCLM_add hα) hK ht hs (q.toFormSpace hα u)

/-- On a reducing subspace, the Rayleigh quotients of a closed form and of its operator have the
same lower bounds. -/
theorem lowerBounds_rayleighQuotients_eq (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) :
    lowerBounds (q.rayleighQuotients K) = lowerBounds ((q.operator hd).rayleighQuotients K) := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have := (q.isClosed_iff_completeSpace hα).1 hq
  rw [q.operator_eq_closedFormOperator hα hd] at hK ⊢
  rw [q.rayleighQuotients_eq_formRayleighQuotients hα]
  exact ContinuousLinearMap.lowerBounds_formRayleighQuotients_eq (q.inclusion hα)
    (q.inclusion_injective hα) (q.denseRange_inclusion hα hd) one_pos
    (q.norm_sq_le_re_formCLM_add hα) hK

/-- **Form bounds inside a reducing subspace.** Let `K` be a subspace reducing the operator `A` of a
closed form `q`. Then `t * ‖u‖ ^ 2 ≤ re (q u u)` for every `u` of the form domain in `K` exactly
when `t * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` for every `x` of `dom A ∩ K`. -/
theorem forall_mem_mul_norm_sq_le_re_form_iff (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) {t : ℝ} :
    (∀ u : q.domain, (u : H) ∈ K → t * ‖(u : H)‖ ^ 2 ≤ re (q.form u u)) ↔
      ∀ x : (q.operator hd).domain, (x : H) ∈ K →
        t * ‖(x : H)‖ ^ 2 ≤ re ⟪q.operator hd x, (x : H)⟫_𝕜 := by
  rw [← mem_lowerBounds_rayleighQuotients_iff, lowerBounds_rayleighQuotients_eq hq hd hK,
    LinearPMap.mem_lowerBounds_rayleighQuotients_iff]

/-- On a reducing subspace, the Rayleigh quotients of a closed form and of its operator have the
same greatest lower bound. -/
theorem isGLB_rayleighQuotients_iff (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) {m : ℝ} :
    IsGLB (q.rayleighQuotients K) m ↔ IsGLB ((q.operator hd).rayleighQuotients K) m :=
  isGLB_congr (lowerBounds_rayleighQuotients_eq hq hd hK)

/-- A closed form has Rayleigh quotients on every nonzero subspace that reduces its operator. -/
theorem rayleighQuotients_nonempty (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) (hK0 : K ≠ ⊥) : (q.rayleighQuotients K).Nonempty := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have := (q.isClosed_iff_completeSpace hα).1 hq
  rw [q.operator_eq_closedFormOperator hα hd] at hK
  rw [q.rayleighQuotients_eq_formRayleighQuotients hα]
  exact ContinuousLinearMap.formRayleighQuotients_nonempty (q.inclusion hα)
    (q.inclusion_injective hα) (q.denseRange_inclusion hα hd) one_pos
    (q.norm_sq_le_re_formCLM_add hα) hK hK0

/-- **The two Rayleigh infima agree.** On a subspace `K` that reduces the operator `A` of a closed
form `q`, the infimum of `re (q u u) / ‖u‖ ^ 2` over the nonzero vectors `u` of the form domain in
`K` is the infimum of `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors `x` of `dom A ∩ K`. For
`K = 0` both are infima of the empty set. -/
theorem sInf_rayleighQuotients_eq_rayleighBottom (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) :
    sInf (q.rayleighQuotients K) = (q.operator hd).rayleighBottom K := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have := (q.isClosed_iff_completeSpace hα).1 hq
  rw [q.operator_eq_closedFormOperator hα hd] at hK ⊢
  rw [q.rayleighQuotients_eq_formRayleighQuotients hα]
  exact ContinuousLinearMap.sInf_formRayleighQuotients_eq_rayleighBottom (q.inclusion hα)
    (q.inclusion_injective hα) (q.denseRange_inclusion hα hd) one_pos
    (q.norm_sq_le_re_formCLM_add hα) hK

end RCLike

/-! ### The spectral form of the infimum -/

section Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {q : SemiboundedForm ℂ H} {K : Submodule ℂ H}

/-- The spectrum of the operator of a closed form is bounded below. -/
theorem bddBelow_realSpectrum_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) :
    BddBelow (LinearPMap.realSpectrum (q.operator hd)) := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have := (q.isClosed_iff_completeSpace hα).1 hq
  rw [q.operator_eq_closedFormOperator hα hd]
  exact ContinuousLinearMap.bddBelow_realSpectrum_closedFormOperator (q.inclusion hα)
    (q.inclusion_injective hα) (q.denseRange_inclusion hα hd)
    (q.formCLM_apply_eq_star hα) one_pos (q.norm_sq_le_re_formCLM_add hα)

/-- The bottom of the spectrum of the operator of a closed form `q` is the greatest lower bound of
`re (q u u) / ‖u‖ ^ 2` over the nonzero vectors of the form domain. -/
theorem isGLB_rayleighQuotients_top [Nontrivial H] (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) :
    IsGLB (q.rayleighQuotients ⊤) (q.operator hd).spectralBottom := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have := (q.isClosed_iff_completeSpace hα).1 hq
  rw [q.rayleighQuotients_eq_formRayleighQuotients hα, q.operator_eq_closedFormOperator hα hd]
  exact ContinuousLinearMap.isGLB_formRayleighQuotients_top (q.inclusion hα)
    (q.inclusion_injective hα) (q.denseRange_inclusion hα hd)
    (q.formCLM_apply_eq_star hα) one_pos (q.norm_sq_le_re_formCLM_add hα)

variable [CompleteSpace K] [Nontrivial K]

/-- **The bottom of the spectrum of a reduced part through the form.** Let `K ≠ 0` reduce the
operator `A` of a closed form `q`. The bottom of the spectrum of the reduced part `A_K` is the
greatest lower bound of `re (q u u) / ‖u‖ ^ 2` over the nonzero `u` of the form domain in `K`. -/
theorem isGLB_rayleighQuotients_spectralBottom (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) :
    IsGLB (q.rayleighQuotients K)
      ((q.operator hd).restrict hK.isInvariant.apply_mem).spectralBottom := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have := (q.isClosed_iff_completeSpace hα).1 hq
  revert hK
  rw [q.rayleighQuotients_eq_formRayleighQuotients hα, q.operator_eq_closedFormOperator hα hd]
  exact ContinuousLinearMap.isGLB_formRayleighQuotients_spectralBottom (q.inclusion hα)
    (q.inclusion_injective hα) (q.denseRange_inclusion hα hd)
    (q.formCLM_apply_eq_star hα) one_pos (q.norm_sq_le_re_formCLM_add hα)

/-- The infimum of the Rayleigh quotients of a closed form on a nonzero subspace that reduces its
operator is the least point of the spectrum of the reduced part. -/
theorem isLeast_realSpectrum_restrict_sInf_rayleighQuotients (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) (hK : (q.operator hd).IsReducing K) :
    IsLeast (LinearPMap.realSpectrum ((q.operator hd).restrict hK.isInvariant.apply_mem))
      (sInf (q.rayleighQuotients K)) := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have := (q.isClosed_iff_completeSpace hα).1 hq
  revert hK
  rw [q.rayleighQuotients_eq_formRayleighQuotients hα, q.operator_eq_closedFormOperator hα hd]
  exact ContinuousLinearMap.isLeast_realSpectrum_restrict_sInf_formRayleighQuotients
    (q.inclusion hα) (q.inclusion_injective hα) (q.denseRange_inclusion hα hd)
    (q.formCLM_apply_eq_star hα) one_pos (q.norm_sq_le_re_formCLM_add hα)

/-- The infimum of the Rayleigh quotients of a closed form on a nonzero subspace that reduces its
operator is at least `t` exactly when the spectral measure of the reduced part vanishes on
`(-∞, t)`. -/
theorem le_sInf_rayleighQuotients_iff_spectralPVM_proj_Iio_eq_zero (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) (hK : (q.operator hd).IsReducing K) {t : ℝ} :
    t ≤ sInf (q.rayleighQuotients K) ↔
      (((q.operator hd).restrict hK.isInvariant.apply_mem).spectralPVM
        (hK.isSelfAdjoint_restrict (q.isSelfAdjoint_operator hd hq))).proj
          (Set.Iio t) measurableSet_Iio = 0 := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have := (q.isClosed_iff_completeSpace hα).1 hq
  revert hK
  generalize q.isSelfAdjoint_operator hd hq = hA
  revert hA
  rw [q.rayleighQuotients_eq_formRayleighQuotients hα, q.operator_eq_closedFormOperator hα hd]
  exact fun _ hK ↦
    ContinuousLinearMap.le_sInf_formRayleighQuotients_iff_spectralPVM_proj_Iio_eq_zero
      (q.inclusion hα) (q.inclusion_injective hα) (q.denseRange_inclusion hα hd)
      (q.formCLM_apply_eq_star hα) one_pos (q.norm_sq_le_re_formCLM_add hα) hK

end Complex

end SemiboundedForm

end TauCeti
