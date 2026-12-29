/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.RayleighQuotients
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Representation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.ReducedBottom

/-!
# Rayleigh quotients of a closed form on a reducing subspace

Let `q` be a closed semibounded form on a dense subspace of a Hilbert space `H` over `ℝ` or `ℂ`, let
`A` be the self-adjoint operator it represents, and let `K` be a closed subspace. The Rayleigh
quotients `re (q u u) / ‖u‖ ^ 2` over the nonzero vectors `u` of the form domain that lie in `K`
include the Rayleigh quotients `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors of `dom A ∩ K`. If
`K` reduces `A`, the two sets have the same lower bounds
(`TauCeti.SemiboundedForm.lowerBounds_rayleighQuotients_eq`), hence the same infimum. Over `ℂ` this
infimum is the bottom of the spectrum of the reduced part of `A`.

The proof does not show that `dom A ∩ K` is dense in the part of the form domain in `K`. If
`t * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on `dom A ∩ K` and `γ` is a lower bound of `q`, then with the orthogonal
projection `P` onto `K`

`t * ‖P u‖ ^ 2 + γ * ‖u - P u‖ ^ 2 ≤ re (q u u)`

for `u` in the domain of `A`, since the form of `A` splits along `K ⊕ Kᗮ`. Both sides are continuous
for the form norm, so the inequality holds on the form domain.

Reduction is needed: `dom A ∩ K` can be zero for a line `K` spanned by a vector of the form domain.

## Main declarations

* `TauCeti.SemiboundedForm.rayleighQuotients`: the set of Rayleigh quotients of a form on `K`.
* `TauCeti.SemiboundedForm.forall_mul_norm_sq_le_re_form_iff`: on a reducing subspace, the form and
  its operator have the same lower bounds.
* `TauCeti.SemiboundedForm.sInf_rayleighQuotients_eq`: the two infima agree.
* `TauCeti.SemiboundedForm.isGLB_rayleighQuotients_top`,
  `TauCeti.SemiboundedForm.isGLB_rayleighQuotients_spectralBottom`,
  `TauCeti.SemiboundedForm.isLeast_sInf_rayleighQuotients`,
  `TauCeti.SemiboundedForm.le_sInf_rayleighQuotients_iff`: over `ℂ`, the infimum is the least point
  of the spectrum of the reduced part, and its lower bounds through the spectral measure.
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
  (fun u : q.domain ↦ re (q.form u u) / ‖(u : H)‖ ^ 2) '' {u | (u : H) ∈ K ∧ u ≠ 0}

/-- The definition of `TauCeti.SemiboundedForm.rayleighQuotients`. -/
theorem rayleighQuotients_def (q : SemiboundedForm 𝕜 H) (K : Submodule 𝕜 H) :
    q.rayleighQuotients K =
      (fun u : q.domain ↦ re (q.form u u) / ‖(u : H)‖ ^ 2) '' {u | (u : H) ∈ K ∧ u ≠ 0} :=
  (rfl)

/-- A nonzero vector of the form domain in `K` gives a Rayleigh quotient of `q` on `K`. -/
theorem div_mem_rayleighQuotients {u : q.domain} (hu : (u : H) ∈ K) (h0 : u ≠ 0) :
    re (q.form u u) / ‖(u : H)‖ ^ 2 ∈ q.rayleighQuotients K :=
  ⟨u, ⟨hu, h0⟩, rfl⟩

/-- The set of Rayleigh quotients of `q` grows with the subspace. -/
@[gcongr]
theorem rayleighQuotients_mono {K' : Submodule 𝕜 H} (h : K ≤ K') :
    q.rayleighQuotients K ⊆ q.rayleighQuotients K' :=
  Set.image_mono fun _ hu ↦ ⟨h hu.1, hu.2⟩

/-- There are no Rayleigh quotients on the zero subspace. -/
@[simp]
theorem rayleighQuotients_bot : q.rayleighQuotients ⊥ = ∅ := by
  rw [rayleighQuotients_def, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
  exact fun u hu ↦ hu.2 (Subtype.ext ((Submodule.mem_bot 𝕜).1 hu.1))

/-- A number `t` is a lower bound of the Rayleigh quotients of `q` on `K` exactly when
`t * ‖u‖ ^ 2 ≤ re (q u u)` for every `u` of the form domain in `K`. -/
theorem mem_lowerBounds_rayleighQuotients_iff {t : ℝ} :
    t ∈ lowerBounds (q.rayleighQuotients K) ↔
      ∀ u : q.domain, (u : H) ∈ K → t * ‖(u : H)‖ ^ 2 ≤ re (q.form u u) := by
  refine ⟨fun h u hu ↦ ?_, ?_⟩
  · rcases eq_or_ne u 0 with rfl | h0
    · simp
    · have h0' : 0 < ‖(u : H)‖ ^ 2 := by
        have : (u : H) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
        positivity
      exact (le_div_iff₀ h0').1 (h (div_mem_rayleighQuotients hu h0))
  · rintro h _ ⟨u, ⟨hu, h0⟩, rfl⟩
    have h0' : 0 < ‖(u : H)‖ ^ 2 := by
      have : (u : H) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
      positivity
    exact (le_div_iff₀ h0').2 (h u hu)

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
  rw [LinearPMap.rayleighQuotients_def]
  rintro _ ⟨x, ⟨hx, h0⟩, rfl⟩
  have h := div_mem_rayleighQuotients (q := q) (K := K)
    (u := ⟨x, q.domain_operator_le hd x.property⟩) hx fun h ↦ h0 (Subtype.ext (congrArg
      (fun z : q.domain ↦ (z : H)) h))
  rwa [form_eq_inner_operator] at h

variable [K.HasOrthogonalProjection]

/-- Let `K` reduce the operator `A` of a closed form `q` with lower bound `γ`, and let
`t * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on `dom A ∩ K`. With `P` the orthogonal projection onto `K`,
`t * ‖P u‖ ^ 2 + γ * ‖u - P u‖ ^ 2 ≤ re (q u u)` on the whole form domain. -/
theorem mul_norm_starProjection_sq_add_le_re_form (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) (hγ : q.IsLowerBound γ) (hK : (q.operator hd).IsReducing K)
    {t : ℝ} (ht : ∀ x : (q.operator hd).domain, (x : H) ∈ K →
      t * ‖(x : H)‖ ^ 2 ≤ re ⟪q.operator hd x, (x : H)⟫_𝕜) (u : q.domain) :
    t * ‖K.starProjection (u : H)‖ ^ 2 + γ * ‖(u : H) - K.starProjection (u : H)‖ ^ 2 ≤
      re (q.form u u) := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  let p (z : q.FormSpace α hα) : Prop :=
    t * ‖K.starProjection (q.inclusion hα z)‖ ^ 2 +
      γ * ‖q.inclusion hα z - K.starProjection (q.inclusion hα z)‖ ^ 2 ≤ re (q.formCLM hα z z)
  have hc : Continuous fun z : q.FormSpace α hα ↦ q.formCLM hα z z :=
    (q.formCLM hα).continuous.clm_apply continuous_id
  -- The inequality is closed in the form space and holds on the dense operator domain.
  have hcl : _root_.IsClosed {z | p z} :=
    isClosed_le (by fun_prop) (RCLike.continuous_re.comp hc)
  have hu := (denseRange_toFormSpace_domain_operator hq hd hα).induction_on (p := p)
    (q.toFormSpace hα u) hcl fun x ↦ by
      simp only [p, formCLM_toFormSpace, inclusion_toFormSpace]
      rw [form_eq_inner_operator, hK.inner_apply_self x, _root_.map_add]
      exact add_le_add (ht ⟨_, hK.starProjection_mem_domain x.property⟩
          (K.starProjection_apply_mem _))
        (q.mul_norm_sq_le_re_inner_operator hd hγ
          ⟨_, hK.sub_starProjection_mem_domain x.property⟩)
  simpa only [p, formCLM_toFormSpace, inclusion_toFormSpace] using hu

/-- **Lower bounds on a reducing subspace.** Let `K` reduce the operator `A` of a closed form `q`.
Then `t * ‖u‖ ^ 2 ≤ re (q u u)` for every `u` of the form domain in `K` exactly when
`t * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` for every `x` of `dom A` in `K`. -/
theorem forall_mul_norm_sq_le_re_form_iff (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) {t : ℝ} :
    (∀ u : q.domain, (u : H) ∈ K → t * ‖(u : H)‖ ^ 2 ≤ re (q.form u u)) ↔
      ∀ x : (q.operator hd).domain, (x : H) ∈ K →
        t * ‖(x : H)‖ ^ 2 ≤ re ⟪q.operator hd x, (x : H)⟫_𝕜 := by
  refine ⟨fun h x hx ↦ ?_, fun h u hu ↦ ?_⟩
  · have := h ⟨x, q.domain_operator_le hd x.property⟩ hx
    rwa [form_eq_inner_operator] at this
  · obtain ⟨γ, hγ⟩ := q.exists_isLowerBound
    have := mul_norm_starProjection_sq_add_le_re_form hq hd hγ hK h u
    simpa [Submodule.starProjection_eq_self_iff.2 hu] using this

/-- On a reducing subspace, the Rayleigh quotients of a closed form and of its operator have the
same lower bounds. -/
theorem lowerBounds_rayleighQuotients_eq (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) :
    lowerBounds (q.rayleighQuotients K) = lowerBounds ((q.operator hd).rayleighQuotients K) := by
  ext t
  rw [mem_lowerBounds_rayleighQuotients_iff, LinearPMap.mem_lowerBounds_rayleighQuotients_iff,
    forall_mul_norm_sq_le_re_form_iff hq hd hK]

/-- A closed form has Rayleigh quotients on every nonzero subspace that reduces its operator. -/
theorem rayleighQuotients_nonempty (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) (hK0 : K ≠ ⊥) : (q.rayleighQuotients K).Nonempty :=
  (hK.rayleighQuotients_nonempty (dense_domain_operator hq hd) hK0).mono
    (rayleighQuotients_operator_subset hd K)

/-- **The two Rayleigh infima agree.** On a subspace `K` that reduces the operator `A` of a closed
form `q`, the infimum of `re (q u u) / ‖u‖ ^ 2` over the form domain is the infimum of
`re ⟪A x, x⟫ / ‖x‖ ^ 2` over the domain of `A`. For `K = 0` both are infima of the empty set. -/
theorem sInf_rayleighQuotients_eq (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) :
    sInf (q.rayleighQuotients K) = sInf ((q.operator hd).rayleighQuotients K) := by
  rcases eq_or_ne K ⊥ with rfl | hK0
  · simp
  have h := isGLB_csInf (rayleighQuotients_nonempty hq hd hK hK0) (q.bddBelow_rayleighQuotients K)
  rw [IsGLB, lowerBounds_rayleighQuotients_eq hq hd hK] at h
  exact (IsGLB.sInf_eq h).symm

end RCLike

/-! ### The spectral form of the infimum -/

section Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {q : SemiboundedForm ℂ H} {K : Submodule ℂ H}

/-- The spectrum of the operator of a closed form is bounded below. -/
theorem bddBelow_realSpectrum_operator (hq : q.IsClosed) (hd : Dense (q.domain : Set H)) :
    BddBelow (LinearPMap.realSpectrum (q.operator hd)) :=
  let ⟨γ, hγ⟩ := q.exists_isLowerBound
  (q.isSelfAdjoint_operator hd hq).bddBelow_realSpectrum_iff.2
    ⟨γ, q.mul_norm_sq_le_re_inner_operator hd hγ⟩

/-- The bottom of the spectrum of the operator of a closed form `q` is the greatest lower bound of
`re (q u u) / ‖u‖ ^ 2` over the nonzero vectors of the form domain. -/
theorem isGLB_rayleighQuotients_top [Nontrivial H] (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) :
    IsGLB (q.rayleighQuotients ⊤) (q.operator hd).spectralBottom := by
  rw [IsGLB, lowerBounds_rayleighQuotients_eq hq hd (LinearPMap.isReducing_top _)]
  exact (q.isSelfAdjoint_operator hd hq).isGLB_rayleighQuotients_top
    (bddBelow_realSpectrum_operator hq hd)

variable [CompleteSpace K] [Nontrivial K]

/-- **The bottom of the spectrum of a reduced part through the form.** Let `K ≠ 0` reduce the
operator `A` of a closed form `q`. The bottom of the spectrum of the reduced part `A_K` is the
greatest lower bound of `re (q u u) / ‖u‖ ^ 2` over the nonzero `u` of the form domain in `K`. -/
theorem isGLB_rayleighQuotients_spectralBottom (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) :
    IsGLB (q.rayleighQuotients K)
      ((q.operator hd).restrict hK.isInvariant.apply_mem).spectralBottom := by
  rw [IsGLB, lowerBounds_rayleighQuotients_eq hq hd hK]
  exact hK.isGLB_rayleighQuotients_spectralBottom (q.isSelfAdjoint_operator hd hq)
    (bddBelow_realSpectrum_operator hq hd)

/-- The infimum of the Rayleigh quotients of a closed form on a nonzero subspace that reduces its
operator is the least point of the spectrum of the reduced part. -/
theorem isLeast_sInf_rayleighQuotients (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) :
    IsLeast (LinearPMap.realSpectrum ((q.operator hd).restrict hK.isInvariant.apply_mem))
      (sInf (q.rayleighQuotients K)) := by
  rw [sInf_rayleighQuotients_eq hq hd hK]
  exact hK.isLeast_sInf_rayleighQuotients (q.isSelfAdjoint_operator hd hq)
    (bddBelow_realSpectrum_operator hq hd)

/-- The infimum of the Rayleigh quotients of a closed form on a nonzero subspace that reduces its
operator is at least `t` exactly when the spectral measure of the reduced part vanishes on
`(-∞, t)`. -/
theorem le_sInf_rayleighQuotients_iff (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) {t : ℝ} :
    t ≤ sInf (q.rayleighQuotients K) ↔
      (((q.operator hd).restrict hK.isInvariant.apply_mem).spectralPVM
        (hK.isSelfAdjoint_restrict (q.isSelfAdjoint_operator hd hq))).proj
          (Set.Iio t) measurableSet_Iio = 0 := by
  rw [sInf_rayleighQuotients_eq hq hd hK]
  exact hK.le_sInf_rayleighQuotients_iff (q.isSelfAdjoint_operator hd hq)
    (bddBelow_realSpectrum_operator hq hd)

end Complex

end SemiboundedForm

end TauCeti
