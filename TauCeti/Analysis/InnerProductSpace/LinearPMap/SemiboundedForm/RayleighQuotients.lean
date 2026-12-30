/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Rayleigh.Bottom
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Representation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.ReducedBottom

/-!
# Rayleigh quotients of a closed form on a reducing subspace

Let `q` be a closed semibounded form on a dense subspace of an inner product space `H` over `ℝ` or
`ℂ`, let `A` be the operator it represents, and let `K` be a subspace of `H`. The Rayleigh quotients
`re (q u u) / ‖u‖ ^ 2` over the nonzero vectors `u` of the form domain that lie in `K` include the
Rayleigh quotients `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors of `dom A ∩ K`. If `K` reduces
`A`, the two sets have the same lower bounds
(`TauCeti.SemiboundedForm.lowerBounds_rayleighQuotients_eq`), hence the same infimum. Neither
statement needs `H` to be complete.

If `H` is a complex Hilbert space, then `A` is self-adjoint, and for `K ≠ 0` the infimum is the
bottom of the spectrum of the reduced part of `A`. Completeness is used only for these spectral
statements.

The comparison of lower bounds on `K` is
`TauCeti.SemiboundedForm.forall_mem_mul_norm_sq_le_re_form_iff`. Lower bounds on `K` and on `Kᗮ`
combine to a bound on the whole form domain: if `K` reduces `A`, `t * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on
`dom A ∩ K` and `s * ‖x‖ ^ 2 ≤ re ⟪A x, x⟫` on `dom A ∩ Kᗮ`, for example with `s` a lower bound of
`q`, then with the orthogonal projection `P` onto `K`

`t * ‖P u‖ ^ 2 + s * ‖u - P u‖ ^ 2 ≤ re (q u u)`

for every `u` of the form domain, since the form of `A` splits along `K ⊕ Kᗮ`.

Reduction is needed: `dom A ∩ K` can be zero for a line `K` spanned by a vector of the form domain.

## Main declarations

* `TauCeti.SemiboundedForm.rayleighQuotients`: the set of Rayleigh quotients of a form on `K`, with
  elements `TauCeti.SemiboundedForm.mem_rayleighQuotients_iff`.
* `TauCeti.SemiboundedForm.lowerBounds_rayleighQuotients_eq`,
  `TauCeti.SemiboundedForm.isGLB_rayleighQuotients_iff`: on a reducing subspace, the Rayleigh
  quotients of the form and of its operator have the same lower bounds.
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

/-- The set of Rayleigh quotients of `q` grows with the subspace. -/
@[gcongr]
theorem rayleighQuotients_mono {K' : Submodule 𝕜 H} (h : K ≤ K') :
    q.rayleighQuotients K ⊆ q.rayleighQuotients K' :=
  Set.image_mono fun _ hu ↦ ⟨h hu.1, hu.2⟩

/-- There are no Rayleigh quotients on the zero subspace. -/
@[simp]
theorem rayleighQuotients_bot : q.rayleighQuotients ⊥ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun r hr ↦ ?_
  obtain ⟨u, hu, h0, -⟩ := mem_rayleighQuotients_iff.1 hr
  exact h0 ((Submodule.mem_bot 𝕜).1 hu)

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
  intro r hr
  obtain ⟨x, hx, h0, rfl⟩ := LinearPMap.mem_rayleighQuotients_iff.1 hr
  have h := div_mem_rayleighQuotients (q := q) (K := K)
    (u := ⟨x, q.domain_operator_le hd x.property⟩) hx h0
  rwa [form_eq_inner_operator] at h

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
      re (q.form u u) :=
  le_re_form_of_forall_operator hq hd (f := fun x ↦ t * ‖K.starProjection x‖ ^ 2 +
    s * ‖x - K.starProjection x‖ ^ 2) (by fun_prop)
    (hK.mul_norm_starProjection_sq_add_le_re_inner ht hs) u

/-- On a reducing subspace, the Rayleigh quotients of a closed form and of its operator have the
same lower bounds. -/
theorem lowerBounds_rayleighQuotients_eq (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) :
    lowerBounds (q.rayleighQuotients K) = lowerBounds ((q.operator hd).rayleighQuotients K) := by
  ext t
  rw [mem_lowerBounds_rayleighQuotients_iff, LinearPMap.mem_lowerBounds_rayleighQuotients_iff,
    forall_mem_mul_norm_sq_le_re_form_iff hq hd hK]

/-- On a reducing subspace, the Rayleigh quotients of a closed form and of its operator have the
same greatest lower bound. -/
theorem isGLB_rayleighQuotients_iff (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) {m : ℝ} :
    IsGLB (q.rayleighQuotients K) m ↔ IsGLB ((q.operator hd).rayleighQuotients K) m :=
  isGLB_congr (lowerBounds_rayleighQuotients_eq hq hd hK)

/-- A closed form has Rayleigh quotients on every nonzero subspace that reduces its operator. -/
theorem rayleighQuotients_nonempty (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) (hK0 : K ≠ ⊥) : (q.rayleighQuotients K).Nonempty :=
  (hK.rayleighQuotients_nonempty (dense_domain_operator hq hd) hK0).mono
    (rayleighQuotients_operator_subset hd K)

/-- **The two Rayleigh infima agree.** On a subspace `K` that reduces the operator `A` of a closed
form `q`, the infimum of `re (q u u) / ‖u‖ ^ 2` over the nonzero vectors `u` of the form domain in
`K` is the infimum of `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors `x` of `dom A ∩ K`. For
`K = 0` both are infima of the empty set. -/
theorem sInf_rayleighQuotients_eq_rayleighBottom (hq : q.IsClosed) (hd : Dense (q.domain : Set H))
    (hK : (q.operator hd).IsReducing K) :
    sInf (q.rayleighQuotients K) = (q.operator hd).rayleighBottom K := by
  rw [LinearPMap.rayleighBottom_def]
  rcases eq_or_ne K ⊥ with rfl | hK0
  · simp
  · exact ((isGLB_rayleighQuotients_iff hq hd hK).1 (isGLB_csInf
      (rayleighQuotients_nonempty hq hd hK hK0) (q.bddBelow_rayleighQuotients K))).sInf_eq.symm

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
  rw [isGLB_rayleighQuotients_iff hq hd (LinearPMap.isReducing_top _)]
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
  rw [isGLB_rayleighQuotients_iff hq hd hK]
  exact hK.isGLB_rayleighQuotients_spectralBottom (q.isSelfAdjoint_operator hd hq)
    (bddBelow_rayleighQuotients_operator hd K)

/-- The infimum of the Rayleigh quotients of a closed form on a nonzero subspace that reduces its
operator is the least point of the spectrum of the reduced part. -/
theorem isLeast_realSpectrum_restrict_sInf_rayleighQuotients (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) (hK : (q.operator hd).IsReducing K) :
    IsLeast (LinearPMap.realSpectrum ((q.operator hd).restrict hK.isInvariant.apply_mem))
      (sInf (q.rayleighQuotients K)) := by
  rw [sInf_rayleighQuotients_eq_rayleighBottom hq hd hK]
  exact hK.isLeast_rayleighBottom (q.isSelfAdjoint_operator hd hq)
    (bddBelow_rayleighQuotients_operator hd K)

/-- The infimum of the Rayleigh quotients of a closed form on a nonzero subspace that reduces its
operator is at least `t` exactly when the spectral measure of the reduced part vanishes on
`(-∞, t)`. -/
theorem le_sInf_rayleighQuotients_iff_spectralPVM_proj_Iio_eq_zero (hq : q.IsClosed)
    (hd : Dense (q.domain : Set H)) (hK : (q.operator hd).IsReducing K) {t : ℝ} :
    t ≤ sInf (q.rayleighQuotients K) ↔
      (((q.operator hd).restrict hK.isInvariant.apply_mem).spectralPVM
        (hK.isSelfAdjoint_restrict (q.isSelfAdjoint_operator hd hq))).proj
          (Set.Iio t) measurableSet_Iio = 0 := by
  rw [sInf_rayleighQuotients_eq_rayleighBottom hq hd hK]
  exact hK.le_rayleighBottom_iff_spectralPVM_proj_Iio_eq_zero
    (q.isSelfAdjoint_operator hd hq) (bddBelow_rayleighQuotients_operator hd K)

end Complex

end SemiboundedForm

end TauCeti
