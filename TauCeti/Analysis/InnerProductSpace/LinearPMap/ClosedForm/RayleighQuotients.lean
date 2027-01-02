/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Rayleigh.Bottom
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom
import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.OperatorDomain
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.ReducedBottom

/-!
# Rayleigh quotients of a closed form and of its operator

Let `j : V →L[𝕜] H` be an injective continuous linear map with dense range from a Banach space to an
inner product space over `ℝ` or `ℂ`, and let `p` be a bounded sesquilinear form on `V` with
`c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2` for some `c > 0`. Let
`A = ContinuousLinearMap.closedFormOperator j hj hdense p` be the operator on `H` that represents
`p`. This file recovers the infima of `p` on subspaces from `A`, where the domain of `A` is in
general smaller than the range of `j`. Only the spectral statements assume that `p` is Hermitian,
which makes `A` self-adjoint when `H` is complete.

* If a subspace `K` reduces `A`, lower bounds of `re ⟪A x, x⟫ / ‖x‖ ^ 2` on `dom A ∩ K` and on
  `dom A ∩ Kᗮ` combine to a bound of `re (p u u)` on the whole of `V`, since the form of `A` splits
  along `K ⊕ Kᗮ`.
* If a subspace `K` reduces `A`, the infimum of `re (p u u) / ‖j u‖ ^ 2` over the nonzero `u`
  with `j u ∈ K` is the infimum of `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero `x` of `dom A ∩ K`.
* Over `ℂ`, for Hermitian `p`, complete `H` and `K ≠ 0`, this infimum is the least point of the
  spectrum of the reduced part `A_K`, and it is at least `t` exactly when the spectral measure of
  `A_K` vanishes on `(-∞, t)`.

The first two hold because `{u | j u ∈ dom A}` is dense in `V`
(`ContinuousLinearMap.dense_preimage_closedFormDomain_of_coercive`). The statements for closed forms
on subspaces of `H` (`TauCeti.SemiboundedForm`) are the case where `V` is a form space
(`TauCeti.SemiboundedForm.rayleighQuotients_eq_formRayleighQuotients`).

## Main declarations

* `ContinuousLinearMap.formRayleighQuotients`: the values `re (p u u) / ‖j u‖ ^ 2` for `j u ∈ K`,
  with elements `ContinuousLinearMap.mem_formRayleighQuotients_iff`.
* `ContinuousLinearMap.mem_lowerBounds_formRayleighQuotients_iff`,
  `ContinuousLinearMap.bddBelow_formRayleighQuotients`: their lower bounds.
* `ContinuousLinearMap.mul_norm_starProjection_sq_add_le_re_of_coercive`: lower bounds on a reducing
  subspace and on its orthogonal complement combine to a bound of the form.
* `ContinuousLinearMap.lowerBounds_formRayleighQuotients_eq`,
  `ContinuousLinearMap.isGLB_formRayleighQuotients_iff`: on a reducing subspace, the Rayleigh
  quotients of the form and of its operator have the same lower bounds.
* `ContinuousLinearMap.sInf_formRayleighQuotients_eq_rayleighBottom`: the two infima agree on a
  reducing subspace.
* `ContinuousLinearMap.isGLB_formRayleighQuotients_top`,
  `ContinuousLinearMap.isGLB_formRayleighQuotients_spectralBottom`,
  `ContinuousLinearMap.isLeast_realSpectrum_restrict_sInf_formRayleighQuotients`,
  `ContinuousLinearMap.le_sInf_formRayleighQuotients_iff_spectralPVM_proj_Iio_eq_zero`: the
  spectral form of the infimum.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §2.1.
-/

public section

open RCLike Filter Topology TauCeti
open scoped InnerProductSpace

namespace ContinuousLinearMap

section RCLike

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-! ### Rayleigh quotients of the form -/

/-- The **Rayleigh quotients** of a form `p` on `V` along `j : V →L[𝕜] H` on a subspace `K` of `H`:
the values `re (p u u) / ‖j u‖ ^ 2` for the vectors `u` with `j u ∈ K` and `j u ≠ 0`. -/
noncomputable def formRayleighQuotients (j : V →L[𝕜] H) (p : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (K : Submodule 𝕜 H) : Set ℝ :=
  (fun u ↦ re (p u u) / ‖j u‖ ^ 2) '' {u | j u ∈ K ∧ j u ≠ 0}

/-- The definition of `ContinuousLinearMap.formRayleighQuotients`. -/
theorem formRayleighQuotients_def (j : V →L[𝕜] H) (p : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (K : Submodule 𝕜 H) :
    formRayleighQuotients j p K = (fun u ↦ re (p u u) / ‖j u‖ ^ 2) '' {u | j u ∈ K ∧ j u ≠ 0} :=
  (rfl)

section Basic

variable {j : V →L[𝕜] H} {p : V →L⋆[𝕜] V →L[𝕜] 𝕜} {K : Submodule 𝕜 H}

/-- The Rayleigh quotients of `p` along `j` on `K` are the numbers `re (p u u) / ‖j u‖ ^ 2` for the
vectors `u` with `j u ∈ K` and `j u ≠ 0`. -/
theorem mem_formRayleighQuotients_iff {r : ℝ} :
    r ∈ formRayleighQuotients j p K ↔
      ∃ u, j u ∈ K ∧ j u ≠ 0 ∧ re (p u u) / ‖j u‖ ^ 2 = r := by
  simp only [formRayleighQuotients_def, Set.mem_image, Set.mem_ofPred_eq, and_assoc]

/-- A vector `u` with `j u ∈ K` and `j u ≠ 0` gives a Rayleigh quotient of `p` along `j` on `K`. -/
theorem div_mem_formRayleighQuotients {u : V} (hu : j u ∈ K) (h0 : j u ≠ 0) :
    re (p u u) / ‖j u‖ ^ 2 ∈ formRayleighQuotients j p K :=
  mem_formRayleighQuotients_iff.2 ⟨u, hu, h0, rfl⟩

/-- The set of Rayleigh quotients of `p` along `j` grows with the subspace. -/
@[gcongr]
theorem formRayleighQuotients_mono {K' : Submodule 𝕜 H} (h : K ≤ K') :
    formRayleighQuotients j p K ⊆ formRayleighQuotients j p K' :=
  Set.image_mono fun _ hu ↦ ⟨h hu.1, hu.2⟩

/-- There are no Rayleigh quotients on the zero subspace. -/
@[simp]
theorem formRayleighQuotients_bot : formRayleighQuotients j p ⊥ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun r hr ↦ ?_
  obtain ⟨u, hu, h0, -⟩ := mem_formRayleighQuotients_iff.1 hr
  exact h0 ((Submodule.mem_bot 𝕜).1 hu)

/-- A number `t` is a lower bound of the Rayleigh quotients of `p` along `j` on `K` exactly when
`t * ‖j u‖ ^ 2 ≤ re (p u u)` for every `u` with `j u ∈ K`. -/
theorem mem_lowerBounds_formRayleighQuotients_iff (hj : Function.Injective j) {t : ℝ} :
    t ∈ lowerBounds (formRayleighQuotients j p K) ↔
      ∀ u, j u ∈ K → t * ‖j u‖ ^ 2 ≤ re (p u u) :=
  mem_lowerBounds_div_norm_sq_iff (S := (K : Set H)) fun u hu ↦ by
    obtain rfl : u = 0 := (map_eq_zero_iff j hj).1 hu
    simp

/-- If `p` has a lower bound along `j`, its Rayleigh quotients on every subspace are bounded
below. The map `j` need not be injective. -/
theorem bddBelow_formRayleighQuotients (hb : ∃ γ : ℝ, ∀ u, γ * ‖j u‖ ^ 2 ≤ re (p u u))
    (K : Submodule 𝕜 H) : BddBelow (formRayleighQuotients j p K) :=
  hb.imp fun _ hγ ↦ Set.forall_mem_image.2 fun u hu ↦
    (le_div_iff₀ (pow_pos (norm_pos_iff.2 hu.2) 2)).2 (hγ u)

end Basic

/-- The Rayleigh quotients of the represented operator are Rayleigh quotients of the form. -/
theorem rayleighQuotients_closedFormOperator_subset (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) (p : V →L⋆[𝕜] V →L[𝕜] 𝕜) (K : Submodule 𝕜 H) :
    (closedFormOperator j hj hdense p).rayleighQuotients K ⊆ formRayleighQuotients j p K := by
  intro r hr
  obtain ⟨x, hx, h0, rfl⟩ := LinearPMap.mem_rayleighQuotients_iff.1 hr
  obtain ⟨u, hu, -⟩ := (mem_domain_closedFormOperator_iff j hj hdense p).1 x.property
  rw [← hu] at hx h0
  rw [← hu, inner_closedFormOperator j hj hdense p hu]
  exact div_mem_formRayleighQuotients hx h0

/-- If `p` has a lower bound along `j`, the Rayleigh quotients of the operator it represents are
bounded below on every subspace. -/
theorem bddBelow_rayleighQuotients_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) {p : V →L⋆[𝕜] V →L[𝕜] 𝕜}
    (hb : ∃ γ : ℝ, ∀ u, γ * ‖j u‖ ^ 2 ≤ re (p u u)) (K : Submodule 𝕜 H) :
    BddBelow ((closedFormOperator j hj hdense p).rayleighQuotients K) :=
  (bddBelow_formRayleighQuotients hb K).mono
    (rayleighQuotients_closedFormOperator_subset j hj hdense p K)

variable [CompleteSpace V] (j : V →L[𝕜] H) (hj : Function.Injective j)
  (hdense : DenseRange j) {p : V →L⋆[𝕜] V →L[𝕜] 𝕜} {c ω : ℝ} (hc : 0 < c)
  (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2)

/-! ### Rayleigh quotients on a reducing subspace -/

variable {K : Submodule 𝕜 H} [K.HasOrthogonalProjection]
  (hK : (closedFormOperator j hj hdense p).IsReducing K)

include hc hcoercive hK

/-- Let `K` reduce the operator `A` of the closed form `p`, and let `re ⟪A x, x⟫` be at least
`t * ‖x‖ ^ 2` on `dom A ∩ K` and at least `s * ‖x‖ ^ 2` on `dom A ∩ Kᗮ`. With `P` the orthogonal
projection onto `K`, `t * ‖P (j u)‖ ^ 2 + s * ‖j u - P (j u)‖ ^ 2 ≤ re (p u u)` for every `u`. The
number `-ω` can serve as `s`, by
`ContinuousLinearMap.neg_mul_norm_sq_le_re_inner_closedFormOperator`. -/
theorem mul_norm_starProjection_sq_add_le_re_of_coercive {t s : ℝ}
    (ht : ∀ x : (closedFormOperator j hj hdense p).domain, (x : H) ∈ K →
      t * ‖(x : H)‖ ^ 2 ≤ re ⟪closedFormOperator j hj hdense p x, (x : H)⟫_𝕜)
    (hs : ∀ x : (closedFormOperator j hj hdense p).domain, (x : H) ∈ Kᗮ →
      s * ‖(x : H)‖ ^ 2 ≤ re ⟪closedFormOperator j hj hdense p x, (x : H)⟫_𝕜) (u : V) :
    t * ‖K.starProjection (j u)‖ ^ 2 + s * ‖j u - K.starProjection (j u)‖ ^ 2 ≤ re (p u u) :=
  le_re_of_forall_closedFormOperator j hj hdense hc hcoercive
    (f := fun x ↦ t * ‖K.starProjection x‖ ^ 2 + s * ‖x - K.starProjection x‖ ^ 2) (by fun_prop)
    (hK.mul_norm_starProjection_sq_add_le_re_inner ht hs) u

/-- On a subspace that reduces the represented operator, the Rayleigh quotients of the form and of
the operator have the same lower bounds. The form need not be Hermitian. -/
theorem lowerBounds_formRayleighQuotients_eq :
    lowerBounds (formRayleighQuotients j p K) =
      lowerBounds ((closedFormOperator j hj hdense p).rayleighQuotients K) := by
  refine (lowerBounds_mono_set
    (rayleighQuotients_closedFormOperator_subset j hj hdense p K)).antisymm fun t ht ↦ ?_
  rw [LinearPMap.mem_lowerBounds_rayleighQuotients_iff] at ht
  refine (mem_lowerBounds_formRayleighQuotients_iff hj).2 fun u hu ↦ ?_
  have h := mul_norm_starProjection_sq_add_le_re_of_coercive j hj hdense hc hcoercive hK ht
    (fun x _ ↦ neg_mul_norm_sq_le_re_inner_closedFormOperator j hj hdense p hc.le hcoercive x) u
  simpa [Submodule.starProjection_eq_self_iff.2 hu] using h

/-- On a subspace that reduces the represented operator, the Rayleigh quotients of the form and of
the operator have the same greatest lower bound. -/
theorem isGLB_formRayleighQuotients_iff {m : ℝ} :
    IsGLB (formRayleighQuotients j p K) m ↔
      IsGLB ((closedFormOperator j hj hdense p).rayleighQuotients K) m :=
  isGLB_congr (lowerBounds_formRayleighQuotients_eq j hj hdense hc hcoercive hK)

/-- The form has Rayleigh quotients on every nonzero subspace that reduces the represented
operator. -/
theorem formRayleighQuotients_nonempty (hK0 : K ≠ ⊥) : (formRayleighQuotients j p K).Nonempty :=
  (hK.rayleighQuotients_nonempty (dense_domain_closedFormOperator_of_coercive j hj hdense hc
    hcoercive) hK0).mono (rayleighQuotients_closedFormOperator_subset j hj hdense p K)

/-- **The two Rayleigh infima agree.** On a subspace `K` that reduces the operator `A` of the closed
form `p`, the infimum of `re (p u u) / ‖j u‖ ^ 2` over the nonzero `u` with `j u ∈ K` is the infimum
of `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors `x` of `dom A ∩ K`. -/
theorem sInf_formRayleighQuotients_eq_rayleighBottom :
    sInf (formRayleighQuotients j p K) =
      (closedFormOperator j hj hdense p).rayleighBottom K := by
  rw [LinearPMap.rayleighBottom_def]
  rcases eq_or_ne K ⊥ with rfl | hK0
  · simp
  · exact ((isGLB_formRayleighQuotients_iff j hj hdense hc hcoercive hK).1
      (isGLB_csInf (formRayleighQuotients_nonempty j hj hdense hc hcoercive hK hK0)
        (bddBelow_formRayleighQuotients
          ⟨-ω, neg_mul_norm_sq_le_re_of_coercive j p hc.le hcoercive⟩ K))).sInf_eq.symm

end RCLike

/-! ### The spectral form of the infimum -/

section Complex

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (j : V →L[ℂ] H)
  (hj : Function.Injective j) (hdense : DenseRange j) {p : V →L⋆[ℂ] V →L[ℂ] ℂ}
  (hp : ∀ u v, p u v = star (p v u)) {c ω : ℝ} (hc : 0 < c)
  (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2)

include hp hc hcoercive

/-- The spectrum of the operator of a closed form is bounded below. -/
theorem bddBelow_realSpectrum_closedFormOperator :
    BddBelow (LinearPMap.realSpectrum (closedFormOperator j hj hdense p)) := by
  have hA := isSelfAdjoint_closedFormOperator_of_coercive j hj p hp hdense hc hcoercive
  exact hA.bddBelow_realSpectrum_iff.2
    ⟨-ω, neg_mul_norm_sq_le_re_inner_closedFormOperator j hj hdense p hc.le hcoercive⟩

/-- The bottom of the spectrum of the operator of a closed form `p` is the greatest lower bound of
`re (p u u) / ‖j u‖ ^ 2` over the nonzero `u`. -/
theorem isGLB_formRayleighQuotients_top [Nontrivial H] :
    IsGLB (formRayleighQuotients j p ⊤) (closedFormOperator j hj hdense p).spectralBottom := by
  rw [isGLB_formRayleighQuotients_iff j hj hdense hc hcoercive (LinearPMap.isReducing_top _)]
  have hA := isSelfAdjoint_closedFormOperator_of_coercive j hj p hp hdense hc hcoercive
  exact hA.isGLB_rayleighQuotients_top
    (bddBelow_realSpectrum_closedFormOperator j hj hdense hp hc hcoercive)

variable {K : Submodule ℂ H} [CompleteSpace K] [Nontrivial K]
  (hK : (closedFormOperator j hj hdense p).IsReducing K)

/-- **The bottom of the spectrum of a reduced part through the form.** Let `K ≠ 0` reduce the
operator `A` of the closed form `p`. The bottom of the spectrum of the reduced part `A_K` is the
greatest lower bound of `re (p u u) / ‖j u‖ ^ 2` over the nonzero `u` with `j u ∈ K`. -/
theorem isGLB_formRayleighQuotients_spectralBottom :
    IsGLB (formRayleighQuotients j p K)
      ((closedFormOperator j hj hdense p).restrict hK.isInvariant.apply_mem).spectralBottom := by
  rw [isGLB_formRayleighQuotients_iff j hj hdense hc hcoercive hK]
  exact hK.isGLB_rayleighQuotients_spectralBottom
    (isSelfAdjoint_closedFormOperator_of_coercive j hj p hp hdense hc hcoercive)
    (bddBelow_rayleighQuotients_closedFormOperator j hj hdense
      ⟨-ω, neg_mul_norm_sq_le_re_of_coercive j p hc.le hcoercive⟩ K)

/-- The infimum of the Rayleigh quotients of a closed form on a nonzero subspace that reduces its
operator is the least point of the spectrum of the reduced part. -/
theorem isLeast_realSpectrum_restrict_sInf_formRayleighQuotients :
    IsLeast (LinearPMap.realSpectrum
      ((closedFormOperator j hj hdense p).restrict hK.isInvariant.apply_mem))
      (sInf (formRayleighQuotients j p K)) := by
  rw [sInf_formRayleighQuotients_eq_rayleighBottom j hj hdense hc hcoercive hK]
  exact hK.isLeast_rayleighBottom
    (isSelfAdjoint_closedFormOperator_of_coercive j hj p hp hdense hc hcoercive)
    (bddBelow_rayleighQuotients_closedFormOperator j hj hdense
      ⟨-ω, neg_mul_norm_sq_le_re_of_coercive j p hc.le hcoercive⟩ K)

/-- The infimum of the Rayleigh quotients of a closed form on a nonzero subspace that reduces its
operator is at least `t` exactly when the spectral measure of the reduced part vanishes on
`(-∞, t)`. -/
theorem le_sInf_formRayleighQuotients_iff_spectralPVM_proj_Iio_eq_zero {t : ℝ} :
    t ≤ sInf (formRayleighQuotients j p K) ↔
      (((closedFormOperator j hj hdense p).restrict hK.isInvariant.apply_mem).spectralPVM
        (hK.isSelfAdjoint_restrict
          (isSelfAdjoint_closedFormOperator_of_coercive j hj p hp hdense hc hcoercive))).proj
            (Set.Iio t) measurableSet_Iio = 0 := by
  rw [sInf_formRayleighQuotients_eq_rayleighBottom j hj hdense hc hcoercive hK]
  exact hK.le_rayleighBottom_iff_spectralPVM_proj_Iio_eq_zero
    (isSelfAdjoint_closedFormOperator_of_coercive j hj p hp hdense hc hcoercive)
    (bddBelow_rayleighQuotients_closedFormOperator j hj hdense
      ⟨-ω, neg_mul_norm_sq_le_re_of_coercive j p hc.le hcoercive⟩ K)

end Complex

end ContinuousLinearMap
