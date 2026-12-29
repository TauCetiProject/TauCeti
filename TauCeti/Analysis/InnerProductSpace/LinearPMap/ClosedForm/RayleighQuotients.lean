/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.RayleighQuotients
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.OperatorSequence
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.ReducedBottom

/-!
# A closed form and its operator: approximation and Rayleigh quotients

Let `j : V →L[𝕜] H` be an injective continuous linear map with dense range from a Banach space to an
inner product space over `ℝ` or `ℂ`, and let `p` be a bounded Hermitian sesquilinear form on `V`
with `c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2` for some `c > 0`. Let
`A = ContinuousLinearMap.closedFormOperator j hj hdense p` be the operator on `H` that represents
`p`, self-adjoint when `H` is complete. This file recovers `p` and its infima from `A`, where the
domain of `A` is in general smaller than the range of `j`.

* The range of `j` consists of the limits in `H` of the sequences `xₙ` of `dom A` with
  `re ⟪A (xₙ - xₘ), xₙ - xₘ⟫ + α * ‖xₙ - xₘ‖ ^ 2 → 0`, and `⟪A xₙ, yₙ⟫ → p u v` along such sequences
  with limits `j u` and `j v`. This holds for every real `α`.
* If a closed subspace `K` reduces `A`, the infimum of `re (p u u) / ‖j u‖ ^ 2` over the nonzero `u`
  with `j u ∈ K` is the infimum of `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero `x` of `dom A ∩ K`.
* Over `ℂ`, for complete `H` and `K ≠ 0`, this infimum is the least point of the spectrum of the
  reduced part `A_K`, and it is at least `t` exactly when the spectral measure of `A_K` vanishes on
  `(-∞, t)`.

These are the statements for closed forms on subspaces of `H` (`TauCeti.SemiboundedForm`), read
through the form `TauCeti.SemiboundedForm.ofModel` on the range of `j`.

## Main declarations

* `ContinuousLinearMap.mem_range_iff_exists_tendsto_closedFormOperator`,
  `ContinuousLinearMap.tendsto_inner_closedFormOperator`: the form through sequences of `dom A`.
* `ContinuousLinearMap.formRayleighQuotients`: the values `re (p u u) / ‖j u‖ ^ 2` for `j u ∈ K`.
* `ContinuousLinearMap.mem_lowerBounds_formRayleighQuotients_iff`,
  `ContinuousLinearMap.bddBelow_formRayleighQuotients`: their lower bounds.
* `ContinuousLinearMap.sInf_formRayleighQuotients_eq_rayleighBottom`: the two infima agree on a
  reducing subspace.
* `ContinuousLinearMap.isGLB_formRayleighQuotients_top`,
  `ContinuousLinearMap.isGLB_formRayleighQuotients_spectralBottom`,
  `ContinuousLinearMap.isLeast_realSpectrum_restrict_sInf_formRayleighQuotients`,
  `ContinuousLinearMap.le_sInf_formRayleighQuotients_iff_spectralPVM_proj_Iio_eq_zero`: the
  spectral form of the infimum.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §1.4 and §2.1.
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

/-- A vector `u` with `j u ∈ K` and `j u ≠ 0` gives a Rayleigh quotient of `p` along `j` on `K`. -/
theorem div_mem_formRayleighQuotients {u : V} (hu : j u ∈ K) (h0 : j u ≠ 0) :
    re (p u u) / ‖j u‖ ^ 2 ∈ formRayleighQuotients j p K :=
  ⟨u, ⟨hu, h0⟩, rfl⟩

/-- The set of Rayleigh quotients of `p` along `j` grows with the subspace. -/
@[gcongr]
theorem formRayleighQuotients_mono {K' : Submodule 𝕜 H} (h : K ≤ K') :
    formRayleighQuotients j p K ⊆ formRayleighQuotients j p K' :=
  Set.image_mono fun _ hu ↦ ⟨h hu.1, hu.2⟩

/-- There are no Rayleigh quotients on the zero subspace. -/
@[simp]
theorem formRayleighQuotients_bot : formRayleighQuotients j p ⊥ = ∅ := by
  rw [formRayleighQuotients_def, Set.image_eq_empty, Set.eq_empty_iff_forall_notMem]
  exact fun u hu ↦ hu.2 ((Submodule.mem_bot 𝕜).1 hu.1)

/-- A number `t` is a lower bound of the Rayleigh quotients of `p` along `j` on `K` exactly when
`t * ‖j u‖ ^ 2 ≤ re (p u u)` for every `u` with `j u ∈ K`. -/
theorem mem_lowerBounds_formRayleighQuotients_iff (hj : Function.Injective j) {t : ℝ} :
    t ∈ lowerBounds (formRayleighQuotients j p K) ↔
      ∀ u, j u ∈ K → t * ‖j u‖ ^ 2 ≤ re (p u u) :=
  mem_lowerBounds_div_norm_sq_iff (S := (K : Set H)) fun u hu ↦ by
    obtain rfl : u = 0 := (map_eq_zero_iff j hj).1 hu
    simp

/-- If `p` has a lower bound along `j`, its Rayleigh quotients on every subspace are bounded
below. -/
theorem bddBelow_formRayleighQuotients (hj : Function.Injective j)
    (hb : ∃ γ : ℝ, ∀ u, γ * ‖j u‖ ^ 2 ≤ re (p u u)) (K : Submodule 𝕜 H) :
    BddBelow (formRayleighQuotients j p K) :=
  hb.imp fun _ hγ ↦ (mem_lowerBounds_formRayleighQuotients_iff hj).2 fun u _ ↦ hγ u

end Basic

/-- If `p` is coercive along `j` after a shift, the Rayleigh quotients of the operator it represents
are bounded below on every subspace. -/
theorem bddBelow_rayleighQuotients_closedFormOperator (j : V →L[𝕜] H) (hj : Function.Injective j)
    (hdense : DenseRange j) {p : V →L⋆[𝕜] V →L[𝕜] 𝕜} {c ω : ℝ} (hc : 0 ≤ c)
    (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2) (K : Submodule 𝕜 H) :
    BddBelow ((closedFormOperator j hj hdense p).rayleighQuotients K) :=
  ⟨-ω, LinearPMap.mem_lowerBounds_rayleighQuotients_iff.2 fun x _ ↦
    neg_mul_norm_sq_le_re_inner_closedFormOperator j hj hdense p hc hcoercive x⟩

/-- The Rayleigh quotients of `p` along `j` are those of the form transported to the range of
`j`. -/
theorem _root_.TauCeti.SemiboundedForm.rayleighQuotients_ofModel (j : V →L[𝕜] H)
    (hj : Function.Injective j) (p : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hp : ∀ u v, p u v = star (p v u))
    (hb : ∃ γ : ℝ, ∀ u, γ * ‖j u‖ ^ 2 ≤ re (p u u)) (K : Submodule 𝕜 H) :
    (SemiboundedForm.ofModel j hj p hp hb).rayleighQuotients K = formRayleighQuotients j p K := by
  let e := SemiboundedForm.toOfModel j hj p hp hb
  rw [SemiboundedForm.rayleighQuotients_def, formRayleighQuotients_def]
  have hset : {x : (SemiboundedForm.ofModel j hj p hp hb).domain | (x : H) ∈ K ∧ (x : H) ≠ 0} =
      e '' {u | j u ∈ K ∧ j u ≠ 0} := by
    ext x
    obtain ⟨u, rfl⟩ := e.surjective x
    simp [e, map_eq_zero_iff j hj]
  rw [hset, Set.image_image]
  simp only [e, SemiboundedForm.ofModel_form_toOfModel, SemiboundedForm.coe_toOfModel]

variable [CompleteSpace V] (j : V →L[𝕜] H) (hj : Function.Injective j)
  (hdense : DenseRange j) {p : V →L⋆[𝕜] V →L[𝕜] 𝕜} (hp : ∀ u v, p u v = star (p v u)) {c ω : ℝ}
  (hc : 0 < c) (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2)

omit [CompleteSpace V] in
include hc hcoercive in
/-- A shifted coercivity bound gives a lower bound. -/
private theorem exists_lowerBound : ∃ γ : ℝ, ∀ u, γ * ‖j u‖ ^ 2 ≤ re (p u u) :=
  ⟨-ω, neg_mul_norm_sq_le_re_of_coercive j p hc.le hcoercive⟩

include hdense in
/-- The form transported to the range of `j` is closed and densely defined. -/
private theorem isClosed_and_dense_ofModel :
    (SemiboundedForm.ofModel j hj p hp (exists_lowerBound j hc hcoercive)).IsClosed ∧
      Dense ((SemiboundedForm.ofModel j hj p hp (exists_lowerBound j hc hcoercive)).domain :
        Set H) :=
  ⟨SemiboundedForm.isClosed_ofModel j hj p hp _ hc hcoercive,
    SemiboundedForm.dense_ofModel_domain j hj p hp _ hdense⟩

/-! ### The form through sequences of the operator domain -/

include hp hc hcoercive in
/-- **The range of `j` through the operator.** Let `A` represent the closed form `p`, and let `α` be
real. A vector `x` lies in the range of `j` exactly when it is the limit in `H` of a sequence `xₙ`
of the domain of `A` with `re ⟪A (xₙ - xₘ), xₙ - xₘ⟫ + α * ‖xₙ - xₘ‖ ^ 2 → 0` as `n, m → ∞`. -/
theorem mem_range_iff_exists_tendsto_closedFormOperator (α : ℝ) {x : H} :
    x ∈ Set.range j ↔ ∃ s : ℕ → (closedFormOperator j hj hdense p).domain,
      Tendsto (fun n ↦ (s n : H)) atTop (𝓝 x) ∧
      Tendsto (fun k : ℕ × ℕ ↦ re ⟪closedFormOperator j hj hdense p (s k.1 - s k.2),
          ((s k.1 - s k.2 : (closedFormOperator j hj hdense p).domain) : H)⟫_𝕜 +
        α * ‖((s k.1 - s k.2 : (closedFormOperator j hj hdense p).domain) : H)‖ ^ 2)
          atTop (𝓝 0) := by
  obtain ⟨hq, hd⟩ := isClosed_and_dense_ofModel j hj hdense hp hc hcoercive
  have h := SemiboundedForm.mem_domain_iff_exists_tendsto_operator hq hd α (x := x)
  rw [SemiboundedForm.operator_ofModel j hj p hp _ hdense, SemiboundedForm.ofModel_domain] at h
  exact h

include hp hc hcoercive in
/-- **The values of the form through the operator.** Let `A` represent the closed form `p`, and let
`α` be real. If sequences `sₙ` and `tₙ` of the domain of `A` converge in `H` to `j u` and `j v` and
are Cauchy for the form of `A`, then `⟪A sₙ, tₙ⟫` tends to `p u v`. -/
theorem tendsto_inner_closedFormOperator (α : ℝ)
    {s t : ℕ → (closedFormOperator j hj hdense p).domain} {u v : V}
    (hsu : Tendsto (fun n ↦ (s n : H)) atTop (𝓝 (j u)))
    (hs : Tendsto (fun k : ℕ × ℕ ↦ re ⟪closedFormOperator j hj hdense p (s k.1 - s k.2),
          ((s k.1 - s k.2 : (closedFormOperator j hj hdense p).domain) : H)⟫_𝕜 +
        α * ‖((s k.1 - s k.2 : (closedFormOperator j hj hdense p).domain) : H)‖ ^ 2)
          atTop (𝓝 0))
    (htv : Tendsto (fun n ↦ (t n : H)) atTop (𝓝 (j v)))
    (ht : Tendsto (fun k : ℕ × ℕ ↦ re ⟪closedFormOperator j hj hdense p (t k.1 - t k.2),
          ((t k.1 - t k.2 : (closedFormOperator j hj hdense p).domain) : H)⟫_𝕜 +
        α * ‖((t k.1 - t k.2 : (closedFormOperator j hj hdense p).domain) : H)‖ ^ 2)
          atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⟪closedFormOperator j hj hdense p (s n), (t n : H)⟫_𝕜) atTop
      (𝓝 (p u v)) := by
  obtain ⟨hq, hd⟩ := isClosed_and_dense_ofModel j hj hdense hp hc hcoercive
  let e := SemiboundedForm.toOfModel j hj p hp (exists_lowerBound j hc hcoercive)
  have h := fun s t ↦ SemiboundedForm.tendsto_inner_operator (s := s) (t := t) hq hd α
    (x := e u) (y := e v)
  rw [SemiboundedForm.operator_ofModel j hj p hp _ hdense] at h
  simp only [e, SemiboundedForm.coe_toOfModel, SemiboundedForm.ofModel_form_toOfModel] at h
  exact h s t hsu hs htv ht

/-! ### Rayleigh quotients on a reducing subspace -/

variable {K : Submodule 𝕜 H} [K.HasOrthogonalProjection]
  (hK : (closedFormOperator j hj hdense p).IsReducing K)

include hp hc hcoercive hK

/-- A subspace that reduces the represented operator reduces the operator of the form transported
to the range of `j`. -/
private theorem isReducing_operator_ofModel :
    ((SemiboundedForm.ofModel j hj p hp (exists_lowerBound j hc hcoercive)).operator
      (isClosed_and_dense_ofModel j hj hdense hp hc hcoercive).2).IsReducing K := by
  rwa [SemiboundedForm.operator_ofModel j hj p hp _ hdense]

/-- On a subspace that reduces the represented operator, the Rayleigh quotients of the form and of
the operator have the same lower bounds. -/
theorem lowerBounds_formRayleighQuotients_eq :
    lowerBounds (formRayleighQuotients j p K) =
      lowerBounds ((closedFormOperator j hj hdense p).rayleighQuotients K) := by
  obtain ⟨hq, hd⟩ := isClosed_and_dense_ofModel j hj hdense hp hc hcoercive
  have h := SemiboundedForm.lowerBounds_rayleighQuotients_eq hq hd
    (isReducing_operator_ofModel j hj hdense hp hc hcoercive hK)
  rwa [SemiboundedForm.operator_ofModel j hj p hp _ hdense,
    SemiboundedForm.rayleighQuotients_ofModel] at h

/-- The form has Rayleigh quotients on every nonzero subspace that reduces the represented
operator. -/
theorem formRayleighQuotients_nonempty (hK0 : K ≠ ⊥) : (formRayleighQuotients j p K).Nonempty := by
  obtain ⟨hq, hd⟩ := isClosed_and_dense_ofModel j hj hdense hp hc hcoercive
  rw [← SemiboundedForm.rayleighQuotients_ofModel j hj p hp (exists_lowerBound j hc hcoercive)]
  exact SemiboundedForm.rayleighQuotients_nonempty hq hd
    (isReducing_operator_ofModel j hj hdense hp hc hcoercive hK) hK0

/-- **The two Rayleigh infima agree.** On a subspace `K` that reduces the operator `A` of the closed
form `p`, the infimum of `re (p u u) / ‖j u‖ ^ 2` over the nonzero `u` with `j u ∈ K` is the infimum
of `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero vectors `x` of `dom A ∩ K`. -/
theorem sInf_formRayleighQuotients_eq_rayleighBottom :
    sInf (formRayleighQuotients j p K) =
      (closedFormOperator j hj hdense p).rayleighBottom K := by
  obtain ⟨hq, hd⟩ := isClosed_and_dense_ofModel j hj hdense hp hc hcoercive
  have h := SemiboundedForm.sInf_rayleighQuotients_eq_rayleighBottom hq hd
    (isReducing_operator_ofModel j hj hdense hp hc hcoercive hK)
  rwa [SemiboundedForm.operator_ofModel j hj p hp _ hdense,
    SemiboundedForm.rayleighQuotients_ofModel] at h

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
  rw [IsGLB, lowerBounds_formRayleighQuotients_eq j hj hdense hp hc hcoercive
    (LinearPMap.isReducing_top _)]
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
  rw [IsGLB, lowerBounds_formRayleighQuotients_eq j hj hdense hp hc hcoercive hK]
  exact hK.isGLB_rayleighQuotients_spectralBottom
    (isSelfAdjoint_closedFormOperator_of_coercive j hj p hp hdense hc hcoercive)
    (bddBelow_rayleighQuotients_closedFormOperator j hj hdense hc.le hcoercive K)

/-- The infimum of the Rayleigh quotients of a closed form on a nonzero subspace that reduces its
operator is the least point of the spectrum of the reduced part. -/
theorem isLeast_realSpectrum_restrict_sInf_formRayleighQuotients :
    IsLeast (LinearPMap.realSpectrum
      ((closedFormOperator j hj hdense p).restrict hK.isInvariant.apply_mem))
      (sInf (formRayleighQuotients j p K)) := by
  rw [sInf_formRayleighQuotients_eq_rayleighBottom j hj hdense hp hc hcoercive hK]
  exact hK.isLeast_rayleighBottom
    (isSelfAdjoint_closedFormOperator_of_coercive j hj p hp hdense hc hcoercive)
    (bddBelow_rayleighQuotients_closedFormOperator j hj hdense hc.le hcoercive K)

/-- The infimum of the Rayleigh quotients of a closed form on a nonzero subspace that reduces its
operator is at least `t` exactly when the spectral measure of the reduced part vanishes on
`(-∞, t)`. -/
theorem le_sInf_formRayleighQuotients_iff_spectralPVM_proj_Iio_eq_zero {t : ℝ} :
    t ≤ sInf (formRayleighQuotients j p K) ↔
      (((closedFormOperator j hj hdense p).restrict hK.isInvariant.apply_mem).spectralPVM
        (hK.isSelfAdjoint_restrict
          (isSelfAdjoint_closedFormOperator_of_coercive j hj p hp hdense hc hcoercive))).proj
            (Set.Iio t) measurableSet_Iio = 0 := by
  rw [sInf_formRayleighQuotients_eq_rayleighBottom j hj hdense hp hc hcoercive hK]
  exact hK.le_rayleighBottom_iff_spectralPVM_proj_Iio_eq_zero
    (isSelfAdjoint_closedFormOperator_of_coercive j hj p hp hdense hc hcoercive)
    (bddBelow_rayleighQuotients_closedFormOperator j hj hdense hc.le hcoercive K)

end Complex

end ContinuousLinearMap
