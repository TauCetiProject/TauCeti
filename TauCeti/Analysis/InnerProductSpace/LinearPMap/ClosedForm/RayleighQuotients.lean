/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.RayleighQuotients
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Bottom
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.ReducedBottom
import TauCeti.Analysis.InnerProductSpace.Renorming

/-!
# A closed form and its operator: approximation and Rayleigh quotients

Let `j : V →L[𝕜] H` be an injective continuous linear map with dense range from a Banach space to an
inner product space over `ℝ` or `ℂ`, and let `p` be a bounded sesquilinear form on `V` with
`c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2` for some `c > 0`. Let
`A = ContinuousLinearMap.closedFormOperator j hj hdense p` be the operator on `H` that represents
`p`. This file recovers `p` and its infima from `A`, where the domain of `A` is in general smaller
than the range of `j`. Only the spectral statements assume that `p` is Hermitian, which makes `A`
self-adjoint when `H` is complete.

* The vectors `u` with `j u ∈ dom A` are dense in `V`.
* The range of `j` consists of the limits in `H` of the sequences `xₙ` of `dom A` with
  `re ⟪A (xₙ - xₘ), xₙ - xₘ⟫ + α * ‖xₙ - xₘ‖ ^ 2 → 0`, and `⟪A xₙ, yₙ⟫ → p u v` along such sequences
  with limits `j u` and `j v`. This holds for every real `α`.
* If a subspace `K` reduces `A`, the infimum of `re (p u u) / ‖j u‖ ^ 2` over the nonzero `u`
  with `j u ∈ K` is the infimum of `re ⟪A x, x⟫ / ‖x‖ ^ 2` over the nonzero `x` of `dom A ∩ K`.
* Over `ℂ`, for Hermitian `p`, complete `H` and `K ≠ 0`, this infimum is the least point of the
  spectrum of the reduced part `A_K`, and it is at least `t` exactly when the spectral measure of
  `A_K` vanishes on `(-∞, t)`.

The first three hold because `V` is complete for the norm `(re (p u u) + ω * ‖j u‖ ^ 2) ^ (1 / 2)`,
the energy norm of the Hermitian part of the shifted form, which is equivalent to the given one. For
Hermitian `p` they are the statements for closed forms on subspaces of `H`
(`TauCeti.SemiboundedForm`), applied to the form `TauCeti.SemiboundedForm.ofModel` on the range of
`j`; its Rayleigh quotients are those of `p` (`TauCeti.SemiboundedForm.rayleighQuotients_ofModel`).

## Main declarations

* `ContinuousLinearMap.dense_preimage_closedFormDomain_of_coercive`: the operator domain is a form
  core.
* `ContinuousLinearMap.mem_range_iff_exists_tendsto_closedFormOperator`,
  `ContinuousLinearMap.tendsto_inner_closedFormOperator`: the form through sequences of `dom A`.
* `ContinuousLinearMap.formRayleighQuotients`: the values `re (p u u) / ‖j u‖ ^ 2` for `j u ∈ K`,
  with elements `ContinuousLinearMap.mem_formRayleighQuotients_iff`.
* `ContinuousLinearMap.mem_lowerBounds_formRayleighQuotients_iff`,
  `ContinuousLinearMap.bddBelow_formRayleighQuotients`: their lower bounds.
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

/-- The Rayleigh quotients of `p` along `j` are those of the form transported to the range of
`j`. -/
theorem _root_.TauCeti.SemiboundedForm.rayleighQuotients_ofModel (j : V →L[𝕜] H)
    (hj : Function.Injective j) (p : V →L⋆[𝕜] V →L[𝕜] 𝕜) (hp : ∀ u v, p u v = star (p v u))
    (hb : ∃ γ : ℝ, ∀ u, γ * ‖j u‖ ^ 2 ≤ re (p u u)) (K : Submodule 𝕜 H) :
    (SemiboundedForm.ofModel j hj p hp hb).rayleighQuotients K = formRayleighQuotients j p K := by
  ext r
  rw [SemiboundedForm.mem_rayleighQuotients_iff, mem_formRayleighQuotients_iff,
    ← (SemiboundedForm.toOfModel j hj p hp hb).toEquiv.exists_congr_right]
  simp only [LinearEquiv.coe_toEquiv, SemiboundedForm.ofModel_form_toOfModel,
    SemiboundedForm.coe_toOfModel]

variable [CompleteSpace V] (j : V →L[𝕜] H) (hj : Function.Injective j)
  (hdense : DenseRange j) {p : V →L⋆[𝕜] V →L[𝕜] 𝕜} {c ω : ℝ} (hc : 0 < c)
  (hcoercive : ∀ u, c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2)

/-! ### The operator domain is a form core -/

include hj hc hcoercive in
/-- **The operator domain is a form core, on a Banach space.** If `V` is a Banach space, `j` is
injective and `c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2` with `c > 0`, the vectors `u` with `j u` in
the domain of the represented operator are dense in `V`. The form need not be Hermitian: this is
`ContinuousLinearMap.dense_preimage_closedFormDomain` on the energy space of the Hermitian part of
the shifted form. -/
theorem dense_preimage_closedFormDomain_of_coercive :
    Dense (j ⁻¹' (closedFormDomain j p : Set H)) := by
  let a := CoerciveHermitianForm.ofCoercive (shiftedForm j p ω)
    ⟨c, hc, mul_norm_sq_le_re_shiftedForm_self j le_rfl hcoercive⟩
  let e := a.toEnergySpace.symm
  let j' := j.comp (e : a.EnergySpace →L[𝕜] V)
  let p' := p.bilinearComp (e : a.EnergySpace →L[𝕜] V) (e : a.EnergySpace →L[𝕜] V)
  have hp' (x : a.EnergySpace) : 1 * ‖x‖ ^ 2 ≤ re (p' x x) + ω * ‖j' x‖ ^ 2 := by
    obtain ⟨u, rfl⟩ := a.toEnergySpace.surjective x
    rw [one_mul, CoerciveHermitianForm.norm_toEnergySpace_sq,
      CoerciveHermitianForm.re_ofCoercive_form_self, re_shiftedForm_self]
    simp [e, j', p']
  have hunit := isUnit_continuousLinearMapOfBilin_shiftedForm j' one_pos le_rfl hp'
  rw [← scalarShiftedForm_ofReal] at hunit
  have hD := dense_preimage_closedFormDomain j' (hj.comp e.injective) p' hunit
  refine (e.surjective.denseRange.dense_image e.continuous hD).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, h, hh⟩ := (mem_closedFormDomain_iff j' p').1 hx
  exact (mem_closedFormDomain_iff j p).2
    ⟨e u, hu, h, fun v ↦ by simpa [p', j'] using hh (e.symm v)⟩

include hc hcoercive in
/-- The operator of a form on a Banach space with a shifted coercivity bound is densely defined. -/
theorem dense_domain_closedFormOperator_of_coercive :
    Dense ((closedFormOperator j hj hdense p).domain : Set H) := by
  rw [domain_closedFormOperator]
  exact (hdense.dense_image j.continuous
    (dense_preimage_closedFormDomain_of_coercive j hj hc hcoercive)).mono
      (Set.image_preimage_subset _ _)

include hc hcoercive in
/-- **Bounds of a form from its operator.** A continuous function of the vector that bounds the
form of the represented operator from below bounds `re (p u u)` from below. -/
theorem le_re_of_forall_closedFormOperator {f : H → ℝ} (hf : Continuous f)
    (h : ∀ x : (closedFormOperator j hj hdense p).domain,
      f x ≤ re ⟪closedFormOperator j hj hdense p x, (x : H)⟫_𝕜) (u : V) :
    f (j u) ≤ re (p u u) := by
  have hclosed : IsClosed {u | f (j u) ≤ re (p u u)} :=
    isClosed_le (hf.comp j.continuous)
      (RCLike.continuous_re.comp (p.continuous.clm_apply continuous_id))
  refine hclosed.closure_subset_iff.2 (fun w hw ↦ ?_)
    (dense_preimage_closedFormDomain_of_coercive j hj hc hcoercive u)
  let x : (closedFormOperator j hj hdense p).domain :=
    ⟨j w, (domain_closedFormOperator j hj hdense p).ge hw⟩
  have hx := h x
  rwa [inner_closedFormOperator j hj hdense p (x := x) rfl w] at hx

/-! ### The form through sequences of the operator domain -/

include hc hcoercive in
/-- A sequence of the domain of the represented operator that converges in `H` and is Cauchy for the
form comes from a convergent sequence of `V`. -/
private theorem exists_tendsto_of_tendsto_closedFormOperator (α : ℝ)
    {s : ℕ → (closedFormOperator j hj hdense p).domain} {x : H}
    (hsx : Tendsto (fun n ↦ (s n : H)) atTop (𝓝 x))
    (hs : Tendsto (fun k : ℕ × ℕ ↦ re ⟪closedFormOperator j hj hdense p (s k.1 - s k.2),
          ((s k.1 - s k.2 : (closedFormOperator j hj hdense p).domain) : H)⟫_𝕜 +
        α * ‖((s k.1 - s k.2 : (closedFormOperator j hj hdense p).domain) : H)‖ ^ 2)
          atTop (𝓝 0)) :
    ∃ (w : ℕ → V) (u : V), (∀ n, j (w n) = s n) ∧ j u = x ∧ Tendsto w atTop (𝓝 u) := by
  choose w hw using fun n ↦
    closedFormDomain_le_range j p ((domain_closedFormOperator j hj hdense p).le (s n).property)
  simp only [ContinuousLinearMap.coe_coe] at hw
  have hsub (k : ℕ × ℕ) : j (w k.1 - w k.2) =
      ((s k.1 - s k.2 : (closedFormOperator j hj hdense p).domain) : H) := by
    rw [_root_.map_sub, hw, hw, Submodule.coe_sub]
  have hcauchy : CauchySeq w := by
    refine (cauchySeq_iff_tendsto_re_sub_add_of_coercive j p hc hcoercive
      (by simpa only [hw] using hsx.cauchySeq) α).2 (hs.congr fun k ↦ ?_)
    rw [← hsub, inner_closedFormOperator j hj hdense p (hsub k)]
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨w, u, hw, tendsto_nhds_unique (((j.continuous.tendsto u).comp hu).congr hw) hsx, hu⟩

include hc hcoercive in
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
  refine ⟨?_, fun ⟨s, hsx, hs⟩ ↦ ?_⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨w, hw, hwu⟩ := mem_closure_iff_seq_limit.1
      (dense_preimage_closedFormDomain_of_coercive j hj hc hcoercive u)
    let s (n : ℕ) : (closedFormOperator j hj hdense p).domain :=
      ⟨j (w n), (domain_closedFormOperator j hj hdense p).ge (hw n)⟩
    have hsub (k : ℕ × ℕ) : j (w k.1 - w k.2) =
        ((s k.1 - s k.2 : (closedFormOperator j hj hdense p).domain) : H) :=
      _root_.map_sub j _ _
    have hjw := (j.continuous.tendsto u).comp hwu
    refine ⟨s, hjw, ((cauchySeq_iff_tendsto_re_sub_add_of_coercive j p hc hcoercive
      hjw.cauchySeq α).1 hwu.cauchySeq).congr fun k ↦ ?_⟩
    rw [← hsub, inner_closedFormOperator j hj hdense p (hsub k)]
  · obtain ⟨-, u, -, hu, -⟩ :=
      exists_tendsto_of_tendsto_closedFormOperator j hj hdense hc hcoercive α hsx hs
    exact ⟨u, hu⟩

include hc hcoercive in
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
  obtain ⟨w, u', hw, hu, hwu⟩ :=
    exists_tendsto_of_tendsto_closedFormOperator j hj hdense hc hcoercive α hsu hs
  obtain ⟨z, v', hz, hv, hzv⟩ :=
    exists_tendsto_of_tendsto_closedFormOperator j hj hdense hc hcoercive α htv ht
  obtain rfl := hj hu
  obtain rfl := hj hv
  have hp : Continuous fun y : V × V ↦ p y.1 y.2 :=
    (p.continuous.comp continuous_fst).clm_apply continuous_snd
  refine ((hp.tendsto (u', v')).comp (hwu.prodMk_nhds hzv)).congr fun n ↦ ?_
  rw [← hz, inner_closedFormOperator j hj hdense p (hw n), Function.comp_apply]

/-! ### Rayleigh quotients on a reducing subspace -/

variable {K : Submodule 𝕜 H} [K.HasOrthogonalProjection]
  (hK : (closedFormOperator j hj hdense p).IsReducing K)

include hc hcoercive hK

/-- On a subspace that reduces the represented operator, the Rayleigh quotients of the form and of
the operator have the same lower bounds. The form need not be Hermitian. -/
theorem lowerBounds_formRayleighQuotients_eq :
    lowerBounds (formRayleighQuotients j p K) =
      lowerBounds ((closedFormOperator j hj hdense p).rayleighQuotients K) := by
  refine (lowerBounds_mono_set
    (rayleighQuotients_closedFormOperator_subset j hj hdense p K)).antisymm fun t ht ↦ ?_
  rw [LinearPMap.mem_lowerBounds_rayleighQuotients_iff] at ht
  refine (mem_lowerBounds_formRayleighQuotients_iff hj).2 fun u hu ↦ ?_
  -- The bounds `t` on `K` and `-ω` on `Kᗮ` add up on `dom A`, hence on `V`.
  have h := le_re_of_forall_closedFormOperator j hj hdense hc hcoercive
    (f := fun x ↦ t * ‖K.starProjection x‖ ^ 2 + -ω * ‖x - K.starProjection x‖ ^ 2)
    (by fun_prop) (hK.mul_norm_starProjection_sq_add_le_re_inner ht fun x _ ↦
      neg_mul_norm_sq_le_re_inner_closedFormOperator j hj hdense p hc.le hcoercive x) u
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
