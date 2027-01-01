/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
import TauCeti.Analysis.InnerProductSpace.Renorming

/-!
# The domain of the operator of a closed form is a form core

Let `j : V →L[𝕜] H` be an injective continuous linear map with dense range from a Banach space to an
inner product space over `ℝ` or `ℂ`, and let `p` be a bounded sesquilinear form on `V`, not
necessarily Hermitian, with `c * ‖u‖ ^ 2 ≤ re (p u u) + ω * ‖j u‖ ^ 2` for some `c > 0`. Let
`A = ContinuousLinearMap.closedFormOperator j hj hdense p` be the operator on `H` that represents
`p`. This file recovers `p` from `A`, where the domain of `A` is in general smaller than the range
of `j`.

* The vectors `u` with `j u ∈ dom A` are dense in `V`, and `dom A` is dense in `H`. So a lower bound
  of `re ⟪A x, x⟫` by a continuous function of `x` extends to `re (p u u)`.
* The range of `j` consists of the limits in `H` of the sequences `xₙ` of `dom A` with
  `re ⟪A (xₙ - xₘ), xₙ - xₘ⟫ + α * ‖xₙ - xₘ‖ ^ 2 → 0`, and `⟪A xₙ, yₙ⟫ → p u v` along such sequences
  with limits `j u` and `j v`. This holds for every real `α`.

They hold because `V` is complete for the norm `(re (p u u) + ω * ‖j u‖ ^ 2) ^ (1 / 2)`, the energy
norm of the Hermitian part of the shifted form, which is equivalent to the given one. The statements
for closed forms on subspaces of `H` (`TauCeti.SemiboundedForm`) are the case where `V` is a form
space.

## Main declarations

* `ContinuousLinearMap.dense_preimage_closedFormDomain_of_coercive`: the operator domain is a form
  core.
* `ContinuousLinearMap.dense_domain_closedFormOperator_of_coercive`: the operator is densely
  defined.
* `ContinuousLinearMap.le_re_of_forall_closedFormOperator`: bounds of the form from its operator.
* `ContinuousLinearMap.mem_range_iff_exists_tendsto_closedFormOperator`,
  `ContinuousLinearMap.tendsto_inner_closedFormOperator`: the form through sequences of `dom A`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §1.4 and §2.1.
-/

public section

open RCLike Filter Topology TauCeti
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (j : V →L[𝕜] H) (hj : Function.Injective j) (hdense : DenseRange j)

/-- The vectors of `V` over the domain of the represented operator, as a linear map. -/
private noncomputable def domainLift (p : V →L⋆[𝕜] V →L[𝕜] 𝕜) :
    (closedFormOperator j hj hdense p).domain →ₗ[𝕜] V :=
  (LinearEquiv.ofInjective (j : V →ₗ[𝕜] H) hj).symm.toLinearMap ∘ₗ Submodule.inclusion
    ((domain_closedFormOperator j hj hdense p).trans_le (closedFormDomain_le_range j p))

private theorem apply_domainLift (p : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (x : (closedFormOperator j hj hdense p).domain) : j (domainLift j hj hdense p x) = x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (j : V →ₗ[𝕜] H) hj).apply_symm_apply _)

private theorem apply_domainLift_left (p : V →L⋆[𝕜] V →L[𝕜] 𝕜)
    (x : (closedFormOperator j hj hdense p).domain) (v : V) :
    p (domainLift j hj hdense p x) v = ⟪closedFormOperator j hj hdense p x, j v⟫_𝕜 :=
  (inner_closedFormOperator j hj hdense p (apply_domainLift j hj hdense p x) v).symm

variable [CompleteSpace V] {p : V →L⋆[𝕜] V →L[𝕜] 𝕜} {c ω : ℝ} (hc : 0 < c)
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
private theorem denseRange_domainLift : DenseRange (domainLift j hj hdense p) :=
  (dense_preimage_closedFormDomain_of_coercive j hj hc hcoercive).mono fun u hu ↦
    ⟨⟨j u, (domain_closedFormOperator j hj hdense p).ge hu⟩,
      hj (apply_domainLift j hj hdense p _)⟩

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
  have h := mem_range_iff_exists_tendsto_of_coercive j p hc hcoercive α
    (denseRange_domainLift j hj hdense hc hcoercive) (x := x)
  simpa only [apply_domainLift_left, apply_domainLift] using h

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
  have h := tendsto_apply_of_coercive j p hc hcoercive hj α
    (f := fun n ↦ domainLift j hj hdense p (s n)) (g := fun n ↦ domainLift j hj hdense p (t n))
    (u := u) (v := v)
  simp only [← _root_.map_sub, apply_domainLift_left, apply_domainLift] at h
  exact h hsu hs htv ht

end ContinuousLinearMap
