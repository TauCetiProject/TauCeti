/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Lower semicontinuity of closed semibounded forms

Let `q` be a closed semibounded form on an inner product space `H`, with form domain `D`. Extended
by `q(x) = ∞` off `D`, the quadratic form `x ↦ q(x, x)` is lower semicontinuous on `H`: if vectors
`uᵢ ∈ D` converge to `x` in `H` and `q(uᵢ, uᵢ) ≤ cᵢ` with `cᵢ → C`, then `x ∈ D` and `q(x, x) ≤ C`
(`TauCeti.SemiboundedForm.IsClosed.exists_re_form_self_le_of_tendsto`). Convergence of the `uᵢ` in
the form norm is not assumed, and it can fail; only the values of the form are controlled. This is
how one shows that a vector obtained as a limit in `H` lies in the domain of a closed form.

The form space `D`, with the norm `(q(u, u) + α ‖u‖²) ^ (1 / 2)` of an admissible shift `α`, is a
Hilbert space, so its closed balls are weakly compact and their images in `H` are closed. The
`uᵢ` lie in such a ball as soon as their form values are bounded.

## Main statements

* `TauCeti.SemiboundedForm.IsClosed.exists_re_form_self_le_of_tendsto`: closed semibounded forms
  are lower semicontinuous.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, 2nd ed., Springer, 1976: Chapter VI, §1
  (closed and closable forms).
-/

public section

open Filter Metric RCLike Set Topology

namespace TauCeti.SemiboundedForm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {q : SemiboundedForm 𝕜 H}

/-- **Closed semibounded forms are lower semicontinuous.** If `u i → x` in `H` and, frequently,
`u i` lies in the form domain with `q (u i) (u i) ≤ c i`, where `c i → C`, then `x` lies in the form
domain and `q x x ≤ C`. -/
theorem IsClosed.exists_re_form_self_le_of_tendsto (hq : q.IsClosed) {ι : Type*} {l : Filter ι}
    {u : ι → H} {x : H} (hu : Tendsto u l (𝓝 x)) {c : ι → ℝ} {C : ℝ} (hc : Tendsto c l (𝓝 C))
    (h : ∃ᶠ i in l, ∃ hi : u i ∈ q.domain, re (q.form ⟨u i, hi⟩ ⟨u i, hi⟩) ≤ c i) :
    ∃ hx : x ∈ q.domain, re (q.form ⟨x, hx⟩ ⟨x, hx⟩) ≤ C := by
  obtain ⟨α, hα⟩ := q.exists_isAdmissibleShift
  have := (q.isClosed_iff_completeSpace hα).1 hq
  -- `x` lies in the image of each ball of the form space of squared radius `r > C + α ‖x‖²`.
  have key : ∀ r, C + α * ‖x‖ ^ 2 < r →
      ∃ hx : x ∈ q.domain, re (q.form ⟨x, hx⟩ ⟨x, hx⟩) + α * ‖x‖ ^ 2 ≤ r := by
    intro r hr
    have hball : ∃ᶠ i in l, ∃ v : q.domain, (v : H) = u i ∧ ‖q.toFormSpace hα v‖ ^ 2 ≤ r := by
      have hev := (hc.add ((hu.norm.pow 2).const_mul α)).eventually_lt_const hr
      refine (h.and_eventually hev).mono fun i ⟨⟨hi, hle⟩, hlt⟩ ↦ ⟨⟨u i, hi⟩, rfl, ?_⟩
      rw [norm_toFormSpace_sq]
      linarith [hle, hlt]
    have hr0 : 0 ≤ r := let ⟨_, _, _, hv⟩ := hball.exists; (sq_nonneg _).trans hv
    obtain ⟨y, hy, rfl⟩ : x ∈ q.inclusion hα '' closedBall 0 √r :=
      (ContinuousLinearMap.isClosed_image_closedBall
        (surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜 := 𝕜)) (q.inclusion hα) 0
        √r).mem_of_frequently_of_tendsto (hball.mono fun i ⟨v, hv, hvr⟩ ↦ ⟨q.toFormSpace hα v,
          mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le hvr),
          (q.inclusion_toFormSpace hα v).trans hv⟩) hu
    obtain ⟨v, rfl⟩ := (q.toFormSpace hα).surjective y
    rw [inclusion_toFormSpace]
    exact ⟨v.property, (q.norm_toFormSpace_sq hα v).symm.trans_le <|
      (Real.le_sqrt (norm_nonneg _) hr0).1 (mem_closedBall_zero_iff.1 hy)⟩
  obtain ⟨hx, -⟩ := key _ (lt_add_one _)
  exact ⟨hx, le_of_add_le_add_right
    (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ let ⟨_, h⟩ := key r hr; h)⟩

end TauCeti.SemiboundedForm
