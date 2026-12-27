/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The kernel of the operator of a nonnegative form

Let `q` be a nonnegative semibounded form (`q.IsLowerBound 0`) on a subspace `D` of an inner
product space `H` over `𝕜 = ℝ` or `ℂ`. A vector `u ∈ D` with `q u u = 0` is a null vector of `q`:
`q u v = 0` for every `v ∈ D` (`TauCeti.SemiboundedForm.form_eq_zero_of_form_self_eq_zero`), by the
Cauchy–Schwarz argument. When `D` is dense, the null vectors of `q` are therefore exactly the kernel
of the operator `A` that `q` represents: `u ∈ D(A)` with `A u = 0` if and only if `u ∈ D` and
`q u u = 0` (`TauCeti.SemiboundedForm.mem_graph_operator_zero_iff`). For the Dirichlet form of a
Markov semigroup this identifies the functions of zero energy with the invariant functions.

## Main results

* `TauCeti.SemiboundedForm.form_eq_zero_of_form_self_eq_zero`: `q u u = 0` implies `q u v = 0`.
* `TauCeti.SemiboundedForm.mem_graph_operator_zero_iff`: the kernel of the represented operator
  consists of the vectors `u ∈ D` with `q u u = 0`.
-/

public section

noncomputable section

open RCLike
open scoped InnerProductSpace

namespace TauCeti.SemiboundedForm

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {q : SemiboundedForm 𝕜 H}

/-- **Null vectors of a nonnegative form.** If `q` is nonnegative and `q u u = 0`, then
`q u v = 0` for every `v` in the form domain. -/
theorem form_eq_zero_of_form_self_eq_zero (hq : q.IsLowerBound 0) {u : q.domain}
    (hu : q.form u u = 0) (v : q.domain) : q.form u v = 0 := by
  -- The real part of `q u w` vanishes: `t ↦ re q(u + t w, u + t w)` is a nonnegative quadratic
  -- polynomial without constant term.
  have hre (w : q.domain) : re (q.form u w) = 0 := by
    have h (t : ℝ) : 0 ≤ re (q.form w w) * (t * t) + 2 * re (q.form u w) * t + 0 := by
      have h := (isLowerBound_iff q).1 hq (u + (t : 𝕜) • w)
      simp only [zero_mul, map_add, map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply, hu,
        smul_eq_mul, RingHom.id_apply, conj_ofReal, q.form_apply_eq_star w u, star_def,
        re_ofReal_mul, conj_re, map_zero] at h
      linarith
    -- Its discriminant `(2 re q(u, w))²` is nonpositive.
    have hd := discrim_le_zero h
    rw [discrim, mul_zero, sub_zero] at hd
    nlinarith [sq_nonneg (re (q.form u w))]
  refine ext (by simpa using hre v) ?_
  -- The imaginary part is the real part at `I • v`, up to sign.
  have h := hre ((I : 𝕜) • v)
  rw [map_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at h
  simpa using h

/-- **The kernel of the represented operator.** For a nonnegative form `q` on a dense subspace,
`x` lies in the domain of the represented operator `A` with `A x = 0` exactly when `x` lies in the
form domain and `q x x = 0`. -/
theorem mem_graph_operator_zero_iff (hq : q.IsLowerBound 0) (hd : Dense (q.domain : Set H))
    {x : H} : (x, 0) ∈ (q.operator hd).graph ↔ ∃ hx : x ∈ q.domain, q.form ⟨x, hx⟩ ⟨x, hx⟩ = 0 := by
  rw [q.mem_graph_operator_iff hd]
  constructor
  · rintro ⟨u, rfl, hu⟩
    exact ⟨u.property, by simpa using hu u⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, rfl, fun v ↦ by
      rw [inner_zero_left]
      exact form_eq_zero_of_form_self_eq_zero hq h v⟩

end TauCeti.SemiboundedForm
