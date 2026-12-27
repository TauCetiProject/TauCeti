/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
import TauCeti.Analysis.RCLike.SesquilinearForm

/-!
# The kernel of the operator of a nonnegative form

Let `q` be a nonnegative semibounded form (`q.IsLowerBound 0`) on a dense subspace `D` of an inner
product space `H` over `𝕜 = ℝ` or `ℂ`. By the kernel identity for nonnegative Hermitian forms
(`LinearMap.forall_apply_eq_zero_iff_re_apply_self_eq_zero`), a vector `u ∈ D` with `q u u = 0`
satisfies `q u v = 0` for every `v ∈ D`. The null vectors of `q` are therefore exactly the kernel
of the operator `A` that `q` represents: `u ∈ D(A)` with `A u = 0` if and only if `u ∈ D` and
`q u u = 0` (`TauCeti.SemiboundedForm.mem_graph_operator_zero_iff`). For the Dirichlet form of a
Markov semigroup this identifies the functions of zero energy with the invariant functions.

## Main results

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
      exact (LinearMap.forall_apply_eq_zero_iff_re_apply_self_eq_zero q.form_apply_eq_star
        (fun u ↦ by simpa using (isLowerBound_iff q).1 hq u)).2 (by simp [h]) v⟩

end TauCeti.SemiboundedForm
