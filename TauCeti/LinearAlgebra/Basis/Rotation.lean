/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Linear maps rotating the planes of a basis

Let `b` be a basis of a real vector space `V` indexed by `Fin n × Fin 2`, so that `V` is the sum of
the planes `span(b (k, 0), b (k, 1))`. A linear map `f` rotates the plane of index `k` by a complex
number `zₖ` if it maps `b (k, 0)` to `Re zₖ • b (k, 0) + Im zₖ • b (k, 1)` and `b (k, 1)` to
`-Im zₖ • b (k, 0) + Re zₖ • b (k, 1)`. This is the form of a representation of a compact
commutative group in a weight decomposition, for instance in a Darboux basis of a symplectic
vector space.

## Main results

* `Module.Basis.ext_of_rotation`: a linear map is determined by the complex numbers by which it
  rotates the planes of a basis.
-/

public section

namespace Module.Basis

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (b : Basis (Fin n × Fin 2) ℝ V)

/-- **A linear map is determined by its rotation numbers.** Two linear maps which rotate every
plane `span(b (k, 0), b (k, 1))` of a basis `b` by the same complex number `z k` are equal. -/
theorem ext_of_rotation {f f' : V →ₗ[ℝ] V} (z : Fin n → ℂ)
    (hf : ∀ k, f (b (k, 0)) = (z k).re • b (k, 0) + (z k).im • b (k, 1) ∧
      f (b (k, 1)) = -(z k).im • b (k, 0) + (z k).re • b (k, 1))
    (hf' : ∀ k, f' (b (k, 0)) = (z k).re • b (k, 0) + (z k).im • b (k, 1) ∧
      f' (b (k, 1)) = -(z k).im • b (k, 0) + (z k).re • b (k, 1)) : f = f' :=
  b.ext fun ⟨k, i⟩ ↦ by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · exact (hf k).1.trans (hf' k).1.symm
    · exact (hf k).2.trans (hf' k).2.symm

end Module.Basis
