/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.Algebra.Ring.Subsemiring.Basic

/-!
# Clearing denominators along a chain

If a scalar times each edge maps the integral submodule at its source into that at its target,
the corresponding power of the scalar clears a composite. This works for chains of different
modules and for submodules that vary along the chain.
-/

public section

namespace Submodule

/-- Clearing each edge by `d` clears the endpoint at step `j` by `d ^ j`. -/
theorem pow_smul_mem_of_chain {R : Type*} [Semiring R] {O : Subsemiring R} {m : ℕ}
    {V : Fin (m + 1) → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (L : ∀ j, Submodule O (V j)) (v : ∀ j, V j)
    (A : ∀ j : Fin m, V j.castSucc →ₗ[R] V j.succ) (d : R)
    (h₀ : v 0 ∈ L 0) (hv : ∀ j, v j.succ = A j (v j.castSucc))
    (hA : ∀ (j : Fin m) (w : V j.castSucc), w ∈ L j.castSucc → d • A j w ∈ L j.succ)
    (j : Fin (m + 1)) : d ^ j.val • v j ∈ L j := by
  induction j using Fin.induction with
  | zero => simpa using h₀
  | succ j ih =>
    simpa only [Fin.val_succ, Fin.val_castSucc, pow_succ', mul_smul, map_smul, hv] using
      hA j (d ^ j.val • v j.castSucc) ih

end Submodule
