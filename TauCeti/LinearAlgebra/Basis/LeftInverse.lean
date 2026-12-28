/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Left inverses of linear maps between bases

A linear map that sends a basis to different members of another basis has a left inverse that sends
the remaining members of the second basis to `0`.

## Main results

* `Module.Basis.exists_leftInverse_of_apply_eq`: the left inverse and its values on the basis.
-/

public section

namespace Module.Basis

variable {K M N ν ν' : Type*} [Semiring K] [AddCommMonoid M] [AddCommMonoid N] [Module K M]
  [Module K N]

/-- Let `g` be a linear map that sends the members `b' j` of a basis to different members `b (e j)`
of a basis `b`. Then `g` has a left inverse that sends `b (e j)` to `b' j` and the other members of
`b` to `0`. -/
theorem exists_leftInverse_of_apply_eq (b : Basis ν K M) (b' : Basis ν' K N) {e : ν' → ν}
    (he : Function.Injective e) {g : N →ₗ[K] M} (hg : ∀ j, g (b' j) = b (e j)) :
    ∃ r : M →ₗ[K] N, r ∘ₗ g = LinearMap.id ∧ (∀ j, r (b (e j)) = b' j) ∧
      ∀ n ∉ Set.range e, r (b n) = 0 := by
  let r : M →ₗ[K] N := b.constr ℕ (Function.extend e b' 0)
  have hr (j : ν') : r (b (e j)) = b' j := by simp [r, he.extend_apply]
  exact ⟨r, b'.ext fun j => by simp [hg, hr], hr, fun n hn => by
    simp [r, Function.extend_apply' _ _ _ hn]⟩

end Module.Basis
