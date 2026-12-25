/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.TropicalMutation

/-!
# The tropical mutation of the plane

On the character lattice `ℤ²` of the two-dimensional torus, take the exchange exponent
`v = (0, 1)` and the weight `w = -pr₁`, so that the mutation is
`z₁ ↦ z₁ / (1 + z₂)`, `z₂ ↦ z₂`. A weight `w₀` is the valuation with `w₀(z₁) = w₀(1, 0)` and
`w₀(z₂) = w₀(0, 1)`. The weight with values `(0, -1)` is sent to the weight with values
`(1, -1)`: the valuation `z₁ ↦ 0`, `z₂ ↦ -1` takes the value `0 - (-1) = 1` on `z₁ / (1 + z₂)`.
The opposite sign in the tropical mutation would give `(-1, -1)`. Weights with `w₀(z₂) ≥ 0` are
fixed.

This is the example of Hacking and Keel, *Mirror symmetry and cluster algebras*, Proc. ICM 2018,
Example 3-10, where `N = ℤ²` and their vectors are `v = e₁` and `m = e₂^*`. In the notation of
this file the exchange exponent `v` is their `m = e₂^*`, and the weight `w` is
`-⟨-, e₁⟩ = -pr₁`.
-/

public section

namespace TauCeti

/-- The weight `w₀` with `w₀(z₁) = 0` and `w₀(z₂) = -1` is sent to the weight with values `1`
and `-1`. -/
example :
    tropicalTorusMutation ((0, 1) : ℤ × ℤ) (-AddMonoidHom.fst ℤ ℤ) (-AddMonoidHom.snd ℤ ℤ) =
      AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ := by
  ext a
  simp [neg_add_eq_sub]

/-- The weight `pr₂`, nonnegative on `z₂`, is fixed (an instance of
`TauCeti.tropicalTorusMutation_of_nonneg`). -/
example :
    tropicalTorusMutation ((0, 1) : ℤ × ℤ) (-AddMonoidHom.fst ℤ ℤ) (AddMonoidHom.snd ℤ ℤ) =
      AddMonoidHom.snd ℤ ℤ :=
  tropicalTorusMutation_of_nonneg _ _ (by simp)

end TauCeti
