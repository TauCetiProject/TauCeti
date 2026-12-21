/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.JackLaplaceBeltrami

/-!
# The Jack symmetric functions of degree two as eigenvectors

Checks of `TauCeti.Jack.stableLaplaceBeltrami` in degree two over a commutative `ℚ`-algebra. The
Jack symmetric functions `J_(2) = p₁² + α p₂` and `J_(1,1) = p₁² - p₂` are eigenvectors of `□(α)`
with eigenvalues `α` and `-1`. These are the values of `α n(λ') - n(λ)` at `λ = (2)` and
`λ = (1, 1)`, where `n(λ) = ∑ᵢ i λᵢ` with `i` counted from `0`. They fix the normalization of the
three terms of the operator.

## References

* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115: the operator and its eigenvalues are in §3.
-/

public section

namespace TauCeti.Examples

open TauCeti.SymmetricFunction TauCeti.Jack

variable {R : Type*} [CommRing R] [Algebra ℚ R]

local notation "p₁" => DirectSum.of (fun k => stableSymmetricSubmodule R k) 1
  (stablePsum R one_ne_zero)
local notation "p₂" => DirectSum.of (fun k => stableSymmetricSubmodule R k) 2
  (stablePsum R two_ne_zero)

private theorem stableLaplaceBeltrami_p₁ (α : R) : stableLaplaceBeltrami α p₁ = 0 := by
  rw [stableLaplaceBeltrami_of_stablePsum]
  simp [Finset.Nat.antidiagonal_succ]

private theorem stableLaplaceBeltrami_p₂ (α : R) :
    stableLaplaceBeltrami α p₂ = p₁ ^ 2 + (α - 1) • p₂ := by
  rw [stableLaplaceBeltrami_of_stablePsum]
  norm_num [Finset.Nat.antidiagonal_succ, sq]

private theorem stableLaplaceBeltrami_p₁_sq (α : R) :
    stableLaplaceBeltrami α (p₁ ^ 2) = α • p₂ := by
  have h : ∀ r, 2 ≤ r → skew R (psumOrZero R r) p₁ = 0 := fun r hr =>
    skew_psumOrZero_of_eq_zero_of_lt _ hr
  rw [sq, stableLaplaceBeltrami_mul α h h, stableLaplaceBeltrami_p₁]
  simp [skew_psumOrZero_of_stablePsum]

/-- `J_(2) = p₁² + α p₂` is an eigenvector of `□(α)` with eigenvalue `α`. -/
theorem stableLaplaceBeltrami_jack_two (α : R) :
    stableLaplaceBeltrami α (p₁ ^ 2 + α • p₂) = α • (p₁ ^ 2 + α • p₂) := by
  rw [map_add, map_smul, stableLaplaceBeltrami_p₁_sq, stableLaplaceBeltrami_p₂]
  module

/-- `J_(1,1) = p₁² - p₂` is an eigenvector of `□(α)` with eigenvalue `-1`. -/
theorem stableLaplaceBeltrami_jack_one_one (α : R) :
    stableLaplaceBeltrami α (p₁ ^ 2 - p₂) = (-1 : R) • (p₁ ^ 2 - p₂) := by
  rw [map_sub, stableLaplaceBeltrami_p₁_sq, stableLaplaceBeltrami_p₂]
  module

end TauCeti.Examples
