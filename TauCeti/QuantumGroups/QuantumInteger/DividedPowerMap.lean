/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# Quantum divided powers under semilinear multiplicative maps

A homomorphism of `K`-algebras commutes with the quantum divided powers at a parameter in `K`
(`TauCeti.map_quantumDividedPower`). This file treats multiplicative maps from a `K`-algebra to an
`L`-algebra that are semilinear along a homomorphism of fields `σ : K →+* L`: they send the
divided powers at `t` to the divided powers at `σ t`.

## Main results

* `TauCeti.map_quantumDividedPower_of_map_smul`: the image of a quantum divided power under a
  semilinear multiplicative map.
-/

public section

namespace TauCeti

/-- A multiplicative map that is semilinear along `σ : K →+* L` sends the quantum divided powers of
`x` at a parameter `t` to the quantum divided powers of the image of `x` at `σ t`. -/
theorem map_quantumDividedPower_of_map_smul {K L A B F : Type*} [Field K] [Field L]
    [Semiring A] [Algebra K A] [Semiring B] [Algebra L B] [FunLike F A B] [MonoidHomClass F A B]
    (σ : K →+* L) (f : F) (hf : ∀ (c : K) (x : A), f (c • x) = σ c • f x) (t : K) (x : A) (n : ℕ) :
    f (quantumDividedPower t x n) = quantumDividedPower (σ t) (f x) n := by
  rw [quantumDividedPower_def, quantumDividedPower_def, hf, map_pow, map_inv₀,
    RingHom.map_quantumFactorial]

end TauCeti
