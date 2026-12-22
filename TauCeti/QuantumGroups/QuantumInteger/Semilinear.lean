/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# Quantum divided powers under semilinear ring homomorphisms

Let `A` be an algebra over a field `K`, `B` an algebra over a field `L`, and `f : A → B` a ring
homomorphism that is semilinear over a homomorphism `φ : K → L`. Then `f` sends the quantum divided
power of `x` for the parameter `q` to that of `f x` for the parameter `φ q`. For `K`-algebra
homomorphisms this is `TauCeti.map_quantumDividedPower`.

## Main results

* `RingHom.map_quantumDividedPower`: the image of a quantum divided power.
-/

public section

namespace TauCeti

/-- A ring homomorphism that is semilinear over `φ` sends the quantum divided power of `x` for the
parameter `q` to that of its image for the parameter `φ q`. -/
theorem _root_.RingHom.map_quantumDividedPower {K L A B : Type*} [Field K] [Field L] [Semiring A]
    [Algebra K A] [Semiring B] [Algebra L B] (φ : K →+* L) (f : A →+* B)
    (hf : ∀ (c : K) (x : A), f (c • x) = φ c • f x) (q : K) (x : A) (n : ℕ) :
    f (quantumDividedPower q x n) = quantumDividedPower (φ q) (f x) n := by
  rw [quantumDividedPower_def, quantumDividedPower_def, hf, _root_.map_pow, map_inv₀,
    RingHom.map_quantumFactorial]

end TauCeti
