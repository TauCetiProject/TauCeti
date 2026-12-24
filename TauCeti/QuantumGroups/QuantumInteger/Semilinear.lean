/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Factorial

/-!
# Quantum divided powers and semilinear maps

Let `σ : K → L` be a homomorphism of fields, and let `ψ : M → N` be a `σ`-semilinear map from a
module over a `K`-algebra to a module over an `L`-algebra. If `ψ` intertwines the actions of `x` and
`x'`, then it intertwines the actions of the divided powers `x ^ n / [n]_q!` and
`x' ^ n / [n]_(σ q)!` (`LinearMap.map_quantumDividedPower_smul`).

For a bar map, that is, for `L = K` and `σ q = q⁻¹`, the two parameters give the same divided
powers, by `TauCeti.quantumDividedPower_inv`.
-/

public section

open TauCeti

/-- Let `ψ` be a `σ`-semilinear map from a module over a `K`-algebra to a module over an
`L`-algebra. If `ψ` intertwines the actions of `x` and `x'`, then it intertwines the actions of the
divided powers of `x` for the parameter `q` and of `x'` for the parameter `σ q`. -/
theorem LinearMap.map_quantumDividedPower_smul {K L A B M N : Type*} [Field K] [Field L]
    [Semiring A] [Algebra K A] [Semiring B] [Algebra L B] [AddCommMonoid M] [Module K M]
    [Module A M] [IsScalarTower K A M] [AddCommMonoid N] [Module L N] [Module B N]
    [IsScalarTower L B N] {σ : K →+* L} (ψ : M →ₛₗ[σ] N) {x : A} {x' : B}
    (hx : ∀ m, ψ (x • m) = x' • ψ m) (q : K) (n : ℕ) (m : M) :
    ψ (quantumDividedPower q x n • m) = quantumDividedPower (σ q) x' n • ψ m := by
  have hpow : ψ (x ^ n • m) = x' ^ n • ψ m := by
    simpa only [smul_iterate] using Function.Semiconj.iterate_right hx n m
  rw [quantumDividedPower_def, quantumDividedPower_def, smul_assoc, smul_assoc, map_smulₛₗ, hpow,
    map_inv₀, RingHom.map_quantumFactorial]
