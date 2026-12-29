/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.WeightLattice
public import TauCeti.LinearAlgebra.RootSystem.HalfIntegral.TestNode

/-!
# Test modules for half-integral points

Let `L` be a finite-dimensional Killing Lie algebra over a field of characteristic zero with a
splitting Cartan subalgebra `H`, and let `b` be a base of its root system, of Cartan type `t`. The
*test modules* of `L` are the adjoint module and modules `Vᵢ` in which the fundamental weight `ϖᵢ`
occurs, one for each test node `i` of `t` (`TauCeti.DynkinType.IsTestNode`).

This file proves that the test modules detect zero. Let `ν` be an additive functional on the weights
with values in a linearly ordered field, such as `ℝ`, satisfying the following conditions: it takes
values between `0` and `1` on the simple roots, it never takes the value `1` on a positive root, and
some element of the Weyl group carries it to `-ν`. If `ν` is half-integral on every weight of every
test module, then it vanishes on the integral weights.

When `L` is the Lie algebra of the dual group of a split adjoint `p`-adic group, `ν` stands for the
dominant real part of the Satake parameter of an unramified representation. If the compact part of
the parameter is central, the three conditions are consequences of the representation being generic
and unitary. For a noncentral compact part they can fail: genericity then no longer excludes the
value `1` on a positive root. The statement here assumes the conditions and does not derive them
from a representation.

`TauCeti.DynkinType.eq_zero_of_forall_weight_fundamentalModule_halfIntegral`, in
`TauCeti/LinearAlgebra/RootSystem/SimplyConnectedRootDatum/LieAlgebra/Fundamental/TestModule.lean`,
is the case where the `Vᵢ` are the fundamental modules of the pinned rational Lie algebra of type
`t`.

## Main results

* `RootPairing.Base.map_eq_zero_of_forall_weight_halfIntegral`: a functional as above which is
  half-integral on the weights of the test modules is zero on the integral weights.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §6.12.
-/

public section

namespace RootPairing.Base

open TauCeti LieAlgebra LieModule Module

variable {K L 𝕜 : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **The test modules detect zero.** Let `b` be a base of Cartan type `t`, with the simple roots
numbered by `e`, and for each test node `i` let `V i` be a module in which the fundamental weight
`ω i` occurs. Suppose that `ν` takes values between `0` and `1` on the simple roots, never takes the
value `1` on a positive root, and is carried to `-ν` by some element of the Weyl group. If `ν` is
half-integral on the weights of the adjoint module and of every `V i`, then it is zero on the
integral weights.

For `ν` with values in `ℝ`, half-integral on the simple roots, and `V i` irreducible with a
highest-weight vector of weight `ω i`, half-integrality on all weights of `V i` is the same as
half-integrality on `ω i`, by `TauCeti.forall_weight_halfIntegral_iff_highestWeight`. -/
theorem map_eq_zero_of_forall_weight_halfIntegral (b : (IsKilling.rootSystem H).Base)
    {t : DynkinType} (e : Fin t.rank ≃ b.support)
    (he : ∀ i j, b.cartanMatrix (e i) (e j) = t.cartanMatrix i j)
    {V : {i // t.IsTestNode i} → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, LieRingModule L (V i)] [∀ i, LieModule K L (V i)]
    {ω : {i // t.IsTestNode i} → Dual K H}
    (hω : ∀ i j, ω i ((IsKilling.rootSystem H).coroot (e j)) = if j = i then 1 else 0)
    (hV : ∀ i, genWeightSpace (V i) (ω i : H → K) ≠ ⊥)
    {ν : Dual K H →+ 𝕜}
    (hnonneg : ∀ i ∈ b.support, 0 ≤ ν ((IsKilling.rootSystem H).root i))
    (hle : ∀ i ∈ b.support, ν ((IsKilling.rootSystem H).root i) ≤ 1)
    (hne : ∀ j, b.IsPos j → ν ((IsKilling.rootSystem H).root j) ≠ 1)
    {w : (IsKilling.rootSystem H).weylGroup}
    (hw : ∀ μ ∈ integralWeightLattice H, ν (w • μ) = -ν μ)
    (hadj : ∀ μ : Dual K H, genWeightSpace L (μ : H → K) ≠ ⊥ → ∃ n : ℤ, 2 * ν μ = n)
    (htest : ∀ i, ∀ μ : Dual K H, genWeightSpace (V i) (μ : H → K) ≠ ⊥ → ∃ n : ℤ, 2 * ν μ = n)
    {μ : Dual K H} (hμ : μ ∈ integralWeightLattice H) : ν μ = 0 := by
  rw [integralWeightLattice_eq_coweightLattice_flip] at hw hμ
  refine b.map_eq_zero_of_forall_isTestNode_halfIntegral e he (ω := ω) (fun i j ↦ ?_) hnonneg hle
    hne hw (fun i _ ↦ hadj _ ?_) (fun i ↦ htest i _ (hV i)) hμ
  · simpa using hω i j
  · simpa using i.val.genWeightSpace_ne_bot

end RootPairing.Base
