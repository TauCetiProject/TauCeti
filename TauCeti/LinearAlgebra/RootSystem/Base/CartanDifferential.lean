/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis

/-!
# The differential of a character on the span of the simple coroots

Let `b` be a base of a root pairing over `R`, and let `A` be an `R`-module. A family `c` of elements
of `A`, indexed by the simple roots, gives the element `H = ∑ᵢ cᵢ ⊗ αᵢ^∨` of the span of the simple
coroots with coefficients in `A`. For a root datum and a field `A`, this is an element of the Lie
algebra of the torus, and the differential of a character `χ` takes the value
`dχ(H) = ∑ᵢ ⟨χ, αᵢ^∨⟩ cᵢ` there. This file defines the map `χ ↦ dχ(H)`, which is linear in `H`.

## Main definitions

* `RootPairing.Base.cartanDifferential`: the linear map `χ ↦ dχ(H)`, as a linear function of `H`.

## Main results

* `RootPairing.Base.cartanDifferential_eq_toLinearMap`: for coefficients in `R`, the differential is
  the pairing with the coweight `H`.
* `RootPairing.Base.cartanDifferential_root`: the differentials of the simple roots are given by the
  rows of the Cartan matrix.
* `RootPairing.Base.cartanDifferential_smul`: the differential commutes with every action on the
  coefficients that commutes with the scalars.
* `RootPairing.Base.cartanDifferential_smul_right`: the differential of the family `cᵢ f` is
  `dχ(H) f`.
-/

public section

namespace RootPairing.Base

variable {ι R M N A : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup A] [Module R A] {P : RootPairing ι R M N} {b : P.Base}

/-- **The differential of characters** at the element `H = ∑ᵢ cᵢ ⊗ αᵢ^∨` of the span of the simple
coroots with coefficients in `A`: it sends the character `χ` to `dχ(H) = ∑ᵢ ⟨χ, αᵢ^∨⟩ cᵢ`. It is
linear in `χ` and in the family `c`. -/
def cartanDifferential (b : P.Base) : (b.support → A) →ₗ[R] M →ₗ[R] A :=
  ∑ i : b.support, LinearMap.smulRightₗ (P.coroot' i) ∘ₗ LinearMap.proj i

-- Not `@[simp]`: `simp` would expand `dχ(H)` into a sum before it can use linearity in `χ`, or a
-- hypothesis on `dχ(H)`.
/-- The defining formula `dχ(H) = ∑ᵢ ⟨χ, αᵢ^∨⟩ cᵢ`. -/
theorem cartanDifferential_apply (c : b.support → A) (χ : M) :
    b.cartanDifferential c χ = ∑ i : b.support, P.coroot' i χ • c i := by
  simp [cartanDifferential]

/-- For coefficients in `R`, the element `H` is the coweight `∑ᵢ xᵢ αᵢ^∨`, and the differential is
the pairing with it. -/
theorem cartanDifferential_eq_toLinearMap (x : b.support → R) (χ : M) :
    b.cartanDifferential x χ = P.toLinearMap χ (∑ i, x i • P.coroot i) := by
  simp [cartanDifferential_apply, mul_comm]

/-- The differentials of the simple roots are given by the rows of the Cartan matrix. -/
theorem cartanDifferential_root [P.IsCrystallographic] (c : b.support → A) (i : b.support) :
    b.cartanDifferential c (P.root i) = ∑ j, b.cartanMatrix i j • c j := by
  simp only [cartanDifferential_apply, root_coroot'_eq_cartanMatrix, Int.cast_smul_eq_zsmul]

/-- The differential commutes with every action on the coefficients that commutes with the scalars,
`dχ(u H) = u dχ(H)`. -/
@[simp]
theorem cartanDifferential_smul {G : Type*} [Monoid G] [DistribMulAction G A] [SMulCommClass R G A]
    (u : G) (c : b.support → A) : b.cartanDifferential (u • c) = u • b.cartanDifferential c := by
  ext
  simp only [cartanDifferential_apply, Finset.smul_sum, Pi.smul_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ u _

/-- The differential of the multiples `cᵢ f` of one element `f` by scalars `cᵢ` is
`∑ᵢ ⟨χ, αᵢ^∨⟩ cᵢ f = dχ(H) f`, where `H = ∑ᵢ cᵢ ⊗ αᵢ^∨`. -/
@[simp]
theorem cartanDifferential_smul_right {S : Type*} [Ring S] [Module R S] [Module S A]
    [IsScalarTower R S A] (c : b.support → S) (f : A) (χ : M) :
    b.cartanDifferential (fun i ↦ c i • f) χ = b.cartanDifferential c χ • f := by
  simp only [cartanDifferential_apply, Finset.sum_smul, smul_assoc]

end RootPairing.Base
