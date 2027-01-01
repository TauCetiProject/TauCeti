/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Milnor.OddPrime.Primitive
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Basic

/-!
# The Steenrod algebra at an odd prime and the dual of the Milnor Hopf algebra

Let `p` be an odd prime, and let `A` be the Steenrod algebra at `p`, defined by the generators `β`
and `P^i`, the relations `β² = 0` and `P^0 = 1`, and the Adem relations. This file constructs
Milnor's homomorphism from `A` to the dual of `C = Λ(τ₀, τ₁, …) ⊗ 𝔽_p[ξ₁, ξ₂, …]`. It sends `β` to
the functional dual to `τ₀`, and `P^i` to the functional dual to `ξ₁ ^ i`, with respect to the
monomial basis of `C`.

That it is well defined means that these functionals satisfy the Adem relations for the product dual
to Milnor's coproduct. For `P^i P^j` this is a statement about `𝔽_p[ξ₁, ξ₂, …]`. By the relation
`P^(i + 1) Q₀ = Q₀ P^(i + 1) + Q₁ P^i`, the one for `P^(i + 1) β P^j` follows from it on multiplying
by `Q₁`.

The elements `Q₀ = β` and `Qₖ₊₁ = P^(p^k) Qₖ - Qₖ P^(p^k)` of `A` are mapped to the functionals dual
to the `τₖ`.

## Main definitions

* `TauCeti.OddPrimeSteenrodAlgebra.milnorPrimitive`: the elements `Qₖ` of the Steenrod algebra.
* `TauCeti.OddPrimeSteenrodAlgebra.toMilnorDual`: the homomorphism to the dual of the Milnor Hopf
  algebra.

## Main results

* `TauCeti.OddPrimeSteenrodAlgebra.toMilnorDual_milnorPrimitive`: the element `Qₖ` is mapped to the
  functional dual to `τₖ`.

## References

* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171, §§5–6.
-/

public section

namespace TauCeti

namespace OddPrimeSteenrodAlgebra

variable (p : ℕ)

/-- **Milnor's primitive elements** of the Steenrod algebra at an odd prime, defined by `Q₀ = β` and
`Qₖ₊₁ = P^(p^k) Qₖ - Qₖ P^(p^k)`. -/
noncomputable def milnorPrimitive : ℕ → OddPrimeSteenrodAlgebra p
  | 0 => bockstein
  | k + 1 => reducedPower (p ^ k) * milnorPrimitive k - milnorPrimitive k * reducedPower (p ^ k)

@[simp]
theorem milnorPrimitive_zero : milnorPrimitive p 0 = bockstein := by
  rw [milnorPrimitive]

/-- Milnor's recursion `Qₖ₊₁ = P^(p^k) Qₖ - Qₖ P^(p^k)`. -/
theorem milnorPrimitive_succ (k : ℕ) : milnorPrimitive p (k + 1) =
    reducedPower (p ^ k) * milnorPrimitive p k - milnorPrimitive p k * reducedPower (p ^ k) := by
  rw [milnorPrimitive]

variable [Fact p.Prime]

open OddPrimeMilnorHopfAlgebra in
/-- **Milnor's homomorphism** from the Steenrod algebra at an odd prime to the dual of the Milnor
Hopf algebra `Λ(τ₀, τ₁, …) ⊗ 𝔽_p[ξ₁, ξ₂, …]`. It sends `β` to the functional dual to `τ₀`, and `P^i`
to the functional dual to `ξ₁ ^ i`. -/
noncomputable def toMilnorDual : OddPrimeSteenrodAlgebra p →ₐ[ZMod p]
    ConvolutionDual (ZMod p) (OddPrimeMilnorHopfAlgebra (ZMod p) p) :=
  lift (primitive (ZMod p) p 0)
    (fun i ↦ ofMilnorDual (ZMod p) p (MilnorHopfAlgebra.reducedPower (ZMod p) p i))
    (primitive_mul_self 0) (by rw [MilnorHopfAlgebra.reducedPower_zero, map_one])
    (by
      convert (MilnorHopfAlgebra.isAdemFamily_reducedPower_mul_reducedPower p).map
        (ofMilnorDual (ZMod p) p).toLinearMap.toAddMonoidHom using 3 with i j
      simp)
    (by
      convert (MilnorHopfAlgebra.isAdemFamily_reducedPower_mul_reducedPower p).map
        ((AddMonoidHom.mulLeft (primitive (ZMod p) p 1)).comp
          (ofMilnorDual (ZMod p) p).toLinearMap.toAddMonoidHom) using 3 with i j
      simp [ofMilnorDual_reducedPower_mul_primitive, add_mul, mul_assoc])

@[simp]
theorem toMilnorDual_bockstein :
    toMilnorDual p bockstein = OddPrimeMilnorHopfAlgebra.primitive (ZMod p) p 0 :=
  lift_bockstein ..

@[simp]
theorem toMilnorDual_reducedPower (i : ℕ) : toMilnorDual p (reducedPower i) =
    OddPrimeMilnorHopfAlgebra.ofMilnorDual (ZMod p) p
      (MilnorHopfAlgebra.reducedPower (ZMod p) p i) :=
  lift_reducedPower ..

/-- The element `Qₖ` of the Steenrod algebra is mapped to the functional dual to `τₖ`. -/
@[simp]
theorem toMilnorDual_milnorPrimitive (k : ℕ) :
    toMilnorDual p (milnorPrimitive p k) = OddPrimeMilnorHopfAlgebra.primitive (ZMod p) p k := by
  induction k with
  | zero => simp
  | succ k ih => simp [milnorPrimitive_succ, OddPrimeMilnorHopfAlgebra.primitive_succ, ih]

end OddPrimeSteenrodAlgebra

end TauCeti
