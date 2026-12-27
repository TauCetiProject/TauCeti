/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import TauCeti.Algebra.WeakBialgebra.Basic

/-!
# Weak Hopf algebras

A weak Hopf algebra is a weak bialgebra with an antipode `S` satisfying
`a₁ S(a₂) = ε_t(a)`, `S(a₁) a₂ = ε_s(a)` and `S(a₁) a₂ S(a₃) = S(a)`, where `ε_t` and `ε_s` are
the target and source counital maps. When the comultiplication is unital, `ε_t` and `ε_s` are
both `a ↦ ε(a) 1` and these become the antipode axioms of a Hopf algebra.

## Main definitions

* `TauCeti.WeakHopfAlgebra R A`: the structure of a weak Hopf algebra on the `R`-algebra `A`.
* `TauCeti.WeakHopfAlgebra.toHopfAlgebra`: a weak Hopf algebra with unital comultiplication and
  counit is a Hopf algebra with the same antipode.

## Main results

* `TauCeti.WeakHopfAlgebra.ofHopfAlgebra`: every Hopf algebra is a weak Hopf algebra, with the
  same antipode (`TauCeti.WeakHopfAlgebra.antipode_eq_hopfAlgebra_antipode`).

## References

* [P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Definition 7.23.1]
* [G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), Definition 2.1]
-/

public section

universe u v

open Coalgebra TensorProduct WithConv

namespace TauCeti

open WeakBialgebra

/-- A weak Hopf algebra over a commutative semiring `R` is a weak bialgebra with an `R`-linear
antipode `S` satisfying `a₁ S(a₂) = ε_t(a)`, `S(a₁) a₂ = ε_s(a)` and `S(a₁) a₂ S(a₃) = S(a)`. -/
class WeakHopfAlgebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] extends
    WeakBialgebra R A where
  /-- The antipode of the weak Hopf algebra. -/
  antipode (R) : A →ₗ[R] A
  /-- The antipode axiom `a₁ S(a₂) = ε_t(a)`. -/
  mul_antipode_lTensor_comul :
    LinearMap.mul' R A ∘ₗ antipode.lTensor A ∘ₗ comul = targetCounit R
  /-- The antipode axiom `S(a₁) a₂ = ε_s(a)`. -/
  mul_antipode_rTensor_comul :
    LinearMap.mul' R A ∘ₗ antipode.rTensor A ∘ₗ comul = sourceCounit R
  /-- The antipode axiom `S(a₁) a₂ S(a₃) = S(a)`. -/
  antipode_mul_mul_antipode :
    LinearMap.mul' R A ∘ₗ map (LinearMap.mul' R A ∘ₗ antipode.rTensor A ∘ₗ comul) antipode ∘ₗ
      comul = antipode

namespace WeakHopfAlgebra

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A]

section HopfAlgebra

variable [HopfAlgebra R A]

/-- Every Hopf algebra is a weak Hopf algebra. -/
instance (priority := 100) ofHopfAlgebra : WeakHopfAlgebra R A where
  antipode := HopfAlgebra.antipode R
  mul_antipode_lTensor_comul := by
    rw [targetCounit_eq_of_comul_one Bialgebra.comul_one]
    exact HopfAlgebra.mul_antipode_lTensor_comul
  mul_antipode_rTensor_comul := by
    rw [sourceCounit_eq_of_comul_one Bialgebra.comul_one]
    exact HopfAlgebra.mul_antipode_rTensor_comul
  antipode_mul_mul_antipode := by
    rw [HopfAlgebra.mul_antipode_rTensor_comul]
    ext a
    have h (x : A ⊗[R] A) : LinearMap.mul' R A
        (map (Algebra.linearMap R A ∘ₗ counit) (HopfAlgebra.antipode R) x) =
        HopfAlgebra.antipode R (TensorProduct.lid R A (counit.rTensor A x)) := by
      induction x using TensorProduct.inductionOn with
      | tmul x y => simp [← Algebra.smul_def]
      | add x y hx hy => simp only [map_add, hx, hy]
    simp [h, rTensor_counit_comul]

/-- The antipode of a Hopf algebra, viewed as a weak Hopf algebra, is its Hopf algebra antipode. -/
@[simp]
theorem antipode_eq_hopfAlgebra_antipode : antipode R (A := A) = HopfAlgebra.antipode R :=
  rfl

end HopfAlgebra

variable [WeakHopfAlgebra R A]

/-- The antipode axiom `a₁ S(a₂) = ε_t(a)`, elementwise. -/
@[simp]
theorem mul_antipode_lTensor_comul_apply (a : A) :
    LinearMap.mul' R A ((antipode R).lTensor A (comul a)) = targetCounit R a :=
  congr($mul_antipode_lTensor_comul a)

/-- The antipode axiom `S(a₁) a₂ = ε_s(a)`, elementwise. -/
@[simp]
theorem mul_antipode_rTensor_comul_apply (a : A) :
    LinearMap.mul' R A ((antipode R).rTensor A (comul a)) = sourceCounit R a :=
  congr($mul_antipode_rTensor_comul a)

/-- The antipode axiom `S(a₁) a₂ S(a₃) = S(a)`, elementwise. -/
theorem antipode_mul_mul_antipode_apply (a : A) :
    LinearMap.mul' R A (map (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A ∘ₗ comul)
      (antipode R) (comul a)) = antipode R a :=
  congr($antipode_mul_mul_antipode a)

/-- `ε_s(a₁) S(a₂) = S(a)`: the third antipode axiom written with the source counital map. -/
theorem mul_map_sourceCounit_antipode_comul_apply (a : A) :
    LinearMap.mul' R A (map (sourceCounit R) (antipode R) (comul a)) = antipode R a := by
  rw [← mul_antipode_rTensor_comul, antipode_mul_mul_antipode_apply]

/-- The antipode of a weak Hopf algebra preserves its counit. -/
@[simp]
theorem counit_antipode (a : A) : counit (R := R) (antipode R a) = counit a := by
  have hc : counit ∘ₗ LinearMap.mul' R A ∘ₗ TensorProduct.map (sourceCounit R) (antipode R) =
      counit ∘ₗ LinearMap.mul' R A ∘ₗ (antipode R).lTensor A := by
    refine TensorProduct.ext' fun x y => ?_
    simp
  rw [← counit_targetCounit a, ← mul_map_sourceCounit_antipode_comul_apply (R := R) a,
    ← mul_antipode_lTensor_comul_apply (R := R) a]
  exact LinearMap.congr_fun hc (comul a)

/-- The antipode of a weak Hopf algebra fixes the unit. -/
@[simp]
theorem antipode_one : antipode R (1 : A) = 1 := by
  rw [← mul_map_sourceCounit_antipode_comul_apply, ← LinearMap.lTensor_comp_rTensor]
  simp only [LinearMap.comp_apply, rTensor_sourceCounit_comul_one,
    mul_antipode_lTensor_comul_apply, targetCounit_one]

local notation "𝑰" => toConv (LinearMap.id : A →ₗ[R] A)
local notation "𝑺" => toConv (antipode R (A := A))
local notation "𝑻" => toConv (targetCounit R (A := A))
local notation "𝑷" => toConv (sourceCounit R (A := A))

/-- The identity convolved with the antipode is the target counital map. -/
@[simp]
theorem id_convMul_antipode : 𝑰 * 𝑺 = 𝑻 := by
  ext a
  simpa only [LinearMap.convMul_apply, ofConv_toConv, LinearMap.lTensor_def] using
    mul_antipode_lTensor_comul_apply (R := R) a

/-- The antipode convolved with the identity is the source counital map. -/
@[simp]
theorem antipode_convMul_id : 𝑺 * 𝑰 = 𝑷 := by
  ext a
  simpa only [LinearMap.convMul_apply, ofConv_toConv, LinearMap.rTensor_def] using
    mul_antipode_rTensor_comul_apply (R := R) a

/-- The source counital map acts as a left identity for convolution with the antipode. -/
@[simp]
theorem sourceCounit_convMul_antipode : 𝑷 * 𝑺 = 𝑺 := by
  ext a
  simpa using mul_map_sourceCounit_antipode_comul_apply (R := R) a

/-- The target counital map acts as a right identity for convolution with the antipode. -/
@[simp]
theorem antipode_convMul_targetCounit : 𝑺 * 𝑻 = 𝑺 := by
  rw [← id_convMul_antipode, ← mul_assoc, antipode_convMul_id, sourceCounit_convMul_antipode]

/-- A weak Hopf algebra whose comultiplication and counit are unital is a Hopf algebra, with the
same algebra, coalgebra and antipode. -/
@[instance_reducible, expose]
def toHopfAlgebra (comul_one : comul (R := R) (1 : A) = 1)
    (counit_one : counit (R := R) (1 : A) = 1) : HopfAlgebra R A :=
  letI := toBialgebra comul_one counit_one
  { antipode := antipode R
    mul_antipode_rTensor_comul :=
      (mul_antipode_rTensor_comul (R := R) (A := A)).trans
        (sourceCounit_eq_of_comul_one comul_one)
    mul_antipode_lTensor_comul :=
      (mul_antipode_lTensor_comul (R := R) (A := A)).trans
        (targetCounit_eq_of_comul_one comul_one) }

end WeakHopfAlgebra

end TauCeti
