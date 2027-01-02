/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.RepresentationTheory.BaseChange.Along
public import TauCeti.RepresentationTheory.ExteriorPower

/-!
# Exterior powers of representations commute with extension of scalars

For a representation `ρ` of a monoid on a module `V` over a commutative ring `A` and a commutative
`A`-algebra `B`, Mathlib's isomorphism `B ⊗ ⋀ⁿ V ≃ ⋀ⁿ (B ⊗ V)` is equivariant. So is the same
isomorphism for an extension of scalars along a ring homomorphism `φ : A →+* B`.

## Main definitions

* `Representation.baseChangeExteriorPowerEquiv`: the equivalence for an `A`-algebra `B`.
* `Representation.baseChangeAlongExteriorPowerEquiv`: the equivalence for a ring homomorphism.
-/

public noncomputable section

open TauCeti
open scoped TensorProduct

namespace Representation

variable {A B G V : Type*} [CommRing A] [CommRing B] [Monoid G] [AddCommGroup V] [Module A V]

variable (B) in
/-- **Extension of scalars commutes with exterior powers of representations**, by Mathlib's
`exteriorPower.baseChangeEquiv`. -/
def baseChangeExteriorPowerEquiv [Algebra A B] (ρ : Representation A G V) (n : ℕ) :
    ((ρ.exteriorPower n).baseChange B).Equiv ((ρ.baseChange B).exteriorPower n) :=
  .mk (_root_.exteriorPower.baseChangeEquiv A V B n) fun g ↦ by
    refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext_ring ?_)
    refine _root_.exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    simp [Function.comp_def]

/-- The identification `B ⊗ ⋀ⁿ V ≃ ⋀ⁿ (B ⊗ V)` on pure wedges. -/
@[simp]
theorem baseChangeExteriorPowerEquiv_tmul_ιMulti [Algebra A B] (ρ : Representation A G V) {n : ℕ}
    (b : B) (v : Fin n → V) :
    ρ.baseChangeExteriorPowerEquiv B n (b ⊗ₜ _root_.exteriorPower.ιMulti A n v) =
      b • _root_.exteriorPower.ιMulti B n fun i ↦ (1 : B) ⊗ₜ[A] v i :=
  _root_.exteriorPower.baseChangeEquiv_tmul_ιMulti b v

/-- **Extension of scalars along a ring homomorphism commutes with exterior powers of
representations.** -/
def baseChangeAlongExteriorPowerEquiv (φ : A →+* B) (ρ : Representation A G V) (n : ℕ) :
    ((ρ.exteriorPower n).baseChangeAlong φ).Equiv ((ρ.baseChangeAlong φ).exteriorPower n) :=
  letI := φ.toAlgebra
  .mk (_root_.exteriorPower.baseChangeEquiv A V B n) fun g ↦ by
    rw [baseChangeAlong_def, baseChangeAlong_def]
    exact (ρ.baseChangeExteriorPowerEquiv B n).isIntertwining' g

/-- The identification `B ⊗[A, φ] ⋀ⁿ V ≃ ⋀ⁿ (B ⊗[A, φ] V)` on pure wedges. -/
@[simp]
theorem baseChangeAlongExteriorPowerEquiv_tmul_ιMulti (φ : A →+* B) (ρ : Representation A G V)
    {n : ℕ} (b : B) (v : Fin n → V) :
    ρ.baseChangeAlongExteriorPowerEquiv φ n
        (TensorAlong.tmul b (_root_.exteriorPower.ιMulti A n v)) =
      b • _root_.exteriorPower.ιMulti B n fun i ↦ (TensorAlong.tmul 1 (v i) : TensorAlong φ V) := by
  let := φ.toAlgebra
  simp only [TensorAlong.tmul_def]
  exact _root_.exteriorPower.baseChangeEquiv_tmul_ιMulti b v

end Representation
