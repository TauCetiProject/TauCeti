/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.OfGL

/-!
# Scalar extension of a matrix representation

A homomorphism `ρ : G →* GL_n(R)` gives the representation `Representation.ofGL ρ` of `G` on
`R^n`. For a commutative `R`-algebra `A` there are two ways to obtain a representation over `A`:
extend the scalars of `Representation.ofGL ρ` to `A ⊗_R R^n` (`Representation.baseChange`), or map
the entries of the matrices `ρ g` to `A` and take the representation on `A^n`. The identification
`A ⊗_R R^n ≃ A^n` of `TensorProduct.piScalarRight` intertwines the two, so the general base-change
results for representations, such as the comparison of invariants, apply to matrix representations
with their entries mapped along `algebraMap R A`.

## Main definitions

* `Representation.baseChangeOfGLEquiv`: the equivalence between the scalar extension of
  `Representation.ofGL ρ` and `Representation.ofGL` of `ρ` with its entries mapped to `A`.
-/

public section

open Matrix TensorProduct

namespace Representation

variable {G R A : Type*} [Monoid G] [CommRing R] [CommRing A] [Algebra R A]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Scalar extension of a matrix representation maps its entries.** For `ρ : G →* GL_n(R)`, the
identification `A ⊗_R R^n ≃ A^n` (`TensorProduct.piScalarRight`) is an equivalence between the
scalar extension of `Representation.ofGL ρ` and the representation of `ρ` with its entries mapped
to `A`. -/
noncomputable def baseChangeOfGLEquiv (ρ : G →* GL n R) :
    (baseChange A (ofGL ρ)).Equiv (ofGL ((GeneralLinearGroup.map (algebraMap R A)).comp ρ)) :=
  .mk (piScalarRight R A A n) fun g ↦ by
    refine LinearMap.ext fun x ↦ ?_
    induction x with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a v =>
      funext i
      simp [mulVec, dotProduct, Finset.mul_sum, Algebra.smul_def, mul_comm, mul_left_comm]

/-- The identification `A ⊗_R R^n ≃ A^n` sends `a ⊗ v` to the vector with entries `v i • a`. -/
@[simp]
theorem baseChangeOfGLEquiv_tmul (ρ : G →* GL n R) (a : A) (v : n → R) :
    baseChangeOfGLEquiv ρ (a ⊗ₜ v) = fun i ↦ v i • a := by
  simp [baseChangeOfGLEquiv]

end Representation
