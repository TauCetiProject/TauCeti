/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.MatrixCoefficients

/-!
# Matrix coefficients after a change of coefficients

Let `ρ` be a representation of a monoid `G` on an `A`-module `V` and let `B` be an `A`-algebra. A
linear form `l` on `V` extends to the linear form `b ⊗ v ↦ b * l v` on `B ⊗_A V`. This file computes
the matrix coefficients of `B ⊗_A V` at such linear forms, and shows that for free `B` they
determine the vectors of `B ⊗_A V` if those at `l` determine the vectors of `V`.

## Main results

* `Representation.matrixCoefficient_baseChange_tmul`: the matrix coefficients of `B ⊗_A V` at base
  changes of linear forms and pure tensors.
* `Representation.eq_zero_of_matrixCoefficient_baseChange_eq_zero`: if a vector of `V` is zero as
  soon as its matrix coefficient at `l` is zero, the same holds for `B ⊗_A V` and the base change
  of `l`.
-/

public section

open Module TensorProduct

namespace Representation

variable {A : Type*} (B : Type*) {G V : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [Monoid G] [AddCommMonoid V] [Module A V]

/-- The matrix coefficient of a base change at the base change of a linear form `l` and a pure
tensor `b ⊗ v` is `b` times the matrix coefficient at `l` and `v`. -/
@[simp]
theorem matrixCoefficient_baseChange_tmul (ρ : Representation A G V) (l : Dual A V) (b : B) (v : V)
    (g : G) : (ρ.baseChange B).matrixCoefficient (l.baseChange B) (b ⊗ₜ v) g =
      b * algebraMap A B (ρ.matrixCoefficient l v g) := by
  simp [matrixCoefficient_apply, Algebra.smul_def, mul_comm]

/-- Let `B` be a free `A`-module. If only the zero vector of `V` has matrix coefficient zero at a
linear form `l`, then the same holds for `B ⊗_A V` and the base change of `l`. -/
theorem eq_zero_of_matrixCoefficient_baseChange_eq_zero [Module.Free A B]
    {ρ : Representation A G V} {l : Dual A V} (hl : ∀ v, ρ.matrixCoefficient l v = 0 → v = 0)
    {x : B ⊗[A] V} (hx : (ρ.baseChange B).matrixCoefficient (l.baseChange B) x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis A B
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  have hc (i) : c i = 0 := by
    by_contra hi
    refine hi (hl _ <| funext fun g ↦ ?_)
    -- The value `l (ρ g (c i))` is the coordinate at `i` of the coefficient at `g`.
    have h := congrArg (b.repr · i) (congrFun hx g)
    simpa [Finsupp.sum, matrixCoefficient_apply, Finsupp.single_apply, hi] using h
  simp [Finsupp.sum, hc]

end Representation
