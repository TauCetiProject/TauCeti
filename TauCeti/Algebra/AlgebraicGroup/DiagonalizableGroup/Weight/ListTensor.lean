/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Monoidal
public import TauCeti.CategoryTheory.Monoidal.ListTensor
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.TensorProduct

/-!
# Weights of ordered tensor products

Let `D(X) → G` be a homomorphism from a diagonalizable group, or monoid, and let `Y j` be
representations of `G` on which `D(X)` acts through one character `f j`. Then `D(X)` acts on the
ordered tensor product `Y j₁ ⊗ (Y j₂ ⊗ ⋯)` of a word `j₁, j₂, …` through the product of the
characters `f j₁, f j₂, …`.

## Main result

* `TauCeti.DiagonalizableGroup.weightSpace_listTensor_eq_top`
-/

public section

namespace TauCeti.DiagonalizableGroup

universe u v w x

/-- **Weights of words.** If the comodule `Y j` has only the weight `f j` for each letter `j` of a
word, then the ordered tensor product of the `Y j` over the word has only the product of the
corresponding weights. -/
theorem weightSpace_listTensor_eq_top {R : Type u} [CommSemiring R]
    {C : Type v} [Semiring C] [Bialgebra R C] {X : Type x} [Monoid X]
    {π : C →ₐc[R] MonoidAlgebra R X} {ι : Type w} {Y : ι → FGComoduleCat.{u, v, u} R C}
    {f : ι → X} {l : List ι} (hY : ∀ j ∈ l, weightSpace (Y j) π.toCoalgHom (f j) = ⊤) :
    weightSpace (listTensor Y l : FGComoduleCat.{u, v, u} R C) π.toCoalgHom (l.map f).prod = ⊤ := by
  classical
  -- By definition, the tensor unit in `FGComoduleCat` is `R` with the trivial coaction, and the
  -- tensor product is the tensor product of comodules.
  induction l with
  | nil => exact (weightSpace_trivial (V := R) π 1).trans (ite_eq_left rfl)
  | cons j l ih =>
    exact weightSpace_tensor_eq_top (hY j List.mem_cons_self)
      (ih fun k hk ↦ hY k (List.mem_cons_of_mem j hk))

end TauCeti.DiagonalizableGroup
