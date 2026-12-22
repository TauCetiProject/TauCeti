/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Commutativity
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level

/-!
# Examples of Hecke functions over a nonarchimedean local field

Let `L` be a nonarchimedean local field, `K = GL_n(𝒪[L])` and `A` a commutative ring. Every double
coset `K g K` in `GL_n(L)` is a finite union of left cosets, because `(GL_n(L), K)` is a Hecke
pair, so:

* the Hecke functions are the `K`-bi-invariant functions supported on finitely many double cosets;
* they form the Hecke algebra of level `K`, through `f ↦ ((x K, y K) ↦ f (x⁻¹ y))`;
* on `K`-invariant vectors, the Hecke operator of `f` is the right action of the kernel of
  `x ↦ f x⁻¹`.
-/

public section

noncomputable section

open HeckeRing.GLn TauCeti ValuativeRel

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  (n : ℕ) (A : Type*) [CommRing A]

-- The Hecke functions are the bi-invariant functions supported on finitely many double cosets.
example (f : GL (Fin n) L → A) :
    (integralGL 𝒪[L] L (Fin n)).IsHeckeFunction f ↔
      (∀ g : GL (Fin n) L, ∀ k ∈ integralGL 𝒪[L] L (Fin n), f (k * g) = f g ∧ f (g * k) = f g) ∧
        {d : DoubleCoset.Quotient (integralGL 𝒪[L] L (Fin n) : Set (GL (Fin n) L))
          (integralGL 𝒪[L] L (Fin n)) | f d.out ≠ 0}.Finite :=
  Subgroup.isHeckeFunction_iff_finite_doubleCoset

-- The algebra of Hecke functions is the Hecke algebra of level `GL_n(𝒪[L])`.
example : (integralGL 𝒪[L] L (Fin n)).HeckeFunctionAlgebra A ≃ₐ[A]
    HeckeAlgebraLevel (GL (Fin n) L) (integralGL 𝒪[L] L (Fin n)) A :=
  Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv _ A

-- The Hecke operator of `f` is the right action of the kernel of `x ↦ f x⁻¹`.
example {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A (GL (Fin n) L) V)
    (f : (integralGL 𝒪[L] L (Fin n)).HeckeFunctionAlgebra A)
    (v : Representation.invariants (ρ.comp (integralGL 𝒪[L] L (Fin n)).subtype)) :
    (HeckeAlgebraLevel.rightAction ρ (MulOpposite.op
        (Subgroup.HeckeFunctionAlgebra.toLevelAlgEquiv _ A
          (Subgroup.HeckeFunctionAlgebra.compInv _ A f))) v : V) =
      ρ.heckeOp (integralGL 𝒪[L] L (Fin n)) f v :=
  f.coe_rightAction_toLevelAlgEquiv_compInv ρ v
