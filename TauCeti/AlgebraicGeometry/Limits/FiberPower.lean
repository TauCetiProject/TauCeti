/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit

/-!
# Fibre powers of schemes

The `n`-fold fibre power of a morphism `f : X ⟶ S` is formed by repeatedly taking the fibre
product with `X` over `S`. Its structure morphism is proper whenever `f` is proper.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

namespace TauCeti.AlgebraicGeometry

universe u

/-- Every fibre power of a proper scheme over the base has proper structure morphism. -/
instance isProper_tensorPow_hom {S : Scheme.{u}} {X : Over S} [IsProper X.hom] (n : ℕ) :
    IsProper (tensorPow X n).hom := by
  induction n with
  | zero =>
    rw [tensorPow_zero]
    exact isProper_tensorUnit_hom S
  | succ n ih =>
    rw [tensorPow_succ, Over.tensorObj_hom]
    exact inferInstanceAs (IsProper (pullback.fst X.hom (tensorPow X n).hom ≫ X.hom))

end TauCeti.AlgebraicGeometry
