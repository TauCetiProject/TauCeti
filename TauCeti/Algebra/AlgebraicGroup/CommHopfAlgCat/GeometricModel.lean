/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange

/-!
# Presentations of a geometric fiber

An affine group may come with a convenient coordinate algebra for its geometric
fiber. Smoothness transfers from the original group along the chosen identification.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.CommHopfAlgCat

universe u v

variable {k : Type u} [Field k]

/-- A coordinate Hopf algebra for the geometric fiber, identified with
the scalar extension of the given group. -/
structure GeometricModel (G : _root_.CommHopfAlgCat.{v} k) where
  /-- A coordinate Hopf algebra for the group over the algebraic closure. -/
  obj : _root_.CommHopfAlgCat.{max u v} (AlgebraicClosure k)
  /-- The identification of this model with the original group after scalar extension. -/
  identify : obj ≅ CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G

/-- A model of the geometric fiber of a group of finite type is of finite type. -/
instance GeometricModel.finiteType {G : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k G]
    (M : GeometricModel G) :
    Algebra.FiniteType (AlgebraicClosure k) M.obj := by
  let : Algebra.FiniteType (AlgebraicClosure k)
      (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G) :=
    inferInstanceAs (Algebra.FiniteType (AlgebraicClosure k)
      (TensorProduct k (AlgebraicClosure k) G))
  let e := (_root_.CommHopfAlgCat.ofIso M.identify.symm).toAlgEquiv
  exact Algebra.FiniteType.of_surjective e.toAlgHom e.surjective

/-- Smoothness of the given group implies smoothness of any model of its geometric fiber. -/
instance GeometricModel.smooth {G : _root_.CommHopfAlgCat.{v} k} [Algebra.Smooth k G]
    (M : GeometricModel G) :
    Algebra.Smooth (AlgebraicClosure k) M.obj := by
  let : Algebra.Smooth (AlgebraicClosure k)
      (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G) :=
    Algebra.Smooth.baseChange k G (AlgebraicClosure k)
  exact Algebra.Smooth.of_equiv (_root_.CommHopfAlgCat.ofIso M.identify.symm).toAlgEquiv

end TauCeti.CommHopfAlgCat
