/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic

/-!
# Presentations of a geometric fiber

A reductive group may come with a convenient coordinate algebra for its geometric
fiber. Smoothness transfers from the original group along the chosen identification.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.ReductiveCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/-- A coordinate Hopf algebra for the geometric fiber, identified with
the scalar extension of the given group. -/
structure GeometricModel (G : ReductiveCommHopfAlgCat.{u} k) where
  /-- A coordinate Hopf algebra for the group over the algebraic closure. -/
  obj : _root_.CommHopfAlgCat.{u} (AlgebraicClosure k)
  /-- The identification of this model with the original group after scalar extension. -/
  identify : obj ≅ CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj

/-- The geometric fiber is smooth in every presentation. -/
instance GeometricModel.smooth {G : ReductiveCommHopfAlgCat.{u} k} (M : GeometricModel G) :
    Algebra.Smooth (AlgebraicClosure k) M.obj := by
  let : Algebra.Smooth k G.obj.obj := G.property.smooth
  let : Algebra.Smooth (AlgebraicClosure k)
      (CommHopfAlgCat.baseChange (K := AlgebraicClosure k) G.obj.obj) :=
    Algebra.Smooth.baseChange k G.obj.obj (AlgebraicClosure k)
  exact Algebra.Smooth.of_equiv (_root_.CommHopfAlgCat.ofIso M.identify.symm).toAlgEquiv

end TauCeti.ReductiveCommHopfAlgCat
