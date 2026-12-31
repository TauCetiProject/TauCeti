/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Algebra.Homology.Embedding.StupidTrunc

import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Brutal truncations of complexes of finite free modules

A term of a brutal truncation of a complex is either isomorphic to the corresponding term of the
complex or zero (`HomologicalComplex.prop_stupidTrunc_X`). So a term of a brutal truncation of a
complex of modules is finite free where the complex is
(`HomologicalComplex.free_finite_stupidTrunc_X`); in particular the brutal truncations of a
complex of finite free modules are again complexes of finite free modules.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

universe v

variable {R : Type*} [Ring R] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-- A term of a brutal truncation of a complex of modules is finite free as soon as the
corresponding term of the complex is. -/
lemma free_finite_stupidTrunc_X (K : HomologicalComplex (ModuleCat.{v} R) c')
    (e : c.Embedding c') [e.IsRelIff] {i : ι'}
    (hK : Module.Free R (K.X i) ∧ Module.Finite R (K.X i)) :
    Module.Free R ((K.stupidTrunc e).X i) ∧ Module.Finite R ((K.stupidTrunc e).X i) :=
  K.prop_stupidTrunc_X e (fun X : ModuleCat.{v} R ↦ Module.Free R X ∧ Module.Finite R X)
    (fun e h ↦ have := h.1; have := h.2
      ⟨Module.Free.of_equiv e.toLinearEquiv, Module.Finite.equiv e.toLinearEquiv⟩)
    (fun _ hX ↦ have := ModuleCat.subsingleton_of_isZero hX; ⟨inferInstance, inferInstance⟩)
    hK

end HomologicalComplex
