/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.Ext.CovariantSequence

/-!
# Exact functors on long exact sequences of `Ext`

An exact functor `F : C ⥤ D` between abelian categories induces morphisms of
`TauCeti.LongExactSeq` from the contravariant and covariant long exact `Ext` sequences of a short
exact sequence `hS` in `C` to those of `hS.map_of_exact F` in `D`.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u v u' v' w w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor `F : C ⥤ D` induces a morphism from the contravariant long exact `Ext`
sequence of a short exact sequence `hS` in `C` to that of `hS.map_of_exact F` in `D`. -/
theorem isHom_mapExtAddHom_extContravariantLongExactSeq {S : ShortComplex C}
    (hS : S.ShortExact) (Y : C) :
    (hS.extContravariantLongExactSeq Y).IsHom
      ((hS.map_of_exact F).extContravariantLongExactSeq (F.obj Y))
      (F.mapExtAddHom.{w, w'} S.X₃ Y)
      (F.mapExtAddHom.{w, w'} S.X₂ Y)
      (F.mapExtAddHom.{w, w'} S.X₁ Y) :=
  ⟨fun n (x : Ext.{w} S.X₃ Y n) ↦ by
    change F.mapExtAddHom S.X₂ Y n ((Ext.mk₀ S.g).comp x (zero_add n)) =
      (Ext.mk₀ (F.map S.g)).comp (F.mapExtAddHom S.X₃ Y n x) (zero_add n)
    rw [mapExtAddHom_apply, mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀],
   fun n (x : Ext.{w} S.X₂ Y n) ↦ by
    change F.mapExtAddHom S.X₁ Y n ((Ext.mk₀ S.f).comp x (zero_add n)) =
      (Ext.mk₀ (F.map S.f)).comp (F.mapExtAddHom S.X₂ Y n x) (zero_add n)
    rw [mapExtAddHom_apply, mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀],
   fun n (x : Ext.{w} S.X₁ Y n) ↦ by
    change F.mapExtAddHom S.X₃ Y (n + 1) (hS.extClass.comp x (add_comm 1 n)) =
      (hS.map_of_exact F).extClass.comp (F.mapExtAddHom S.X₁ Y n x) (add_comm 1 n)
    rw [mapExtAddHom_apply, mapExtAddHom_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass]⟩

/-- An exact functor `F : C ⥤ D` induces a morphism from the covariant long exact `Ext`
sequence of a short exact sequence `hS` in `C` to that of `hS.map_of_exact F` in `D`. -/
theorem isHom_mapExtAddHom_extCovariantLongExactSeq (X : C) {S : ShortComplex C}
    (hS : S.ShortExact) :
    (hS.extCovariantLongExactSeq X).IsHom
      ((hS.map_of_exact F).extCovariantLongExactSeq (F.obj X))
      (F.mapExtAddHom.{w, w'} X S.X₁)
      (F.mapExtAddHom.{w, w'} X S.X₂)
      (F.mapExtAddHom.{w, w'} X S.X₃) :=
  ⟨fun n (x : Ext.{w} X S.X₁ n) ↦ by
    change F.mapExtAddHom X S.X₂ n (x.comp (Ext.mk₀ S.f) (add_zero n)) =
      (F.mapExtAddHom X S.X₁ n x).comp (Ext.mk₀ (F.map S.f)) (add_zero n)
    rw [mapExtAddHom_apply, mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀],
   fun n (x : Ext.{w} X S.X₂ n) ↦ by
    change F.mapExtAddHom X S.X₃ n (x.comp (Ext.mk₀ S.g) (add_zero n)) =
      (F.mapExtAddHom X S.X₂ n x).comp (Ext.mk₀ (F.map S.g)) (add_zero n)
    rw [mapExtAddHom_apply, mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀],
   fun n (x : Ext.{w} X S.X₃ n) ↦ by
    change F.mapExtAddHom X S.X₁ (n + 1) (x.comp hS.extClass rfl) =
      (F.mapExtAddHom X S.X₃ n x).comp (hS.map_of_exact F).extClass rfl
    rw [mapExtAddHom_apply, mapExtAddHom_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass]⟩

end CategoryTheory.Functor
