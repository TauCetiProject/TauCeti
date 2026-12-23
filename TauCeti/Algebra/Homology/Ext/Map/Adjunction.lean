/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import TauCeti.Algebra.Homology.Ext.Basic
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Exact adjunctions and Ext with fixed coefficients

For an adjunction `F ⊣ G` between exact functors of abelian categories, bijectivity of the
map on `Extⁿ(X, Y)` is equivalent to bijectivity of postcomposition with the unit
`Y → G(F(Y))`. In particular, if this unit is an isomorphism, then `F` induces a bijection on
`Extⁿ(X, Y)` for every `X` and every degree. Neither functor needs to be fully faithful on the
whole category.

This criterion applies, for example, to extension of scalars along a flat ring map
which leaves a particular coefficient module unchanged. Its proof uses Mathlib's
`CategoryTheory.Adjunction.extEquiv`, together with transport of Ext along the unit isomorphism.

The file also computes the adjunction bijection `CategoryTheory.Adjunction.extEquiv` on the image
of an `Ext` class under `F`: for `e : Ext X Y n`, the class `F e : Ext (F X) (F Y) n` corresponds
to `e` followed by the unit `Y ⟶ G (F Y)` (`CategoryTheory.Adjunction.extEquiv_mapExactFunctor`),
as in degree zero, where a morphism `F f` corresponds to `f ≫ η_Y`. For extension and restriction
of scalars along a flat ring map `R → S` and `e ∈ Ext_R(X, Y)`, this says that the class
`S ⊗ e ∈ Ext_S(S ⊗ X, S ⊗ Y)` corresponds to `e` composed with `y ↦ 1 ⊗ y`, an element of
`Ext_R(X, S ⊗ Y)`. This identity needs no invertibility of the unit.
-/

public section

open CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Adjunction

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteColimits G]

/-- Under an exact adjunction, bijectivity of the map on Ext is equivalent to bijectivity of
postcomposition with the adjunction unit on the coefficient object. -/
theorem mapExt_bijective_iff_postcomp_unit_app (adj : F ⊣ G) (X Y : C) (n : ℕ) :
    Function.Bijective (F.mapExtAddHom.{w, w'} X Y n) ↔
      Function.Bijective ((Ext.mk₀ (adj.unit.app Y)).postcomp X (add_zero n)) := by
  -- A right adjoint of an additive functor is additive and preserves finite limits.
  have := adj.right_adjoint_additive
  have : G.IsRightAdjoint := adj.isRightAdjoint
  have : PreservesFiniteLimits G := inferInstance
  have he : adj.extEquiv.symm ∘
      (Ext.mk₀ (adj.unit.app Y)).postcomp X (add_zero n) = F.mapExtAddHom X Y n := by
    funext a
    simp [Adjunction.extEquiv_symm_apply, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀]
  rw [← he]
  exact adj.extEquiv.symm.bijective.of_comp_iff' _

/-- For an adjunction `F ⊣ G` between exact functors, `F` preserves Ext bijectively with
coefficients in any object on which the unit is an isomorphism. The source object is
unrestricted. -/
theorem mapExt_bijective_of_isIso_unit_app (adj : F ⊣ G) (X Y : C) (n : ℕ)
    [IsIso (adj.unit.app Y)] : Function.Bijective (F.mapExtAddHom.{w, w'} X Y n) := by
  apply (adj.mapExt_bijective_iff_postcomp_unit_app X Y n).mpr
  let e := TauCeti.extAddEquivOfIso (Iso.refl X) (asIso (adj.unit.app Y)) n
  have he : ⇑e = ⇑((Ext.mk₀ (adj.unit.app Y)).postcomp X (add_zero n)) := by
    funext α
    simp [e]
  exact he ▸ e.bijective

/-- The adjunction bijection `Ext (F X) (F Y) n ≃ Ext X (G (F Y)) n` sends the image `F e` of a
class `e : Ext X Y n` to `e` followed by the unit `Y ⟶ G (F Y)`. -/
@[simp]
theorem extEquiv_mapExactFunctor [G.Additive] [PreservesFiniteLimits G] (adj : F ⊣ G) {X Y : C}
    {n : ℕ} (e : Ext X Y n) :
    adj.extEquiv (e.mapExactFunctor F) = e.comp (Ext.mk₀ (adj.unit.app Y)) (add_zero n) := by
  rw [extEquiv_apply, ← Ext.comp_mapExactFunctor]
  have h := e.mapExactFunctor_comp_mk₀_natTransApp adj.unit
  rw [Ext.id_mapExactFunctor] at h
  exact h.symm

end CategoryTheory.Adjunction
