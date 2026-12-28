/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Principal
public import TauCeti.RingTheory.SimpleModule.Socle
public import TauCeti.SetTheory.Cardinal.AlephOne

import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.CategoryTheory.Preadditive.ModCat.Bass

/-!
# The descending chain condition and right modules

When principal right ideals satisfy the descending chain condition, each nonzero right module
contains a simple subobject. One may choose a minimal principal right ideal among those whose
generators send a fixed element to a nonzero element. The image of that generator then spans
a simple submodule. A right module over a ring has a nonzero socle exactly when the
corresponding module over the one-object category has a simple subobject
(`TauCeti.socle_ne_bot_iff_exists_simple_subobject`, and
`TauCeti.socle_inverse_obj_ne_bot_iff_exists_simple_subobject` from the side of the category), so
specializing to a one-object category gives the nonzero socle result of Bass, *Finitistic
dimension and a homological generalization of semi-primary rings*, Theorem P, (6) implying (7).

Projectivity of countably (`ℵ₁`-)presentable flat left modules implies the descending chain
condition by applying it to Bass modules, which are sequential colimits of representables with a
countable presentation. This is the argument of Bass's Theorem P, (5) implying (6), which only
uses the countably presented modules of Lemma 1.1 there, and of the flat-projective implication of
Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
Theorem 5.4 (1) to (5) with arrows reversed.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti
namespace ModCat

open RightMorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C]

attribute [local instance] TauCeti.fact_isRegular_aleph_one in
/-- If all `ℵ₁`-presentable flat left modules are projective, the principal right ideals at every
object satisfy the descending chain condition. In particular this holds when all flat left
modules are projective. -/
theorem wellFoundedLT_principalAt_of_flat_projective
    (h : ∀ M : ModCat.{v} C, M.Flat → IsCardinalPresentable M (Cardinal.aleph.{v} 1) →
      Projective M) (X : C) :
    WellFoundedLT {I : RightMorphismIdeal C // I.IsPrincipalAt X} :=
  (wellFoundedLT_principalAt_iff.2 fun c f ↦
    have := h (bassModule c f) inferInstance inferInstance
    isFactorizable_of_projective_bassModule c f) X

-- A minimal principal ideal whose generator acts nontrivially on x gives an atom.
private theorem exists_isAtom_of_ne_zero (N : ModCat.{w} Cᵒᵖ) {X : C}
    [WellFoundedLT {I : RightMorphismIdeal C // I.IsPrincipalAt X}]
    {x : N.obj.obj (op (op X))} (hx : x ≠ 0) :
    ∃ S : Submodule N, IsAtom S := by
  let P : Set {I : RightMorphismIdeal C // I.IsPrincipalAt X} :=
    {I | ∃ (Y : C) (f : X ⟶ Y), principal f = I.val ∧ N.obj.map f.op.op x ≠ 0}
  have hP : P.Nonempty :=
    ⟨⟨principal (𝟙 X), principal_isPrincipalAt _⟩, X, 𝟙 X, rfl, by simpa⟩
  obtain ⟨I, hI⟩ := WellFoundedLT.exists_minimal inferInstance P hP
  obtain ⟨Y, f, hf, hfx⟩ := hI.prop
  let y := N.obj.map f.op.op x
  refine ⟨Submodule.spanSingleton y, isAtom_iff_le_of_ge.2 ⟨
    fun h ↦ hfx (Submodule.spanSingleton_eq_bot.1 h), fun T hT hle ↦ ?_⟩⟩
  obtain ⟨⟨⟨Z⟩⟩, z, hz⟩ := T.exists_ne_zero_of_ne_bot hT
  have hz' := Submodule.le_def.1 hle _ z.property
  obtain ⟨g, hg⟩ := Submodule.mem_spanSingleton.1 hz'
  let t : Y ⟶ Z := g.unop.unop
  have hmap : N.obj.map (f ≫ t).op.op x = z.val := by
    simpa only [op_comp, Functor.map_comp_apply, t, Quiver.Hom.op_unop,
      y] using hg
  let J : {I : RightMorphismIdeal C // I.IsPrincipalAt X} :=
    ⟨principal (f ≫ t), principal_isPrincipalAt _⟩
  have hJI : J ≤ I := by
    exact principal_le_iff.2 (hf ▸ (mem_principal_hom f (f ≫ t)).2 ⟨t, rfl⟩)
  have hIJ : I ≤ J := hI.le_of_le ⟨Z, f ≫ t, rfl, hmap ▸ hz⟩ hJI
  have hle' : principal f ≤ principal (f ≫ t) := hf ▸ hIJ
  obtain ⟨r, hr⟩ := (mem_principal_hom _ _).1 (principal_le_iff.1 hle')
  apply Submodule.spanSingleton_le_iff.2
  have hy : N.obj.map r.op.op z.val = y := by
    rw [← hmap]
    simpa only [op_comp, Functor.map_comp_apply, y] using
      congrArg (fun k : X ⟶ Y ↦ N.obj.map k.op.op x) hr
  exact hy ▸ T.map_mem r.op.op z.property

/-- If the principal right ideals at each object satisfy DCC, every nonzero right module has
a simple subobject. The module values can lie in any universe. -/
theorem exists_simple_subobject_of_wellFoundedLT_principalAt
    (h : ∀ X : C, WellFoundedLT {I : RightMorphismIdeal C // I.IsPrincipalAt X})
    (N : ModCat.{w} Cᵒᵖ) (hN : ¬ IsZero N) :
    ∃ S : Subobject N, Simple (S : ModCat.{w} Cᵒᵖ) := by
  obtain ⟨⟨⟨X⟩⟩, x, hx⟩ := N.exists_ne_zero_of_not_isZero hN
  have := h X
  obtain ⟨S, hS⟩ := exists_isAtom_of_ne_zero N hx
  let e := Submodule.orderIsoSubobject N
  exact ⟨e S, (subobject_simple_iff_isAtom _).2 ((e.isAtom_iff S).2 hS)⟩

end ModCat

/-- **Socles of right modules over the one-object category.** A right module over a ring has a
nonzero socle exactly when the corresponding module over `(SingleObj Aᵐᵒᵖ)ᵒᵖ` has a simple
subobject: both say that the module has a simple submodule. -/
theorem socle_ne_bot_iff_exists_simple_subobject {A : Type u} [Ring A] (M : Type w)
    [AddCommGroup M] [Module Aᵐᵒᵖ M] :
    socle Aᵐᵒᵖ M ≠ ⊥ ↔ ∃ S : Subobject ((moduleCatMulOppositeEquivModCatOp.{w} A).functor.obj
      (ModuleCat.of Aᵐᵒᵖ M)), Simple (S : ModCat.{w} (SingleObj Aᵐᵒᵖ)ᵒᵖ) := by
  -- Submodules of `M` are the subobjects of the corresponding module, atoms matching atoms.
  let φ := (moduleCatMulOppositeEquivModCatOp.{w} A).submoduleOrderIsoSubobject
    (ModuleCat.of Aᵐᵒᵖ M)
  simp_rw [socle_ne_bot_iff_exists_isAtom, subobject_simple_iff_isAtom, φ.surjective.exists,
    φ.isAtom_iff]

/-- **Socles of right modules over the one-object category**, from the side of the category. A
module over `(SingleObj Aᵐᵒᵖ)ᵒᵖ` has a simple subobject exactly when the corresponding right module
over the ring has a nonzero socle. -/
theorem socle_inverse_obj_ne_bot_iff_exists_simple_subobject {A : Type u} [Ring A]
    (F : ModCat.{w} (SingleObj Aᵐᵒᵖ)ᵒᵖ) :
    socle Aᵐᵒᵖ ((moduleCatMulOppositeEquivModCatOp.{w} A).inverse.obj F) ≠ ⊥ ↔
      ∃ S : Subobject F, Simple (S : ModCat.{w} (SingleObj Aᵐᵒᵖ)ᵒᵖ) := by
  -- Subobjects of `F` are the submodules of the corresponding right module, atoms matching atoms.
  let φ := ((moduleCatMulOppositeEquivModCatOp.{w} A).subobjectOrderIsoSubmodule F).symm
  simp_rw [socle_ne_bot_iff_exists_isAtom, subobject_simple_iff_isAtom, φ.surjective.exists,
    φ.isAtom_iff]

/-- DCC on principal right ideals forces the socle of every nonzero right module
over the ring to be nonzero. -/
theorem socle_ne_bot_of_wellFoundedLT_principal {A : Type u} [Ring A]
    [WellFoundedLT {I : Submodule Aᵐᵒᵖ A // I.IsPrincipal}]
    (M : Type w) [AddCommGroup M] [Module Aᵐᵒᵖ M] [Nontrivial M] :
    socle Aᵐᵒᵖ M ≠ ⊥ := by
  have hN := ((moduleCatMulOppositeEquivModCatOp.{w} A).submoduleOrderIsoSubobject
    (ModuleCat.of Aᵐᵒᵖ M)).symm.nontrivial_iff_not_isZero.1 inferInstance
  exact (socle_ne_bot_iff_exists_simple_subobject M).2 <|
    ModCat.exists_simple_subobject_of_wellFoundedLT_principalAt (C := SingleObj Aᵐᵒᵖ)
      (fun ⟨⟩ ↦ (RightMorphismIdeal.wellFoundedLT_principal_singleObj_iff A).1 inferInstance) _ hN

end TauCeti
