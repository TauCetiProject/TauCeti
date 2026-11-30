/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Principal
public import TauCeti.RingTheory.SimpleModule.Socle

import Mathlib.Algebra.Category.ModuleCat.Subobject
import TauCeti.CategoryTheory.Preadditive.ModCat.Bass
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.SingleObj

/-!
# The descending chain condition and right modules

When principal right ideals satisfy the descending chain condition, each nonzero right module
contains a simple subobject. One may choose a minimal principal right ideal among those whose
generators send a fixed element to a nonzero element. The image of that generator then spans
a simple submodule. Specializing to a one-object category gives the nonzero socle result
of Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
Theorem P, (6) implying (7).

Projectivity of flat left modules implies the descending chain condition by applying it to
Bass modules, which are sequential colimits of representables. This is the argument of
Bass's Theorem P, (5) implying (6),
and the flat-projective implication of Simson, *On pure global dimension of locally finitely
presented Grothendieck categories*, Theorem 5.4 (1) to (5) with arrows reversed.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti
namespace ModCat

open RightMorphismIdeal

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- If all flat left modules are projective, the principal right ideals at every object satisfy
the descending chain condition. -/
theorem wellFoundedLT_principalAt_of_flat_projective
    (h : ∀ M : ModCat.{v} C, M.Flat → Projective M) (X : C) :
    WellFoundedLT {I : RightMorphismIdeal C // I.IsPrincipalAt X} :=
  (wellFoundedLT_principalAt_iff.2 fun c f ↦ by
    have hflat (i : ℕ) : ((bassDiagram c f).obj i).Flat := flat_yoneda_obj (c i)
    have := h (bassModule c f) (Flat.of_isColimit (colimit.isColimit (bassDiagram c f)))
    exact isFactorizable_of_projective_bassModule c f) X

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
  have hz : ∃ (Z : (Cᵒᵖ)ᵒᵖ) (z : T.carrier Z), z.val ≠ 0 := by
    by_contra! h
    apply hT
    rw [← Submodule.iSup_spanSingleton T]
    exact iSup_eq_bot.2 fun ⟨Z, z⟩ ↦ Submodule.spanSingleton_eq_bot.2 (h Z z)
  obtain ⟨⟨⟨Z⟩⟩, z, hz⟩ := hz
  have hz' := Submodule.le_def.1 hle _ z.property
  obtain ⟨g, hg⟩ := Submodule.mem_spanSingleton.1 hz'
  let t : Y ⟶ Z := g.unop.unop
  have hmap : N.obj.map (f ≫ t).op.op x = z.val := by
    simpa only [op_comp, N.obj.map_comp, ConcreteCategory.comp_apply, t, Quiver.Hom.op_unop,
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
    simpa only [op_comp, N.obj.map_comp, ConcreteCategory.comp_apply, y] using
      congrArg (fun k : X ⟶ Y ↦ N.obj.map k.op.op x) hr
  exact hy ▸ T.map_mem r.op.op z.property

/-- If the principal right ideals at each object satisfy DCC, every nonzero right module has
a simple subobject. The module values can lie in any universe. -/
theorem exists_simple_subobject_of_wellFoundedLT_principalAt
    (h : ∀ X : C, WellFoundedLT {I : RightMorphismIdeal C // I.IsPrincipalAt X})
    (N : ModCat.{w} Cᵒᵖ) (hN : ¬ IsZero N) :
    ∃ S : Subobject N, Simple (S : ModCat.{w} Cᵒᵖ) := by
  have hpoint : ∃ (X : (Cᵒᵖ)ᵒᵖ) (x : N.obj.obj X), x ≠ 0 := by
    by_contra! hzero
    apply hN
    rw [IsZero.iff_id_eq_zero]
    ext X x
    simp [hzero X x]
  obtain ⟨⟨⟨X⟩⟩, x, hx⟩ := hpoint
  have := h X
  obtain ⟨S, hS⟩ := exists_isAtom_of_ne_zero N hx
  let e := Submodule.orderIsoSubobject N
  exact ⟨e S, (subobject_simple_iff_isAtom _).2 ((e.isAtom_iff S).2 hS)⟩

end ModCat

/-- DCC on principal right ideals forces the socle of every nonzero right module
over the ring to be nonzero. -/
theorem socle_ne_bot_of_wellFoundedLT_principal {A : Type u} [Ring A]
    [WellFoundedLT {I : Submodule Aᵐᵒᵖ A // I.IsPrincipal}]
    (M : Type w) [AddCommGroup M] [Module Aᵐᵒᵖ M] [Nontrivial M] :
    socle Aᵐᵒᵖ M ≠ ⊥ := by
  let E := moduleCatMulOppositeEquivModCatOp.{w} A
  let N := ModuleCat.of Aᵐᵒᵖ M
  have hN : ¬ IsZero (E.functor.obj N) := by
    intro hz
    have hz' := (E.inverse.map_isZero hz).of_iso (E.unitIso.app N)
    exact not_subsingleton M (ModuleCat.isZero_iff_subsingleton.1 hz')
  obtain ⟨S, hS⟩ := ModCat.exists_simple_subobject_of_wellFoundedLT_principalAt
    (C := SingleObj Aᵐᵒᵖ) (fun ⟨⟩ ↦ (RightMorphismIdeal.wellFoundedLT_principal_singleObj_iff A).1
      inferInstance) _ hN
  have := simple_obj E.inverse (S : ModCat.{w} (SingleObj Aᵐᵒᵖ)ᵒᵖ)
  let g := E.inverse.map S.arrow ≫ (E.unitIso.app N).inv
  have : Mono g := mono_comp _ _
  let P : Subobject N := Subobject.mk g
  have hP : IsAtom P := (subobject_simple_iff_isAtom P).1
    (Simple.of_iso (Subobject.underlyingIso g))
  let e := ModuleCat.subobjectModule N
  have hQ := (e.isAtom_iff P).2 hP
  exact ne_bot_of_le_ne_bot hQ.ne_bot (le_socle (isSimpleModule_iff_isAtom.2 hQ))

end TauCeti
