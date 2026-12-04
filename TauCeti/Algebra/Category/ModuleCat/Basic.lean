/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
public import TauCeti.Algebra.Regular.SMul

/-!
# Module morphisms as semimodule morphisms

The standard equivalence retains the underlying linear map in the forward direction.

A submodule whose only element is zero is a zero object of `ModuleCat R`
(`ModuleCat.isZero_of_forall_mem_eq_zero`).

An endomorphism that an isomorphism intertwines with an endomorphism acting by a scalar acts by
the same scalar (`ModuleCat.apply_eq_smul_of_iso`).

Whiskering `ModuleCat.smulNatTrans S` with a functor `Φ : C ⥤ ModuleCat S` defines the natural
`S`-action `CategoryTheory.Functor.moduleScalarAction Φ` on the underlying abelian-group functor
`Φ ⋙ forget₂ (ModuleCat S) AddCommGrpCat`.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

universe u v

/-- The forward module-to-semimodule functor retains the underlying linear map. -/
@[simp]
theorem equivalenceSemimoduleCat_map_hom {R : Type u} [Ring R] {M N : ModuleCat.{v} R}
    (f : M ⟶ N) : (equivalenceSemimoduleCat.functor.map f).hom = f.hom := (rfl)

/-- A submodule whose only element is zero is a zero object of `ModuleCat R`. -/
theorem isZero_of_forall_mem_eq_zero {R : Type u} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M] {p : Submodule R M} (h : ∀ x ∈ p, x = 0) : IsZero (ModuleCat.of R p) :=
  have : Subsingleton p := Submodule.subsingleton_iff_eq_bot.2 ((Submodule.eq_bot_iff p).2 h)
  isZero_of_subsingleton _

/-- If an isomorphism `e : M ≅ N` intertwines an endomorphism `f` of `M` with an endomorphism `g`
of `N` that acts as multiplication by `r`, then `f` also acts as multiplication by `r`. -/
theorem apply_eq_smul_of_iso {R : Type u} [Ring R] {M N : ModuleCat.{v} R} (e : M ≅ N)
    {f : M ⟶ M} {g : N ⟶ N} {r : R} (hnat : f ≫ e.hom = e.hom ≫ g)
    (hg : ∀ y : N, g y = r • y) (z : M) : f z = r • z :=
  calc
    f z = e.inv ((f ≫ e.hom) z) := (e.hom_inv_id_apply (f z)).symm
    _ = e.inv (g (e.hom z)) := by rw [hnat, comp_apply]
    _ = r • z := by rw [hg, map_smul, e.hom_inv_id_apply]

end ModuleCat

namespace CategoryTheory.Functor

universe w v u

/-- The natural `S`-action on the underlying abelian-group functor of `Φ : C ⥤ ModuleCat S`,
obtained by whiskering `ModuleCat.smulNatTrans S` with `Φ`. -/
def moduleScalarAction {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) :
    S →+* End (Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}) where
  toFun s := End.of (Φ.whiskerLeft (ModuleCat.smulNatTrans S s).asHom)
  map_one' := End.ext <| by simp
  map_mul' _ _ := End.ext <| by simp
  map_zero' := End.ext <| by ext c; simp
  map_add' _ _ := End.ext <| by ext c; simp

/-- Evaluation of `moduleScalarAction` on an object is `ModuleCat.smul`. -/
@[simp]
theorem moduleScalarAction_app {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) (s : S) (c : C) :
    (moduleScalarAction Φ s).asHom.app c = ((Φ.obj c).smul s).asHom := by rfl

/-- Evaluation of `moduleScalarAction` on an element is the scalar multiplication. -/
theorem moduleScalarAction_app_apply {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) (s : S) (c : C) (x : Φ.obj c) :
    ((moduleScalarAction Φ s).asHom.app c) x = s • x := by
  rw [moduleScalarAction_app]
  rfl

universe u' v'

/-- The functor of abelian groups underlying a functor `Φ : C ⥤ ModuleCat S` of module-valued
coefficients. -/
abbrev moduleCoeff {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    (Φ : C ⥤ ModuleCat.{w} S) : C ⥤ AddCommGrpCat.{w} :=
  Φ ⋙ forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}

/-- The map of abelian-group-valued coefficient functors induced by a map `β : φ ⋙ Φ ⟶ Φ'`
of module-valued coefficient functors. -/
abbrev moduleCoeffMap {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') :
    φ ⋙ moduleCoeff Φ ⟶ moduleCoeff Φ' :=
  Functor.whiskerRight β (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w})

/-- The components of the coefficient map induced by `β` are the underlying additive maps
of the components of `β`. -/
@[simp]
lemma moduleCoeffMap_app {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (A : C') :
    (moduleCoeffMap β).app A =
      (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w}).map (β.app A) :=
  rfl

/-- The coefficient map induced by `β`, applied to an element, is the component of `β`
applied to that element. -/
@[simp]
lemma moduleCoeffMap_app_apply {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {Φ' : C' ⥤ ModuleCat.{w} S}
    {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') (A : C') (x : (φ ⋙ moduleCoeff Φ).obj A) :
    (moduleCoeffMap β).app A x = (β.app A).hom x :=
  rfl

/-- The coefficient map induced by `β` commutes with the scalar endomorphisms: `β` is a map
of module-valued functors, so each of its components is `S`-linear. -/
lemma moduleCoeffMap_comp_smulHom {C : Type u} [Category.{v} C] {C' : Type u'}
    [Category.{v'} C'] {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S}
    {Φ' : C' ⥤ ModuleCat.{w} S} {φ : C' ⥤ C} (β : φ ⋙ Φ ⟶ Φ') {a : S} :
    φ.whiskerLeft (moduleScalarAction Φ a).asHom ≫ moduleCoeffMap β =
      moduleCoeffMap β ≫ (moduleScalarAction Φ' a).asHom := by
  ext A x
  -- `change` unfolds the applications of the whiskered maps and of the forgetful functor
  -- to the pointwise maps; no rewrite lemma reaches through the `End` wrapper here.
  change (β.app A).hom (((moduleScalarAction Φ a).asHom.app (φ.obj A)) x) =
    ((moduleScalarAction Φ' a).asHom.app A) ((β.app A).hom x)
  rw [moduleScalarAction_app_apply, moduleScalarAction_app_apply]
  exact _root_.map_smul _ _ _

/-- The sequence `0 → Φ → Φ → G → 0` whose first map is multiplication by `a` on the
coefficients `Φ` and whose second map is `q` is short exact. -/
def ModShortExact {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    {Φ : C ⥤ ModuleCat.{w} S} (a : S) {G : C ⥤ AddCommGrpCat.{w}} (q : moduleCoeff Φ ⟶ G) :
    Prop :=
  ∃ zero_comp : (moduleScalarAction Φ a).asHom ≫ q = 0,
    (ShortComplex.mk (moduleScalarAction Φ a).asHom q zero_comp).ShortExact

/-- The defining property of the mod-`a` short exact sequence, stated as an `Iff` so that
it can be used from other modules. -/
theorem modShortExact_iff {C : Type u} [Category.{v} C] {S : Type*} [Ring S]
    {Φ : C ⥤ ModuleCat.{w} S} {G : C ⥤ AddCommGrpCat.{w}} (a : S) (q : moduleCoeff Φ ⟶ G) :
    ModShortExact a q ↔ ∃ zero_comp : (moduleScalarAction Φ a).asHom ≫ q = 0,
      (ShortComplex.mk (moduleScalarAction Φ a).asHom q zero_comp).ShortExact :=
  Iff.rfl

/-- If every `Φ A` is `b`-torsion-free and `q` is a reduction modulo `b` at every `A`, then
`0 → Φ → Φ → G → 0` is short exact, the first map being multiplication by `b`. -/
theorem modShortExact_of_isSMulRegular_of_isReductionMod {C : Type u} [Category.{v} C]
    {S : Type*} [Ring S] {Φ : C ⥤ ModuleCat.{w} S} {G : C ⥤ AddCommGrpCat.{w}}
    {q : moduleCoeff Φ ⟶ G} {b : S}
    (h_regular : ∀ A : C, IsSMulRegular (Φ.obj A) b)
    (h_reduction : ∀ A : C, TauCeti.IsSMulReductionMod b (fun x : Φ.obj A ↦ (q.app A) x)) :
    ModShortExact b q := by
  have h_act (A : C) (x : Φ.obj A) :
      ((moduleScalarAction Φ b).asHom.app A) x = b • x :=
    moduleScalarAction_app_apply Φ b A x
  have h_red (A : C) : Function.Surjective (fun x : Φ.obj A ↦ (q.app A) x) ∧
      Function.Exact (b • ·) (fun x : Φ.obj A ↦ (q.app A) x) :=
    (TauCeti.isSMulReductionMod_iff b _).mp (h_reduction A)
  have h_zero : (moduleScalarAction Φ b).asHom ≫ q = 0 := by
    ext A x
    -- `change` unfolds the application of the composite morphism to its pointwise form;
    -- the composite's hom is not a rewrite normal form here.
    change (q.app A) (((moduleScalarAction Φ b).asHom.app A) x) = 0
    rw [h_act]
    exact ((h_red A).2 _).2 ⟨x, rfl⟩
  refine ⟨h_zero, ShortComplex.shortExact_of_forall_function_exact ?_ ?_ ?_⟩
  · intro A x y hxy
    exact h_regular A (by rwa [h_act A x, h_act A y] at hxy)
  · intro A x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := ((h_red A).2 x).1 hx
      exact ⟨y, by rw [h_act]; exact hy⟩
    · rintro ⟨y, hy⟩
      rw [← hy, h_act]
      exact ((h_red A).2 _).2 ⟨y, rfl⟩
  · intro A
    exact (h_red A).1


end CategoryTheory.Functor
