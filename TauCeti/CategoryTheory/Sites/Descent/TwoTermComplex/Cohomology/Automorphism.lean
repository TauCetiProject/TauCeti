/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Banding.AutomorphismGroup
public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Cohomology.Basic
public import TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Picard

/-!
# Automorphisms in the stack `h¹/h⁰` of a two-term complex

Let `K` be a presheaf of two-term complexes `d : E⁰ ⟶ E¹` of abelian groups whose quotient groupoids
form a prestack, and let `h¹/h⁰(K) = [E¹/E⁰]` be its stack. A section `k` of `H⁰ = ker d` over `U`
translates every object `A` over `U`: it gives the automorphism of `A` whose labels are the
transition sections of `A` plus `k` (`TauCeti.Stack.quotientGroupoidStack.translate`). This file
proves that every endomorphism of `A` is a translation by exactly one section of `H⁰`, and that
translations are compatible with composition, with all morphisms, with pullback and with morphisms
of complexes. In other words the stack is banded by the sheaf `H⁰`
(`TauCeti.Stack.quotientGroupoidStack.banding`), and a morphism of complexes is compatible with the
map it induces on `H⁰`.

For the unit of the Picard stack this identifies the sheaf of automorphisms of the unit with `H⁰`,
naturally in `K` (`TauCeti.Stack.quotientGroupoidStack.tensorUnitAutomorphismIso`,
`TauCeti.Stack.quotientGroupoidStack.tensorUnitAutomorphismIso_naturality`).

The banding is constructed on the stack, not descended from `quotientGroupoid K`, because the fibres
of `quotientGroupoid K` may live in smaller universes than those of the stack.

## References

* P. Deligne, *La formule de dualité globale*, SGA 4, Exposé XVIII, §1.4.
* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §2.
-/

public section

noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor MonoidalCategory TauCeti.TwoTermComplex
open AddCommGrpCat (kerFunctor coe_kerFunctor_map_apply)

namespace TauCeti.Stack.quotientGroupoidStack

open Stackification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {K K' : Cᵒᵖ ⥤ Arrow AddCommGrpCat.{w}} {U V : C} [HasPullbacks C]
  [(quotientGroupoid K).IsPrestack J] [(quotientGroupoid K').IsPrestack J]

section Translate

variable (A B : Obj.{v} J (quotientGroupoid K) U) (k k' : (K.obj (op U)).hom.hom.ker)

/-- **Translation by a section of `H⁰`.** The endomorphism of an object `A` of `h¹/h⁰(K)` over `U`
given by a section `k` of `ker d` over `U`: its labels are the transition sections of `A` plus the
restrictions of `k`. -/
def translate : A ⟶ A :=
  homOfLabel (fun _ i _ a b h ↦ transition A a b h + (K.map (a ≫ A.f i).op).left.hom k.val)
    (fun T i j a b h ↦ by
      rw [map_add, ← map_right_apply_hom, show (K.obj (op U)).hom.hom k.val = 0 from k.property,
        map_zero, add_zero]
      exact d_transition_add A a b h)
    (fun T i j a b h T' g ↦ by
      rw [map_add, map_transition, map_left_map_left, ← op_comp, Category.assoc])
    (fun T i i' j j' a a' b b' h h' ha hb ↦ by
      rw [← ha, ← add_assoc, transition_add_transition, add_right_comm, transition_add_transition])

/-- The labels of a translation are the transition sections plus the restrictions of `k`. -/
@[simp]
lemma localLabel_translate ⦃T : C⦄ ⦃i j : A.ι⦄ (a : T ⟶ A.X i) (b : T ⟶ A.X j)
    (h : a ≫ A.f i = b ≫ A.f j) :
    localLabel (translate A k) a b h =
      transition A a b h + (K.map (a ≫ A.f i).op).left.hom k.val :=
  localLabel_homOfLabel _ _ _ _ a b h

/-- Translation by zero is the identity. -/
@[simp]
lemma translate_zero : translate A 0 = 𝟙 A :=
  hom_ext fun T i j a b h ↦ by
    rw [localLabel_translate, localLabel_id]
    exact (congrArg _ (map_zero _)).trans (add_zero _)

/-- Translation by a sum is the composite of the translations. -/
lemma translate_add : translate A (k + k') = translate A k ≫ translate A k' :=
  eq_comp_of_localLabel fun T i j l a b d h h' ↦ by
    simp only [localLabel_translate, ← h, ← transition_add_transition A a b d h h']
    exact (congrArg _ (map_add _ _ _)).trans (add_add_add_comm _ _ _ _)

variable {A B} in
/-- Translations commute with every morphism of `h¹/h⁰(K)`. -/
@[reassoc]
lemma translate_comp (φ : A ⟶ B) : translate A k ≫ φ = φ ≫ translate B k :=
  hom_ext fun T i j a b h ↦ by
    rw [localLabel_comp (translate A k) φ a a b rfl h,
      localLabel_comp φ (translate B k) a b b h rfl, localLabel_translate,
      localLabel_translate, transition_self, transition_self, zero_add, zero_add, h, add_comm]

variable {A} in
/-- **Every endomorphism is a translation.** Every endomorphism of an object `A` of `h¹/h⁰(K)` over
`U` is translation by some section `k` of `ker d` over `U`. -/
lemma exists_translate_eq (φ : A ⟶ A) : ∃ k, translate A k = φ := by
  -- The labels `φ(a, a)` at a local section `a` of `A` depend only on the base of `a`, so they glue
  -- to a section of `ker d`.
  have diag ⦃T : C⦄ ⦃i i' : A.ι⦄ (a : T ⟶ A.X i) (a' : T ⟶ A.X i') (h : a ≫ A.f i = a' ≫ A.f i') :
      localLabel φ a a rfl = localLabel φ a' a' rfl := by
    have := (transition_add_localLabel φ a a' a' h rfl).trans
      (localLabel_add_transition φ a a a' rfl h).symm
    exact (add_left_cancel (this.trans (add_comm _ _))).symm
  have hsec ⦃T : C⦄ (g : T ⟶ U) (hg : Sieve.ofArrows A.X A.f g) :
      ∃ b : (K.obj (op T)).left, ∀ ⦃i : A.ι⦄ (a : T ⟶ A.X i), a ≫ A.f i = g →
        localLabel φ a a rfl = b := by
    obtain ⟨i, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
    exact ⟨localLabel φ a a rfl, fun i' a' ha' ↦ diag a' a (ha'.trans ha)⟩
  choose b hb using hsec
  obtain ⟨k, hk, hkb⟩ := exists_ker_map_eq (K := K) J A.mem b
    (fun T g hg ↦ by
      obtain ⟨i, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
      rw [← hb g hg a ha.symm]
      exact add_eq_right.1 (d_localLabel_add φ a a rfl))
    (fun T g hg T' h hg' ↦ by
      obtain ⟨i, a, ha⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
      rw [← hb g hg a ha.symm, map_localLabel]
      exact hb _ hg' (h ≫ a) (by rw [Category.assoc, ← ha]))
  refine ⟨⟨k, hk⟩, hom_ext fun T i j a c h ↦ ?_⟩
  have hg : Sieve.ofArrows A.X A.f (a ≫ A.f i) := (Sieve.mem_ofArrows_iff _ _ _).2 ⟨i, a, rfl⟩
  rw [localLabel_translate]
  refine (congrArg (_ + ·) ((hkb _ hg).trans (hb _ hg a rfl).symm)).trans ?_
  rw [add_comm, localLabel_add_transition]

/-- Different sections of `H⁰` give different translations. -/
lemma translate_injective : Function.Injective (translate A) := by
  intro k k' h
  refine Subtype.ext (ker_ext_of_map_eq J A.mem k.property k'.property fun T g hg ↦ ?_)
  obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
  have := congrArg (fun φ ↦ localLabel φ a a rfl) h
  simpa only [localLabel_translate, transition_self, zero_add] using this

/-- **The automorphism group of an object of `h¹/h⁰(K)`** is `H⁰ = ker d`, acting by
translations. -/
def translateMulEquiv : Multiplicative (K.obj (op U)).hom.hom.ker ≃* Aut A :=
  MulEquiv.ofBijective
    (MonoidHom.mk' (fun k ↦ .of (asIso (translate A k.toAdd))) fun k k' ↦ Aut.ext_asIso_hom
      ((congrArg (translate A) (add_comm _ _)).trans (translate_add A k'.toAdd k.toAdd)))
    ⟨fun _ _ h ↦ Multiplicative.toAdd.injective (translate_injective A
      (congrArg (fun e : Aut A ↦ e.asIso.hom) h)),
    fun e ↦ (exists_translate_eq e.asIso.hom).imp' Multiplicative.ofAdd fun _ h ↦
      Aut.ext_asIso_hom h⟩

/-- The automorphism given by a section of `H⁰` is translation by it. -/
@[simp]
lemma translateMulEquiv_apply_asIso_hom (k : Multiplicative (K.obj (op U)).hom.hom.ker) :
    (translateMulEquiv A k).asIso.hom = translate A k.toAdd :=
  (rfl)

/-- Pulling back a translation restricts the section of `H⁰`. -/
@[simp]
lemma pullFunctor_map_translate (q : V ⟶ U) :
    (Obj.pullFunctor J (quotientGroupoid K) q).map (translate A k) =
      translate (Obj.pullObj q A) (((cohomologyZero K).map q.op).hom k) :=
  hom_ext (A := Obj.pullObj q A) (B := Obj.pullObj q A) fun T i j a b h ↦ by
    refine (localLabel_pullFunctor_map _ _ a b h).trans ((localLabel_translate A k _ _ _).trans
      (Eq.trans ?_ (localLabel_translate (Obj.pullObj q A) _ a b h).symm))
    rw [transition_pullObj, Functor.comp_map, coe_kerFunctor_map_apply, map_left_map_left,
      ← op_comp, Category.assoc, Category.assoc, pullback.condition]

/-- A morphism of complexes sends translation by `k` to translation by its image in `H⁰`. -/
@[simp]
lemma mapFunctor_map_translate (φ : K ⟶ K') :
    (Obj.mapFunctor J (quotientGroupoidMap φ) U).map (translate A k) =
      translate (Obj.mapObj (quotientGroupoidMap φ) A) ((kerFunctor.map (φ.app (op U))).hom k) :=
  hom_ext (A := Obj.mapObj (quotientGroupoidMap φ) A) (B := Obj.mapObj (quotientGroupoidMap φ) A)
    fun T i j a b h ↦ by
      refine (localLabel_mapFunctor_map φ (translate A k) a b h).trans
        ((congrArg (φ.app (op T)).left.hom (localLabel_translate A k a b h)).trans (Eq.trans ?_
          (localLabel_translate (Obj.mapObj (quotientGroupoidMap φ) A) _ a b h).symm))
      rw [transition_mapObj, map_add, app_left_map_left, coe_kerFunctor_map_apply]

end Translate

section Banding

variable (J K)

/-- **The stack `h¹/h⁰(K)` is banded by `H⁰`**: the sections of `ker d` over `U` are the
automorphisms of every object over `U`, acting by translations. -/
def banding : (quotientGroupoidStack K J).AbelianBanding J (cohomologySheafZero J K) where
  mulEquiv _ A := translateMulEquiv A
  mapAut_mulEquiv q A k := Aut.ext_asIso_hom (pullFunctor_map_translate A k.toAdd q)
  autMulEquivOfIso_mulEquiv e k := Aut.ext_asIso_hom
    ((congrArg (e.inv ≫ ·) (translate_comp k.toAdd e.hom)).trans (e.inv_hom_id_assoc _))

/-- The band automorphism of a section of `H⁰` is translation by it. -/
@[simp]
lemma banding_mulEquiv_asIso_hom (A : Obj.{v} J (quotientGroupoid K) U)
    (k : Multiplicative (K.obj (op U)).hom.hom.ker) :
    ((banding J K).mulEquiv U A k).asIso.hom = translate A k.toAdd :=
  (rfl)

variable {K} in
/-- The transformation of stacks induced by a morphism of complexes is compatible with the map it
induces on `H⁰`. -/
instance bandCompatible_quotientGroupoidStackMap (φ : K ⟶ K') :
    BandCompatible (cohomologySheafZeroMap J φ) (banding J K) (banding J K')
      (quotientGroupoidStackMap φ J) where
  mapAut_mulEquiv _ A k := Aut.ext_asIso_hom (mapFunctor_map_translate A k.toAdd φ)

end Banding

section Unit

variable (J K U)

/-- **The automorphisms of the unit of `h¹/h⁰(K)` form the sheaf `H⁰`.** The sheaf of automorphisms
of the unit over `U` (the underlying presheaf of `Pseudofunctor.automorphismGroup`) is the
restriction of the cohomology sheaf `H⁰ = ker d` to `Over U`. -/
def tensorUnitAutomorphismIso :
    ((abelianSheafToGrpSheaf (J.over U)).obj ((cohomologySheafZero J K).over U)).obj ⋙
        GrpCat.uliftFunctor.{v, w} ≅
      (quotientGroupoidStack K J).automorphismPresheaf (tensorUnit J K U) :=
  (banding J K).bandIsoAutomorphismPresheaf (tensorUnit J K U)

/-- The isomorphism `tensorUnitAutomorphismIso` sends a section of `ker d` to translation of the
pullback of the unit by it. -/
@[simp↓]
lemma tensorUnitAutomorphismIso_hom_app_asIso_hom (T : (Over U)ᵒᵖ)
    (k : ULift.{v} (Multiplicative (K.obj (op T.unop.left)).hom.hom.ker)) :
    (Aut.asIso ((tensorUnitAutomorphismIso J K U).hom.app T k)).hom =
      translate (Obj.pullObj T.unop.hom (𝟙_ (Obj.{v} J (quotientGroupoid K) U))) k.down.toAdd :=
  congrArg (fun e ↦ (Aut.asIso e).hom)
    ((banding J K).bandIsoAutomorphismPresheaf_hom_app_apply _ T k)

variable {K} in
/-- The comparison `mapFunctorε` of units, as an isomorphism from the unit of `h¹/h⁰(K')` to the
image of the unit of `h¹/h⁰(K)` under the transformation induced by `φ : K ⟶ K'`. -/
abbrev mapFunctorεIso (φ : K ⟶ K') :
    tensorUnit J K' U ≅
      ((quotientGroupoidStackMap φ J).app (.mk (op U))).toFunctor.obj (tensorUnit J K U) :=
  letI e : 𝟙_ (Obj.{v} J (quotientGroupoid K') U) ≅
      Obj.mapObj (quotientGroupoidMap φ) (𝟙_ (Obj.{v} J (quotientGroupoid K) U)) :=
    asIso (mapFunctorε J U φ)
  e

variable {K} in
/-- **Naturality of `H⁰`.** For a morphism `φ : K ⟶ K'` of complexes, the map from the automorphisms
of the unit of `h¹/h⁰(K)` to those of the unit of `h¹/h⁰(K')`, given by the induced transformation
and the comparison `mapFunctorεIso` of units, is the map `H⁰(K) ⟶ H⁰(K')`. -/
theorem tensorUnitAutomorphismIso_naturality (φ : K ⟶ K') :
    (tensorUnitAutomorphismIso J K U).hom ≫
      StrongTrans.automorphismPresheafMap (quotientGroupoidStackMap φ J) (tensorUnit J K U) ≫
        ((quotientGroupoidStack K' J).automorphismPresheafIso (mapFunctorεIso J U φ)).inv =
      Functor.whiskerRight ((abelianSheafToGrpSheaf (J.over U)).map
        ((J.overPullback AddCommGrpCat U).map (cohomologySheafZeroMap J φ))).hom
          GrpCat.uliftFunctor.{v, w} ≫ (tensorUnitAutomorphismIso J K' U).hom := by
  rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc]
  exact ((banding J K).bandIsoAutomorphismPresheaf_hom_comp_automorphismPresheafMap (banding J K')
    (cohomologySheafZeroMap J φ) (quotientGroupoidStackMap φ J) (tensorUnit J K U)).trans
    (congrArg (_ ≫ ·)
      ((banding J K').bandIsoAutomorphismPresheaf_hom_comp_automorphismPresheafIso_hom _).symm)

end Unit

end TauCeti.Stack.quotientGroupoidStack
