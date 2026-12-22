/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Idempotents
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule
public import TauCeti.CategoryTheory.Preadditive.Semilocal

import Mathlib.CategoryTheory.Preadditive.Schur
import TauCeti.CategoryTheory.Preadditive.Opposite
import TauCeti.RingTheory.Idempotents.Semisimple

/-!
# Semilocality from simple subobjects of right modules

Let `C` be a preadditive category in which the radical of every endomorphism ring is nil and no
endomorphism ring has an infinite family of nonzero orthogonal idempotents. If every nonzero right
`C`-module has a simple subobject, then `C` is semilocal.

Write `D = C ⧸ J(C)` for the radical quotient and fix an object `X`. Morphisms `X ⟶ Y` in `D`
form a right `C`-module in `Y`. A nonzero idempotent `e` of `End_D X` spans a nonzero
submodule, which contains a simple submodule `A`. Since `J(D) = 0`, some element `b` of `A` at
`X` has `b ≫ b ≠ 0`, so left composition with `b` is a nonzero endomorphism of `A`, an
automorphism by Schur's lemma. This produces a nonzero idempotent `f ∈ A` with `e ≫ f = f`, and
the left ideal of `End_D X` it generates is simple. The ring statement
`IsSemisimpleRing.of_exists_isSimpleModule_span_corner` then makes `End_D X` semisimple.

This is the semilocal half of Bass, *Finitistic dimension and a homological generalization of
semi-primary rings*, Trans. Amer. Math. Soc. 95 (1960), proof of Theorem P, (7) implies (1),
p. 470, and of Anderson and Fuller, *Rings and Categories of Modules*, 28.4, (f) implies (b),
pp. 316–317, written for preadditive categories. It is a step towards the categorical form of
Bass's Theorem P, D. Simson, *On pure global dimension of locally finitely presented Grothendieck
categories*, Fund. Math. 96 (1977), Thm. 5.4, p. 108 (stated for covariant functors, so applied
here to `Cᵒᵖ`), whose condition (7) asks that `C ⧸ J(C)` be semisimple; Simson's list does not
contain the simple-subobject condition, which comes from Bass's condition (7).

## Main results

* `TauCeti.isSemilocalCategory_of_forall_exists_simple`: the semilocality criterion above.
-/

public section

universe w v u

open CategoryTheory Limits Opposite

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The morphisms out of a fixed object `X` of `C ⧸ J(C)`, as a right `C`-module. -/
private noncomputable def quotientCoyoneda (X : (jacobsonRadicalIdeal C).Quotient) :
    ModCat.{v} Cᵒᵖ :=
  ⟨unopUnop C ⋙ (jacobsonRadicalIdeal C).quotientFunctor ⋙ preadditiveCoyoneda.obj (op X),
    (additiveFunctor_iff _).2 inferInstance⟩

private theorem quotientCoyoneda_map_apply {X : (jacobsonRadicalIdeal C).Quotient}
    {Y Z : Cᵒᵖᵒᵖ} (g : Y ⟶ Z) (x : X ⟶ (jacobsonRadicalIdeal C).quotientFunctor.obj Y.unop.unop) :
    (quotientCoyoneda X).obj.map g x =
      x ≫ (jacobsonRadicalIdeal C).quotientFunctor.map g.unop.unop :=
  rfl

/-- The elements of `quotientCoyoneda X` at `Y` are the morphisms `X ⟶ Y` of `C ⧸ J(C)`, and
its zero element is the zero morphism. -/
private theorem quotientCoyoneda_zero {X : (jacobsonRadicalIdeal C).Quotient} (Y : C) :
    (0 : (quotientCoyoneda X).obj.obj (op (op Y))) =
      (0 : X ⟶ (jacobsonRadicalIdeal C).quotientFunctor.obj Y) :=
  rfl

/-- An endomorphism `a` of `X` in `C ⧸ J(C)` spans the zero submodule of `quotientCoyoneda X`
exactly when it is zero. -/
private theorem spanSingleton_asHom_eq_bot_iff {X : (jacobsonRadicalIdeal C).Quotient}
    {a : End X} :
    ModCat.Submodule.spanSingleton (F := quotientCoyoneda X) (X := op (op X.as)) a.asHom = ⊥ ↔
      a = 0 := by
  refine ModCat.Submodule.spanSingleton_eq_bot.trans ⟨fun h0 ↦ End.ext ?_, fun h0 ↦ ?_⟩
  · rw [End.zero_asHom]
    exact h0.trans (quotientCoyoneda_zero _)
  · rw [h0, End.zero_asHom]
    exact (quotientCoyoneda_zero _).symm

/-- Submodules of `quotientCoyoneda X` are closed under composition on the right. -/
private theorem comp_mem {X : (jacobsonRadicalIdeal C).Quotient}
    (A : ModCat.Submodule (quotientCoyoneda X)) {Y Z : C}
    {a : X ⟶ (jacobsonRadicalIdeal C).quotientFunctor.obj Y} (ha : a ∈ A.carrier (op (op Y)))
    (h : (jacobsonRadicalIdeal C).quotientFunctor.obj Y ⟶
      (jacobsonRadicalIdeal C).quotientFunctor.obj Z) :
    a ≫ h ∈ A.carrier (op (op Z)) := by
  obtain ⟨g, rfl⟩ := (jacobsonRadicalIdeal C).quotientFunctor.map_surjective h
  exact A.map_mem g.op.op ha

/-- Composition on the left with `b : X ⟶ X`, as an endomorphism of `quotientCoyoneda X`. -/
private noncomputable def leftComp {X : (jacobsonRadicalIdeal C).Quotient} (b : X ⟶ X) :
    quotientCoyoneda X ⟶ quotientCoyoneda X :=
  ObjectProperty.homMk
    (Functor.whiskerLeft (unopUnop C ⋙ (jacobsonRadicalIdeal C).quotientFunctor)
      (preadditiveCoyoneda.map b.op))

private theorem leftComp_hom_app_apply {X : (jacobsonRadicalIdeal C).Quotient} (b : X ⟶ X)
    (Y : Cᵒᵖᵒᵖ) (x : X ⟶ (jacobsonRadicalIdeal C).quotientFunctor.obj Y.unop.unop) :
    (leftComp b).hom.app Y x = b ≫ x :=
  rfl

/-- Since `J(C ⧸ J(C)) = 0`, a nonzero submodule of `quotientCoyoneda X` contains some `b` at `X`
with `b ≫ b ≠ 0`. -/
private theorem exists_mem_comp_self_ne_zero {X : (jacobsonRadicalIdeal C).Quotient}
    {A : ModCat.Submodule (quotientCoyoneda X)} (hA : A ≠ ⊥) :
    ∃ b : X ⟶ X, b ∈ A.carrier (op (op X.as)) ∧ b ≫ b ≠ 0 := by
  obtain ⟨⟨⟨Y⟩⟩, u, hu⟩ := A.exists_ne_zero_of_ne_bot hA
  -- The element `u` is a morphism of `C ⧸ J(C)`, nonzero by `quotientCoyoneda_zero`.
  let u' : X ⟶ (jacobsonRadicalIdeal C).quotientFunctor.obj Y := u.val
  have hu' : u' ≠ 0 := fun h ↦ hu (h.trans (quotientCoyoneda_zero Y).symm)
  have hJ : u' ∉ jacobsonRadical X ((jacobsonRadicalIdeal C).quotientFunctor.obj Y) := by
    rwa [← jacobsonRadicalIdeal_hom, jacobsonRadicalIdeal_quotient_jacobsonRadicalIdeal,
      MorphismIdeal.mem_bot]
  obtain ⟨w, hw⟩ := not_forall.1 (mt mem_jacobsonRadical_iff_isIso_id_sub_comp_right.2 hJ)
  exact ⟨u' ≫ w, comp_mem (Z := X.as) A u.property w, fun h0 ↦
    hw ⟨⟨𝟙 X + u' ≫ w, by simp [h0], by simp [h0]⟩⟩⟩

/-- A simple submodule of `quotientCoyoneda X` contains a nonzero idempotent at `X`. -/
private theorem exists_idempotent_mem_of_isAtom {X : (jacobsonRadicalIdeal C).Quotient}
    {A : ModCat.Submodule (quotientCoyoneda X)} (hA : IsAtom A) :
    ∃ f : X ⟶ X, f ∈ A.carrier (op (op X.as)) ∧ f ≫ f = f ∧ f ≠ 0 := by
  obtain ⟨b, hb, hbb⟩ := exists_mem_comp_self_ne_zero hA.ne_bot
  -- Left composition with `b` is a nonzero endomorphism `ψ` of the simple module `A`.
  have := (ModCat.Submodule.simple_toModCat_iff A).2 hA
  have hle : ModCat.Submodule.range (A.ι ≫ leftComp b) ≤ A := by
    refine ModCat.Submodule.le_def.2 fun ⟨⟨Z⟩⟩ y hy ↦ ?_
    obtain ⟨x, rfl⟩ := (ModCat.Submodule.mem_range _).1 hy
    rw [ModCat.Submodule.ι_comp_hom_app_apply]
    exact comp_mem A hb x.val
  let ψ : A.toModCat ⟶ A.toModCat := A.lift (A.ι ≫ leftComp b) hle
  have hψ (a : A.toModCat.obj.obj (op (op X.as))) :
      Subtype.val (ψ.hom.app (op (op X.as)) a) = b ≫ Subtype.val a := by
    rw [ModCat.Submodule.lift_hom_app_apply, ModCat.Submodule.ι_comp_hom_app_apply]
    exact leftComp_hom_app_apply b _ _
  have : IsIso ψ := isIso_of_hom_simple fun h0 ↦ hbb <| by
    have h0' : A.lift (A.ι ≫ leftComp b) hle = 0 := h0
    have hr : ModCat.Submodule.range (A.ι ≫ leftComp b) = ⊥ := by
      rw [ModCat.Submodule.range_eq_bot_iff, ← A.lift_ι _ hle, h0', zero_comp]
    have hmem : b ≫ b ∈ (ModCat.Submodule.range (A.ι ≫ leftComp b)).carrier (op (op X.as)) :=
      (ModCat.Submodule.mem_range _).2 ⟨⟨b, hb⟩,
        (ModCat.Submodule.ι_comp_hom_app_apply A _ _ _).trans (leftComp_hom_app_apply b _ _)⟩
    rw [hr, ModCat.Submodule.carrier_bot] at hmem
    exact (AddSubgroup.mem_bot.1 hmem).trans (quotientCoyoneda_zero _)
  have : IsIso ψ.hom := (ObjectProperty.ι _).map_isIso ψ
  have hbij := ConcreteCategory.bijective_of_isIso (ψ.hom.app (op (op X.as)))
  -- Surjectivity gives `f ∈ A` with `b ≫ f = b`, and injectivity gives `f ≫ f = f`.
  obtain ⟨f, hf⟩ := hbij.2 ⟨b, hb⟩
  have hbf : b ≫ f.val = b := (hψ f).symm.trans (congrArg Subtype.val hf)
  refine ⟨f.val, f.property, ?_, fun h0 ↦ hbb ?_⟩
  · refine congrArg Subtype.val (hbij.1 (a₁ := ⟨_, comp_mem (Z := X.as) A f.property f.val⟩)
      (a₂ := f) (Subtype.ext ?_))
    refine (hψ _).trans (Eq.trans ?_ (hψ f).symm)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f.val) hbf)
  · rw [h0, Limits.comp_zero] at hbf
    rw [← hbf, Limits.zero_comp]

/-- A nonzero element `f` of a simple submodule of `quotientCoyoneda X` generates a simple left
ideal of `End X`. -/
private theorem isSimpleModule_span_of_isAtom {X : (jacobsonRadicalIdeal C).Quotient}
    {A : ModCat.Submodule (quotientCoyoneda X)} (hA : IsAtom A) {f : X ⟶ X}
    (hfA : f ∈ A.carrier (op (op X.as))) (hf0 : f ≠ 0) :
    IsSimpleModule (End X) (Submodule.span (End X) {End.of f}) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h0 ↦ hf0 (by simpa using congrArg End.asHom (Submodule.span_singleton_eq_bot.1 h0)),
    fun N hN ↦ by_contra fun hN0 ↦ ?_⟩
  obtain ⟨t, htN, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hN.le htN)
  have hr : (r • End.of f).asHom = f ≫ r.asHom := by rw [smul_eq_mul, End.mul_asHom]
  -- `t = r • f` generates `A`, so it generates `f`.
  have ht : f ≫ r.asHom ∈ A.carrier (op (op X.as)) := comp_mem (Z := X.as) A hfA r.asHom
  have hsp : ModCat.Submodule.spanSingleton (F := quotientCoyoneda X) (X := op (op X.as))
      (f ≫ r.asHom) = A :=
    (hA.le_iff.1 (ModCat.Submodule.spanSingleton_le_iff.2 ht)).resolve_left fun h0 ↦
      ht0 (spanSingleton_asHom_eq_bot_iff.1 (by rwa [hr]))
  obtain ⟨g, hg⟩ := ModCat.Submodule.mem_spanSingleton.1 (hsp ▸ hfA)
  rw [quotientCoyoneda_map_apply] at hg
  refine hN.not_ge ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  have : End.of f = End.of (X := X) ((jacobsonRadicalIdeal C).quotientFunctor.map g.unop.unop) *
      r • End.of f := End.ext <| by
    rw [End.mul_asHom, hr]
    exact hg.symm
  rw [this]
  exact N.smul_mem _ htN

/-- In `End X` for `X : C ⧸ J(C)`, every nonzero idempotent has a nonzero idempotent in its
corner generating a simple left ideal, provided nonzero right modules have simple subobjects. -/
private theorem exists_isSimpleModule_span_corner
    (h : ∀ N : ModCat.{v} Cᵒᵖ, ¬ IsZero N → ∃ S : Subobject N, Simple (S : ModCat.{v} Cᵒᵖ))
    (X : (jacobsonRadicalIdeal C).Quotient) (e : End X) (he : IsIdempotentElem e)
    (he0 : e ≠ 0) :
    ∃ f : End X, IsIdempotentElem f ∧ f ≠ 0 ∧ e * f = f ∧ f * e = f ∧
      IsSimpleModule (End X) (Submodule.span (End X) {f}) := by
  have hT : ModCat.Submodule.spanSingleton (F := quotientCoyoneda X) (X := op (op X.as))
      e.asHom ≠ ⊥ :=
    mt spanSingleton_asHom_eq_bot_iff.1 he0
  have := ModCat.Submodule.isAtomic_of_forall_exists_simple (F := quotientCoyoneda X) h
  obtain ⟨A, hA, hAT⟩ := (eq_bot_or_exists_atom_le _).resolve_left hT
  obtain ⟨f, hfA, hff, hf0⟩ := exists_idempotent_mem_of_isAtom hA
  obtain ⟨g, hg⟩ := ModCat.Submodule.mem_spanSingleton.1 (ModCat.Submodule.le_def.1 hAT _ hfA)
  rw [quotientCoyoneda_map_apply] at hg
  have hFF : End.of f * End.of f = End.of f := End.ext <| by
    rw [End.mul_asHom]
    exact hff
  have hee : e.asHom ≫ e.asHom = e.asHom := by
    rw [← End.mul_asHom, he.eq]
  have hFe : End.of f * e = End.of f := End.ext <| by
    rw [End.mul_asHom, ← hg, ← Category.assoc, hee]
  refine ⟨e * End.of f, ?_, fun h0 ↦ hf0 ?_, by rw [← mul_assoc, he.eq],
    by rw [mul_assoc, hFe], ?_⟩
  · rw [IsIdempotentElem, mul_assoc, ← mul_assoc (End.of f), hFe, hFF]
  · have h1 : End.of f * (e * End.of f) = End.of f := by rw [← mul_assoc, hFe, hFF]
    rw [h0, mul_zero] at h1
    simpa using congrArg End.asHom h1.symm
  · have hspan : Submodule.span (End X) {e * End.of f} = Submodule.span (End X) {End.of f} := by
      refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.smul_mem _ e (Submodule.mem_span_singleton_self _)))
        ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_singleton.2
          ⟨End.of f, by rw [smul_eq_mul, ← mul_assoc, hFe, hFF]⟩))
    rw [hspan]
    exact isSimpleModule_span_of_isAtom hA hfA hf0

/-- **Semilocality from simple subobjects.** Suppose the radical of every endomorphism ring of
`C` is nil, no endomorphism ring of `C` has an infinite family of nonzero orthogonal idempotents,
and every nonzero right `C`-module has a simple subobject. Then `C` is semilocal. -/
theorem isSemilocalCategory_of_forall_exists_simple
    (hnil : ∀ X : C, ∀ a ∈ Ring.jacobson (End X), IsNilpotent a)
    (hfin : ∀ (X : C) (e : ℕ → End X), OrthogonalIdempotents e → ∃ n, e n = 0)
    (h : ∀ N : ModCat.{v} Cᵒᵖ, ¬ IsZero N → ∃ S : Subobject N, Simple (S : ModCat.{v} Cᵒᵖ)) :
    IsSemilocalCategory C := by
  refine isSemilocalCategory_iff_forall_isSemisimpleRing_end_quotient.2 fun X ↦ ?_
  refine IsSemisimpleRing.of_exists_isSimpleModule_span_corner
    ((jacobsonRadicalIdeal C).quotientFunctor.mapEndRingHom X.as)
    (Functor.mapEndRingHom_surjective _ _) (fun a ha ↦ hnil _ a ?_) (hfin X.as)
    (exists_isSimpleModule_span_corner h X)
  rwa [ker_mapEndRingHom_quotientFunctor_jacobsonRadicalIdeal] at ha

end TauCeti
