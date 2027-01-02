/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Exact.Functor
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum

/-!
# The action of exact functors on Yoneda extensions

An additive functor preserving conflations acts on extensions and on their Yoneda classes.
The images of the comparison morphisms for base and cobase change give the corresponding
identities on classes. Compatibility with cobase change implies additivity for the Baer sum
and, for a linear functor, compatibility with scalar multiplication.

For a fully faithful functor the induced map on classes is injective, since every comparison
of the mapped middle terms lifts to the source category.

The middle term of `Extension.map hF e` must reduce to `F.obj e.obj` for the two dependent
projection formulas `map_f` and `map_g` to typecheck without transports. This is why
`Extension.map` is exposed and implicitly reducible. The map on classes stays opaque.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [HasZeroObject D] [HasBinaryBiproducts D] {K : Type u₃} [Category.{v₃} K]
  [Preadditive K] [HasZeroObject K] [HasBinaryBiproducts K]
  {E : ExactStructure C} {E' : ExactStructure D} {E'' : ExactStructure K}
  {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
  {G : D ⥤ K} [G.Additive] (hG : E'.IsConflationExact E'' G)
  {Z X Z' X' : C}

namespace Extension

/-- Apply a conflation-exact functor to an extension with fixed endpoints. -/
@[expose, implicit_reducible] def map (e : E.Extension Z X) : E'.Extension (F.obj Z) (F.obj X) :=
  ⟨F.obj e.obj, F.map e.f, F.map e.g, (e.shortComplex.map F).zero,
    hF.map_conflation e.conflation⟩

/-- The two maps of the image extension, together with their common middle term. -/
theorem map_def (e : E.Extension Z X) :
    map hF e = ⟨F.obj e.obj, F.map e.f, F.map e.g, (e.shortComplex.map F).zero,
      hF.map_conflation e.conflation⟩ := (rfl)

/-- The middle term of the image extension is the image of the middle term. -/
@[simp]
theorem map_obj (e : E.Extension Z X) : (map hF e).obj = F.obj e.obj := (rfl)

/-- The inflation of the image extension is the image of the inflation. -/
@[simp]
theorem map_f (e : E.Extension Z X) : (map hF e).f = F.map e.f := (rfl)

/-- The deflation of the image extension is the image of the deflation. -/
@[simp]
theorem map_g (e : E.Extension Z X) : (map hF e).g = F.map e.g := (rfl)

/-- Applying the functor to an extension maps its underlying short complex. -/
@[simp]
theorem map_shortComplex (e : E.Extension Z X) :
    (map hF e).shortComplex = e.shortComplex.map F := (rfl)

/-- Applying the functor to the extension of a conflation gives the extension of its image. -/
@[simp]
theorem map_ofConflation (S : ShortComplex C) (hS : E.Conflation S) :
    map hF (ofConflation S hS) = ofConflation (S.map F) (hF.map_conflation hS) := by
  let e : E.Extension S.X₃ S.X₁ := ⟨S.X₂, S.f, S.g, S.zero, hS⟩
  exact (congrArg (map hF) (ofConflation_shortComplex_conflation e)).trans
    (ofConflation_shortComplex_conflation (map hF e)).symm

/-- The identity functor fixes extensions. -/
@[simp]
theorem map_id (e : E.Extension Z X) : map IsConflationExact.id e = e := (rfl)

/-- Applying a composite functor maps each extension successively. -/
theorem map_comp (e : E.Extension Z X) : map (hF.comp hG) e = map hG (map hF e) := (rfl)

/-- A comparison of middle terms maps to a comparison of the image extensions. -/
theorem Rel.map {e e' : E.Extension Z X} (h : e.Rel e') :
    (Extension.map hF e).Rel (Extension.map hF e') := by
  obtain ⟨φ, h₁, h₂⟩ := (rel_def e e').mp h
  rw [rel_def]
  refine ⟨F.map φ, ?_, ?_⟩
  · simpa only [map_f, F.map_comp] using congrArg F.map h₁
  · simpa only [map_g, F.map_comp] using congrArg F.map h₂

/-- A fully faithful functor also reflects Yoneda equivalence. -/
@[simp]
theorem map_rel_iff [F.Full] [F.Faithful] (e e' : E.Extension Z X) :
    (map hF e).Rel (map hF e') ↔ e.Rel e' := by
  refine ⟨fun h ↦ ?_, Rel.map hF⟩
  rw [rel_def] at h
  obtain ⟨φ, h₁, h₂⟩ := h
  rw [rel_def]
  refine ⟨F.preimage φ, F.map_injective ?_, F.map_injective ?_⟩
  · rw [F.map_comp, F.map_preimage]
    simpa only [map_f] using h₁
  · rw [F.map_comp, F.map_preimage]
    simpa only [map_g] using h₂

end Extension

namespace Ext1

/-- The map on Yoneda classes induced by a conflation-exact functor. -/
def map (ξ : E.Ext1 Z X) : E'.Ext1 (F.obj Z) (F.obj X) :=
  lift (fun e ↦ mk (Extension.map hF e))
    (fun _ _ h ↦ (mk_eq_mk_iff _ _).mpr (Extension.Rel.map hF h)) ξ

/-- The image of an extension class is represented by the mapped extension. -/
@[simp]
theorem map_mk (e : E.Extension Z X) : map hF (mk e) = mk (Extension.map hF e) := by
  rw [map, lift_mk]

/-- The identity functor fixes extension classes. -/
@[simp]
theorem map_id (ξ : E.Ext1 Z X) : map IsConflationExact.id ξ = ξ := by
  induction ξ using induction with
  | h e => rw [map_mk, Extension.map_id]

/-- The action of a composite functor is the composite of the two actions. -/
theorem map_comp (ξ : E.Ext1 Z X) : map (hF.comp hG) ξ = map hG (map hF ξ) := by
  induction ξ using induction with
  | h e => rw [map_mk, Extension.map_comp hF hG, map_mk, map_mk]

/-- A fully faithful conflation-exact functor induces an injection on classes. -/
theorem map_injective [F.Full] [F.Faithful] (Z X : C) :
    Function.Injective (map hF : E.Ext1 Z X → E'.Ext1 (F.obj Z) (F.obj X)) := by
  intro ξ η h
  obtain ⟨e, rfl⟩ := mk_surjective ξ
  obtain ⟨e', rfl⟩ := mk_surjective η
  rwa [map_mk, map_mk, mk_eq_mk_iff, Extension.map_rel_iff, ← mk_eq_mk_iff] at h

/-- The image of a cobase change represents the cobase change of the image. -/
@[simp]
theorem mk_map_pushout (e : E.Extension Z X) (v : X ⟶ X') :
    mk (Extension.map hF (e.pushout v)) = mk ((Extension.map hF e).pushout (F.map v)) := by
  rw [eq_comm, mk_eq_mk_iff]
  refine Extension.pushout_rel (F.map (e.pushoutInl v)) ?_ ?_
  · simpa only [Extension.map_f, F.map_comp] using congrArg F.map (e.f_pushoutInl v)
  · simpa only [Extension.map_g, F.map_comp] using congrArg F.map (e.pushoutInl_pushout_g v)

/-- The image of a base change represents the base change of the image. -/
@[simp]
theorem mk_map_pullback (e : E.Extension Z X) (u : Z' ⟶ Z) :
    mk (Extension.map hF (e.pullback u)) = mk ((Extension.map hF e).pullback (F.map u)) := by
  rw [mk_eq_mk_iff]
  refine Extension.rel_pullback (F.map (e.pullbackFst u)) ?_ ?_
  · simpa only [Extension.map_f, F.map_comp] using congrArg F.map (e.pullback_f_pullbackFst u)
  · simpa only [Extension.map_g, F.map_comp] using congrArg F.map (e.pullbackFst_g u)

/-- The induced map commutes with cobase change in the second variable. -/
@[simp↓] -- Move the functor inside nested changes before `pushout_mk` chooses a representative.
theorem map_pushout (ξ : E.Ext1 Z X) (v : X ⟶ X') :
    map hF (ξ.pushout v) = (map hF ξ).pushout (F.map v) := by
  induction ξ using induction with
  | h e => rw [pushout_mk, map_mk, mk_map_pushout, map_mk, pushout_mk]

/-- The induced map commutes with base change in the first variable. -/
@[simp↓] -- Move the functor inside nested changes before `pullback_mk` chooses a representative.
theorem map_pullback (ξ : E.Ext1 Z X) (u : Z' ⟶ Z) :
    map hF (ξ.pullback u) = (map hF ξ).pullback (F.map u) := by
  induction ξ using induction with
  | h e => rw [pullback_mk, map_mk, mk_map_pullback, map_mk, pullback_mk]

/-- The action on Yoneda classes preserves Baer sums. -/
@[simp]
theorem map_add (ξ η : E.Ext1 Z X) : map hF (ξ + η) = map hF ξ + map hF η := by
  obtain ⟨θ, rfl, rfl⟩ := exists_pushout_fst_eq_and_pushout_snd_eq ξ η
  simp only [← pushout_add, map_pushout, F.map_add]

/-- The additive homomorphism on Yoneda groups induced by an exact functor. -/
noncomputable def mapAddHom (Z X : C) : E.Ext1 Z X →+ E'.Ext1 (F.obj Z) (F.obj X) :=
  AddMonoidHom.mk' (map hF) (map_add hF)

/-- Evaluation of the induced additive homomorphism. -/
@[simp]
theorem mapAddHom_apply (ξ : E.Ext1 Z X) : mapAddHom hF Z X ξ = map hF ξ := (rfl)

/-- The split class maps to the split class. -/
@[simp]
theorem map_zero (Z X : C) : map hF (0 : E.Ext1 Z X) = 0 :=
  _root_.map_zero (mapAddHom hF Z X)

/-- A fully faithful functor detects vanishing of extension classes. -/
@[simp]
theorem map_eq_zero_iff [F.Full] [F.Faithful] (ξ : E.Ext1 Z X) : map hF ξ = 0 ↔ ξ = 0 := by
  rw [← map_zero hF Z X, (map_injective hF Z X).eq_iff]

/-- The action on classes preserves additive inverses. -/
@[simp]
theorem map_neg (ξ : E.Ext1 Z X) : map hF (-ξ) = -map hF ξ :=
  _root_.map_neg (mapAddHom hF Z X) ξ

/-- The action on classes preserves differences. -/
@[simp]
theorem map_sub (ξ η : E.Ext1 Z X) : map hF (ξ - η) = map hF ξ - map hF η :=
  _root_.map_sub (mapAddHom hF Z X) ξ η

variable {R : Type*} [Semiring R] [Linear R C] [Linear R D] [F.Linear R]

/-- A linear conflation-exact functor preserves scalar multiplication on Yoneda classes. -/
@[simp]
theorem map_smul (r : R) (ξ : E.Ext1 Z X) : map hF (r • ξ) = r • map hF ξ := by
  rw [smul_eq_pushout, map_pushout, F.map_smul, F.map_id, smul_eq_pushout]

variable (R)

/-- The linear map on Yoneda modules induced by a linear exact functor. -/
noncomputable def mapLinearMap (Z X : C) : E.Ext1 Z X →ₗ[R] E'.Ext1 (F.obj Z) (F.obj X) where
  toFun := map hF
  map_add' := map_add hF
  map_smul' := map_smul hF

/-- Evaluation of the induced linear map. -/
@[simp]
theorem mapLinearMap_apply (ξ : E.Ext1 Z X) : mapLinearMap hF R Z X ξ = map hF ξ := (rfl)

end Ext1

end TauCeti.ExactStructure
