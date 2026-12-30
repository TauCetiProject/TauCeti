/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum

/-!
# Extensions in an extension-closed full subcategory

An extension between objects of the subcategory has its middle term there as well.
Fullness then lets us compare representatives with fixed endpoints. This gives an
additive equivalence of Yoneda extension groups for arbitrary exact structures.
The comparison commutes with pullbacks and pushouts.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C} {P : ObjectProperty C}
  [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
  {Z X Z' X' : P.FullSubcategory}

/-- The ambient representative obtained by forgetting membership in the subcategory. -/
noncomputable def Extension.ambient (e : (E.fullSubcategory P hP).Extension Z X) :
    E.Extension Z.obj X.obj :=
  ⟨e.obj.obj, e.f.hom, e.g.hom, congrArg (fun f : X ⟶ Z ↦ f.hom) e.zero,
    (fullSubcategory_conflation_iff hP _).mp e.conflation⟩

/-- Forgetting membership preserves the middle object of the extension. -/
@[simp]
theorem Extension.ambient_obj (e : (E.fullSubcategory P hP).Extension Z X) :
    (Extension.ambient hP e).obj = e.obj.obj := (rfl)

/-- The underlying short complex of the ambient extension is its image under inclusion. -/
@[simp]
theorem Extension.ambient_shortComplex (e : (E.fullSubcategory P hP).Extension Z X) :
    (Extension.ambient hP e).shortComplex = e.shortComplex.map P.ι := (rfl)

/-- Yoneda equivalence between internal representatives can be checked in the ambient
category, since the comparison of middle terms lifts by fullness. -/
@[simp]
theorem Extension.ambient_rel_iff (e e' : (E.fullSubcategory P hP).Extension Z X) :
    (Extension.ambient hP e).Rel (Extension.ambient hP e') ↔ e.Rel e' := by
  rw [Extension.rel_def, Extension.rel_def]
  constructor
  · rintro ⟨φ, h₁, h₂⟩
    exact ⟨ObjectProperty.homMk φ, P.hom_ext h₁, P.hom_ext h₂⟩
  · rintro ⟨φ, h₁, h₂⟩
    exact ⟨φ.hom, congrArg P.ι.map h₁, congrArg P.ι.map h₂⟩

namespace Ext1

/-- The comparison from internal to ambient Yoneda classes. -/
noncomputable def ambient (ξ : (E.fullSubcategory P hP).Ext1 Z X) : E.Ext1 Z.obj X.obj :=
  lift (fun e ↦ mk (Extension.ambient hP e))
    (fun e e' h ↦ (mk_eq_mk_iff _ _).mpr ((Extension.ambient_rel_iff hP e e').mpr h)) ξ

/-- The comparison on representatives forgets membership of the middle term. -/
@[simp]
theorem ambient_mk (e : (E.fullSubcategory P hP).Extension Z X) :
    ambient hP (mk e) = mk (Extension.ambient hP e) := by
  rw [ambient, lift_mk]

/-- Every ambient class has a unique internal class with the given endpoints. -/
theorem ambient_bijective (Z X : P.FullSubcategory) :
    Function.Bijective (ambient hP : (E.fullSubcategory P hP).Ext1 Z X → E.Ext1 Z.obj X.obj) := by
  constructor
  · intro ξ η h
    induction ξ using induction with
    | h e =>
      induction η using induction with
      | h e' =>
        rw [ambient_mk, ambient_mk, mk_eq_mk_iff, Extension.ambient_rel_iff] at h
        exact (mk_eq_mk_iff _ _).mpr h
  · intro ξ
    induction ξ using induction with
    | h e =>
      let M : P.FullSubcategory := ⟨e.obj, hP.prop_X₂ e.conflation X.property Z.property⟩
      let i : X ⟶ M := ObjectProperty.homMk e.f
      let p : M ⟶ Z := ObjectProperty.homMk e.g
      have hip : i ≫ p = 0 := P.hom_ext e.zero
      let a : (E.fullSubcategory P hP).Extension Z X :=
        ⟨M, i, p, hip, (fullSubcategory_conflation_iff hP _).mpr e.conflation⟩
      exact ⟨mk a, ambient_mk hP a⟩

/-- The comparison commutes with cobase change in the second variable. -/
@[simp]
theorem ambient_pushout (ξ : (E.fullSubcategory P hP).Ext1 Z X) (v : X ⟶ X') :
    ambient hP (ξ.pushout v) = (ambient hP ξ).pushout v.hom := by
  induction ξ using induction with
  | h e =>
    rw [pushout_mk, ambient_mk, ambient_mk, pushout_mk, eq_comm, mk_eq_mk_iff]
    exact Extension.pushout_rel (e.pushoutInl v).hom
      (congrArg P.ι.map (e.f_pushoutInl v)) (congrArg P.ι.map (e.pushoutInl_pushout_g v))

/-- The comparison commutes with base change in the first variable. -/
@[simp]
theorem ambient_pullback (ξ : (E.fullSubcategory P hP).Ext1 Z X) (u : Z' ⟶ Z) :
    ambient hP (ξ.pullback u) = (ambient hP ξ).pullback u.hom := by
  induction ξ using induction with
  | h e =>
    rw [pullback_mk, ambient_mk, ambient_mk, pullback_mk, mk_eq_mk_iff]
    exact Extension.rel_pullback (e.pullbackFst u).hom
      (congrArg P.ι.map (e.pullback_f_pullbackFst u)) (congrArg P.ι.map (e.pullbackFst_g u))

/-- The comparison from internal to ambient Yoneda classes preserves Baer sums. -/
@[simp]
theorem ambient_add (ξ η : (E.fullSubcategory P hP).Ext1 Z X) :
    ambient hP (ξ + η) = ambient hP ξ + ambient hP η := by
  obtain ⟨θ, rfl, rfl⟩ := exists_pushout_fst_eq_and_pushout_snd_eq ξ η
  simp only [← pushout_add, ambient_pushout]
  exact congrArg (ambient hP θ).pushout
    (P.ι.map_add (f := Limits.biprod.fst) (g := Limits.biprod.snd))

/-- Inclusion identifies the internal and ambient Yoneda groups in degree one. -/
noncomputable def fullSubcategoryEquiv (Z X : P.FullSubcategory) :
    (E.fullSubcategory P hP).Ext1 Z X ≃+ E.Ext1 Z.obj X.obj where
  toEquiv := Equiv.ofBijective _ (ambient_bijective hP Z X)
  map_add' := ambient_add hP

/-- The additive comparison acts by inclusion on extension classes. -/
@[simp]
theorem fullSubcategoryEquiv_apply (ξ : (E.fullSubcategory P hP).Ext1 Z X) :
    fullSubcategoryEquiv hP Z X ξ = ambient hP ξ := (rfl)

/-- The split class maps to the split class. -/
@[simp]
theorem ambient_zero (Z X : P.FullSubcategory) :
    ambient hP (0 : (E.fullSubcategory P hP).Ext1 Z X) = 0 :=
  map_zero (fullSubcategoryEquiv hP Z X)

/-- An internal class vanishes exactly when its ambient class vanishes. -/
@[simp]
theorem ambient_eq_zero_iff (ξ : (E.fullSubcategory P hP).Ext1 Z X) :
    ambient hP ξ = 0 ↔ ξ = 0 :=
  (fullSubcategoryEquiv hP Z X).map_eq_zero_iff

/-- Inclusion preserves additive inverses of extension classes. -/
@[simp]
theorem ambient_neg (ξ : (E.fullSubcategory P hP).Ext1 Z X) :
    ambient hP (-ξ) = -ambient hP ξ :=
  map_neg (fullSubcategoryEquiv hP Z X) ξ

/-- Inclusion preserves differences of extension classes. -/
@[simp]
theorem ambient_sub (ξ η : (E.fullSubcategory P hP).Ext1 Z X) :
    ambient hP (ξ - η) = ambient hP ξ - ambient hP η :=
  map_sub (fullSubcategoryEquiv hP Z X) ξ η

/-- The inverse comparison recovers an internal class from its ambient class. -/
@[simp]
theorem fullSubcategoryEquiv_symm_ambient (ξ : (E.fullSubcategory P hP).Ext1 Z X) :
    (fullSubcategoryEquiv hP Z X).symm (ambient hP ξ) = ξ := by
  simpa only [fullSubcategoryEquiv_apply] using (fullSubcategoryEquiv hP Z X).symm_apply_apply ξ

/-- The internal representative of an ambient class maps back to that class. -/
@[simp]
theorem ambient_fullSubcategoryEquiv_symm (ξ : E.Ext1 Z.obj X.obj) :
    ambient hP ((fullSubcategoryEquiv hP Z X).symm ξ) = ξ := by
  simpa only [fullSubcategoryEquiv_apply] using (fullSubcategoryEquiv hP Z X).apply_symm_apply ξ

end Ext1

end TauCeti.ExactStructure
