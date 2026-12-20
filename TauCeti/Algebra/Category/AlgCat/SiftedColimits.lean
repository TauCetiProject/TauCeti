/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.Sifted
import Mathlib.CategoryTheory.ConcreteCategory.ReflectsIso

import TauCeti.Algebra.Category.ModuleCat.SiftedColimits

/-!
# Sifted colimits of algebras

The forgetful functor from algebras over a commutative ring to modules creates sifted colimits. The
multiplications of the stages are compatible bilinear maps, so they induce a multiplication on the
colimit of the underlying modules (`ModuleCat.exists_bilinear_of_isSifted`). The axioms hold because
finitely many elements come from one common stage.

## Main results

* `AlgCat.forget₂ModuleCatCreatesColimitsOfShape`: the forgetful functor from algebras to modules
  creates sifted colimits. Hence it preserves small sifted colimits.
* `AlgCat.hasColimitsOfShape_of_isSifted`: algebras have the sifted colimits that modules have.

## References

* J. Adámek, J. Rosický and E. M. Vitale, *Algebraic Theories*, Cambridge Tracts in Mathematics
  184 (2011), Chapter 2.
-/

public section

open CategoryTheory Limits

universe v u

namespace AlgCat

variable {k : Type u} [CommRing k] {J : Type*} [Category* J] [IsSifted J] {F : J ⥤ AlgCat.{v} k}
  {c : Cocone (F ⋙ forget₂ (AlgCat.{v} k) (ModuleCat.{v} k))}

omit [IsSifted J] in
variable (c) in
/-- The leg of the cocone of modules at the stage `i`, as a linear map on the algebra `F i`. -/
private abbrev leg (i : J) : F.obj i →ₗ[k] c.pt := (c.ι.app i).hom

omit [IsSifted J] in
private lemma leg_map {i j : J} (u : i ⟶ j) (x : F.obj i) : leg c j (F.map u x) = leg c i x :=
  congr($(c.w u) x)

private lemma exists_mul (hc : IsColimit c) : ∃ m : c.pt →ₗ[k] c.pt →ₗ[k] c.pt,
    ∀ (i : J) (x y : F.obj i), m (leg c i x) (leg c i y) = leg c i (x * y) :=
  ModuleCat.exists_bilinear_of_isSifted hc hc c (fun t ↦ LinearMap.mul k (F.obj t))
    fun w x y ↦ map_mul (M := F.obj _) (F.map w).hom x y

/-- The multiplication of the colimit of the underlying modules. -/
private noncomputable def mulMap (hc : IsColimit c) : c.pt →ₗ[k] c.pt →ₗ[k] c.pt :=
  (exists_mul hc).choose

private lemma mulMap_leg (hc : IsColimit c) {i : J} (x y : F.obj i) :
    mulMap hc (leg c i x) (leg c i y) = leg c i (x * y) :=
  (exists_mul hc).choose_spec i x y

variable (c) in
/-- The unit of the colimit: the class of the unit of one stage. -/
private noncomputable def unit : c.pt := leg c (IsSifted.nonempty : Nonempty J).some 1

/-- The unit of each stage has the class `unit c`. -/
private lemma leg_one (i : J) : leg c i 1 = unit c := by
  obtain ⟨t, u, v, -⟩ := IsSiftedOrEmpty.cocone_objs i (IsSifted.nonempty : Nonempty J).some
  rw [unit, ← leg_map u, ← leg_map v, map_one (F.map u).hom, map_one (F.map v).hom]

private lemma mulMap_unit (hc : IsColimit c) (a : c.pt) : mulMap hc a (unit c) = a := by
  obtain ⟨i, x, rfl⟩ := ModuleCat.exists_ι_apply_eq_of_isSifted hc a
  exact (congrArg (mulMap hc (leg c i x)) (leg_one i).symm).trans
    ((mulMap_leg hc x 1).trans (congrArg (leg c i) (mul_one (M := F.obj i) x)))

private lemma unit_mulMap (hc : IsColimit c) (a : c.pt) : mulMap hc (unit c) a = a := by
  obtain ⟨i, x, rfl⟩ := ModuleCat.exists_ι_apply_eq_of_isSifted hc a
  exact (congrArg (mulMap hc · (leg c i x)) (leg_one i).symm).trans
    ((mulMap_leg hc 1 x).trans (congrArg (leg c i) (one_mul (M := F.obj i) x)))

private lemma mulMap_assoc (hc : IsColimit c) (a b d : c.pt) :
    mulMap hc (mulMap hc a b) d = mulMap hc a (mulMap hc b d) := by
  obtain ⟨i, x, y, rfl, rfl⟩ := ModuleCat.exists_ι_apply_eq_pair_of_isSifted hc a b
  obtain ⟨j, z, rfl⟩ := ModuleCat.exists_ι_apply_eq_of_isSifted hc d
  obtain ⟨t, u, v, -⟩ := IsSiftedOrEmpty.cocone_objs i j
  have key : mulMap hc (mulMap hc (leg c i x) (leg c i y)) (leg c j z) =
      mulMap hc (leg c i x) (mulMap hc (leg c i y) (leg c j z)) := by
    rw [← leg_map u x, ← leg_map u y, ← leg_map v z]
    simp only [mulMap_leg, mul_assoc]
  exact key

/-- (Implementation): the ring structure on the colimit of the underlying modules. -/
private noncomputable abbrev ringOfIsSifted (hc : IsColimit c) : Ring c.pt :=
  { (inferInstance : AddCommGroup c.pt) with
    mul := fun a b ↦ mulMap hc a b
    one := unit c
    mul_assoc := mulMap_assoc hc
    one_mul := unit_mulMap hc
    mul_one := mulMap_unit hc
    left_distrib := fun a ↦ map_add (mulMap hc a)
    right_distrib := (mulMap hc).map_add₂
    mul_zero := fun a ↦ map_zero (mulMap hc a)
    zero_mul := (mulMap hc).map_zero₂ }

/-- (Implementation): the algebra structure on the colimit of the underlying modules. -/
private noncomputable abbrev algebraOfIsSifted (hc : IsColimit c) :
    letI := ringOfIsSifted hc
    Algebra k c.pt :=
  letI := ringOfIsSifted hc
  Algebra.ofModule (mulMap hc).map_smul₂ fun r a ↦ map_smul (mulMap hc a) r

/-- The cocone of modules lifted to `AlgCat k`. -/
private noncomputable def coconeOfIsSifted (hc : IsColimit c) : Cocone F where
  pt :=
    letI := ringOfIsSifted hc
    letI := algebraOfIsSifted hc
    AlgCat.of k c.pt
  ι.app i :=
    letI := ringOfIsSifted hc
    letI := algebraOfIsSifted hc
    AlgCat.ofHom (AlgHom.ofLinearMap (leg c i) (leg_one i) fun x y ↦ (mulMap_leg hc x y).symm)
  ι.naturality i j u := by
    ext x
    exact leg_map u x

/-- The linear map from the colimit to the vertex of a cocone of algebras. -/
private noncomputable def descLinear (hc : IsColimit c) (s : Cocone F) : c.pt →ₗ[k] s.pt :=
  (hc.desc (Functor.mapCocone _ s)).hom

omit [IsSifted J] in
private lemma descLinear_leg (hc : IsColimit c) (s : Cocone F) (i : J) (x : F.obj i) :
    descLinear hc s (leg c i x) = (s.ι.app i).hom x :=
  congr($(hc.fac (Functor.mapCocone _ s) i) x)

private lemma descLinear_unit (hc : IsColimit c) (s : Cocone F) : descLinear hc s (unit c) = 1 :=
  (descLinear_leg hc s _ 1).trans (map_one _)

private lemma descLinear_mulMap (hc : IsColimit c) (s : Cocone F) (a b : c.pt) :
    descLinear hc s (mulMap hc a b) = descLinear hc s a * descLinear hc s b := by
  obtain ⟨i, x, y, rfl, rfl⟩ := ModuleCat.exists_ι_apply_eq_pair_of_isSifted hc a b
  have key : descLinear hc s (mulMap hc (leg c i x) (leg c i y)) =
      descLinear hc s (leg c i x) * descLinear hc s (leg c i y) := by
    simp only [mulMap_leg, descLinear_leg]
    exact map_mul (M := F.obj i) (s.ι.app i).hom x y
  exact key

/-- The lifted cocone is colimiting. -/
private noncomputable def isColimitCoconeOfIsSifted (hc : IsColimit c) :
    IsColimit (coconeOfIsSifted hc) where
  desc s :=
    letI := ringOfIsSifted hc
    letI := algebraOfIsSifted hc
    AlgCat.ofHom (AlgHom.ofLinearMap (descLinear hc s) (descLinear_unit hc s)
      (descLinear_mulMap hc s))
  fac s i := by
    ext x
    exact descLinear_leg hc s i x
  uniq s m hm := by
    ext a
    obtain ⟨i, x, rfl⟩ := ModuleCat.exists_ι_apply_eq_of_isSifted hc a
    exact congr($(hm i) x).trans (descLinear_leg hc s i x).symm

private instance reflectsIsomorphisms_forget₂ModuleCat :
    (forget₂ (AlgCat.{v} k) (ModuleCat.{v} k)).ReflectsIsomorphisms :=
  reflectsIsomorphisms_forget₂ (AlgCat.{v} k) (ModuleCat.{v} k)

/-- The forgetful functor from algebras to modules creates sifted colimits. -/
@[no_expose] noncomputable instance forget₂ModuleCatCreatesColimitsOfShape :
    CreatesColimitsOfShape J (forget₂ (AlgCat.{v} k) (ModuleCat.{v} k)) where
  CreatesColimit := createsColimitOfReflectsIso fun _ hc ↦
    -- The lifted cocone is mapped back to the cocone of modules itself.
    ⟨⟨coconeOfIsSifted hc, Iso.refl _⟩, isColimitCoconeOfIsSifted hc⟩

/-- Algebras have the sifted colimits that modules have. -/
instance hasColimitsOfShape_of_isSifted [HasColimitsOfShape J (ModuleCat.{v} k)] :
    HasColimitsOfShape J (AlgCat.{v} k) :=
  hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape
    (forget₂ (AlgCat.{v} k) (ModuleCat.{v} k))

end AlgCat
