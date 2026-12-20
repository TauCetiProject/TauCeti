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
colimit of the underlying modules (`CategoryTheory.Limits.IsColimit.bilinearOfIsSifted`). The axioms
hold because finitely many elements come from one common stage.

The lifted cocone and the proof that the functor creates colimits follow the file
`Mathlib.Algebra.Category.AlgCat.FilteredColimits` by Christian Merten, which treats filtered
colimits and the forgetful functor to rings.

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

/-- The multiplication of the stage `t`, with values in the colimit of the underlying modules. -/
private abbrev mulLeg (c : Cocone (F ⋙ forget₂ (AlgCat.{v} k) (ModuleCat.{v} k))) (t : J) :
    F.obj t →ₗ[k] F.obj t →ₗ[k] c.pt :=
  (LinearMap.mul k (F.obj t)).compr₂ (leg c t)

omit [IsSifted J] in
/-- The multiplications of the stages are compatible with the transition maps. -/
private lemma mulLeg_map {t t' : J} (w : t ⟶ t') (x y : F.obj t) :
    mulLeg c t' (F.map w x) (F.map w y) = mulLeg c t x y :=
  (congrArg (leg c t') (map_mul (F.map w).hom x y).symm).trans (c.w_apply w (x * y : F.obj t))

/-- The multiplication of the colimit of the underlying modules. -/
private noncomputable def mulMap (hc : IsColimit c) : c.pt →ₗ[k] c.pt →ₗ[k] c.pt :=
  hc.bilinearOfIsSifted hc (mulLeg c) mulLeg_map

private lemma mulMap_leg (hc : IsColimit c) {i : J} (x y : F.obj i) :
    mulMap hc (leg c i x) (leg c i y) = leg c i (x * y) :=
  hc.bilinearOfIsSifted_ι_apply hc (mulLeg c) mulLeg_map i x y

variable (c) in
/-- The unit of the colimit: the class of the unit of one stage. -/
private noncomputable def unit : c.pt := leg c (IsSifted.nonempty : Nonempty J).some 1

/-- The unit of each stage has the class `unit c`. -/
private lemma leg_one (i : J) : leg c i 1 = unit c := by
  obtain ⟨t, u, v, -⟩ := IsSiftedOrEmpty.cocone_objs i (IsSifted.nonempty : Nonempty J).some
  have hu : leg c t (F.map u 1) = leg c i 1 := c.w_apply u (1 : F.obj i)
  have hv : leg c t (F.map v 1) = unit c :=
    c.w_apply v (1 : F.obj (IsSifted.nonempty : Nonempty J).some)
  rw [← hu, ← hv, map_one (F.map u).hom, map_one (F.map v).hom]

private lemma mulMap_unit (hc : IsColimit c) (a : c.pt) : mulMap hc a (unit c) = a := by
  obtain ⟨i, x, rfl⟩ : ∃ (i : J) (x : F.obj i), leg c i x = a :=
    hc.exists_ι_apply_eq_of_isSifted a
  rw [← leg_one i, mulMap_leg, mul_one]

private lemma unit_mulMap (hc : IsColimit c) (a : c.pt) : mulMap hc (unit c) a = a := by
  obtain ⟨i, x, rfl⟩ : ∃ (i : J) (x : F.obj i), leg c i x = a :=
    hc.exists_ι_apply_eq_of_isSifted a
  rw [← leg_one i, mulMap_leg, one_mul]

private lemma mulMap_assoc (hc : IsColimit c) (a b d : c.pt) :
    mulMap hc (mulMap hc a b) d = mulMap hc a (mulMap hc b d) := by
  obtain ⟨i, x, y, rfl, rfl⟩ : ∃ (i : J) (x y : F.obj i), leg c i x = a ∧ leg c i y = b :=
    hc.exists_ι_apply_eq_pair_of_isSifted hc a b
  obtain ⟨j, z, rfl⟩ : ∃ (j : J) (z : F.obj j), leg c j z = d :=
    hc.exists_ι_apply_eq_of_isSifted d
  obtain ⟨t, u, v, -⟩ := IsSiftedOrEmpty.cocone_objs i j
  have hx : leg c t (F.map u x) = leg c i x := c.w_apply u x
  have hy : leg c t (F.map u y) = leg c i y := c.w_apply u y
  have hz : leg c t (F.map v z) = leg c j z := c.w_apply v z
  rw [← hx, ← hy, ← hz]
  simp only [mulMap_leg, mul_assoc]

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
    exact c.w_apply u x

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
  obtain ⟨i, x, y, rfl, rfl⟩ : ∃ (i : J) (x y : F.obj i), leg c i x = a ∧ leg c i y = b :=
    hc.exists_ι_apply_eq_pair_of_isSifted hc a b
  rw [mulMap_leg, descLinear_leg, descLinear_leg, descLinear_leg, map_mul]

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
    obtain ⟨i, x, rfl⟩ : ∃ (i : J) (x : F.obj i), leg c i x = a :=
      hc.exists_ι_apply_eq_of_isSifted a
    exact congr($(hm i) x).trans (descLinear_leg hc s i x).symm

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
