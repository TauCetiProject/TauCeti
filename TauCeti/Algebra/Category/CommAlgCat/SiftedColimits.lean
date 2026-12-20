/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.Sifted

import Mathlib.CategoryTheory.ConcreteCategory.Elementwise
import Mathlib.CategoryTheory.IsConnected
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Sifted colimits of commutative algebras are computed on underlying modules

The module colimit of a diagram of commutative algebras over a sifted category carries a
multiplication: two elements of the colimit come from one common stage, and the class of the
product of their representatives does not depend on the choice of this stage, because the
stages form a connected category. This multiplication makes the module colimit a colimit in
`CommAlgCat k`. Hence the underlying module of the colimit is the colimit of the underlying
modules. In particular this holds for a nonempty category with binary coproducts.

## Main results

* `CommAlgCat.preservesColimitsOfShape_forget₂AlgCat_comp_forget₂ModuleCat`: for a sifted small
  category `J`, the forgetful functor from `CommAlgCat k` to `ModuleCat k` preserves colimits of
  shape `J`.

## References

* J. Adámek, J. Rosický and E. M. Vitale, *Algebraic Theories*, Cambridge Tracts in Mathematics
  184 (2011), Chapter 2.
-/

public section

open CategoryTheory Limits

universe v u

namespace CommAlgCat

variable {k : Type u} [CommRing k]

/-- The forgetful functor to modules, with the same values as the composite
`forget₂ _ (AlgCat k) ⋙ forget₂ _ (ModuleCat k)`. -/
private def toModule (k : Type u) [CommRing k] : CommAlgCat.{v} k ⥤ ModuleCat.{v} k where
  obj A := ModuleCat.of k A
  map f := ModuleCat.ofHom f.hom.toLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

section Colimit

variable {J : Type v} [SmallCategory J] (B : J ⥤ CommAlgCat.{v} k)

/-- The colimit of the underlying modules of the diagram `B`. -/
private noncomputable abbrev ColimMod : ModuleCat.{v} k := colimit (B ⋙ toModule k)

/-- The leg of the module colimit at the stage `i`. -/
private noncomputable abbrev leg (i : J) : B.obj i →ₗ[k] ColimMod B :=
  (colimit.ι (B ⋙ toModule k) i).hom

private lemma leg_map {i j : J} (u : i ⟶ j) (x : B.obj i) :
    leg B j (B.map u x) = leg B i x :=
  colimit.w_apply (B ⋙ toModule k) u x

variable [IsSifted J]

/-- Two stages have a common refinement. -/
private lemma nonempty_cospan (i j : J) : Nonempty (Σ t : J, (i ⟶ t) × (j ⟶ t)) := by
  obtain ⟨X⟩ : Nonempty (StructuredArrow (i, j) (Functor.diag J)) := inferInstance
  exact ⟨⟨X.right, X.hom.1, X.hom.2⟩⟩

variable (J) in
/-- A chosen stage; the unit of the colimit is the class of the unit of this stage. -/
private noncomputable def someStage : J := (IsSifted.nonempty : Nonempty J).some

/-- Every element of the module colimit comes from one stage. -/
private lemma exists_leg (a : ColimMod B) : ∃ i, ∃ x : B.obj i, leg B i x = a := by
  let S : Submodule k (ColimMod B) :=
    { carrier := {b | ∃ i, ∃ x : B.obj i, leg B i x = b}
      zero_mem' := ⟨someStage J, 0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨i, x, rfl⟩ ⟨j, y, rfl⟩
        obtain ⟨⟨t, u, v⟩⟩ := nonempty_cospan i j
        exact ⟨t, B.map u x + B.map v y, by rw [map_add, leg_map, leg_map]⟩
      smul_mem' := by
        rintro r _ ⟨i, x, rfl⟩
        exact ⟨i, r • x, map_smul _ _ _⟩ }
  have e : ModuleCat.ofHom S.mkQ = 0 := by
    apply colimit.hom_ext (F := B ⋙ toModule k)
    intro i
    ext x
    exact (Submodule.Quotient.mk_eq_zero S (x := leg B i x)).mpr ⟨i, x, rfl⟩
  have ha : (Submodule.Quotient.mk a : ColimMod B ⧸ S) = 0 := ConcreteCategory.congr_hom e a
  exact (Submodule.Quotient.mk_eq_zero S).mp ha

/-- Two elements of the module colimit come from one common stage. -/
private lemma exists_leg_pair (a b : ColimMod B) :
    ∃ i, ∃ x y : B.obj i, leg B i x = a ∧ leg B i y = b := by
  obtain ⟨i, x, rfl⟩ := exists_leg B a
  obtain ⟨j, y, rfl⟩ := exists_leg B b
  obtain ⟨⟨t, u, v⟩⟩ := nonempty_cospan i j
  exact ⟨t, B.map u x, B.map v y, leg_map B u x, leg_map B v y⟩

omit [IsSifted J] in
/-- The class of a product, taken at a stage `t`, does not change along a map `w : t ⟶ t'`. -/
private lemma cross_map {i j t t' : J} (u : i ⟶ t) (v : j ⟶ t) (u' : i ⟶ t') (v' : j ⟶ t')
    (w : t ⟶ t') (hu : u ≫ w = u') (hv : v ≫ w = v') (x : B.obj i) (y : B.obj j) :
    leg B t (B.map u x * B.map v y) = leg B t' (B.map u' x * B.map v' y) := by
  subst hu hv
  rw [B.map_comp, B.map_comp, CommAlgCat.comp_apply, CommAlgCat.comp_apply, ← map_mul,
    leg_map B w]

/-- The class of the product does not depend on the common stage that is used. -/
private lemma cross_eq {i j t t' : J} (u : i ⟶ t) (v : j ⟶ t) (u' : i ⟶ t') (v' : j ⟶ t')
    (x : B.obj i) (y : B.obj j) :
    leg B t (B.map u x * B.map v y) = leg B t' (B.map u' x * B.map v' y) := by
  -- The common stages of `i` and `j` are the objects of a connected category.
  refine constant_of_preserves_morphisms
    (fun Z : StructuredArrow (i, j) (Functor.diag J) =>
      leg B Z.right
        (B.map (Y := Z.right) Z.hom.1 x * B.map (Y := Z.right) Z.hom.2 y)) (fun Z Z' w => ?_)
    (StructuredArrow.mk (u, v)) (StructuredArrow.mk (u', v'))
  have h1 : Z.hom.1 ≫ w.right = Z'.hom.1 := by
    exact congrArg _root_.Prod.fst (StructuredArrow.w w)
  have h2 : Z.hom.2 ≫ w.right = Z'.hom.2 := by
    exact congrArg _root_.Prod.snd (StructuredArrow.w w)
  exact cross_map B (i := i) (j := j) (t := Z.right) (t' := Z'.right) Z.hom.1 Z.hom.2 Z'.hom.1
    Z'.hom.2 w.right h1 h2 x y

/-- Multiplication by an element of one stage is a linear map of the module colimit. -/
private lemma exists_mulLeft (i : J) (x : B.obj i) :
    ∃ f : ColimMod B →ₗ[k] ColimMod B,
      ∀ (j t : J) (u : i ⟶ t) (v : j ⟶ t) (y : B.obj j),
      f (leg B j y) = leg B t (B.map u x * B.map v y) := by
  let c (j : J) : Σ t : J, (i ⟶ t) × (j ⟶ t) := (nonempty_cospan i j).some
  let cc : Cocone (B ⋙ toModule k) :=
    { pt := colimit (B ⋙ toModule k)
      ι :=
        { app := fun j => ModuleCat.ofHom ((leg B (c j).1).comp
            ((LinearMap.mulLeft k (B.map (c j).2.1 x)).comp
              (B.map (c j).2.2).hom.toLinearMap))
          naturality := by
            intro j j' g
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro (y : B.obj j)
            -- Both sides are the classes of products of `x` and `y` at two common stages.
            change leg B (c j').1 (B.map (c j').2.1 x * B.map (c j').2.2 (B.map g y)) =
              leg B (c j).1 (B.map (c j).2.1 x * B.map (c j).2.2 y)
            rw [← CommAlgCat.comp_apply, ← B.map_comp]
            exact cross_eq B (c j').2.1 (g ≫ (c j').2.2) (c j).2.1 (c j).2.2 x y } }
  exact ⟨(colimit.desc (B ⋙ toModule k) cc).hom, fun j t u v y =>
    (colimit.ι_desc_apply cc j y).trans (cross_eq B (c j).2.1 (c j).2.2 u v x y)⟩

/-- A multiplication on the module colimit that is the product on each stage. -/
private lemma exists_mul :
    ∃ m : ColimMod B → ColimMod B →ₗ[k] ColimMod B,
      ∀ i (x y : B.obj i), m (leg B i x) (leg B i y) = leg B i (x * y) := by
  choose act hact using exists_mulLeft B
  have product (a : ColimMod B) :
      ∃ f : ColimMod B →ₗ[k] ColimMod B, ∀ j y, f (leg B j y) = act j y a := by
    obtain ⟨i, x, rfl⟩ := exists_leg B a
    refine ⟨act i x, fun j y => ?_⟩
    obtain ⟨⟨t, u, v⟩⟩ := nonempty_cospan i j
    rw [hact i x j t u v y, hact j y i t v u x, mul_comm]
  choose mul hmul using product
  refine ⟨mul, fun i x y => ?_⟩
  rw [hmul, hact i y i i (𝟙 i) (𝟙 i) x]
  simp only [B.map_id, CommAlgCat.id_apply]
  rw [mul_comm]

/-- The multiplication of the module colimit. -/
private noncomputable def mulLin : ColimMod B → ColimMod B →ₗ[k] ColimMod B :=
  (exists_mul B).choose

private lemma mulLin_leg {i : J} (x y : B.obj i) :
    mulLin B (leg B i x) (leg B i y) = leg B i (x * y) :=
  (exists_mul B).choose_spec i x y

private lemma mulLin_comm (a b : ColimMod B) : mulLin B a b = mulLin B b a := by
  obtain ⟨i, x, y, rfl, rfl⟩ := exists_leg_pair B a b
  rw [mulLin_leg, mulLin_leg, mul_comm]

private lemma mulLin_assoc (a b c : ColimMod B) :
    mulLin B (mulLin B a b) c = mulLin B a (mulLin B b c) := by
  obtain ⟨i, x, y, rfl, rfl⟩ := exists_leg_pair B a b
  obtain ⟨j, z, rfl⟩ := exists_leg B c
  obtain ⟨⟨t, u, v⟩⟩ := nonempty_cospan i j
  rw [← leg_map B u x, ← leg_map B u y, ← leg_map B v z, mulLin_leg, mulLin_leg, mulLin_leg,
    mulLin_leg, mul_assoc]

/-- The unit of one stage has the same class as the unit of any other stage. -/
private lemma leg_one (i j : J) : leg B i 1 = leg B j 1 := by
  obtain ⟨⟨t, u, v⟩⟩ := nonempty_cospan i j
  rw [← leg_map B u 1, ← leg_map B v 1, map_one (ConcreteCategory.hom (B.map u)),
    map_one (ConcreteCategory.hom (B.map v))]

private lemma mulLin_one (a : ColimMod B) : mulLin B (leg B (someStage J) 1) a = a := by
  obtain ⟨i, x, rfl⟩ := exists_leg B a
  rw [leg_one B (someStage J) i, mulLin_leg, one_mul]

/-- The commutative algebra whose underlying module is the module colimit. -/
private noncomputable def colimAlg : CommAlgCat.{v} k :=
  letI : CommRing (ColimMod B) :=
    { __ := (inferInstance : AddCommGroup (ColimMod B))
      mul := fun a b => mulLin B a b
      one := leg B (someStage J) 1
      mul_assoc := mulLin_assoc B
      mul_comm := mulLin_comm B
      one_mul := mulLin_one B
      mul_one := fun a => (mulLin_comm B a _).trans (mulLin_one B a)
      left_distrib := fun a b c => map_add (mulLin B a) b c
      right_distrib := fun a b c => by
        -- Multiplication of the colimit is `mulLin`.
        change mulLin B (a + b) c = mulLin B a c + mulLin B b c
        rw [mulLin_comm B (a + b) c, mulLin_comm B a c, mulLin_comm B b c]
        exact map_add (mulLin B c) a b
      mul_zero := fun a => map_zero (mulLin B a)
      zero_mul := fun a => (mulLin_comm B 0 a).trans (map_zero (mulLin B a)) }
  letI : Algebra k (ColimMod B) := Algebra.ofModule
    (fun r a b => by
      -- Multiplication of the colimit is `mulLin`.
      change mulLin B (r • a) b = r • mulLin B a b
      rw [mulLin_comm B (r • a), mulLin_comm B a]
      exact map_smul (mulLin B b) r a)
    (fun r a b => map_smul (mulLin B a) r b)
  CommAlgCat.of k (ColimMod B)

/-- The leg of the module colimit at the stage `i`, with values in `colimAlg B`. -/
private noncomputable def legAlg (i : J) : B.obj i →ₗ[k] colimAlg B := leg B i

/-- The leg of the module colimit at the stage `i`, as a morphism of algebras. -/
private noncomputable def colimLeg (i : J) : B.obj i ⟶ colimAlg B :=
  ConcreteCategory.ofHom (C := CommAlgCat.{v} k)
    (AlgHom.ofLinearMap (legAlg B i) (leg_one B i (someStage J))
      (fun x y => (mulLin_leg B x y).symm))

/-- The cocone of the algebra `colimAlg B` over `B`, with the legs of the module colimit. -/
private noncomputable def colimCocone : Cocone B where
  pt := colimAlg B
  ι :=
    { app := colimLeg B
      naturality := by
        intro i j u
        ext x
        exact leg_map B u x }

private lemma map_colimLeg (i : J) :
    (toModule k).map (colimLeg B i) = colimit.ι (B ⋙ toModule k) i := by
  ext x
  rfl

/-- The linear map from the module colimit to the vertex of a cocone `s` over `B`. -/
private noncomputable def descLinear (s : Cocone B) : colimAlg B →ₗ[k] s.pt :=
  (colimit.desc (B ⋙ toModule k) ((toModule k).mapCocone s)).hom

private lemma descLinear_leg (s : Cocone B) (i : J) (x : B.obj i) :
    descLinear B s (leg B i x) = s.ι.app i x :=
  colimit.ι_desc_apply ((toModule k).mapCocone s) i x

private lemma descLinear_one (s : Cocone B) : descLinear B s 1 = 1 := by
  -- The unit of the colimit is the class of the unit of one stage.
  change descLinear B s (leg B (someStage J) 1) = 1
  rw [descLinear_leg, map_one]

private lemma descLinear_mulLin (s : Cocone B) (a b : ColimMod B) :
    descLinear B s (mulLin B a b) = descLinear B s a * descLinear B s b := by
  obtain ⟨i, x, y, rfl, rfl⟩ := exists_leg_pair B a b
  rw [mulLin_leg, descLinear_leg, descLinear_leg, descLinear_leg, map_mul]

/-- The morphism of algebras from `colimAlg B` to the vertex of a cocone `s` over `B`. -/
private noncomputable def toVertex (s : Cocone B) : (colimCocone B).pt ⟶ s.pt :=
  ConcreteCategory.ofHom (C := CommAlgCat.{v} k)
    (AlgHom.ofLinearMap (descLinear B s) (descLinear_one B s)
      (fun a b => descLinear_mulLin B s a b))

private lemma map_toVertex (s : Cocone B) :
    (toModule k).map (toVertex B s) =
      colimit.desc (B ⋙ toModule k) ((toModule k).mapCocone s) := by
  ext x
  rfl

/-- The module colimit of a cocone `s` over `B` is the vertex of `s`, if `s` is a colimit. -/
private lemma isIso_desc_toModule {s : Cocone B} (hs : IsColimit s) :
    IsIso (colimit.desc (B ⋙ toModule k) ((toModule k).mapCocone s)) := by
  have h (i : J) : (colimCocone B).ι.app i ≫ toVertex B s = s.ι.app i := by
    ext x
    exact descLinear_leg B s i x
  have e : hs.desc (colimCocone B) ≫ toVertex B s = 𝟙 _ := by
    apply hs.hom_ext
    intro i
    rw [hs.fac_assoc, h, Category.comp_id]
  refine ⟨(toModule k).map (hs.desc (colimCocone B)), ?_, ?_⟩
  · apply colimit.hom_ext
    intro i
    refine (colimit.ι_desc_assoc _ _ _).trans ?_
    rw [Category.comp_id]
    exact ((toModule k).map_comp (s.ι.app i) (hs.desc (colimCocone B))).symm.trans
      ((congrArg (toModule k).map (hs.fac (colimCocone B) i)).trans (map_colimLeg B i))
  · rw [← map_toVertex B s]
    exact ((toModule k).map_comp (hs.desc (colimCocone B)) (toVertex B s)).symm.trans
      ((congrArg (toModule k).map e).trans ((toModule k).map_id _))

private instance preservesColimitsOfShape_toModule :
    PreservesColimitsOfShape J (toModule.{v} k) where
  preservesColimit {B} :=
    ⟨fun {s} hs => by
      have : IsIso ((colimit.isColimit (B ⋙ toModule k)).desc ((toModule k).mapCocone s)) :=
        isIso_desc_toModule B hs
      exact ⟨IsColimit.ofPointIso (colimit.isColimit (B ⋙ toModule k))⟩⟩

end Colimit

/-- **Sifted colimits of commutative algebras are computed on underlying modules.** For a sifted
small category `J`, the forgetful functor from commutative `k`-algebras to `k`-modules preserves
colimits of shape `J`. -/
instance preservesColimitsOfShape_forget₂AlgCat_comp_forget₂ModuleCat {J : Type v}
    [SmallCategory J] [IsSifted J] :
    PreservesColimitsOfShape J
      (forget₂ (CommAlgCat.{v} k) (AlgCat.{v} k) ⋙
        forget₂ (AlgCat.{v} k) (ModuleCat.{v} k)) :=
  preservesColimitsOfShape_of_natIso (F := toModule.{v} k)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => by simp only [Iso.refl_hom]; rfl))

end CommAlgCat
