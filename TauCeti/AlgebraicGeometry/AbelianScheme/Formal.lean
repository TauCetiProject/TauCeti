/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Basic

import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.CommSq

/-!
# Formal abelian schemes

An abelian scheme over a formal base is a family of abelian schemes on its thickenings,
identified under restriction. The identifications are isomorphisms of group schemes.
This description allows one to work with families before knowing whether they algebraize.

The carrier, compatible morphisms and levelwise isomorphism API are modelled on
`TauCeti.AlgebraicGeometry.AdicThickeningSystem.CoherentFormalModule.Basic`
(commit `a7f30d197acefcfed586bd839e3074df92efa21e`).

* `FormalAbelianScheme.evaluation` restricts families and their homomorphisms to a level.
* `FormalAbelianScheme.isoMk` assembles compatible levelwise isomorphisms.
* `FormalAbelianScheme.relativeDimension` records the common fibre dimension on the
  underlying space, allowing different dimensions on different components.
* `FormalAbelianScheme.ofConstant` identifies families on a constant system
  with abelian schemes on its base by evaluation at zero.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti.AlgebraicGeometry

open AbelianScheme

/-- An abelian scheme on each thickening, with specified identifications on restriction
to the preceding thickening. -/
structure FormalAbelianScheme (𝔖 : AdicThickeningSystem.{u}) where
  /-- The abelian scheme on the `n`-th thickening. -/
  obj (n : ℕ) : AbelianScheme (𝔖.X n)
  /-- Restriction of the next level recovers this one as a group scheme. -/
  iso (n : ℕ) : (baseChangeFunctor (𝔖.ι n)).obj (obj (n + 1)) ≅ obj n

namespace FormalAbelianScheme

variable {𝔖 : AdicThickeningSystem.{u}}

-- The inserter structure map has source given by these component pullbacks.
/-- Restrict each successor to the preceding thickening. -/
@[expose] def restriction (𝔖 : AdicThickeningSystem.{u}) :
    (∀ n, AbelianScheme (𝔖.X n)) ⥤ (∀ n, AbelianScheme (𝔖.X n)) :=
  Functor.pi' fun n ↦ Pi.eval (fun i ↦ AbelianScheme (𝔖.X i)) (n + 1) ⋙
    baseChangeFunctor (𝔖.ι n)

@[simp]
theorem restriction_obj (X : ∀ i, AbelianScheme (𝔖.X i)) (n : ℕ) :
    ((restriction 𝔖).obj X) n = (baseChangeFunctor (𝔖.ι n)).obj (X (n + 1)) := (rfl)

@[simp]
theorem restriction_map {X Y : ∀ i, AbelianScheme (𝔖.X i)} (f : X ⟶ Y) (n : ℕ) :
    ((restriction 𝔖).map f) n = (baseChangeFunctor (𝔖.ι n)).map (f (n + 1)) := (rfl)

-- Evaluation needs the underlying objects of the inserter to reduce to the given levels.
/-- Regard the transition isomorphisms as the structure map of an inserter. -/
@[expose] def toInserter (A : FormalAbelianScheme 𝔖) :
    Inserter (restriction 𝔖) (𝟭 _) where
  obj := A.obj
  hom n := (A.iso n).hom

@[simp]
theorem toInserter_obj (A : FormalAbelianScheme 𝔖) : A.toInserter.obj = A.obj := (rfl)

@[simp]
theorem toInserter_hom (A : FormalAbelianScheme 𝔖) (n : ℕ) :
    A.toInserter.hom n = (A.iso n).hom := (rfl)

/-- Homomorphisms commuting with the restriction isomorphisms. -/
abbrev Hom (A B : FormalAbelianScheme 𝔖) : Type _ :=
  InducedCategory.Hom (F := toInserter) A B

instance : Category (FormalAbelianScheme 𝔖) where
  __ := (inferInstance : Category (InducedCategory _ (toInserter (𝔖 := 𝔖))))
  Hom := Hom

variable {A B C : FormalAbelianScheme 𝔖}

/-- The homomorphism at a given level. -/
def Hom.app (f : A ⟶ B) (n : ℕ) : A.obj n ⟶ B.obj n := f.hom.hom n

-- The exposed constant functor computes its maps using this constructor.
/-- Assemble a homomorphism from a compatible family of homomorphisms. -/
@[expose] def Hom.mk (app : ∀ n, A.obj n ⟶ B.obj n)
    (h : ∀ n, (baseChangeFunctor (𝔖.ι n)).map (app (n + 1)) ≫ (B.iso n).hom =
      (A.iso n).hom ≫ app n) : A ⟶ B :=
  InducedCategory.homMk ⟨app, funext h⟩

@[simp]
theorem Hom.mk_app (app : ∀ n, A.obj n ⟶ B.obj n) (h) (n : ℕ) :
    (Hom.mk app h).app n = app n := (rfl)

/-- Restriction commutes with the homomorphism. -/
@[reassoc (attr := simp)]
theorem Hom.naturality (f : A ⟶ B) (n : ℕ) :
    (baseChangeFunctor (𝔖.ι n)).map (f.app (n + 1)) ≫ (B.iso n).hom =
      (A.iso n).hom ≫ f.app n :=
  congrFun (Inserter.comm f.hom) n

/-- Equality of homomorphisms can be checked on the thickenings. -/
@[ext]
theorem hom_ext {f g : A ⟶ B} (h : ∀ n, f.app n = g.app n) : f = g := by
  exact InducedCategory.hom_ext (Inserter.hom_ext (funext h))

@[simp]
theorem id_app (A : FormalAbelianScheme 𝔖) (n : ℕ) : (𝟙 A : A ⟶ A).app n = 𝟙 (A.obj n) := (rfl)

@[simp]
theorem comp_app (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n := (rfl)

-- The endpoints of mapped arrows must reduce to the levels in evaluation_map.
/-- Evaluate a formal abelian scheme on the `n`-th thickening. -/
@[expose] def evaluation (n : ℕ) : FormalAbelianScheme 𝔖 ⥤ AbelianScheme (𝔖.X n) :=
  inducedFunctor toInserter ⋙ Inserter.proj _ _ ⋙ Pi.eval _ n

@[simp]
theorem evaluation_obj (n : ℕ) (A : FormalAbelianScheme 𝔖) :
    (evaluation n).obj A = A.obj n := (rfl)

@[simp]
theorem evaluation_map (n : ℕ) (f : A ⟶ B) : (evaluation n).map f = f.app n := (rfl)

/-- Compatible isomorphisms at all levels give an isomorphism of formal abelian schemes. -/
def isoMk (e : ∀ n, A.obj n ≅ B.obj n)
    (h : ∀ n, (baseChangeFunctor (𝔖.ι n)).map (e (n + 1)).hom ≫ (B.iso n).hom =
      (A.iso n).hom ≫ (e n).hom) : A ≅ B :=
  InducedCategory.isoMk (Inserter.mkIso (Pi.isoMk e) (funext h))

@[simp]
theorem isoMk_hom_app (e : ∀ n, A.obj n ≅ B.obj n) (h) (n : ℕ) :
    (isoMk e h).hom.app n = (e n).hom := (rfl)

@[simp]
theorem isoMk_inv_app (e : ∀ n, A.obj n ≅ B.obj n) (h) (n : ℕ) :
    (isoMk e h).inv.app n = (e n).inv := (rfl)

instance isIso_app_of_isIso (f : A ⟶ B) [IsIso f] (n : ℕ) : IsIso (f.app n) :=
  ((evaluation n).mapIso (asIso f)).isIso_hom

@[reassoc (attr := simp)]
theorem hom_inv_id_app (e : A ≅ B) (n : ℕ) :
    e.hom.app n ≫ e.inv.app n = 𝟙 (A.obj n) := by
  rw [← comp_app, e.hom_inv_id, id_app]

@[reassoc (attr := simp)]
theorem inv_hom_id_app (e : A ≅ B) (n : ℕ) :
    e.inv.app n ≫ e.hom.app n = 𝟙 (B.obj n) := by
  rw [← comp_app, e.inv_hom_id, id_app]

@[simp]
theorem inv_app (f : A ⟶ B) [IsIso f] (n : ℕ) :
    (inv f).app n = inv (f.app n) :=
  (evaluation n).map_inv f

/-- A formal homomorphism is invertible exactly when it is invertible at every level. -/
theorem isIso_iff_forall_isIso_app (f : A ⟶ B) : IsIso f ↔ ∀ n, IsIso (f.app n) := by
  exact (isIso_iff_of_reflects_iso (C := InducedCategory _ (toInserter (𝔖 := 𝔖))) f
    (inducedFunctor toInserter)).symm.trans
      ((Inserter.isIso_iff _ _ f.hom).trans (isIso_pi_iff f.hom.hom))

/-- The fibre dimension on the common space of the thickenings, represented by level zero. -/
def relativeDimension (A : FormalAbelianScheme 𝔖) : 𝔖.X 0 → ℕ :=
  (A.obj 0).relativeDimension

/-- The dimension function is the one on the level-zero abelian scheme. -/
theorem relativeDimension_def (A : FormalAbelianScheme 𝔖) :
    A.relativeDimension = (A.obj 0).relativeDimension := by
  rfl

/-- Compute the fibre dimension at a point of level zero. -/
@[simp]
theorem relativeDimension_apply (A : FormalAbelianScheme 𝔖) (x : 𝔖.X 0) :
    A.relativeDimension x = (A.obj 0).relativeDimension x :=
  congrFun A.relativeDimension_def x

/-- The relative dimension is locally constant even for a non-Noetherian formal base. -/
theorem isLocallyConstant_relativeDimension (A : FormalAbelianScheme 𝔖) :
    IsLocallyConstant A.relativeDimension :=
  (A.obj 0).isLocallyConstant_relativeDimension

/-- The transition thickening preserves fibre dimensions. -/
@[simp]
theorem relativeDimension_ι (A : FormalAbelianScheme 𝔖) (n : ℕ) (x : 𝔖.X n) :
    (A.obj (n + 1)).relativeDimension (𝔖.ι n x) = (A.obj n).relativeDimension x := by
  rw [← relativeDimension_baseChange]
  exact congrFun (AbelianScheme.relativeDimension_eq_of_iso
    (A := (A.obj (n + 1)).baseChange (𝔖.ι n)) (B := A.obj n)
    (toOverFunctor.mapIso (A.iso n))) x

/-- Every level computes the same function on the common space. -/
@[simp]
theorem relativeDimension_levelMap (A : FormalAbelianScheme 𝔖) (n : ℕ) (x : 𝔖.X 0) :
    (A.obj n).relativeDimension (𝔖.levelMap n x) = A.relativeDimension x := by
  induction n with
  | zero => simp
  | succ n ih => rw [AdicThickeningSystem.levelMap_succ, Scheme.Hom.comp_apply,
      relativeDimension_ι, ih]

/-- Isomorphic formal abelian schemes have equal relative dimension. -/
theorem relativeDimension_eq_of_iso (e : A ≅ B) :
    A.relativeDimension = B.relativeDimension := by
  funext x
  rw [← A.relativeDimension_levelMap 0, ← B.relativeDimension_levelMap 0]
  exact congrFun (AbelianScheme.relativeDimension_eq_of_iso
    (A := A.obj 0) (B := B.obj 0) (toOverFunctor.mapIso ((evaluation 0).mapIso e))) _

/-- Read the dimension at an arbitrary point of a thickening via the common space. -/
theorem relativeDimension_obj (A : FormalAbelianScheme 𝔖) (n : ℕ) (x : 𝔖.X n) :
    (A.obj n).relativeDimension x = A.relativeDimension ((𝔖.homeomorphLevel n).symm x) := by
  rw [← A.relativeDimension_levelMap n, ← AdicThickeningSystem.homeomorphLevel_apply,
    Homeomorph.apply_symm_apply]

section Constant

open AdicThickeningSystem

variable {S : Scheme.{u}}

-- The objects must reduce to their given carriers for const_map_app.
/-- The constant family on the constant system. Its restriction is the canonical
identification of pullback along the identity with the original group scheme. -/
@[expose] def const : AbelianScheme S ⥤ FormalAbelianScheme (ofScheme.obj S) where
  obj A :=
    { obj _ := A
      iso _ := InducedCategory.isoMk
        ((Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso).app (Grp.mk A.toOver)) }
  map f :=
    Hom.mk (fun _ ↦ f) fun _ ↦ InducedCategory.hom_ext
        ((Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso).hom.naturality
          (toGrpFunctor.map f))
  map_id _ := hom_ext fun _ ↦ (rfl)
  map_comp _ _ := hom_ext fun _ ↦ (rfl)

@[simp]
theorem const_obj_obj (A : AbelianScheme S) (n : ℕ) :
    (const.obj A).obj n = A := (rfl)

@[simp]
theorem const_map_app {A B : AbelianScheme S} (f : A ⟶ B) (n : ℕ) :
    (const.map f).app n = f := (rfl)

/-- The transition isomorphisms of constant families are natural in the abelian scheme. -/
@[reassoc, simp]
theorem const_obj_iso_hom_naturality {A B : AbelianScheme S} (f : A ⟶ B) (n : ℕ) :
    (baseChangeFunctor ((ofScheme.obj S).ι n)).map f ≫ ((const.obj B).iso n).hom =
      ((const.obj A).iso n).hom ≫ f := by
  exact (const.map f).naturality n

/-- The transition of a constant family is Mathlib's identity comparison on group objects. -/
theorem const_obj_iso (A : AbelianScheme S) (n : ℕ) :
    ((const.obj A).iso n) = InducedCategory.isoMk
      ((Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso).app (Grp.mk A.toOver)) :=
  (rfl)

@[simp]
theorem relativeDimension_const (A : AbelianScheme S) :
    (const.obj A).relativeDimension = A.relativeDimension :=
  (rfl)

variable (D : FormalAbelianScheme (ofScheme.obj S))

/-- The transition between successive levels over a constant base, after identifying
pullback along the identity with the original abelian scheme. -/
def stepIso (n : ℕ) : D.obj (n + 1) ≅ D.obj n :=
  (((const (S := S)).obj (D.obj (n + 1))).iso n).symm ≪≫ D.iso n

@[simp]
theorem stepIso_hom (n : ℕ) :
    (D.stepIso n).hom = (((const (S := S)).obj (D.obj (n + 1))).iso n).inv ≫ (D.iso n).hom :=
  (rfl)

@[simp]
theorem stepIso_inv (n : ℕ) :
    (D.stepIso n).inv = (D.iso n).inv ≫ (((const (S := S)).obj (D.obj (n + 1))).iso n).hom :=
  (rfl)

private def tower : ℕᵒᵖ ⥤ Core (AbelianScheme S) :=
  Functor.ofOpSequence (X := fun n ↦ Core.mk (D.obj n : AbelianScheme S))
    (fun n ↦ CoreHom.mk (D.stepIso n))

/-- Identify each level over a constant base with level zero by iterating restriction. -/
def levelZeroIso (n : ℕ) : D.obj n ≅ D.obj 0 :=
  (D.tower.map (homOfLE (Nat.zero_le n)).op).iso

@[simp]
theorem levelZeroIso_zero : D.levelZeroIso 0 = Iso.refl _ := (rfl)

@[simp]
theorem levelZeroIso_succ (n : ℕ) :
    D.levelZeroIso (n + 1) = D.stepIso n ≪≫ D.levelZeroIso n := by
  have h := D.tower.map_comp (homOfLE (n.le_add_right 1)).op (homOfLE (Nat.zero_le n)).op
  simp only [tower, Functor.ofOpSequence_map_homOfLE_succ] at h
  -- The composite in ℕᵒᵖ reduces to the arrow from n + 1 to zero by proof irrelevance.
  -- Composition in the core projects to transitivity of the underlying isomorphisms.
  exact (congrArg CoreHom.iso h).trans (coreCategory_comp_iso _ _)

private theorem stepIso_naturality {X Y : FormalAbelianScheme (ofScheme.obj S)}
    (f : X ⟶ Y) (n : ℕ) :
    (X.stepIso n).hom ≫ f.app n = f.app (n + 1) ≫ (Y.stepIso n).hom := by
  -- Paste the inverse identity-pullback square above the restriction square.
  have h := CommSq.mk (const_obj_iso_hom_naturality (S := S) (f.app (n + 1)) n)
  rw [stepIso_hom, stepIso_hom]
  exact (h.vert_inv.vert_comp (CommSq.mk (f.naturality n))).w.symm

private def towerMap {X Y : FormalAbelianScheme (ofScheme.obj S)} (f : X ⟶ Y) :
    X.tower ⋙ Core.inclusion _ ⟶ Y.tower ⋙ Core.inclusion _ :=
  NatTrans.ofOpSequence (fun n ↦ f.app n) fun n ↦ by
    simp only [Functor.comp_map, tower, Functor.ofOpSequence_map_homOfLE_succ]
    -- The inclusion sends CoreHom.mk e to e.hom.
    exact stepIso_naturality f n

/-- Identifying each level with level zero commutes with homomorphisms of families. -/
@[reassoc, simp]
theorem levelZeroIso_hom_naturality {X Y : FormalAbelianScheme (ofScheme.obj S)}
    (f : X ⟶ Y) (n : ℕ) :
    (X.levelZeroIso n).hom ≫ f.app 0 = f.app n ≫ (Y.levelZeroIso n).hom := by
  -- The sequence transformation has components f.app, and inclusion takes the
  -- isomorphism along the arrow to zero to its forward map.
  exact (towerMap f).naturality (homOfLE (Nat.zero_le n)).op

/-- Every family over a constant system is isomorphic to the constant family of its
special fibre. -/
def isoConstObjZero : D ≅ (const (S := S)).obj (D.obj 0) :=
  isoMk D.levelZeroIso fun n ↦ by
    refine (const_obj_iso_hom_naturality (S := S) (D.levelZeroIso (n + 1)).hom n).trans ?_
    rw [levelZeroIso_succ, Iso.trans_hom (D.stepIso n) (D.levelZeroIso n), stepIso_hom]
    -- Each level reduces to S, so reassociate in the category over S.
    exact (Iso.eq_inv_comp (((const (S := S)).obj (D.obj (n + 1))).iso n)).mp
      (Category.assoc _ _ _)

@[simp]
theorem isoConstObjZero_hom_app (n : ℕ) :
    D.isoConstObjZero.hom.app n = (D.levelZeroIso n).hom := (rfl)

@[simp]
theorem isoConstObjZero_inv_app (n : ℕ) :
    D.isoConstObjZero.inv.app n = (D.levelZeroIso n).inv := (rfl)

/-- The comparison with the constant family of the special fibre is natural. -/
def idIsoEvaluationZeroCompConst :
    𝟭 (FormalAbelianScheme (ofScheme.obj S)) ≅ evaluation 0 ⋙ const (S := S) :=
  NatIso.ofComponents isoConstObjZero fun {X Y} f ↦ hom_ext fun n ↦ by
    -- The composite evaluates at zero and takes the constant map, whose every component
    -- is f.app 0. This reduces because the constant base has (ofScheme.obj S).X 0 = S.
    change (f ≫ Y.isoConstObjZero.hom).app n =
      (X.isoConstObjZero.hom ≫ (const (S := S)).map (f.app 0)).app n
    rw [comp_app, comp_app, isoConstObjZero_hom_app, isoConstObjZero_hom_app]
    exact (levelZeroIso_hom_naturality f n).symm

@[simp]
theorem idIsoEvaluationZeroCompConst_app :
    idIsoEvaluationZeroCompConst.app D = D.isoConstObjZero := (rfl)

private theorem evaluation_zero_map_isoConstObjZero_hom :
    (evaluation 0).map D.isoConstObjZero.hom = 𝟙 (D.obj 0 : AbelianScheme S) := by
  rw [evaluation_map, isoConstObjZero_hom_app, levelZeroIso_zero, Iso.refl_hom]

/-- Evaluation at zero over a constant system is an equivalence with abelian schemes
on the base, with inverse the constant family functor. -/
@[expose] def ofConstant : FormalAbelianScheme (ofScheme.obj S) ≌ AbelianScheme S where
  functor := evaluation 0
  inverse := const
  unitIso := idIsoEvaluationZeroCompConst
  counitIso := Iso.refl (𝟭 (AbelianScheme S))
  functor_unitIso_comp A := by
    rw [← Iso.app_hom, idIsoEvaluationZeroCompConst_app]
    -- The counit is the identity on the common base S.
    exact (Category.comp_id _).trans A.evaluation_zero_map_isoConstObjZero_hom

instance evaluationZeroIsEquivalence : (evaluation (𝔖 := ofScheme.obj S) 0).IsEquivalence :=
  (ofConstant (S := S)).isEquivalence_functor

instance constIsEquivalence : (const (S := S)).IsEquivalence :=
  (ofConstant (S := S)).isEquivalence_inverse

@[simp]
theorem ofConstant_functor :
    (ofConstant (S := S)).functor = evaluation 0 := (rfl)

@[simp]
theorem ofConstant_inverse :
    (ofConstant (S := S)).inverse = const := (rfl)

@[simp]
theorem ofConstant_unitIso_app :
    ofConstant.unitIso.app D = D.isoConstObjZero := (rfl)

@[simp]
theorem ofConstant_counitIso_app (A : AbelianScheme S) :
    ofConstant.counitIso.app A = Iso.refl A := (rfl)

end Constant

end FormalAbelianScheme

end TauCeti.AlgebraicGeometry
