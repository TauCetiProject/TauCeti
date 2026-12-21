/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
public import TauCeti.AlgebraicGeometry.AdicThickeningSystem.Basic

/-!
# Formal abelian schemes

An abelian scheme over a formal base is a family of abelian schemes on its thickenings,
identified under restriction. The identifications are isomorphisms of group schemes.
This description allows one to work with families before knowing whether they algebraize.

* `FormalAbelianScheme.evaluation` restricts families and their homomorphisms to a level.
* `FormalAbelianScheme.isoMk` assembles compatible levelwise isomorphisms.
* `FormalAbelianScheme.relativeDimension` records the common fibre dimension on the
  underlying space, allowing different dimensions on different components.
* `FormalAbelianScheme.constantEquivalence` identifies families on a constant system
  with abelian schemes on its base by evaluation at zero.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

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

/-- Homomorphisms on the thickenings commuting with the restriction isomorphisms. -/
structure Hom (A B : FormalAbelianScheme 𝔖) where
  /-- The homomorphism at a given level. -/
  app (n : ℕ) : A.obj n ⟶ B.obj n
  /-- Restriction commutes with the homomorphism. -/
  naturality (n : ℕ) :
    (baseChangeFunctor (𝔖.ι n)).map (app (n + 1)) ≫ (B.iso n).hom =
      (A.iso n).hom ≫ app n

attribute [reassoc (attr := simp)] Hom.naturality

instance : Category (FormalAbelianScheme 𝔖) where
  Hom := Hom
  id A := ⟨fun _ ↦ 𝟙 _, by simp⟩
  comp f g := ⟨fun n ↦ f.app n ≫ g.app n, by simp⟩

variable {A B C : FormalAbelianScheme 𝔖}

/-- Equality of homomorphisms can be checked on the thickenings. -/
@[ext]
theorem hom_ext {f g : A ⟶ B} (h : ∀ n, f.app n = g.app n) : f = g := by
  cases f
  cases g
  congr
  exact funext h

@[simp]
theorem id_app (A : FormalAbelianScheme 𝔖) (n : ℕ) : (𝟙 A : A ⟶ A).app n = 𝟙 (A.obj n) := rfl

@[simp]
theorem comp_app (f : A ⟶ B) (g : B ⟶ C) (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n := rfl

-- The endpoints of mapped arrows must reduce to the levels in evaluation_map.
/-- Evaluate a formal abelian scheme on the `n`-th thickening. -/
@[expose] def evaluation (n : ℕ) : FormalAbelianScheme 𝔖 ⥤ AbelianScheme (𝔖.X n) where
  obj A := A.obj n
  map f := f.app n

@[simp]
theorem evaluation_obj (n : ℕ) (A : FormalAbelianScheme 𝔖) :
    (evaluation n).obj A = A.obj n := (rfl)

@[simp]
theorem evaluation_map (n : ℕ) (f : A ⟶ B) : (evaluation n).map f = f.app n := (rfl)

/-- Compatible isomorphisms at all levels give an isomorphism of formal abelian schemes. -/
def isoMk (e : ∀ n, A.obj n ≅ B.obj n)
    (h : ∀ n, (baseChangeFunctor (𝔖.ι n)).map (e (n + 1)).hom ≫ (B.iso n).hom =
      (A.iso n).hom ≫ (e n).hom) : A ≅ B where
  hom := ⟨fun n ↦ (e n).hom, h⟩
  inv := ⟨fun n ↦ (e n).inv, fun n ↦ by
    rw [← cancel_mono (e n).hom, Category.assoc, ← h, ← Category.assoc,
      ← Functor.map_comp]
    simp⟩
  hom_inv_id := hom_ext fun n ↦ (e n).hom_inv_id
  inv_hom_id := hom_ext fun n ↦ (e n).inv_hom_id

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
  constructor
  · intro hf n
    infer_instance
  · intro h
    exact (isoMk (fun n ↦ asIso (f.app n)) f.naturality).isIso_hom

/-- The fibre dimension on the common space of the thickenings, represented by level zero. -/
def relativeDimension (A : FormalAbelianScheme 𝔖) : 𝔖.X 0 → ℕ :=
  (A.obj 0).relativeDimension

theorem relativeDimension_def (A : FormalAbelianScheme 𝔖) :
    A.relativeDimension = (A.obj 0).relativeDimension := (rfl)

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
  | zero => simp [relativeDimension]
  | succ n ih => rw [AdicThickeningSystem.levelMap_succ, Scheme.Hom.comp_apply,
      relativeDimension_ι, ih]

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
    { app _ := f
      naturality _ := InducedCategory.hom_ext
        ((Functor.mapGrpNatIso Over.pullbackId ≪≫ Functor.mapGrpIdIso).hom.naturality
          (toGrpFunctor.map f)) }
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

@[simp]
theorem const_obj_obj (A : AbelianScheme S) (n : ℕ) :
    (const.obj A).obj n = A := rfl

@[simp]
theorem const_map_app {A B : AbelianScheme S} (f : A ⟶ B) (n : ℕ) :
    (const.map f).app n = f := rfl

/-- The transition isomorphisms of constant families are natural in the abelian scheme. -/
@[reassoc]
theorem const_obj_iso_hom_naturality {A B : AbelianScheme S} (f : A ⟶ B) (n : ℕ) :
    (baseChangeFunctor ((ofScheme.obj S).ι n)).map f ≫ ((const.obj B).iso n).hom =
      ((const.obj A).iso n).hom ≫ f := by
  simpa only [const_map_app] using! (const.map f).naturality n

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

/-- Identify each level over a constant base with level zero by iterating restriction. -/
def levelZeroIso : ∀ n, D.obj n ≅ D.obj 0
  | 0 => Iso.refl _
  | n + 1 => D.stepIso n ≪≫ levelZeroIso n

@[simp]
theorem levelZeroIso_zero : D.levelZeroIso 0 = Iso.refl _ := (rfl)

theorem levelZeroIso_succ (n : ℕ) :
    D.levelZeroIso (n + 1) = D.stepIso n ≪≫ D.levelZeroIso n := (rfl)

/-- Every family over a constant system is isomorphic to the constant family of its
special fibre. -/
def isoConstObjZero : D ≅ (const (S := S)).obj (D.obj 0) :=
  isoMk D.levelZeroIso fun n ↦ by
    -- Each level of ofScheme.obj S reduces to S, and const has the same object at each level.
    refine (const_obj_iso_hom_naturality (S := S) (D.levelZeroIso (n + 1)).hom n).trans ?_
    rw [levelZeroIso_succ]
    -- The composite comparison has hom (stepIso n).hom ≫ (levelZeroIso n).hom.
    calc
      _ = ((((const (S := S)).obj (D.obj (n + 1))).iso n).hom ≫ (D.stepIso n).hom) ≫
          (D.levelZeroIso n).hom := (Category.assoc _ _ _).symm
      _ = _ := by
        rw [stepIso_hom]
        exact congrArg (· ≫ (D.levelZeroIso n).hom)
          ((((const (S := S)).obj (D.obj (n + 1))).iso n).hom_inv_id_assoc (D.iso n).hom)

@[simp]
theorem isoConstObjZero_hom_app (n : ℕ) :
    D.isoConstObjZero.hom.app n = (D.levelZeroIso n).hom := (rfl)

@[simp]
theorem isoConstObjZero_inv_app (n : ℕ) :
    D.isoConstObjZero.inv.app n = (D.levelZeroIso n).inv := (rfl)

/-- Over a constant base every homomorphism is determined by its special fibre. -/
instance : (evaluation (𝔖 := ofScheme.obj S) 0).Faithful where
  map_injective {X Y} f g h := by
    apply hom_ext
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      have he : (baseChangeFunctor ((ofScheme.obj S).ι n)).map (f.app (n + 1)) =
          (baseChangeFunctor ((ofScheme.obj S).ι n)).map (g.app (n + 1)) := by
        rw [← cancel_mono (Y.iso n).hom, f.naturality, g.naturality, ih]
      -- Use S explicitly since the source and target levels both reduce to S.
      apply (cancel_epi (((const (S := S)).obj (X.obj (n + 1))).iso n).hom).mp
      erw [← const_obj_iso_hom_naturality (S := S),
        ← const_obj_iso_hom_naturality (S := S), he]

/-- The comparison with the constant family of the special fibre is natural. -/
def idIsoEvaluationZeroCompConst :
    𝟭 (FormalAbelianScheme (ofScheme.obj S)) ≅ evaluation 0 ⋙ const (S := S) :=
  NatIso.ofComponents isoConstObjZero fun f ↦ by
    apply (evaluation (𝔖 := ofScheme.obj S) 0).map_injective
    -- Both components of the comparison at zero are identities.
    simp only [Functor.id_obj, Functor.id_map, evaluation_map, comp_app, isoConstObjZero_hom_app,
      levelZeroIso_zero, Iso.refl_hom]
    -- The level-zero base of the constant system reduces to S.
    erw [Functor.comp_map, const_map_app, Category.id_comp, Category.comp_id]

@[simp]
theorem idIsoEvaluationZeroCompConst_app :
    idIsoEvaluationZeroCompConst.app D = D.isoConstObjZero := (rfl)

/-- Evaluation at zero over a constant system is an equivalence with abelian schemes
on the base, with inverse the constant family functor. -/
@[expose] def constantEquivalence : FormalAbelianScheme (ofScheme.obj S) ≌ AbelianScheme S where
  functor := evaluation 0
  inverse := const
  unitIso := idIsoEvaluationZeroCompConst
  counitIso := Iso.refl (𝟭 (AbelianScheme S))
  functor_unitIso_comp A := by
    rw [← Iso.app_hom, idIsoEvaluationZeroCompConst_app]
    -- Evaluation lands over (ofScheme.obj S).X 0, definitionally S.
    erw [evaluation_map, isoConstObjZero_hom_app, levelZeroIso_zero, Iso.refl_hom,
      Iso.refl_hom, NatTrans.id_app, Category.id_comp]
    rfl

@[simp]
theorem constantEquivalence_functor :
    (constantEquivalence (S := S)).functor = evaluation 0 := (rfl)

@[simp]
theorem constantEquivalence_inverse :
    (constantEquivalence (S := S)).inverse = const := (rfl)

@[simp]
theorem constantEquivalence_unitIso_app :
    constantEquivalence.unitIso.app D = D.isoConstObjZero := (rfl)

@[simp]
theorem constantEquivalence_counitIso_app (A : AbelianScheme S) :
    constantEquivalence.counitIso.app A = Iso.refl A := (rfl)

end Constant

end FormalAbelianScheme

end TauCeti.AlgebraicGeometry
