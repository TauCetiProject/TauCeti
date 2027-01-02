/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Free.Basic
public import Mathlib.CategoryTheory.Retract
public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Two
import TauCeti.CategoryTheory.Monoidal.EqToHom
import TauCeti.CategoryTheory.Monoidal.Free.TensorPow

/-!
# Tensor powers of the generating object of the Temperley–Lieb category

The object `of n` of the Temperley–Lieb category `TauCeti.TLCat R δ` is the `n`-th tensor power of
`of 1`, and the isomorphisms `tensorPowAddIso` between tensor powers of `of 1` are the transports
along equalities of objects. So a strong monoidal functor sends `of n` to the `n`-th tensor power of
its value on `of 1`, compatibly with the addition of numbers of points. In particular every object
is a tensor word in `of 1` (`TauCeti.TLCat.exists_retract_projectObj`).

If the value on `of 1` is identified with an object `V`, then the value on `of n` is identified with
the `n`-th tensor power of `V` (`CategoryTheory.Functor.temperleyLiebObjIso`), and monoidal natural
transformations are compatible with these identifications
(`CategoryTheory.NatTrans.app_comp_temperleyLiebObjIso_hom`).
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-- The `n`-th tensor power of `of 1` is `of n`. -/
@[simp]
theorem tensorPow_of_one (n : ℕ) : tensorPow (of 1 : TLCat R δ) n = of n := by
  induction n with
  | zero => rw [tensorPow_zero, tensorUnit_eq]
  | succ n ih => rw [tensorPow_succ, ih, tensorObj_of, Nat.add_comm]

/-- **Every object of the Temperley–Lieb category is a retract of a tensor word in `of 1`**: `of n`
is the `n`-th tensor power of `of 1`. This is the hypothesis of the theorems on braidings and
generators, such as `CategoryTheory.BraidedCategory.ext_of_generators`. -/
theorem exists_retract_projectObj (X : TLCat R δ) : ∃ S : FreeMonoidalCategory Unit,
    Nonempty (Retract X (FreeMonoidalCategory.projectObj (fun _ ↦ of 1) S)) :=
  ⟨tensorPow (.of ()) X.as, ⟨.ofIso <| eqToIso <| by
    rw [FreeMonoidalCategory.projectObj_tensorPow, FreeMonoidalCategory.projectObj,
      tensorPow_of_one, of_as]⟩⟩

/-- The multiplication of tensor powers of `of 1` is the transport along the equality of objects. -/
theorem tensorPowAddIso_of_one_hom (m n : ℕ) :
    (tensorPowAddIso (of 1 : TLCat R δ) m n).hom =
      eqToHom (by simp [tensorObj_of, Nat.add_comm]) := by
  -- `tensorPow X 0` is `𝟙_` and `tensorPow X (m + 1)` is `X ⊗ tensorPow X m` by definition, so the
  -- structure morphisms below are transports between the tensor powers.
  induction m with
  | zero => rw [tensorPowAddIso_zero, leftUnitor_hom]
  | succ m ih =>
    rw [tensorPowAddIso_succ_hom, ih, associator_hom, whiskerLeft_eqToHom, eqToHom_trans]

variable {D : Type*} [Category* D] [MonoidalCategory D] (F : TLCat R δ ⥤ D) [F.Monoidal]

/-- A strong monoidal functor sends `of n` to the `n`-th tensor power of its value on `of 1`. -/
noncomputable def mapObjIso (n : ℕ) : F.obj (of n) ≅ tensorPow (F.obj (of 1)) n :=
  F.mapIso (eqToIso (tensorPow_of_one n).symm) ≪≫ F.mapTensorPowIso (of 1) n

theorem mapObjIso_hom (n : ℕ) :
    (mapObjIso F n).hom =
      F.map (eqToHom (tensorPow_of_one n).symm) ≫ (F.mapTensorPowIso (of 1) n).hom := (rfl)

theorem mapObjIso_inv (n : ℕ) :
    (mapObjIso F n).inv =
      (F.mapTensorPowIso (of 1) n).inv ≫ F.map (eqToHom (tensorPow_of_one n)) := (rfl)

/-- For `n = 0` the isomorphism is the inverse unit comparison of `F`. -/
@[simp]
theorem mapObjIso_zero_hom : (mapObjIso F 0).hom = Functor.OplaxMonoidal.η F := by
  rw [mapObjIso_hom, F.mapTensorPowIso_zero]
  -- `of 0` is the unit object and the zeroth tensor power of `of 1` by definition.
  exact (congrArg (· ≫ Functor.OplaxMonoidal.η F) (F.map_id (of 0))).trans (Category.id_comp _)

/-- For `n = 0` the inverse isomorphism is the unit comparison of `F`. -/
@[simp]
theorem mapObjIso_zero_inv : (mapObjIso F 0).inv = Functor.LaxMonoidal.ε F := by
  rw [mapObjIso_inv, F.mapTensorPowIso_zero]
  -- `of 0` is the unit object and the zeroth tensor power of `of 1` by definition.
  exact (congrArg (Functor.LaxMonoidal.ε F ≫ ·) (F.map_id (of 0))).trans (Category.comp_id _)

/-- For `n = 1` the isomorphism is the inverse right unitor of `F.obj (of 1)`. The two sides have
the same target because `tensorPow Y 1` is `Y ⊗ 𝟙_ D` by definition. -/
private theorem mapObjIso_one : mapObjIso F 1 = (ρ_ (F.obj (of 1))).symm := by
  -- `tensorPow Y 1` is `Y ⊗ 𝟙_` by definition, for `Y = of 1` and for `Y = F.obj (of 1)`. The
  -- right unitors are typed with `Y ⊗ 𝟙_` and the other morphisms with `tensorPow Y 1`, so `rw`
  -- does not apply where the two meet, and the equalities are composed as terms.
  have h : (F.mapTensorPowIso (of 1) 1).hom ≫ (ρ_ (F.obj (of 1))).hom = F.map (ρ_ (of 1)).hom :=
    congrArg Iso.hom (F.mapTensorPowIso_one_trans_rightUnitor (of 1))
  refine Iso.ext ((Iso.eq_comp_inv _).mpr ?_ |>.trans (Category.id_comp _))
  rw [mapObjIso_hom, Category.assoc]
  refine (congrArg (F.map (eqToHom (tensorPow_of_one 1).symm) ≫ ·) h).trans ?_
  rw [rightUnitor_hom]
  exact (F.map_comp _ _).symm.trans
    ((congrArg F.map (eqToHom_trans (tensorPow_of_one 1).symm _)).trans (F.map_id (of 1)))

-- In the next two lemmas, `Iso.symm` exchanges `hom` and `inv` by definition.

/-- For `n = 1` the isomorphism is the inverse right unitor of `F.obj (of 1)`. -/
@[simp]
theorem mapObjIso_one_hom : (mapObjIso F 1).hom = (ρ_ (F.obj (of 1))).inv :=
  congrArg Iso.hom (mapObjIso_one F)

/-- For `n = 1` the inverse isomorphism is the right unitor of `F.obj (of 1)`. -/
@[simp]
theorem mapObjIso_one_inv : (mapObjIso F 1).inv = (ρ_ (F.obj (of 1))).hom :=
  congrArg Iso.inv (mapObjIso_one F)

/-- For `n = 2` the isomorphism is the inverse tensor comparison of `F`, after identifying the
second tensor power of `F.obj (of 1)` with `F.obj (of 1) ⊗ F.obj (of 1)`. The two sides have the
same source because `of 2` is `of 1 ⊗ of 1` by definition. -/
@[reassoc]
theorem mapObjIso_two_hom_comp_tensorPowTwoIso_hom :
    (mapObjIso F 2).hom ≫ (tensorPowTwoIso (F.obj (of 1))).hom =
      Functor.OplaxMonoidal.δ F (of 1) (of 1) := by
  -- The identification in `mapObjIso` and the right unitor of `of 1` are transports.
  rw [mapObjIso_hom, Category.assoc, F.mapTensorPowIso_two_hom_comp_tensorPowTwoIso_hom,
    tensorPowTwoIso_hom, rightUnitor_hom, whiskerLeft_eqToHom, ← F.map_comp_assoc,
    eqToHom_trans, eqToHom_refl, F.map_id, Category.id_comp]

/-- For `n = 2` the inverse isomorphism is the tensor comparison of `F`, after identifying the
second tensor power of `F.obj (of 1)` with `F.obj (of 1) ⊗ F.obj (of 1)`. The two sides have the
same target because `of 2` is `of 1 ⊗ of 1` by definition. -/
theorem mapObjIso_two_inv :
    (mapObjIso F 2).inv = (tensorPowTwoIso (F.obj (of 1))).hom ≫
      Functor.LaxMonoidal.μ F (of 1) (of 1) := by
  rw [← cancel_epi (mapObjIso F 2).hom, Iso.hom_inv_id,
    mapObjIso_two_hom_comp_tensorPowTwoIso_hom_assoc]
  -- `of 2` is `of 1 ⊗ of 1` by definition, and `δ_μ` is stated with the latter.
  exact (Functor.Monoidal.δ_μ F (of 1) (of 1)).symm

/-- **The isomorphisms `mapObjIso` are compatible with the addition of numbers of points.** The
transport is along `m + n = n + m`, the order in which `tensorPowAddIso` adds its exponents. -/
@[reassoc]
theorem μ_comp_mapObjIso_hom (m n : ℕ) :
    Functor.LaxMonoidal.μ F (of m) (of n) ≫
        F.map (eqToHom (congrArg of (Nat.add_comm m n))) ≫ (mapObjIso F (n + m)).hom =
      ((mapObjIso F m).hom ⊗ₘ (mapObjIso F n).hom) ≫ (tensorPowAddIso (F.obj (of 1)) m n).hom := by
  have h := F.μ_comp_map_tensorPowAddIso_hom_comp_mapTensorPowIso_hom (of 1) m n
  rw [tensorPowAddIso_of_one_hom] at h
  simp only [mapObjIso_hom]
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← h, Functor.LaxMonoidal.μ_natural_assoc]
  simp only [← F.map_comp_assoc, eqToHom_tensorHom_eqToHom, eqToHom_trans]

/-- The form of `μ_comp_mapObjIso_hom` for the inverse isomorphisms: the multiplication of the
tensor powers of `F.obj (of 1)` corresponds to the tensor comparison of `F`. -/
@[reassoc]
theorem tensorPowAddIso_hom_comp_mapObjIso_inv (m n : ℕ) :
    (tensorPowAddIso (F.obj (of 1)) m n).hom ≫ (mapObjIso F (n + m)).inv ≫
        F.map (eqToHom (congrArg of (Nat.add_comm n m))) =
      ((mapObjIso F m).inv ⊗ₘ (mapObjIso F n).inv) ≫
        Functor.LaxMonoidal.μ F (of m) (of n) := by
  rw [← cancel_epi ((mapObjIso F m).hom ⊗ₘ (mapObjIso F n).hom),
    ← reassoc_of% μ_comp_mapObjIso_hom F m n, Iso.hom_inv_id_assoc, ← F.map_comp,
    eqToHom_trans, eqToHom_refl, F.map_id, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id,
    Iso.hom_inv_id, id_tensorHom_id, Category.id_comp, Category.comp_id]

end TauCeti.TLCat

/-! ### Functors with a prescribed value on one point -/

namespace CategoryTheory

open TauCeti TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R} {D : Type*} [Category* D] [MonoidalCategory D]

namespace Functor

variable (F : TLCat R δ ⥤ D) [F.Monoidal] {V : D} (e : F.obj (of 1) ≅ V)

/-- A strong monoidal functor out of the Temperley–Lieb category whose value on `of 1` is identified
with `V` sends `of n` to the `n`-th tensor power of `V`. -/
noncomputable def temperleyLiebObjIso (n : ℕ) : F.obj (of n) ≅ tensorPow V n :=
  mapObjIso F n ≪≫ tensorPowMapIso e n

theorem temperleyLiebObjIso_hom (n : ℕ) :
    (F.temperleyLiebObjIso e n).hom = (mapObjIso F n).hom ≫ tensorPowMap e.hom n := by
  rw [temperleyLiebObjIso, Iso.trans_hom, tensorPowMapIso_hom]

theorem temperleyLiebObjIso_inv (n : ℕ) :
    (F.temperleyLiebObjIso e n).inv = tensorPowMap e.inv n ≫ (mapObjIso F n).inv := by
  rw [temperleyLiebObjIso, Iso.trans_inv, tensorPowMapIso_inv]

end Functor

/-- A monoidal natural transformation compatible with the identifications of the values on `of 1`
with `V` is compatible with the identifications of the values on `of n` with the tensor powers of
`V`. -/
@[reassoc]
theorem NatTrans.app_comp_temperleyLiebObjIso_hom {F G : TLCat R δ ⥤ D} [F.Monoidal] [G.Monoidal]
    {V : D} {e : F.obj (of 1) ≅ V} {e' : G.obj (of 1) ≅ V} (τ : F ⟶ G) [τ.IsMonoidal]
    (h : τ.app (of 1) ≫ e'.hom = e.hom) (n : ℕ) :
    τ.app (of n) ≫ (G.temperleyLiebObjIso e' n).hom = (F.temperleyLiebObjIso e n).hom := by
  simp only [Functor.temperleyLiebObjIso_hom, mapObjIso_hom, Category.assoc, ← h,
    tensorPowMap_comp]
  rw [← τ.naturality_assoc, NatTrans.app_tensorPow_comp_mapTensorPowIso_hom_assoc]

end CategoryTheory
