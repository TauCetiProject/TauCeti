/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
import TauCeti.Algebra.Module.Projective.FreeComplement
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Free right modules of columns

For a finite type `ι`, the columns `ι → R` form a free right `R`-module `R^ι`, an object of the
category `TauCeti.FiniteProjectiveRight R` of finitely generated projective right `R`-modules. An
invertible matrix `u` over `R` acts on it by `v ↦ u v`, which commutes with right scalar
multiplication, and every automorphism of `R^ι` is of this form for a unique `u`. A block diagonal
matrix acts on `R^(ι ⊕ κ) ≅ R^ι ⊕ R^κ` as the biproduct of its blocks, and reindexing a matrix
conjugates its action by the relabelling of coordinates. Every finitely generated projective right
module is a direct summand of some `Rⁿ`.

## Main definitions

* `TauCeti.FiniteProjectiveRight.free R ι`: the free right module `R^ι` of columns.
* `TauCeti.FiniteProjectiveRight.freeSumIso R ι κ`: the isomorphism `R^ι ⊕ R^κ ≅ R^(ι ⊕ κ)`.
* `TauCeti.FiniteProjectiveRight.freeCongr R e`: the isomorphism `R^ι ≅ R^κ` relabelling the
  coordinates along `e : ι ≃ κ`.
* `TauCeti.FiniteProjectiveRight.autFreeEquiv R ι`: invertible matrices are the automorphisms of
  `R^ι`.

## Main results

* `TauCeti.FiniteProjectiveRight.exists_biprod_iso_free`: every finitely generated projective
  right module is a direct summand of some `Rⁿ`.
* `TauCeti.FiniteProjectiveRight.autFreeEquiv_fromBlocksGL`: a block diagonal matrix acts as the
  biproduct of its blocks.
* `TauCeti.FiniteProjectiveRight.autFreeEquiv_reindexGL`: reindexing a matrix conjugates its
  action by the relabelling of coordinates.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Matrix

namespace TauCeti

universe u

variable {R : Type u} [Ring R]

namespace FiniteProjectiveRight

-- An abbreviation, so that the underlying module of `free R ι` is `ι → R` and its morphisms apply
-- to columns.
variable (R) in
/-- The free right `R`-module `R^ι` of columns, as a finitely generated projective module. -/
abbrev free (ι : Type) [Finite ι] : FiniteProjectiveRight R :=
  ⟨ModuleCat.of Rᵐᵒᵖ (ι → R), by
    have : Module.Finite Rᵐᵒᵖ R := .equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
    have : Module.Free Rᵐᵒᵖ R := .of_equiv (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm
    exact finiteProjectiveModules_iff.2 ⟨inferInstance, inferInstance⟩⟩

variable (R) in
/-- The free module on `ι ⊕ κ` is the biproduct of the free modules on `ι` and on `κ`. -/
def freeSumIso (ι κ : Type) [Finite ι] [Finite κ] : free R ι ⊞ free R κ ≅ free R (ι ⊕ κ) where
  hom := biprod.desc
    (ObjectProperty.homMk (ModuleCat.ofHom ((LinearEquiv.sumArrowLequivProdArrow ι κ Rᵐᵒᵖ R).symm
      ∘ₗ LinearMap.inl Rᵐᵒᵖ (ι → R) (κ → R))))
    (ObjectProperty.homMk (ModuleCat.ofHom ((LinearEquiv.sumArrowLequivProdArrow ι κ Rᵐᵒᵖ R).symm
      ∘ₗ LinearMap.inr Rᵐᵒᵖ (ι → R) (κ → R))))
  inv := biprod.lift (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.funLeft Rᵐᵒᵖ R Sum.inl)))
    (ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.funLeft Rᵐᵒᵖ R Sum.inr)))
  hom_inv_id := by
    -- The goals left by the last `simp` say that the zero vectors of `R^ι` and `R^κ` have zero
    -- coordinates.
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [ModuleCat.ofHom_comp, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
        Category.assoc, biprod.lift_fst, biprod.lift_snd, Category.comp_id, BinaryBicone.inl_fst,
        BinaryBicone.inl_snd, BinaryBicone.inr_fst, BinaryBicone.inr_snd] <;>
      refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (LinearMap.ext fun v ↦ funext fun i ↦ ?_)) <;>
      simp <;> rfl
  inv_hom_id := by
    rw [biprod.lift_desc]
    apply (finiteProjectiveModules Rᵐᵒᵖ).ι.map_injective
    rw [Functor.map_add]
    refine ModuleCat.hom_ext (LinearMap.ext fun (v : ι ⊕ κ → R) ↦ funext fun i ↦ ?_)
    rw [ModuleCat.hom_add, LinearMap.add_apply]
    rcases i with i | i <;> simp

@[reassoc (attr := simp)]
theorem freeSumIso_inv_fst (ι κ : Type) [Finite ι] [Finite κ] :
    (freeSumIso R ι κ).inv ≫ biprod.fst =
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.funLeft Rᵐᵒᵖ R Sum.inl)) :=
  biprod.lift_fst _ _

@[reassoc (attr := simp)]
theorem freeSumIso_inv_snd (ι κ : Type) [Finite ι] [Finite κ] :
    (freeSumIso R ι κ).inv ≫ biprod.snd =
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.funLeft Rᵐᵒᵖ R Sum.inr)) :=
  biprod.lift_snd _ _

variable (R) in
/-- Relabelling the coordinates along `e : ι ≃ κ` identifies the free modules `R^ι` and `R^κ`. -/
def freeCongr {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) : free R ι ≅ free R κ :=
  ObjectProperty.isoMk _ (LinearEquiv.funCongrLeft Rᵐᵒᵖ R e.symm).toModuleIso

@[simp]
theorem freeCongr_hom_hom_hom {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) :
    (freeCongr R e).hom.hom.hom = LinearMap.funLeft Rᵐᵒᵖ R e.symm :=
  (rfl)

@[simp]
theorem freeCongr_inv_hom_hom {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) :
    (freeCongr R e).inv.hom.hom = LinearMap.funLeft Rᵐᵒᵖ R e :=
  (rfl)

/-- Every finitely generated projective right module is a direct summand of some `Rⁿ`. -/
theorem exists_biprod_iso_free (X : FiniteProjectiveRight R) :
    ∃ (Y : FiniteProjectiveRight R) (n : ℕ), Nonempty (X ⊞ Y ≅ free R (Fin n)) := by
  obtain ⟨_, _⟩ := finiteProjectiveModules_iff.1 X.property
  obtain ⟨N, _, _, _, _, n, ⟨e⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin Rᵐᵒᵖ X.obj
  let Y : FiniteProjectiveRight R :=
    ⟨ModuleCat.of Rᵐᵒᵖ N, finiteProjectiveModules_iff.2 ⟨‹_›, ‹_›⟩⟩
  exact ⟨Y, n, ⟨ObjectProperty.isoMk _ ((FiniteProjectiveModules.biprodLinearEquiv X Y).trans
    (e.trans (.piCongrRight fun _ ↦ (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm))).toModuleIso⟩⟩

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable (R ι) in
/-- Invertible matrices are the automorphisms of the free module `R^ι` of columns: `u` acts by
`v ↦ u v`. -/
def autFreeEquiv : GL ι R ≃* Aut (free R ι) where
  toFun u := .of <| ObjectProperty.isoMk _ <| LinearEquiv.toModuleIso <|
    { mulVecBilin R Rᵐᵒᵖ (u : Matrix ι ι R) with
      invFun v := ((u⁻¹ : GL ι R) : Matrix ι ι R) *ᵥ v
      left_inv := fun v ↦ by simp [mulVec_mulVec]
      right_inv := fun v ↦ by simp [mulVec_mulVec] }
  invFun a :=
    let e : (ι → R) ≃ₗ[Rᵐᵒᵖ] (ι → R) :=
      .ofLinearMap a.asIso.hom.hom.hom a.asIso.inv.hom.hom
        (by rw [← ModuleCat.hom_comp, ObjectProperty.isoInv_hom_id_hom, ModuleCat.hom_id])
        (by rw [← ModuleCat.hom_comp, ObjectProperty.isoHom_inv_id_hom, ModuleCat.hom_id])
    { val := Matrix.of fun i j ↦ e.toLinearMap (Pi.single j 1) i
      inv := Matrix.of fun i j ↦ e.symm.toLinearMap (Pi.single j 1) i
      val_inv := ext_of_mulVec_single fun j ↦ by
        rw [← mulVec_mulVec, LinearMap.of_apply_single_mulVec, LinearMap.of_apply_single_mulVec,
          one_mulVec]
        simp
      inv_val := ext_of_mulVec_single fun j ↦ by
        rw [← mulVec_mulVec, LinearMap.of_apply_single_mulVec, LinearMap.of_apply_single_mulVec,
          one_mulVec]
        simp }
  left_inv u := by
    ext i j
    simp
  right_inv a := by
    refine Aut.ext (Iso.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (LinearMap.ext fun v ↦ ?_))))
    -- The matrix of the entries `a (eⱼ) i` acts on columns as `a`.
    exact LinearMap.of_apply_single_mulVec a.asIso.hom.hom.hom v
  map_mul' u v := by
    ext w
    simp

@[simp]
theorem autFreeEquiv_asIso_hom_hom_hom (u : GL ι R) :
    (autFreeEquiv R ι u).asIso.hom.hom.hom = mulVecBilin R Rᵐᵒᵖ (u : Matrix ι ι R) :=
  (rfl)

@[simp]
theorem autFreeEquiv_asIso_inv_hom_hom (u : GL ι R) :
    (autFreeEquiv R ι u).asIso.inv.hom.hom = mulVecBilin R Rᵐᵒᵖ ((u⁻¹ : GL ι R) : Matrix ι ι R) :=
  (rfl)

/-- The `j`-th column of the matrix of an automorphism `a` of `R^ι` is `a eⱼ`. -/
@[simp]
theorem coe_autFreeEquiv_symm_apply (a : Aut (free R ι)) (i j : ι) :
    ((autFreeEquiv R ι).symm a : Matrix ι ι R) i j = a.asIso.hom.hom.hom (Pi.single j 1) i :=
  (rfl)

/-- A block diagonal matrix acts on `R^(ι ⊕ κ) ≅ R^ι ⊕ R^κ` as the biproduct of its blocks. -/
theorem autFreeEquiv_fromBlocksGL (u : GL ι R) (v : GL κ R) :
    (autFreeEquiv R (ι ⊕ κ) (fromBlocksGL (u, v))).asIso =
      (freeSumIso R ι κ).symm ≪≫ biprod.mapIso (autFreeEquiv R ι u).asIso
        (autFreeEquiv R κ v).asIso ≪≫ freeSumIso R ι κ := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom, biprod.mapIso_hom]
  rw [← Category.assoc, ← Iso.comp_inv_eq]
  apply biprod.hom_ext <;>
    simp only [Category.assoc, freeSumIso_inv_fst, freeSumIso_inv_snd, biprod.map_fst,
      biprod.map_snd, freeSumIso_inv_fst_assoc, freeSumIso_inv_snd_assoc] <;>
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (LinearMap.ext fun w ↦ funext fun i ↦ ?_)) <;>
    simp [fromBlocks_mulVec, mulVec, dotProduct]

/-- Reindexing an invertible matrix conjugates its action by the relabelling of coordinates. -/
theorem autFreeEquiv_reindexGL (e : ι ≃ κ) (u : GL ι R) :
    (autFreeEquiv R κ (e.reindexGL R u)).asIso =
      (freeCongr R e).symm ≪≫ (autFreeEquiv R ι u).asIso ≪≫ freeCongr R e := by
  ext1
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Iso.eq_inv_comp]
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun w ↦ funext fun k ↦ ?_))
  have hw : LinearMap.funLeft Rᵐᵒᵖ R e.symm w ∘ e = w := funext fun j ↦ by simp
  simp [submatrix_mulVec_equiv, hw]

end FiniteProjectiveRight

end TauCeti
