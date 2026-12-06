/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.Single
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential

/-!
# Tensor product of a chain complex with a single-degree complex

An `ℕ`-indexed chain complex `K` tensored on the right with the single-degree complex
`(ChainComplex.single₀ C).obj M` concentrated in degree zero is canonically isomorphic to applying
`MonoidalCategory.tensorRight M` degreewise to `K` (`HomologicalComplex.tensorSingle₀Iso`).

## Main declarations

* `HomologicalComplex.tensorSingle₀Iso`: the isomorphism
  `HomologicalComplex.tensorObj K ((ChainComplex.single₀ C).obj M) ≅`
  `((MonoidalCategory.tensorRight M).mapHomologicalComplex (.down ℕ)).obj K`.
* `HomologicalComplex.tensorSingle₀Iso_hom_f`,
  `HomologicalComplex.ιTensorObj_tensorSingle₀Iso_hom_f`, and
  `HomologicalComplex.tensorSingle₀Iso_inv_f`: degreewise component descriptions of the forward
  and inverse maps.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [(curriedTensor C).Additive] [∀ X : C, ((curriedTensor C).obj X).Additive]
  [HasZeroObject C]

/-- Tensoring an `ℕ`-indexed chain complex `K` on the right with a single-degree complex
`single₀ M` is isomorphic to applying `- ⊗ M` degreewise to `K`. -/
def tensorSingle₀Iso (K : ChainComplex C ℕ) (M : C)
    [K.HasTensor ((ChainComplex.single₀ C).obj M)] :
    tensorObj K ((ChainComplex.single₀ C).obj M) ≅
      ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj K :=
  (Hom.isoOfComponents
    (fun k ↦
      { hom := (K.X k ◁ (singleObjXSelf (.down ℕ) 0 M).inv) ≫
          ιTensorObj K ((ChainComplex.single₀ C).obj M) k 0 k (add_zero k)
        inv := mapBifunctorDesc (K₁ := K) (K₂ := (ChainComplex.single₀ C).obj M)
          (F := curriedTensor C) (c := .down ℕ) (A := K.X k ⊗ M) fun p q hpq ↦
          if hq : q = 0 then
            (K.XIsoOfEq (by
              have : p + q = k := hpq
              omega)).hom ⊗ₘ
              (((ChainComplex.single₀ C).obj M).XIsoOfEq hq ≪≫
                singleObjXSelf (.down ℕ) 0 M).hom
          else 0
        hom_inv_id := by
          rw [Category.assoc, ι_mapBifunctorDesc]
          simp
        inv_hom_id := by
          refine mapBifunctor.hom_ext fun p q hpq ↦ ?_
          rw [← Category.assoc, ι_mapBifunctorDesc]
          by_cases hq : q = 0
          · subst hq
            have hp : p = k := by
              have : p + 0 = k := hpq
              omega
            subst hp
            simp [ChainComplex.single₀ObjXSelf]
          · rw [dite_eq_right hq, zero_comp]
            have hz : IsZero (((ChainComplex.single₀ C).obj M).X q) := by
              cases q with
              | zero => exact (hq rfl).elim
              | succ q => exact Limits.isZero_zero _
            exact ((tensorLeft (K.X p)).map_isZero hz).eq_of_src _ _ })
    (fun i j hij ↦ by
      have hi : i = j + 1 := hij.symm
      subst hi
      simp only [Functor.mapHomologicalComplex_obj_d, Category.assoc]
      rw [ιTensorObj_d_of_not_rel_right _ _ (add_zero (j + 1)) hij (by simp) (add_zero j),
        whisker_exchange_assoc]
      simp)).symm

/-- The degree-`k` component of the forward map of `HomologicalComplex.tensorSingle₀Iso`. -/
lemma tensorSingle₀Iso_hom_f (K : ChainComplex C ℕ) (M : C)
    [K.HasTensor ((ChainComplex.single₀ C).obj M)] (k : ℕ) :
    (K.tensorSingle₀Iso M).hom.f k =
      mapBifunctorDesc (K₁ := K) (K₂ := (ChainComplex.single₀ C).obj M)
        (F := curriedTensor C) (c := .down ℕ) (A := K.X k ⊗ M) fun p q hpq ↦
        if hq : q = 0 then
          (K.XIsoOfEq (by
            have : p + q = k := hpq
            omega)).hom ⊗ₘ
            (((ChainComplex.single₀ C).obj M).XIsoOfEq hq ≪≫
              singleObjXSelf (.down ℕ) 0 M).hom
        else 0 := by
  simp [tensorSingle₀Iso]

/-- Restricting the forward map of `HomologicalComplex.tensorSingle₀Iso` to the degree-`(k, 0)`
summand yields the canonical identification of `((single₀ C).obj M).X 0` with `M`. -/
@[reassoc (attr := simp)]
lemma ιTensorObj_tensorSingle₀Iso_hom_f (K : ChainComplex C ℕ) (M : C)
    [K.HasTensor ((ChainComplex.single₀ C).obj M)] (k : ℕ) :
    ιTensorObj K ((ChainComplex.single₀ C).obj M) k 0 k (add_zero k) ≫
        (K.tensorSingle₀Iso M).hom.f k =
      K.X k ◁ (singleObjXSelf (.down ℕ) 0 M).hom := by
  rw [tensorSingle₀Iso_hom_f, ι_mapBifunctorDesc]
  simp [ChainComplex.single₀ObjXSelf]

/-- Restricting the forward map of `HomologicalComplex.tensorSingle₀Iso` to a summand with
`q ≠ 0` gives zero. -/
@[reassoc]
lemma ιTensorObj_tensorSingle₀Iso_hom_f_of_ne (K : ChainComplex C ℕ) (M : C)
    [K.HasTensor ((ChainComplex.single₀ C).obj M)] {p q k : ℕ} (hpq : p + q = k) (hq : q ≠ 0) :
    ιTensorObj K ((ChainComplex.single₀ C).obj M) p q k hpq ≫
        (K.tensorSingle₀Iso M).hom.f k = 0 := by
  rw [tensorSingle₀Iso_hom_f, ι_mapBifunctorDesc]
  exact dite_eq_right hq

/-- The degree-`k` component of the inverse map of `HomologicalComplex.tensorSingle₀Iso`. -/
lemma tensorSingle₀Iso_inv_f (K : ChainComplex C ℕ) (M : C)
    [K.HasTensor ((ChainComplex.single₀ C).obj M)] (k : ℕ) :
    (K.tensorSingle₀Iso M).inv.f k =
      (K.X k ◁ (singleObjXSelf (.down ℕ) 0 M).inv) ≫
        ιTensorObj K ((ChainComplex.single₀ C).obj M) k 0 k (add_zero k) := by
  simp [tensorSingle₀Iso]

end HomologicalComplex
