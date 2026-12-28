/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

/-!
# Čech cochains of a singleton family

After collapsing the product indexed by tuples of covering objects, the cochains of a
single covering object consist of sections on its finite powers. The differential is
the alternating sum of the restrictions along the coordinate-deleting maps. The singleton
index may live in any universe in which the coefficient category has products. If these
sections are further identified with other objects, turning each restriction into a given map,
the differential is the alternating sum of those maps
(`TauCeti.CategoryTheory.singletonCech_d_comp_termIso_trans_hom`).
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

universe w

variable {C A : Type*} [Category* C] [HasFiniteProducts C]
  [Category* A] [Preadditive A] [HasProducts.{w} A]
variable (U : C) (P : Cᵒᵖ ⥤ A)

/-- The singleton Čech term is the presheaf value on the corresponding finite power. -/
def singletonCechTermIso (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{w + 1} ↦ U)).obj P).X n ≅
      P.obj (op (∏ᶜ fun _ : Fin (n + 1) ↦ U)) :=
  cechXIso (fun _ : PUnit.{w + 1} ↦ U) P n ≪≫ productUniqueIso _

/-- The comparison projects to the unique tuple of singleton covering objects. -/
theorem singletonCechTermIso_hom (n : ℕ) :
    (singletonCechTermIso U P n).hom =
      (cechXIso (fun _ : PUnit.{w + 1} ↦ U) P n).hom ≫ Pi.π _ default := by
  rw [singletonCechTermIso, Iso.trans_hom, productUniqueIso_hom]

/-- The coface omitting the `m`-th coordinate of the next finite power. -/
def singletonCechFace {n : ℕ} (m : Fin (n + 2)) :
    (∏ᶜ fun _ : Fin (n + 2) ↦ U) ⟶ (∏ᶜ fun _ : Fin (n + 1) ↦ U) :=
  Pi.lift fun i ↦ Pi.π (fun _ : Fin (n + 2) ↦ U) (m.succAbove i)

/-- The surviving coordinate projections follow the order of the original coordinates. -/
@[reassoc (attr := simp)]
theorem singletonCechFace_π {n : ℕ} (m : Fin (n + 2)) (i : Fin (n + 1)) :
    singletonCechFace U m ≫ Pi.π (fun _ : Fin (n + 1) ↦ U) i =
      Pi.π (fun _ : Fin (n + 2) ↦ U) (m.succAbove i) :=
  Pi.lift_comp_π _ _

/-- The singleton coface is the map of finite powers selecting the coordinates `m.succAbove i`. -/
theorem singletonCechFace_eq_lift {n : ℕ} (m : Fin (n + 2)) :
    singletonCechFace U m = Pi.lift fun i ↦ Pi.π (fun _ : Fin (n + 2) ↦ U) (m.succAbove i) :=
  Pi.hom_ext _ _ fun i ↦ by rw [singletonCechFace_π, Pi.lift_comp_π]

/-- Passing to singleton coordinates takes the Čech differential to the alternating face sum. -/
@[reassoc]
theorem singletonCech_d_comp_termIso_hom (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{w + 1} ↦ U)).obj P).d n (n + 1) ≫
      (singletonCechTermIso U P (n + 1)).hom =
      (singletonCechTermIso U P n).hom ≫
        ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • P.map (singletonCechFace U m).op := by
  rw [Preadditive.comp_sum]
  simp only [singletonCechTermIso_hom]
  rw [cechComplexFunctor_obj_d_comp_cechXIso_hom_π]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Preadditive.comp_zsmul, Category.assoc]
  have htuple : (default : Fin (n + 2) → PUnit.{w + 1}) ∘ m.succAbove = default :=
    Subsingleton.elim _ _
  rw [htuple]
  -- The tuple is constant, so its coordinate-deleting map is the singleton face.
  rfl

/-- If the sections on the finite powers in degrees `n` and `n + 1` are identified with `Y₀` and
`Y₁` so that restriction along the `m`-th coface becomes `δ m`, then in these coordinates the
Čech differential is the alternating sum of the `δ m`. -/
@[reassoc]
theorem singletonCech_d_comp_termIso_trans_hom (n : ℕ) {Y₀ Y₁ : A}
    (e₀ : P.obj (op (∏ᶜ fun _ : Fin (n + 1) ↦ U)) ≅ Y₀)
    (e₁ : P.obj (op (∏ᶜ fun _ : Fin (n + 2) ↦ U)) ≅ Y₁) (δ : Fin (n + 2) → (Y₀ ⟶ Y₁))
    (hδ : ∀ m, P.map (singletonCechFace U m).op ≫ e₁.hom = e₀.hom ≫ δ m) :
    ((cechComplexFunctor (fun _ : PUnit.{w + 1} ↦ U)).obj P).d n (n + 1) ≫
        (singletonCechTermIso U P (n + 1) ≪≫ e₁).hom =
      (singletonCechTermIso U P n ≪≫ e₀).hom ≫
        ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • δ m := by
  rw [Iso.trans_hom, Iso.trans_hom, singletonCech_d_comp_termIso_hom_assoc, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, hδ, ← Preadditive.comp_zsmul, ← Preadditive.comp_sum,
    Category.assoc]

end TauCeti.CategoryTheory
