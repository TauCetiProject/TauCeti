/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Prod
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Pseudo
public import Mathlib.CategoryTheory.IsoCat

/-!
# Tight transformations into products and hom-category universal property

Given pseudo double categories `D` and `E`, tight transformations into `D × E` are constructed
componentwise (`PrelaxTightTrans.prod'` and `PseudoDoubleFunctor.prodTrans`). Pairing of pseudo
double functors and tight transformations satisfies the projection, uniqueness, and left-whiskering
laws, yielding an isomorphism of categories
`PseudoDoubleFunctor.prodHomIso : IsoCat (PseudoDoubleFunctor K (D × E))`
`  (PseudoDoubleFunctor K D × PseudoDoubleFunctor K E)`.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738; [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2),
  Definition 6.15 and Proposition 6.17 (arXiv numbering).
* M. Grandis and R. Paré, *Limits in double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **40** (1999), no. 3, 162–220, §1.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂ u₃ v₃ w₃ x₃ u₄ v₄ w₄ x₄

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {K : Type u₃} [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  {L : Type u₄} [Category.{v₄} L] [PseudoDoubleCategory.{u₄, v₄, w₄, x₄} L]

/-! ### Pairing of prelax tight transformations -/

namespace PrelaxTightTrans

/-- Pairing of two prelax tight transformations with a common domain into a product pseudo double
category. -/
-- Exposed so `toNatTrans`, `app`, and `appLoose` reduce definitionally.
@[expose] def prod' {F₁ F₂ : PrelaxDoubleFunctor K D} {G₁ G₂ : PrelaxDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) : F₁.prod' G₁ ⟶ F₂.prod' G₂ where
  __ := NatTrans.prod' τ.toNatTrans σ.toNatTrans
  appLoose m := (τ.appLoose m, σ.appLoose m)
  naturality_cell α :=
    PseudoDoubleCategory.Prod.cell_ext (τ.naturality_cell α) (σ.naturality_cell α)

@[simp]
theorem prod'_toNatTrans {F₁ F₂ : PrelaxDoubleFunctor K D} {G₁ G₂ : PrelaxDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) :
    (τ.prod' σ).toNatTrans = NatTrans.prod' τ.toNatTrans σ.toNatTrans := (rfl)

theorem prod'_app {F₁ F₂ : PrelaxDoubleFunctor K D} {G₁ G₂ : PrelaxDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) (a : K) :
    (τ.prod' σ).app a = (τ.app a, σ.app a) := (rfl)

@[simp]
theorem prod'_appLoose {F₁ F₂ : PrelaxDoubleFunctor K D} {G₁ G₂ : PrelaxDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) {a b : K} (m : Loose a b) :
    (τ.prod' σ).appLoose m = (τ.appLoose m, σ.appLoose m) := (rfl)

@[simp]
theorem prod'_id (F : PrelaxDoubleFunctor K D) (G : PrelaxDoubleFunctor K E) :
    PrelaxTightTrans.prod' (𝟙 F) (𝟙 G) = 𝟙 (F.prod' G) :=
  ext' (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)

@[simp]
theorem prod'_comp {F₁ F₂ F₃ : PrelaxDoubleFunctor K D} {G₁ G₂ G₃ : PrelaxDoubleFunctor K E}
    (τ₁ : F₁ ⟶ F₂) (τ₂ : F₂ ⟶ F₃) (σ₁ : G₁ ⟶ G₂) (σ₂ : G₂ ⟶ G₃) :
    PrelaxTightTrans.prod' (τ₁ ≫ τ₂) (σ₁ ≫ σ₂) =
      PrelaxTightTrans.prod' τ₁ σ₁ ≫ PrelaxTightTrans.prod' τ₂ σ₂ :=
  ext' (fun _ ↦ rfl) (fun _ ↦ HEq.rfl)

end PrelaxTightTrans

/-! ### Pairing of tight transformations between pseudo double functors -/

namespace PseudoDoubleFunctor

/-- Pairing of two tight transformations between pseudo double functors with a common domain into
a product pseudo double category. -/
-- Exposed so `toPrelaxTightTrans` reduces definitionally.
@[expose] def prodTrans {F₁ F₂ : PseudoDoubleFunctor K D} {G₁ G₂ : PseudoDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) : F₁.prod' G₁ ⟶ F₂.prod' G₂ where
  __ := τ.toPrelaxTightTrans.prod' σ.toPrelaxTightTrans
  -- The component equations have different dependent cell boundaries until the prelax
  -- pairing is reduced. Product composition and unit cells then compute componentwise.
  mapUnit_compat a := by
    apply PseudoDoubleCategory.Prod.cell_ext
    · dsimp only [vcomp, unitCell, PrelaxTightTrans.prod', NatTrans.prod']
      exact τ.mapUnit_compat a
    · dsimp only [vcomp, unitCell, PrelaxTightTrans.prod', NatTrans.prod']
      exact σ.mapUnit_compat a
  mapComp_compat m n := by
    apply PseudoDoubleCategory.Prod.cell_ext
    · dsimp only [vcomp, PseudoDoubleCategoryStruct.hcomp, PrelaxTightTrans.prod', NatTrans.prod']
      exact τ.mapComp_compat m n
    · dsimp only [vcomp, PseudoDoubleCategoryStruct.hcomp, PrelaxTightTrans.prod', NatTrans.prod']
      exact σ.mapComp_compat m n

@[simp]
theorem prodTrans_toPrelaxTightTrans
    {F₁ F₂ : PseudoDoubleFunctor K D} {G₁ G₂ : PseudoDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) :
    (prodTrans τ σ).toPrelaxTightTrans = τ.toPrelaxTightTrans.prod' σ.toPrelaxTightTrans :=
  (rfl)

theorem prodTrans_app
    {F₁ F₂ : PseudoDoubleFunctor K D} {G₁ G₂ : PseudoDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) (a : K) :
    (prodTrans τ σ).app a = (τ.app a, σ.app a) := (rfl)

@[simp]
theorem prodTrans_appLoose
    {F₁ F₂ : PseudoDoubleFunctor K D} {G₁ G₂ : PseudoDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) {a b : K} (m : Loose a b) :
    (prodTrans τ σ).appLoose m = (τ.appLoose m, σ.appLoose m) := (rfl)

@[simp]
theorem prodTrans_id (F : PseudoDoubleFunctor K D) (G : PseudoDoubleFunctor K E) :
    prodTrans (𝟙 F) (𝟙 G) = 𝟙 (F.prod' G) := by
  apply LaxTightTrans.ext_toPrelax
  exact PrelaxTightTrans.prod'_id F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor

@[simp]
theorem prodTrans_comp
    {F₁ F₂ F₃ : PseudoDoubleFunctor K D} {G₁ G₂ G₃ : PseudoDoubleFunctor K E}
    (τ₁ : F₁ ⟶ F₂) (τ₂ : F₂ ⟶ F₃) (σ₁ : G₁ ⟶ G₂) (σ₂ : G₂ ⟶ G₃) :
    prodTrans (τ₁ ≫ τ₂) (σ₁ ≫ σ₂) = prodTrans τ₁ σ₁ ≫ prodTrans τ₂ σ₂ := by
  apply LaxTightTrans.ext_toPrelax
  exact PrelaxTightTrans.prod'_comp τ₁.toPrelaxTightTrans τ₂.toPrelaxTightTrans
    σ₁.toPrelaxTightTrans σ₂.toPrelaxTightTrans

@[simp]
theorem whiskerRight_prodTrans_fst
    {F₁ F₂ : PseudoDoubleFunctor K D} {G₁ G₂ : PseudoDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) :
    whiskerRight (prodTrans τ σ) (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor =
      eqToHom (prod'_comp_fst F₁ G₁) ≫ τ ≫ eqToHom (prod'_comp_fst F₂ G₂).symm := by
  apply LaxTightTrans.ext_toPrelax
  simp only [whiskerRight_toPrelaxTightTrans, prodTrans_toPrelaxTightTrans,
    comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).symm

@[simp]
theorem whiskerRight_prodTrans_snd
    {F₁ F₂ : PseudoDoubleFunctor K D} {G₁ G₂ : PseudoDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) :
    whiskerRight (prodTrans τ σ) (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor =
      eqToHom (prod'_comp_snd F₁ G₁) ≫ σ ≫ eqToHom (prod'_comp_snd F₂ G₂).symm := by
  apply LaxTightTrans.ext_toPrelax
  simp only [whiskerRight_toPrelaxTightTrans, prodTrans_toPrelaxTightTrans,
    comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).symm

@[simp]
theorem prodTrans_whiskerRight_fst_snd
    {H₁ H₂ : PseudoDoubleFunctor K (D × E)} (ρ : H₁ ⟶ H₂) :
    eqToHom (prod'_comp_fst_snd H₁).symm ≫
      prodTrans
        (whiskerRight ρ (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor)
        (whiskerRight ρ (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor) ≫
      eqToHom (prod'_comp_fst_snd H₂) = ρ := by
  apply LaxTightTrans.ext_toPrelax
  simp only [comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans, prodTrans_toPrelaxTightTrans,
    whiskerRight_toPrelaxTightTrans]
  exact PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Two tight transformations into `D × E` agree if their right whisker composites with `fst` and
`snd` agree. -/
theorem prodTrans_ext {H₁ H₂ : PseudoDoubleFunctor K (D × E)} {ρ₁ ρ₂ : H₁ ⟶ H₂}
    (h₁ : whiskerRight ρ₁ (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor =
      whiskerRight ρ₂ (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor)
    (h₂ : whiskerRight ρ₁ (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor =
      whiskerRight ρ₂ (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor) :
    ρ₁ = ρ₂ := by
  calc
    ρ₁ = eqToHom (prod'_comp_fst_snd H₁).symm ≫
          prodTrans
            (whiskerRight ρ₁ (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor)
            (whiskerRight ρ₁ (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor) ≫
          eqToHom (prod'_comp_fst_snd H₂) :=
        (prodTrans_whiskerRight_fst_snd ρ₁).symm
    _ = eqToHom (prod'_comp_fst_snd H₁).symm ≫
          prodTrans
            (whiskerRight ρ₂ (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor)
            (whiskerRight ρ₂ (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor) ≫
          eqToHom (prod'_comp_fst_snd H₂) := by
        rw [h₁, h₂]
    _ = ρ₂ := prodTrans_whiskerRight_fst_snd ρ₂

@[simp]
theorem whiskerLeft_prodTrans (H : PseudoDoubleFunctor L K)
    {F₁ F₂ : PseudoDoubleFunctor K D} {G₁ G₂ : PseudoDoubleFunctor K E}
    (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂) :
    whiskerLeft H (prodTrans τ σ) =
      eqToHom (comp_prod' H F₁ G₁) ≫
        prodTrans (whiskerLeft H τ) (whiskerLeft H σ) ≫
        eqToHom (comp_prod' H F₂ G₂).symm := by
  apply LaxTightTrans.ext_toPrelax
  simp only [whiskerLeft_toPrelaxTightTrans, prodTrans_toPrelaxTightTrans,
    comp_toPrelaxTightTrans, eqToHom_toPrelaxTightTrans]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)).symm

end PseudoDoubleFunctor

end

/-! ### Universal property as an isomorphism of hom-categories -/

namespace PseudoDoubleFunctor

section ProdHom

variable (K : Type u₃) [Category.{v₃} K] [PseudoDoubleCategory.{u₃, v₃, w₃, x₃} K]
  (D : Type u₁) [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  (E : Type u₂) [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- The functor projecting a pseudo double functor `K ⥤ D × E` and tight transformations to its
pair of components in `D` and `E`. -/
-- Exposed so `obj` and `map` reduce in downstream simp lemmas and hom-category statements.
@[expose] def prodHomFunctor :
    PseudoDoubleFunctor K (D × E) ⥤ PseudoDoubleFunctor K D × PseudoDoubleFunctor K E where
  obj H :=
    (H.comp (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor,
      H.comp (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor)
  map ρ :=
    (whiskerRight ρ (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor,
      whiskerRight ρ (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor)
  map_id H := by ext <;> simp
  map_comp ρ₁ ρ₂ := by ext <;> simp

@[simp]
theorem prodHomFunctor_obj (H : PseudoDoubleFunctor K (D × E)) :
    (prodHomFunctor K D E).obj H =
      (H.comp (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor,
        H.comp (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor) :=
  (rfl)

@[simp]
theorem prodHomFunctor_map {H₁ H₂ : PseudoDoubleFunctor K (D × E)} (ρ : H₁ ⟶ H₂) :
    (prodHomFunctor K D E).map ρ =
      (whiskerRight ρ (StrictPseudoDoubleFunctor.fst D E).toPseudoDoubleFunctor,
        whiskerRight ρ (StrictPseudoDoubleFunctor.snd D E).toPseudoDoubleFunctor) :=
  (rfl)

/-- The functor pairing a pair of pseudo double functors `(F, G)` and tight transformations into
`D × E`. -/
-- Exposed so `obj` and `map` reduce in downstream simp lemmas and hom-category statements.
@[expose] def prodHomInverse :
    PseudoDoubleFunctor K D × PseudoDoubleFunctor K E ⥤ PseudoDoubleFunctor K (D × E) where
  obj p := p.1.prod' p.2
  map α := prodTrans α.1 α.2
  map_id p := prodTrans_id p.1 p.2
  map_comp α β := prodTrans_comp α.1 β.1 α.2 β.2

@[simp]
theorem prodHomInverse_obj (p : PseudoDoubleFunctor K D × PseudoDoubleFunctor K E) :
    (prodHomInverse K D E).obj p = p.1.prod' p.2 := (rfl)

@[simp]
theorem prodHomInverse_map {p q : PseudoDoubleFunctor K D × PseudoDoubleFunctor K E}
    (α : p ⟶ q) :
    (prodHomInverse K D E).map α = prodTrans α.1 α.2 := (rfl)

/-- The binary product universal property of `D × E` as an isomorphism of hom-categories of pseudo
double functors and tight transformations. -/
-- Exposed so `functor` and `inverse` reduce in `DblCat.prodHomIso`.
@[expose] def prodHomIso :
    IsoCat (PseudoDoubleFunctor K (D × E)) (PseudoDoubleFunctor K D × PseudoDoubleFunctor K E) where
  functor := prodHomFunctor K D E
  inverse := prodHomInverse K D E
  unit_eq := by
    refine Functor.ext (fun H ↦ (prod'_comp_fst_snd H).symm) (fun _ _ ρ ↦ ?_)
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
      prodHomFunctor_obj, prodHomFunctor_map, prodHomInverse_obj, prodHomInverse_map]
    exact (prodTrans_whiskerRight_fst_snd ρ).symm
  counit_eq := by
    refine Functor.ext (fun p ↦ by ext <;> simp) (fun _ _ α ↦ ?_)
    apply Prod.ext
    · rw [prod_comp, prod_comp, eqToHom_fst, eqToHom_fst, Functor.id_map]
      dsimp only [Functor.comp_map, Functor.comp_obj, prodHomFunctor_map, prodHomFunctor_obj,
        prodHomInverse_map, prodHomInverse_obj]
      exact whiskerRight_prodTrans_fst α.1 α.2
    · rw [prod_comp, prod_comp, eqToHom_snd, eqToHom_snd, Functor.id_map]
      dsimp only [Functor.comp_map, Functor.comp_obj, prodHomFunctor_map, prodHomFunctor_obj,
        prodHomInverse_map, prodHomInverse_obj]
      exact whiskerRight_prodTrans_snd α.1 α.2

@[simp]
theorem prodHomIso_functor : (prodHomIso K D E).functor = prodHomFunctor K D E := (rfl)

@[simp]
theorem prodHomIso_inverse : (prodHomIso K D E).inverse = prodHomInverse K D E := (rfl)

end ProdHom

end PseudoDoubleFunctor

end TauCeti
