/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor

/-!
# Composition of Čech comparisons

The Čech comparison along functors preserving the products of chart tuples respects
composition. A natural transformation of functors gives the corresponding refinement
of chart covers and restriction map on the composed presheaves.
-/

public section

open CategoryTheory Limits Opposite

universe u v w

namespace TauCeti.CategoryTheory

variable {C D E : Type u} {A : Type w} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Category.{v} A] [HasFiniteProducts C] [HasFiniteProducts D] [HasFiniteProducts E]
  [HasProducts A] [Preadditive A] {ι : Type u}

/-- The comparison of Čech complexes for a composite of functors is the composite of the
comparisons along the factors. -/
theorem cechComplexCompIso_comp_hom (G : C ⥤ D) (H : D ⥤ E) (U : ι → C) (Q : Eᵒᵖ ⥤ A)
    (hG : ∀ (n : ℕ) (a : Fin (n + 1) → ι), IsIso (piComparison G fun j ↦ U (a j)))
    (hH : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsIso (piComparison H fun j ↦ G.obj (U (a j))))
    (hGH : ∀ (n : ℕ) (a : Fin (n + 1) → ι), IsIso (piComparison (G ⋙ H) fun j ↦ U (a j))) :
    (cechComplexCompIso (G ⋙ H) U Q hGH).hom =
      (cechComplexCompIso H (fun i ↦ G.obj (U i)) Q hH).hom ≫
        (cechComplexCompIso G U (H.op ⋙ Q) hG).hom := by
  ext n : 1
  rw [← cancel_mono (cechXIso U ((G ⋙ H).op ⋙ Q) n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, Category.assoc, cechXIso_hom_π]
  erw [cechComplexCompIso_hom_f_π (G ⋙ H) U Q hGH n a,
    cechComplexCompIso_hom_f_π G U (H.op ⋙ Q) hG n a]
  erw [← Category.assoc ((cechComplexCompIso H (fun i ↦ G.obj (U i)) Q hH).hom.f n),
    cechComplexCompIso_hom_f_π H (fun i ↦ G.obj (U i)) Q hH n a]
  let p := Pi.lift fun j ↦ G.map (Pi.π (fun j ↦ U (a j)) j)
  let q := Pi.lift fun j ↦ H.map (Pi.π (fun j ↦ G.obj (U (a j))) j)
  have hpq : (Pi.lift fun j ↦ (G ⋙ H).map (Pi.π (fun j ↦ U (a j)) j)) =
      H.map p ≫ q := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    -- Identify each object of the composite functor with the two successive images.
    change (Pi.lift fun k ↦ H.map (G.map (Pi.π (fun i ↦ U (a i)) k))) ≫
        Pi.π (fun k ↦ H.obj (G.obj (U (a k)))) j =
      (H.map p ≫ q) ≫ Pi.π (fun k ↦ H.obj (G.obj (U (a k)))) j
    simp only [p, q, Category.assoc, Pi.lift_comp_π, ← H.map_comp]
  simp only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op]
  erw [Category.assoc, ← Q.map_comp, ← op_comp]
  exact congrArg (fun φ ↦ Pi.π (fun k : Fin (n + 1) → ι ↦
    Q.obj (op (∏ᶜ fun j ↦ H.obj (G.obj (U (k j)))))) a ≫ Q.map φ.op) hpq

/-- The Čech comparison intertwines a refinement induced by a natural transformation of
functors with the resulting map on the composed presheaves. -/
theorem cechComplexMap_comp_cechComplexCompIso_hom_of_natTrans {G H : C ⥤ D} (α : G ⟶ H)
    (U : ι → C) (Q : Dᵒᵖ ⥤ A)
    (hG : ∀ (n : ℕ) (a : Fin (n + 1) → ι), IsIso (piComparison G fun j ↦ U (a j)))
    (hH : ∀ (n : ℕ) (a : Fin (n + 1) → ι), IsIso (piComparison H fun j ↦ U (a j))) :
    cechComplexMap Q
        (⟨id, fun i ↦ α.app (U i)⟩ :
          FormalCoproduct.mk _ (fun i ↦ G.obj (U i)) ⟶
            FormalCoproduct.mk _ (fun i ↦ H.obj (U i))) ≫
        (cechComplexCompIso G U Q hG).hom =
      (cechComplexCompIso H U Q hH).hom ≫
        (cechComplexFunctor U).map (Functor.whiskerRight (NatTrans.op α) Q) := by
  let ρ : FormalCoproduct.mk _ (fun i ↦ G.obj (U i)) ⟶
      FormalCoproduct.mk _ (fun i ↦ H.obj (U i)) := ⟨id, fun i ↦ α.app (U i)⟩
  ext n : 1
  rw [← cancel_mono (cechXIso U (G.op ⋙ Q) n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, Category.assoc, cechXIso_hom_π]
  erw [cechComplexCompIso_hom_f_π G U Q hG n a,
    cechComplexFunctor_map_f_π U (H.op ⋙ Q) (Functor.whiskerRight (NatTrans.op α) Q) n a]
  erw [← Category.assoc ((cechComplexMap Q ρ).f n),
    cechComplexMap_f_π Q ρ n a,
    ← Category.assoc ((cechComplexCompIso H U Q hH).hom.f n),
    cechComplexCompIso_hom_f_π H U Q hH n a]
  let pG := Pi.lift fun j ↦ G.map (Pi.π (fun i ↦ U (a i)) j)
  let pH := Pi.lift fun j ↦ H.map (Pi.π (fun i ↦ U (a i)) j)
  have hprod :
      pG ≫ Limits.Pi.map (fun j ↦ α.app (U (a j))) =
        α.app (∏ᶜ fun j ↦ U (a j)) ≫ pH := by
    refine Pi.hom_ext _ _ fun j ↦ ?_
    simp only [pH, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π]
    erw [← Category.assoc pG]
    dsimp only [pG]
    erw [Pi.lift_comp_π]
    exact α.naturality _
  simp only [Functor.whiskerRight_app, NatTrans.op_app]
  erw [Category.assoc, Category.assoc, ← Q.map_comp, ← Q.map_comp, ← op_comp, ← op_comp]
  exact congrArg (fun φ ↦ Pi.π (fun k : Fin (n + 1) → ι ↦
    Q.obj (op (∏ᶜ fun j ↦ H.obj (U (k j))))) a ≫ Q.map φ.op) hprod

end TauCeti.CategoryTheory
