/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.LooseHom
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Prelax

/-!
# Globular components of tight transformations

A tight transformation whose tight components are identities induces natural transformations
between the functors on globular hom-categories. These are the components of an icon between
the induced functors on loose bicategories. Equality of the object maps is supplied explicitly;
the target hom-category is transported back to the source endpoints. The construction already
works for prelax double functors, and therefore applies to lax, oplax and pseudo double functors.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738, Remark 6.21 (arXiv numbering).
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti.PrelaxTightTrans

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]
  {F G : PrelaxDoubleFunctor D E}

/-- The natural transformation on globular hom-categories induced by a tight transformation
with identity tight components. Equal object maps are identified using `h`. -/
def toHomNatTrans (τ : PrelaxTightTrans F G) (h : ∀ a, F.obj a = G.obj a)
    (hτ : ∀ a, τ.app a = eqToHom (h a)) (a b : D) :
    F.mapHomFunctor a b ⟶
      G.mapHomFunctor a b ⋙ LooseHom.castFunctor (h a).symm (h b).symm where
  app m := LooseHom.globularOfEqToHom (h a) (h b) ((τ.appLoose m).cast (hτ a) (hτ b))
  naturality {m n} α := by
    apply LooseHom.globularOfEqToHom_naturality
    -- Compute both the objects and maps of the induced hom-functors together.
    dsimp only [PrelaxDoubleFunctor.mapHomFunctor]
    have hn := congrArg (Cell.cast · (hτ a) (hτ b)) (τ.naturality_globular α)
    simpa only [cast_vcomp, vcomp_cast_left, vcomp_cast_right] using hn

@[simp]
theorem toHomNatTrans_app (τ : PrelaxTightTrans F G) (h : ∀ a, F.obj a = G.obj a)
    (hτ : ∀ a, τ.app a = eqToHom (h a)) {a b : D} (m : LooseHom a b) :
    (τ.toHomNatTrans h hτ a b).app m =
      LooseHom.globularOfEqToHom (h a) (h b) ((τ.appLoose m).cast (hτ a) (hτ b)) := (rfl)

/-- The induced natural transformation has the same underlying component cells. -/
theorem toHomNatTrans_app_heq (τ : PrelaxTightTrans F G) (h : ∀ a, F.obj a = G.obj a)
    (hτ : ∀ a, τ.app a = eqToHom (h a)) {a b : D} (m : LooseHom a b) :
    (τ.toHomNatTrans h hτ a b).app m ≍ τ.appLoose m :=
  (LooseHom.globularOfEqToHom_heq _ _ _).trans (Cell.cast_heq _ _ _)

/-- A tight transformation with identity tight components is determined by its induced
transformations on hom-categories. -/
theorem ext_of_toHomNatTrans {τ σ : PrelaxTightTrans F G} (h : ∀ a, F.obj a = G.obj a)
    (hτ : ∀ a, τ.app a = eqToHom (h a)) (hσ : ∀ a, σ.app a = eqToHom (h a))
    (heq : ∀ a b, τ.toHomNatTrans h hτ a b = σ.toHomNatTrans h hσ a b) : τ = σ := by
  apply ext' (fun a ↦ (hτ a).trans (hσ a).symm)
  intro a b m
  exact (toHomNatTrans_app_heq τ h hτ m).symm.trans
    ((heq_of_eq (NatTrans.congr_app (heq a b) m)).trans (toHomNatTrans_app_heq σ h hσ m))

/-- Identity tight transformations induce identity transformations on hom-categories,
with the target identified by the right identity law for functor composition. -/
@[simp]
theorem toHomNatTrans_id (F : PrelaxDoubleFunctor D E) (a b : D) :
    (𝟙 F : F ⟶ F).toHomNatTrans (fun _ ↦ rfl) (fun _ ↦ rfl) a b =
      eqToHom (Functor.comp_id (F.mapHomFunctor a b)).symm := by
  apply NatTrans.ext
  funext m
  -- Heterogeneous equality compares the components before the target endpoint transport.
  apply eq_of_heq
  refine (toHomNatTrans_app_heq _ _ _ m).trans ?_
  refine (heq_of_eq (id_appLoose F m)).trans ?_
  refine (heq_of_eq (LooseHom.id_def (F.mapLoose m : LooseHom (F.obj a) (F.obj b))).symm).trans ?_
  exact ((heq_of_eq (CategoryTheory.eqToHom_app
    (Functor.comp_id (F.mapHomFunctor a b)).symm m)).trans
    (eqToHom_heq_id_dom _ _ _)).symm

end TauCeti.PrelaxTightTrans
