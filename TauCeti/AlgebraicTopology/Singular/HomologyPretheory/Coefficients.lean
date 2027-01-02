/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.HomologyPretheory

/-!
# Change of coefficients as a morphism of singular homology pretheories

A coefficient map acts on spaces and pairs, preserving the comparison with the
empty subspace and all connecting morphisms.
-/

public section
noncomputable section

open CategoryTheory Limits

universe w v u

namespace TopPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R S : A} (φ : R ⟶ S)

/-- The change of coefficients as a morphism of singular homology pretheories. -/
@[expose]
def singularHomologyPretheoryMap :
    singularHomologyPretheory.{w} R ⟶ singularHomologyPretheory.{w} S where
  hom n := (AlgebraicTopology.singularHomologyFunctor A n).map φ
  homₚ n :=
    { app := fun P ↦ eqToHom (singularHomologyFunctor_obj P R n) ≫
        P.singularHomologyCoefficientMap φ n ≫ eqToHom (singularHomologyFunctor_obj P S n).symm
      naturality := by
        intro P Q f
        dsimp only [singularHomologyPretheory]
        rw [singularHomologyFunctor_map, singularHomologyFunctor_map]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          singularHomologyMap_singularHomologyCoefficientMap_assoc] }
  iso_comm n := by
    ext X
    erw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
      singularHomologyPretheory_iso, singularHomologyPretheory_iso]
    dsimp only
    rw [singularHomologyInclIso_hom_app, singularHomologyInclIso_hom_app]
    erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) ((toSSetPair.obj (incl.obj X)).homologyπ_coefficient_naturality φ n).symm
  w n m := by
    by_cases h : m + 1 = n
    · apply NatTrans.ext
      funext P
      rw [singularHomologyPretheory_δ R n m h, singularHomologyPretheory_δ S n m h]
      erw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app]
      dsimp only
      rw [singularHomologyδNatTrans_app, singularHomologyδNatTrans_app]
      erw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.comp_id]
      dsimp only [singularHomologyPretheory]
      simp only [Category.assoc]
      erw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        singularHomologyδ_coefficient_naturality]
      rfl
    · rw [HomologyPretheory.shape_δ _ n m h, HomologyPretheory.shape_δ _ n m h,
        Limits.zero_comp, Limits.comp_zero]

/-- The absolute component is the coefficient morphism in singular homology. -/
@[simp]
lemma singularHomologyPretheoryMap_hom (n : ℕ) :
    (singularHomologyPretheoryMap.{w} φ).hom n =
      (AlgebraicTopology.singularHomologyFunctor A n).map φ := rfl

/-- After identifying relative homology, the relative component is induced by
the same coefficient morphism on the chains of the pair. -/
lemma singularHomologyPretheoryMap_homₚ_app (n : ℕ) (P : TopPair.{w}) :
    ((singularHomologyPretheoryMap φ).homₚ n).app P =
      eqToHom (singularHomologyFunctor_obj P R n) ≫ P.singularHomologyCoefficientMap φ n ≫
        eqToHom (singularHomologyFunctor_obj P S n).symm := rfl

/-- The relative components determine a morphism of homology pretheories. -/
theorem HomologyPretheory.hom_ext_relative {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι : Type*} {c : ComplexShape ι} {X Y : HomologyPretheory.{w} C c} {f g : X ⟶ Y}
    (h : ∀ i P, (f.homₚ i).app P = (g.homₚ i).app P) : f = g := by
  have he (i : ι) : f.homₚ i = g.homₚ i := NatTrans.ext (funext (h i))
  refine HomologyPretheory.Hom.ext (funext he) ?_
  funext i
  rw [← iso_homₚ_inv_hom f i, ← iso_homₚ_inv_hom g i, he]

/-- Singular homology as a functor of its coefficients valued in pretheories. -/
@[expose]
def singularHomologyPretheoryFunctor :
    A ⥤ HomologyPretheory.{w} A (ComplexShape.down ℕ) where
  obj N := singularHomologyPretheory N
  map f := singularHomologyPretheoryMap f
  map_id N := by
    apply HomologyPretheory.hom_ext_relative
    intro n P
    rw [singularHomologyPretheoryMap_homₚ_app, singularHomologyCoefficientMap_id,
      Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl
  map_comp f g := by
    apply HomologyPretheory.hom_ext_relative
    intro n P
    rw [singularHomologyPretheoryMap_homₚ_app, singularHomologyCoefficientMap_comp]
    simp only [HomologyPretheory.comp_homₚ, NatTrans.comp_app,
      singularHomologyPretheoryMap_homₚ_app, Category.assoc]
    erw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

end TopPair
end
end
