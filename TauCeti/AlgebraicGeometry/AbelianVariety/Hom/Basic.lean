/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom

/-!
# Homomorphisms of abelian varieties

This file supplies the morphism part of the basic abelian-variety API. A homomorphism of abelian
varieties over `K` is a morphism over `Spec K` preserving the unit and multiplication of the
underlying group schemes. Such morphisms form the category `AbelianVariety K`, inherited from
Mathlib's category of commutative group objects.

The category morphism type `A ⟶ B` is the type required by the Jacobian's universal property: the
factorization from the Jacobian to another abelian variety must preserve the group law, rather than
being only a morphism of the underlying schemes. The characteristic lemmas expose preservation of
the unit, multiplication, and inverse, as well as the forgetful functors to schemes over `Spec K`
and to schemes. That a homomorphism carries the zero section to the zero section, as morphisms of
schemes, is the general `CategoryTheory.Over.one_hom_left`, which `simp` uses. The pullback
`stalkMapZeroPoint` at the identity also respects evaluation along the zero section and the
identification of the residue field with `K`.

No external mathematics is vendored; the implementation reuses Mathlib's `CommGrp` category and
its `IsMonHom` API for group objects in a cartesian monoidal category.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace AbelianVariety

variable {K : Type u} [Field K]

noncomputable section

/-- Abelian varieties over a fixed field form a category with group-scheme homomorphisms. -/
noncomputable instance : Category (AbelianVariety K) :=
  inferInstanceAs (Category (InducedCategory _ (fun A ↦ CommGrp.mk A.toOver)))

/-- Construct a homomorphism of abelian varieties from a morphism over `Spec K` and proofs that it
preserves the unit and multiplication. -/
def Hom.mk' {A B : AbelianVariety K} (f : A.toOver ⟶ B.toOver)
    (one_f : η[A.toOver] ≫ f = η[B.toOver] := by cat_disch)
    (mul_f : μ[A.toOver] ≫ f = (f ⊗ₘ f) ≫ μ[B.toOver] := by cat_disch) : A ⟶ B :=
  InducedCategory.homMk (InducedCategory.homMk (Grp.homMk'' f one_f mul_f))

/-- The forgetful functor from abelian varieties to schemes over `Spec K`. -/
@[expose] noncomputable def Hom.toOverFunctor :
    AbelianVariety K ⥤ Over (Spec (.of K)) :=
  inducedFunctor (fun A : AbelianVariety K ↦ CommGrp.mk A.toOver) ⋙
    CommGrp.forget (Over (Spec (.of K)))

/-- The underlying morphism of group schemes over `Spec K`. -/
abbrev Hom.toOverHom {A B : AbelianVariety K} (f : A ⟶ B) : A.toOver ⟶ B.toOver :=
  (Hom.toOverFunctor).map f

/-- `toOverHom` sends the identity homomorphism to the identity over `Spec K`. -/
lemma Hom.toOverHom_id (A : AbelianVariety K) : Hom.toOverHom (𝟙 A) = 𝟙 A.toOver :=
  (Hom.toOverFunctor).map_id A

/-- `toOverHom` sends composition to composition over `Spec K`. -/
@[reassoc]
lemma Hom.toOverHom_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.toOverHom (f ≫ g) = Hom.toOverHom f ≫ Hom.toOverHom g :=
  (Hom.toOverFunctor).map_comp f g

/-- `toOverHom` is definitionally the iterated underlying-morphism projection through the two
induced categories, `CommGrp`, and `Grp`. -/
private lemma Hom.toOverHom_def {A B : AbelianVariety K} (f : A ⟶ B) :
    Hom.toOverHom f = f.hom.hom.hom.hom :=
  rfl

/-- The underlying morphism over `Spec K` of a homomorphism of abelian varieties is that of the
underlying homomorphism of group objects, `(CommGrp.forget₂Grp _).map f.hom`. -/
lemma toOverHom_eq_forget₂Grp_map {A B : AbelianVariety K} (f : A ⟶ B) :
    Hom.toOverHom f = ((CommGrp.forget₂Grp _).map f.hom).hom.hom :=
  (rfl)

/-- The underlying morphism of an abelian-variety homomorphism preserves the group-object
structure. -/
instance {A B : AbelianVariety K} (f : A ⟶ B) : IsMonHom (Hom.toOverHom f) :=
  Hom.toOverHom_def f ▸ inferInstance

/-- The underlying morphism over `Spec K` of a homomorphism built by `Hom.mk'` is the supplied
morphism. -/
@[simp]
lemma Hom.toOverHom_mk' {A B : AbelianVariety K} (f : A.toOver ⟶ B.toOver)
    (one_f : η[A.toOver] ≫ f = η[B.toOver] := by cat_disch)
    (mul_f : μ[A.toOver] ≫ f = (f ⊗ₘ f) ≫ μ[B.toOver] := by cat_disch) :
    Hom.toOverHom (Hom.mk' f one_f mul_f) = f :=
  by
    rw [Hom.toOverHom_def]
    exact Grp.homMk''_hom_hom (A := Grp.mk A.toOver) (B := Grp.mk B.toOver) f one_f mul_f

/-- A homomorphism of abelian varieties preserves the unit section. -/
@[reassoc]
lemma Hom.one_hom {A B : AbelianVariety K} (f : A ⟶ B) :
    η[A.toOver] ≫ Hom.toOverHom f = η[B.toOver] := by
  rw [Hom.toOverHom_def]
  exact IsMonHom.one_hom _

/-- A homomorphism of abelian varieties preserves multiplication. -/
@[reassoc]
lemma Hom.mul_hom {A B : AbelianVariety K} (f : A ⟶ B) :
    μ[A.toOver] ≫ Hom.toOverHom f =
      (Hom.toOverHom f ⊗ₘ Hom.toOverHom f) ≫ μ[B.toOver] := by
  rw [Hom.toOverHom_def]
  exact IsMonHom.mul_hom _

/-- A homomorphism of abelian varieties preserves inverses. -/
@[reassoc]
lemma Hom.inv_hom {A B : AbelianVariety K} (f : A ⟶ B) :
    ι[A.toOver] ≫ Hom.toOverHom f = Hom.toOverHom f ≫ ι[B.toOver] := by
  rw [Hom.toOverHom_def]
  exact GrpObj.inv_hom _

/-- The forgetful functor from abelian varieties to their underlying schemes. -/
noncomputable def Hom.toSchemeFunctor : AbelianVariety K ⥤ Scheme :=
  Hom.toOverFunctor ⋙ Over.forget (Spec (.of K))

/-- The object map of `Hom.toSchemeFunctor` returns the underlying scheme. -/
@[simp]
lemma Hom.toSchemeFunctor_obj (A : AbelianVariety K) :
    (Hom.toSchemeFunctor (K := K)).obj A = A.toScheme :=
  (rfl)

/-- The underlying morphism between the schemes of two abelian varieties. -/
abbrev Hom.toSchemeHom {A B : AbelianVariety K} (f : A ⟶ B) : A.toScheme ⟶ B.toScheme :=
  (Hom.toOverHom f).left

/-- The underlying scheme morphism of a homomorphism of abelian varieties is that of its underlying
homomorphism of group objects `f.hom.hom`, the form in which group-scheme results such as kernel
criteria apply. -/
lemma toSchemeHom_eq_hom_hom_hom_hom_left {A B : AbelianVariety K} (f : A ⟶ B) :
    Hom.toSchemeHom f = f.hom.hom.hom.hom.left :=
  (rfl)

/-- The morphism map of `Hom.toSchemeFunctor` returns the underlying scheme morphism, transported
along its object-map equalities. -/
@[simp]
lemma Hom.toSchemeFunctor_map {A B : AbelianVariety K} (f : A ⟶ B) :
    (Hom.toSchemeFunctor (K := K)).map f =
      eqToHom (Hom.toSchemeFunctor_obj A) ≫ Hom.toSchemeHom f ≫
        eqToHom (Hom.toSchemeFunctor_obj B).symm :=
  (rfl)

/-- The underlying scheme morphism of a homomorphism built by `Hom.mk'` is the supplied morphism's
left component. -/
@[simp]
lemma Hom.toSchemeHom_mk' {A B : AbelianVariety K} (f : A.toOver ⟶ B.toOver)
    (one_f : η[A.toOver] ≫ f = η[B.toOver] := by cat_disch)
    (mul_f : μ[A.toOver] ≫ f = (f ⊗ₘ f) ≫ μ[B.toOver] := by cat_disch) :
    Hom.toSchemeHom (Hom.mk' f one_f mul_f) = f.left := by
  exact congrArg Over.Hom.left (Hom.toOverHom_mk' f one_f mul_f)

/-- `toSchemeHom` sends the identity homomorphism to the identity scheme morphism. -/
@[simp]
lemma Hom.toSchemeHom_id (A : AbelianVariety K) :
    Hom.toSchemeHom (𝟙 A) = 𝟙 A.toScheme :=
  congrArg Over.Hom.left (Hom.toOverHom_id A)

/-- `toSchemeHom` sends composition to composition of scheme morphisms. -/
@[simp, reassoc]
lemma Hom.toSchemeHom_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.toSchemeHom (f ≫ g) = Hom.toSchemeHom f ≫ Hom.toSchemeHom g :=
  congrArg Over.Hom.left (Hom.toOverHom_comp f g)

/-- A homomorphism of abelian varieties sends the identity point to the identity point. -/
@[simp]
lemma toSchemeHom_zeroPoint {A B : AbelianVariety K} (f : A ⟶ B) :
    (Hom.toSchemeHom f) A.zeroPoint = B.zeroPoint := by
  have h : A.zeroSection ≫ Hom.toSchemeHom f = B.zeroSection := Over.one_hom_left (Hom.toOverHom f)
  rw [A.zeroPoint_def, B.zeroPoint_def, ← h]
  exact (Scheme.Hom.comp_apply A.zeroSection (Hom.toSchemeHom f)
    (IsLocalRing.closedPoint K)).symm

/-- Pull back germs at the identity along an abelian variety homomorphism `f`. -/
noncomputable def stalkMapZeroPoint {A B : AbelianVariety K} (f : A ⟶ B) :
    B.toScheme.presheaf.stalk B.zeroPoint ⟶ A.toScheme.presheaf.stalk A.zeroPoint :=
  (B.toScheme.presheaf.stalkCongr (.of_eq (toSchemeHom_zeroPoint f).symm)).hom ≫
    (Hom.toSchemeHom f).stalkMap A.zeroPoint

/-- `stalkMapZeroPoint` is the pullback on stalks after identifying the image of the identity.
This is not a simp rule, so that the identity and composition rules can simplify pullbacks
without exposing the point transport. -/
lemma stalkMapZeroPoint_eq_stalkCongr_comp {A B : AbelianVariety K} (f : A ⟶ B) :
    stalkMapZeroPoint f =
      (B.toScheme.presheaf.stalkCongr (.of_eq (toSchemeHom_zeroPoint f).symm)).hom ≫
        (Hom.toSchemeHom f).stalkMap A.zeroPoint := by
  rw [stalkMapZeroPoint]

/-- Pullback at the identity is a local ring homomorphism. -/
instance isLocalHom_stalkMapZeroPoint {A B : AbelianVariety K} (f : A ⟶ B) :
    IsLocalHom (stalkMapZeroPoint f).hom := by
  rw [stalkMapZeroPoint_eq_stalkCongr_comp]
  infer_instance

/-- Pullback along the identity leaves germs at the identity unchanged. -/
@[simp]
lemma stalkMapZeroPoint_id (A : AbelianVariety K) : stalkMapZeroPoint (𝟙 A) = 𝟙 _ := by
  rw [stalkMapZeroPoint_eq_stalkCongr_comp,
    Scheme.Hom.stalkMap_congr_hom _ _ (Hom.toSchemeHom_id A),
    Scheme.Hom.stalkMap_id]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  refine (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).trans ?_
  exact (congrArg (fun k ↦ k ≫ 𝟙 _) (TopCat.Presheaf.stalkSpecializes_refl _ _)).trans
    (Category.id_comp _)

/-- Pullback on the stalks at the identity reverses composition. -/
@[simp]
lemma stalkMapZeroPoint_comp {A B C : AbelianVariety K} (f : A ⟶ B) (g : B ⟶ C) :
    stalkMapZeroPoint (f ≫ g) = stalkMapZeroPoint g ≫ (stalkMapZeroPoint f) := by
  simp only [stalkMapZeroPoint_eq_stalkCongr_comp]
  rw [Scheme.Hom.stalkMap_congr_hom _ _ (Hom.toSchemeHom_comp f g), Scheme.Hom.stalkMap_comp]
  simp only [TopCat.Presheaf.stalkCongr_hom, Category.assoc]
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_assoc (Hom.toSchemeHom g) _ _
    (toSchemeHom_zeroPoint f).ge]
  exact (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).trans
    (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).symm

/-- `stalkMapZeroPoint f` followed by evaluation along the source zero section is evaluation
along the target zero section, with the stalks identified by `zeroPoint_def`. -/
lemma stalkMapZeroPoint_stalkClosedPointTo {A B : AbelianVariety K} (f : A ⟶ B) :
    stalkMapZeroPoint f ≫
        (A.toScheme.presheaf.stalkCongr (.of_eq A.zeroPoint_def)).hom ≫
        Scheme.stalkClosedPointTo A.zeroSection =
      (B.toScheme.presheaf.stalkCongr (.of_eq B.zeroPoint_def)).hom ≫
        Scheme.stalkClosedPointTo B.zeroSection := by
  have h : B.zeroSection = A.zeroSection ≫ (Hom.toSchemeHom f) :=
    (Over.one_hom_left (Hom.toOverHom f)).symm
  simp only [stalkMapZeroPoint_eq_stalkCongr_comp, Scheme.stalkClosedPointTo]
  let p : Spec (CommRingCat.of K) := IsLocalRing.closedPoint (CommRingCat.of K)
  rw [Scheme.Hom.stalkMap_congr_hom _ _ h p, Scheme.Hom.stalkMap_comp]
  simp only [Category.assoc]
  rw [Scheme.Hom.stalkMap_congr_assoc _ _ rfl A.zeroPoint (A.zeroSection p) A.zeroPoint_def]
  simp only [TopCat.Presheaf.stalkCongr_hom]
  exact (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).trans
    (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).symm

/-- Under `zeroResidueFieldRingEquiv`, the residue field map induced by `stalkMapZeroPoint f`
is the identity on the ground field `K`. This rule simplifies the composite before
`zeroResidueFieldRingEquiv_apply` expands the evaluation map. -/
@[simp↓]
lemma zeroResidueFieldRingEquiv_map_stalkMapZeroPoint {A B : AbelianVariety K} (f : A ⟶ B)
    (r : IsLocalRing.ResidueField (B.toScheme.presheaf.stalk B.zeroPoint)) :
    A.zeroResidueFieldRingEquiv (IsLocalRing.ResidueField.map (stalkMapZeroPoint f).hom r) =
      B.zeroResidueFieldRingEquiv r := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  rw [IsLocalRing.ResidueField.map_residue]
  rw [zeroResidueFieldRingEquiv_residue, zeroResidueFieldRingEquiv_residue]
  simpa only [ConcreteCategory.comp_apply] using
    congrArg (fun (F : _ ⟶ CommRingCat.of K) ↦ F x) (stalkMapZeroPoint_stalkClosedPointTo f)

/-- The underlying scheme morphism of an abelian-variety homomorphism commutes with the structure
morphisms to `Spec K`. -/
-- Not `@[simp]`: `CategoryTheory.Over.w` is already a simp lemma and discharges this goal.
@[reassoc]
lemma Hom.toSchemeHom_comp_hom {A B : AbelianVariety K} (f : A ⟶ B) :
    Hom.toSchemeHom f ≫ B.toOver.hom = A.toOver.hom :=
  (Hom.toOverHom f).w

/-- The underlying scheme morphism of any homomorphism of abelian varieties is proper. -/
instance isProper_toSchemeHom {A B : AbelianVariety K} (f : A ⟶ B) :
    IsProper (Hom.toSchemeHom f) := by
  have : IsProper (Hom.toSchemeHom f ≫ B.toOver.hom) := by
    rw [Hom.toSchemeHom_comp_hom]
    infer_instance
  exact IsProper.of_comp _ B.toOver.hom

/-- Two homomorphisms of abelian varieties are equal when their underlying scheme morphisms are
equal. -/
@[ext]
lemma Hom.ext {A B : AbelianVariety K} {f g : A ⟶ B}
    (h : Hom.toSchemeHom f = Hom.toSchemeHom g) : f = g := by
  simp only [Hom.toSchemeHom, Hom.toOverHom_def] at h
  apply InducedCategory.hom_ext
  apply CommGrp.hom_ext
  exact Over.OverMorphism.ext h

/-- Forgetting an abelian-variety homomorphism to its underlying morphism over `Spec K` is
faithful. -/
instance : (Hom.toOverFunctor (K := K)).Faithful where
  map_injective h := Hom.ext (congrArg Over.Hom.left h)

/-- Two homomorphisms of abelian varieties with the same underlying morphism over `Spec K` are
equal. -/
lemma Hom.toOverHom_injective {A B : AbelianVariety K} {f g : A ⟶ B}
    (h : Hom.toOverHom f = Hom.toOverHom g) : f = g :=
  Hom.toOverFunctor.map_injective h

end

end AbelianVariety

end AlgebraicGeometry

end TauCeti
