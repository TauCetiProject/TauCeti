/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Induction.Basic

/-!
# The right adjunction for induction into the centre of a tensor functor

Let `C` be a fusion category over an algebraically closed field `k`: a rigid, `k`-linear, finite
semisimple abelian monoidal category with simple unit, finitely many simple classes and
finite-dimensional morphism spaces. Let `D` be a `k`-linear monoidal category with bilinear tensor
product and finite biproducts, and `F : C ⥤ D` a strong monoidal, additive, `k`-linear functor. In
`TauCeti.CategoryTheory.Monoidal.Center.Relative.Induction.Basic` the induction functor
`Functor.RelativeCenter.induction k F : D ⥤ Z(F)` sends `V` to `⨁ S, F S ⊗ V ⊗ F Sᘁ` with a
half-braiding built from dual bases of the spaces `S ⟶ U ⊗ T` of `C`. This file shows that it is
right adjoint to the forgetful functor `Z(F) ⥤ D`:
`Functor.RelativeCenter.forgetInductionAdjunction k F : forget F ⊣ induction k F`.

The unit at an object `X` of `Z(F)` with half-braiding `β` has `S`-component

`X ⟶ X ⊗ F S ⊗ F Sᘁ ⟶ F S ⊗ X ⊗ F Sᘁ`,

which inserts the image of the coevaluation of `S` and moves `X` past `F S` with `β`. It commutes
with the half-braidings because of the completeness relation `∑ bᵢ* ≫ bᵢ = 𝟙 (U ⊗ T)`, summed over
the simple classes `S` and dual bases `bᵢ` of `S ⟶ U ⊗ T`: the summands of the half-braiding of
the induced object contract, against the coevaluation of `S`, to the image of `bᵢ* ≫ bᵢ`.

The counit at `V` is the projection onto the summand `F R ⊗ V ⊗ F Rᘁ` of the class `R` of the
tensor unit, followed by the identifications `F R ≅ F (𝟙_ C) ≅ 𝟙_ D` and
`F Rᘁ ⟶ F (𝟙_ C) ≅ 𝟙_ D` induced by an isomorphism `u : R ≅ 𝟙_ C`, the second through the right
adjoint mate `(u.inv)ᘁ : Rᘁ ⟶ 𝟙_ C`. This uses that the tensor unit is simple. The triangle
identity at induced objects reduces, summand by summand, to the zigzag identity of the image of
the pairing of `S` and `Sᘁ`: the component of the half-braiding past `F S` from the summand of
`S'` into that of `R` vanishes unless `S' = S`.

No pivotal structure is used. The construction follows that of the right adjunction
`CategoryTheory.Center.forgetInductionAdjunction` for the Drinfeld centre, the case of the identity
functor, with `F` inserted; there the counit is defined through the universal end property of the
induced object, which avoids the simplicity of the unit.

## Main declarations

* `CategoryTheory.Functor.RelativeCenter.forgetInductionAdjunction`: the adjunction
  `forget F ⊣ induction k F`, so that `induction k F` is a right adjoint
  (`CategoryTheory.Functor.RelativeCenter.instIsRightAdjointInduction`);
* `CategoryTheory.Functor.RelativeCenter.forgetInductionAdjunction_unit_app_f_comp_π` and
  `CategoryTheory.Functor.RelativeCenter.forgetInductionAdjunction_counit_app`: the components of
  its unit and its counit.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Section 3.2.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§7.13, 9.3
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Module TauCeti Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RelativeCenter

section Wedge

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {F : C ⥤ D} [F.Monoidal]

/-- The `Y`-component `X ⟶ F Y ⊗ X ⊗ F Yᘁ` of the unit at an object with half-braiding `b`:
insert the image of the coevaluation of `Y` and move `X` past `F Y`. -/
private def unitWedge {X : D} (b : F.RelativeHalfBraiding X) (Y : C) :
    X ⟶ F.obj Y ⊗ X ⊗ F.obj Yᘁ :=
  (ρ_ X).inv ≫ X ◁ (ε F ≫ F.map (η_ Y Yᘁ) ≫ δ F Y Yᘁ) ≫ (α_ _ _ _).inv ≫
    (b.β Y).hom ▷ F.obj Yᘁ ≫ (α_ _ _ _).hom

/-- The morphism `X ⊗ F U ⟶ F U ⊗ F T ⊗ X ⊗ F Tᘁ` which inserts the image of the coevaluation of
`T`, applies the image of `h : U ⊗ T ⟶ U ⊗ T` and moves `X` past it. For `h` the identity it is the
half-braiding followed by the `T`-component of the unit (`unitTerm_id`). -/
private def unitTerm {X : D} (b : F.RelativeHalfBraiding X) (U T : C) (h : U ⊗ T ⟶ U ⊗ T) :
    X ⊗ F.obj U ⟶ F.obj U ⊗ F.obj T ⊗ X ⊗ F.obj Tᘁ :=
  X ◁ ((ρ_ (F.obj U)).inv ≫ F.obj U ◁ (ε F ≫ F.map (η_ T Tᘁ) ≫ δ F T Tᘁ) ≫
      (α_ _ _ _).inv ≫ μ F U T ▷ F.obj Tᘁ ≫ F.map h ▷ F.obj Tᘁ) ≫ (α_ _ _ _).inv ≫
    (b.β (U ⊗ T)).hom ▷ F.obj Tᘁ ≫ (α_ _ _ _).hom ≫ δ F U T ▷ (X ⊗ F.obj Tᘁ) ≫ (α_ _ _ _).hom

private theorem unitTerm_id {X : D} (b : F.RelativeHalfBraiding X) (U T : C) :
    unitTerm b U T (𝟙 _) = (b.β U).hom ≫ F.obj U ◁ unitWedge b T := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ F.obj U ◁ (ε F ≫ F.map (η_ T Tᘁ) ≫ δ F T Tᘁ) ⊗≫
          (X ◁ μ F U T ≫ (b.β (U ⊗ T)).hom) ▷ F.obj Tᘁ ⊗≫ δ F U T ▷ (X ⊗ F.obj Tᘁ) ⊗≫ 𝟙 _ := by
      simp only [unitTerm, Functor.map_id, id_whiskerRight, Category.comp_id]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ F.obj U ◁ (ε F ≫ F.map (η_ T Tᘁ) ≫ δ F T Tᘁ) ⊗≫
          (b.β U).hom ▷ F.obj T ▷ F.obj Tᘁ ⊗≫ F.obj U ◁ (b.β T).hom ▷ F.obj Tᘁ ⊗≫
          (μ F U T ≫ δ F U T) ▷ X ▷ F.obj Tᘁ ⊗≫ 𝟙 _ := by
      rw [b.monoidal]; simp only [comp_whiskerRight]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ F.obj U) ◁ (ε F ≫ F.map (η_ T Tᘁ) ≫ δ F T Tᘁ) ≫
          (b.β U).hom ▷ (F.obj T ⊗ F.obj Tᘁ)) ⊗≫ F.obj U ◁ (b.β T).hom ▷ F.obj Tᘁ ⊗≫ 𝟙 _ := by
      rw [μ_δ]; monoidal
    _ = _ := by
      rw [whisker_exchange]
      simp only [unitWedge, MonoidalCategory.whiskerLeft_comp]
      monoidal

variable (F) in
/-- The morphism `F R ⊗ V ⊗ F Rᘁ ⟶ V` induced by an isomorphism `u : R ≅ 𝟙_ C`: it removes `F R`
through `u` and `F Rᘁ` through the right adjoint mate `(u.inv)ᘁ : Rᘁ ⟶ 𝟙_ C`. -/
private def counitSummand {R : C} (u : R ≅ 𝟙_ C) (V : D) : F.obj R ⊗ V ⊗ F.obj Rᘁ ⟶ V :=
  (F.map u.hom ≫ η F) ▷ (V ⊗ F.obj Rᘁ) ≫ (λ_ _).hom ≫ V ◁ (F.map ((u.inv)ᘁ) ≫ η F) ≫
    (ρ_ V).hom

private theorem counitSummand_naturality {R : C} (u : R ≅ 𝟙_ C) {V V' : D} (h : V ⟶ V') :
    F.obj R ◁ h ▷ F.obj Rᘁ ≫ counitSummand F u V' = counitSummand F u V ≫ h := by
  simp only [counitSummand]
  calc
    _ = 𝟙 _ ⊗≫ (F.obj R ◁ h ▷ F.obj Rᘁ ≫ (F.map u.hom ≫ η F) ▷ (V' ⊗ F.obj Rᘁ)) ⊗≫
          V' ◁ (F.map ((u.inv)ᘁ) ≫ η F) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (F.map u.hom ≫ η F) ▷ (V ⊗ F.obj Rᘁ) ⊗≫
          (h ▷ F.obj Rᘁ ≫ V' ◁ (F.map ((u.inv)ᘁ) ≫ η F)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (F.map u.hom ≫ η F) ▷ (V ⊗ F.obj Rᘁ) ⊗≫ V ◁ (F.map ((u.inv)ᘁ) ≫ η F) ⊗≫
          (h ▷ 𝟙_ D ≫ (ρ_ V').hom) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [rightUnitor_naturality]; monoidal

/-- The right adjoint mate `(u.inv)ᘁ`, after `u`, contracts the image of the coevaluation of `R` to
the identity. -/
private theorem coevaluation_comp_rightAdjointMate_map {R : C} (u : R ≅ 𝟙_ C) :
    (ε F ≫ F.map (η_ R Rᘁ) ≫ δ F R Rᘁ) ≫ (F.map u.hom ≫ η F) ▷ F.obj Rᘁ ≫ (λ_ _).hom ≫
      F.map ((u.inv)ᘁ) ≫ η F = 𝟙 (𝟙_ D) := by
  have hC : η_ R Rᘁ ≫ u.hom ▷ Rᘁ ≫ (λ_ _).hom ≫ (u.inv)ᘁ = 𝟙 (𝟙_ C) := by
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc, coevaluation_comp_rightAdjointMate_assoc,
      inv_hom_whiskerRight_assoc]
    -- The chosen right dual of the unit is the unit itself; reduce it for unitor rewriting.
    dsimp only [HasRightDual.rightDual]
    rw [TauCeti.ExactPairing.unit_coevaluation, unitors_equal, Iso.inv_hom_id]
  have h := congrArg (fun f ↦ ε F ≫ F.map f ≫ η F) hC
  simp only [Functor.map_comp, map_whiskerRight, map_leftUnitor, Category.assoc, μ_δ_assoc,
    Functor.map_id, Category.id_comp, ε_η] at h
  rw [← h]
  simp only [comp_whiskerRight, Category.assoc]

/-- The unit followed by the counit, at the summand of an object `R ≅ 𝟙_ C`, is the identity. -/
private theorem unitWedge_comp_counitSummand {R : C} (u : R ≅ 𝟙_ C) {X : D}
    (b : F.RelativeHalfBraiding X) : unitWedge b R ≫ counitSummand F u X = 𝟙 X := by
  have hβ : (b.β (𝟙_ C)).hom ≫ η F ▷ X = X ◁ η F ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [← cancel_epi (X ◁ ε F), b.unit_assoc]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (ε F ≫ F.map (η_ R Rᘁ) ≫ δ F R Rᘁ) ⊗≫
          ((b.β R).hom ≫ F.map u.hom ▷ X) ▷ F.obj Rᘁ ⊗≫ η F ▷ X ▷ F.obj Rᘁ ⊗≫
          X ◁ (F.map ((u.inv)ᘁ) ≫ η F) ⊗≫ 𝟙 _ := by
      simp only [unitWedge, counitSummand]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (ε F ≫ F.map (η_ R Rᘁ) ≫ δ F R Rᘁ) ⊗≫
          (X ◁ F.map u.hom ≫ (b.β (𝟙_ C)).hom ≫ η F ▷ X) ▷ F.obj Rᘁ ⊗≫
          X ◁ (F.map ((u.inv)ᘁ) ≫ η F) ⊗≫ 𝟙 _ := by
      rw [← b.naturality]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((ε F ≫ F.map (η_ R Rᘁ) ≫ δ F R Rᘁ) ≫ (F.map u.hom ≫ η F) ▷ F.obj Rᘁ ≫
          (λ_ _).hom ≫ F.map ((u.inv)ᘁ) ≫ η F) ⊗≫ 𝟙 _ := by
      rw [hβ]; simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = _ := by rw [coevaluation_comp_rightAdjointMate_map]; monoidal

end Wedge

section Term

variable (k : Type w) [Field k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable {F : C ⥤ D} [F.Monoidal]

/-- The mate of `A ◁ u.hom ≫ ρ : A ⊗ R ⟶ A`, followed by the right adjoint mate
`(u.inv)ᘁ : Rᘁ ⟶ 𝟙_ C`, is the evaluation of `A`. -/
private theorem inductionMate_comp_rightAdjointMate {A R : C} (u : R ≅ 𝟙_ C) :
    Center.inductionMate k A (A ◁ u.hom ≫ (ρ_ A).hom) ≫ (u.inv)ᘁ = ε_ A Aᘁ := by
  have hε : (u.inv)ᘁ = (ρ_ _).inv ≫ (Rᘁ : C) ◁ u.inv ≫ ε_ R Rᘁ := by
    rw [← rightAdjointMate_comp_evaluation]
    exact (Iso.eq_inv_comp _).2 (rightUnitor_naturality _).symm
  rw [hε, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    Center.inductionMate_whiskerRight_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ A ◁ (u.inv ≫ u.hom) ⊗≫ ε_ A Aᘁ := by monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

omit [Preadditive D] [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The image under `F` of `Center.coevaluation_whiskerRight_comp_whiskerLeft_inductionMate`. -/
private theorem coevaluation_whiskerRight_comp_whiskerLeft_map_inductionMate {U A T : C}
    (g : U ⊗ T ⟶ A) :
    (ε F ≫ F.map (η_ A Aᘁ) ≫ δ F A Aᘁ) ▷ F.obj U ≫ (α_ _ _ _).hom ≫
        F.obj A ◁ (μ F Aᘁ U ≫ F.map (Center.inductionMate k U g)) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ F.obj U ◁ (ε F ≫ F.map (η_ T Tᘁ) ≫ δ F T Tᘁ) ≫
        (α_ _ _ _).inv ≫ μ F U T ▷ F.obj Tᘁ ≫ F.map g ▷ F.obj Tᘁ := by
  calc
    _ = (λ_ _).hom ≫ F.map ((λ_ U).inv ≫ η_ A Aᘁ ▷ U ≫ (α_ _ _ _).hom ≫
          A ◁ Center.inductionMate k U g) ≫ δ F A Tᘁ := by
      simp only [Functor.map_comp, map_leftUnitor_inv, map_whiskerRight, map_associator,
        map_whiskerLeft, Category.assoc, μ_δ_assoc, μ_δ, Iso.hom_inv_id_assoc, Category.comp_id,
        comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    _ = (λ_ _).hom ≫ F.map ((ρ_ U).inv ≫ U ◁ η_ T Tᘁ ≫ (α_ _ _ _).inv ≫ g ▷ Tᘁ) ≫
          δ F A Tᘁ := by
      rw [Center.coevaluation_whiskerRight_comp_whiskerLeft_inductionMate, Iso.inv_hom_id_assoc]
    _ = _ := by
      simp only [Functor.map_comp, map_rightUnitor_inv, map_whiskerRight, map_associator_inv,
        map_whiskerLeft, Category.assoc, μ_δ_assoc, μ_δ, Category.comp_id,
        MonoidalCategory.whiskerLeft_comp]

variable [F.Additive] [F.Linear k]

/-- The `A`-component of the unit, followed by the building block `inductionTerm k F X g f` of
the half-braiding of the induced object, is `unitTerm b U T (g ≫ f)`. -/
private theorem unitWedge_whiskerRight_comp_inductionTerm {X : D} (b : F.RelativeHalfBraiding X)
    {U A T : C} (g : U ⊗ T ⟶ A) (f : A ⟶ U ⊗ T) :
    unitWedge b A ▷ F.obj U ≫ inductionTerm k F X g f = unitTerm b U T (g ≫ f) := by
  rw [inductionTerm_apply, unitWedge, unitTerm]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (ε F ≫ F.map (η_ A Aᘁ) ≫ δ F A Aᘁ) ▷ F.obj U ⊗≫
          ((b.β A).hom ≫ F.map f ▷ X) ▷ F.obj Aᘁ ▷ F.obj U ⊗≫ δ F U T ▷ X ▷ F.obj Aᘁ ▷ F.obj U ⊗≫
          F.obj U ◁ F.obj T ◁ X ◁ (μ F Aᘁ U ≫ F.map (Center.inductionMate k U g)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (ε F ≫ F.map (η_ A Aᘁ) ≫ δ F A Aᘁ) ▷ F.obj U ⊗≫
          (X ◁ F.map f ≫ (b.β (U ⊗ T)).hom) ▷ F.obj Aᘁ ▷ F.obj U ⊗≫
          (δ F U T ▷ (X ⊗ F.obj Aᘁ ⊗ F.obj U) ≫ (F.obj U ⊗ F.obj T) ◁ X ◁
            (μ F Aᘁ U ≫ F.map (Center.inductionMate k U g))) ⊗≫ 𝟙 _ := by
      rw [b.naturality]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (ε F ≫ F.map (η_ A Aᘁ) ≫ δ F A Aᘁ) ▷ F.obj U ⊗≫
          X ◁ F.map f ▷ F.obj Aᘁ ▷ F.obj U ⊗≫
          ((b.β (U ⊗ T)).hom ▷ (F.obj Aᘁ ⊗ F.obj U) ≫ (F.obj (U ⊗ T) ⊗ X) ◁
            (μ F Aᘁ U ≫ F.map (Center.inductionMate k U g))) ⊗≫
          δ F U T ▷ (X ⊗ F.obj Tᘁ) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (ε F ≫ F.map (η_ A Aᘁ) ≫ δ F A Aᘁ) ▷ F.obj U ⊗≫
          ((X ◁ F.map f) ▷ (F.obj Aᘁ ⊗ F.obj U) ≫ (X ⊗ F.obj (U ⊗ T)) ◁
            (μ F Aᘁ U ≫ F.map (Center.inductionMate k U g))) ⊗≫
          (b.β (U ⊗ T)).hom ▷ F.obj Tᘁ ⊗≫ δ F U T ▷ (X ⊗ F.obj Tᘁ) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (b.β (U ⊗ T)).hom
        (μ F Aᘁ U ≫ F.map (Center.inductionMate k U g))]
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((ε F ≫ F.map (η_ A Aᘁ) ≫ δ F A Aᘁ) ▷ F.obj U ≫ (α_ _ _ _).hom ≫
            F.obj A ◁ (μ F Aᘁ U ≫ F.map (Center.inductionMate k U g))) ⊗≫
          X ◁ F.map f ▷ F.obj Tᘁ ⊗≫ (b.β (U ⊗ T)).hom ▷ F.obj Tᘁ ⊗≫
          δ F U T ▷ (X ⊗ F.obj Tᘁ) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [coevaluation_whiskerRight_comp_whiskerLeft_map_inductionMate]
      simp only [Functor.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      monoidal

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [CategoryTheory.Linear k D] [MonoidalLinear k D] [F.Linear k] in
private theorem unitTerm_sum {X : D} (b : F.RelativeHalfBraiding X) (U T : C) {ι : Type*}
    (s : Finset ι) (h : ι → (U ⊗ T ⟶ U ⊗ T)) :
    unitTerm b U T (∑ i ∈ s, h i) = ∑ i ∈ s, unitTerm b U T (h i) := by
  simp only [unitTerm, Functor.map_sum, sum_whiskerRight, Preadditive.comp_sum, whiskerLeft_sum,
    Preadditive.sum_comp]

/-- At an induced object, the unit followed by the counit on the summand of `S` is the identity:
`inductionTerm` of `S ≅ S ⊗ R` and its inverse, contracted against the coevaluation of `S` and
the identification of `R` with `𝟙_ C`, is a zigzag. -/
private theorem coevaluation_comp_inductionTerm_comp_counitSummand {S R : C} (u : R ≅ 𝟙_ C)
    (V : D) :
    (ρ_ _).inv ≫ (F.obj S ⊗ V ⊗ F.obj Sᘁ) ◁ (ε F ≫ F.map (η_ S Sᘁ) ≫ δ F S Sᘁ) ≫
        (α_ _ _ _).inv ≫
        inductionTerm k F V (S ◁ u.hom ≫ (ρ_ S).hom) ((ρ_ S).inv ≫ S ◁ u.inv) ▷ F.obj Sᘁ ≫
        (α_ _ _ _).hom ≫ F.obj S ◁ counitSummand F u V ▷ F.obj Sᘁ = 𝟙 _ := by
  have hP : (F.map ((ρ_ S).inv ≫ S ◁ u.inv) ≫ δ F S R) ≫ F.obj S ◁ (F.map u.hom ≫ η F) =
      (ρ_ (F.obj S)).inv := by
    simp
  have hQ : F.obj Sᘁ ◁ (ε F ≫ F.map (η_ S Sᘁ) ≫ δ F S Sᘁ) ≫ (α_ _ _ _).inv ≫
      ((μ F Sᘁ S ≫ F.map (Center.inductionMate k S (S ◁ u.hom ≫ (ρ_ S).hom))) ≫
        F.map ((u.inv)ᘁ) ≫ η F) ▷ F.obj Sᘁ = (ρ_ _).hom ≫ (λ_ _).inv := by
    rw [Category.assoc, ← F.map_comp_assoc, inductionMate_comp_rightAdjointMate]
    -- The zigzag identity of the image pairing `(F S, F Sᘁ)`, with its coevaluation and
    -- evaluation unfolded to the comparisons of `F`.
    let := F.mapExactPairing S Sᘁ
    have h := ExactPairing.coevaluation_evaluation (F.obj S) (F.obj Sᘁ)
    rw [Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_evaluation] at h
    simpa using h
  calc
    _ = 𝟙 _ ⊗≫ (F.obj S ⊗ V ⊗ F.obj Sᘁ) ◁ (ε F ≫ F.map (η_ S Sᘁ) ≫ δ F S Sᘁ) ⊗≫
          (F.map ((ρ_ S).inv ≫ S ◁ u.inv) ≫ δ F S R) ▷ V ▷ F.obj Sᘁ ▷ F.obj S ▷ F.obj Sᘁ ⊗≫
          ((F.obj S ⊗ F.obj R) ◁ V ◁
              (μ F Sᘁ S ≫ F.map (Center.inductionMate k S (S ◁ u.hom ≫ (ρ_ S).hom))) ▷ F.obj Sᘁ ≫
            (F.obj S ◁ (F.map u.hom ≫ η F)) ▷ (V ⊗ F.obj Rᘁ ⊗ F.obj Sᘁ)) ⊗≫
          F.obj S ◁ V ◁ (F.map ((u.inv)ᘁ) ≫ η F) ▷ F.obj Sᘁ ⊗≫ 𝟙 _ := by
      simp only [inductionTerm_apply, counitSummand]; monoidal
    _ = 𝟙 _ ⊗≫ (F.obj S ⊗ V ⊗ F.obj Sᘁ) ◁ (ε F ≫ F.map (η_ S Sᘁ) ≫ δ F S Sᘁ) ⊗≫
          ((F.map ((ρ_ S).inv ≫ S ◁ u.inv) ≫ δ F S R) ≫ F.obj S ◁ (F.map u.hom ≫ η F)) ▷ V ▷
            F.obj Sᘁ ▷ F.obj S ▷ F.obj Sᘁ ⊗≫
          F.obj S ◁ V ◁
            (μ F Sᘁ S ≫ F.map (Center.inductionMate k S (S ◁ u.hom ≫ (ρ_ S).hom))) ▷ F.obj Sᘁ ⊗≫
          F.obj S ◁ V ◁ (F.map ((u.inv)ᘁ) ≫ η F) ▷ F.obj Sᘁ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ F.obj S ◁ V ◁ (F.obj Sᘁ ◁ (ε F ≫ F.map (η_ S Sᘁ) ≫ δ F S Sᘁ) ≫
          (α_ _ _ _).inv ≫ ((μ F Sᘁ S ≫
            F.map (Center.inductionMate k S (S ◁ u.hom ≫ (ρ_ S).hom))) ≫
              F.map ((u.inv)ᘁ) ≫ η F) ▷ F.obj Sᘁ) ⊗≫ 𝟙 _ := by
      rw [hP]; monoidal
    _ = _ := by rw [hQ]; monoidal

end Term

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [HasFiniteBiproducts D]
variable {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k]

/-- The underlying morphism `X ⟶ ⨁ S, F S ⊗ X ⊗ F Sᘁ` of the unit of `forgetInductionAdjunction`
at an object with half-braiding `b`. -/
private def unitF {X : D} (b : F.RelativeHalfBraiding X) : X ⟶ inductionObj F X :=
  biproduct.lift fun S ↦ unitWedge b S.repr

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [F.Additive]
  [F.Linear k] in
@[reassoc]
private theorem unitF_comp_π {X : D} (b : F.RelativeHalfBraiding X) (S : SimpleClasses C) :
    unitF b ≫ biproduct.π (inductionSummand F X) S = unitWedge b S.repr :=
  biproduct.lift_π _ _

/-- The unit commutes with the half-braidings. -/
private theorem unitF_comm {X : D} (b : F.RelativeHalfBraiding X) (U : C) :
    unitF b ▷ F.obj U ≫ inductionβHom k F X U = (b.β U).hom ≫ F.obj U ◁ unitF b := by
  -- On the summand of `T`, both sides are `unitTerm` of the completeness relation for `U ⊗ T`.
  have key : ∀ T, unitF b ▷ F.obj U ≫ inductionβHom k F X U ≫
      F.obj U ◁ biproduct.π (inductionSummand F X) T =
        (b.β U).hom ≫ F.obj U ◁ unitWedge b T.repr := fun T ↦ by
    rw [unitF, biproduct.lift_eq, sum_whiskerRight, Preadditive.sum_comp]
    simp only [comp_whiskerRight, Category.assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
      inductionβComponent_eq k F X U _ _ (Module.finBasis k _), Preadditive.comp_sum,
      unitWedge_whiskerRight_comp_inductionTerm]
    simp only [← unitTerm_sum]
    rw [sum_sum_homDual_comp_eq_id, unitTerm_id]
  exact (biproduct.isLimit _).hom_ext_whiskerLeft fun T ↦ by
    simpa [← MonoidalCategory.whiskerLeft_comp, unitF_comp_π] using key T.as

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [F.Additive]
  [F.Linear k] in
/-- The unit is natural in morphisms commuting with the half-braidings. -/
private theorem unitF_naturality {X X' : D} {b : F.RelativeHalfBraiding X}
    {b' : F.RelativeHalfBraiding X'} (f : X ⟶ X')
    (hf : ∀ U, f ▷ F.obj U ≫ (b'.β U).hom = (b.β U).hom ≫ F.obj U ◁ f) :
    f ≫ unitF b' = unitF b ≫ inductionMap F f := by
  refine biproduct.hom_ext _ _ fun S ↦ ?_
  simp only [Category.assoc, unitF_comp_π, biproduct.map_π, unitF_comp_π_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ D ≫ X' ◁ (ε F ≫ F.map (η_ S.repr S.reprᘁ) ≫ δ F S.repr S.reprᘁ)) ⊗≫
          (b'.β S.repr).hom ▷ F.obj S.reprᘁ ⊗≫ 𝟙 _ := by
      simp only [unitWedge]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (ε F ≫ F.map (η_ S.repr S.reprᘁ) ≫ δ F S.repr S.reprᘁ) ⊗≫
          (f ▷ F.obj S.repr ≫ (b'.β S.repr).hom) ▷ F.obj S.reprᘁ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hf]; simp only [unitWedge]; monoidal

variable [Simple (𝟙_ C)]

/-- The counit of `forgetInductionAdjunction` at `V`: the projection onto the summand of the class
of the unit, identified with `V`. -/
private def counitF (V : D) : inductionObj F V ⟶ V :=
  biproduct.π (inductionSummand F V) (SimpleClasses.classOf (𝟙_ C)) ≫
    counitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [F.Additive]
  [F.Linear k] in
private theorem counitF_naturality {V V' : D} (h : V ⟶ V') :
    inductionMap F h ≫ counitF V' = counitF V ≫ h := by
  simp only [counitF, biproduct.map_π_assoc, Category.assoc, counitSummand_naturality]

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [F.Additive]
  [F.Linear k] in
private theorem unitF_comp_counitF {X : D} (b : F.RelativeHalfBraiding X) :
    unitF b ≫ counitF X = 𝟙 X := by
  rw [counitF, unitF_comp_π_assoc, unitWedge_comp_counitSummand]

omit [Fintype (SimpleClasses C)] [HasFiniteBiproducts D] in
/-- Off the diagonal, the components of the half-braiding past `F S` into the summand of the class
of the unit vanish. -/
private theorem inductionβComponent_classOf_tensorUnit_of_ne (V : D) {S S' : SimpleClasses C}
    (h : S' ≠ S) :
    inductionβComponent k F V S.repr S' (SimpleClasses.classOf (𝟙_ C)) = 0 := by
  have := SimpleClasses.homOrthogonal_repr (D := C) h
  rw [inductionβComponent_eq k F V S.repr S' _ (Module.finBasis k _)]
  exact Basis.sum_homDual_eq_zero_of_iso _
    (whiskerLeftIso S.repr (SimpleClasses.classOfReprIso (𝟙_ C)) ≪≫ ρ_ _) _

omit [Fintype (SimpleClasses C)] [HasFiniteBiproducts D] in
/-- On the diagonal, the component of the half-braiding past `F S` into the summand of the class
of the unit is `inductionTerm` of `S ≅ S ⊗ R` and its inverse. -/
private theorem inductionβComponent_classOf_tensorUnit_self (V : D) (S : SimpleClasses C) :
    inductionβComponent k F V S.repr S (SimpleClasses.classOf (𝟙_ C)) =
      inductionTerm k F V (S.repr ◁ (SimpleClasses.classOfReprIso (𝟙_ C)).hom ≫ (ρ_ _).hom)
        ((ρ_ _).inv ≫ S.repr ◁ (SimpleClasses.classOfReprIso (𝟙_ C)).inv) := by
  rw [inductionβComponent_eq k F V S.repr S _ (Module.finBasis k _), Basis.sum_homDual_eq_of_iso _
    ((ρ_ S.repr).symm ≪≫ whiskerLeftIso S.repr (SimpleClasses.classOfReprIso (𝟙_ C)).symm)]
  simp

variable [LeftRigidCategory C]

/-- The components of the unit at an induced object, followed by the induced counit. -/
private theorem ι_comp_unitF_comp_inductionMap_counitF_comp_π (V : D) (S' S : SimpleClasses C) :
    biproduct.ι (inductionSummand F V) S' ≫ unitF (inductionHalfBraiding k F V) ≫
        inductionMap F (counitF V) ≫ biproduct.π (inductionSummand F V) S =
      (ρ_ _).inv ≫ inductionSummand F V S' ◁
          (ε F ≫ F.map (η_ S.repr S.reprᘁ) ≫ δ F S.repr S.reprᘁ) ≫ (α_ _ _ _).inv ≫
        inductionβComponent k F V S.repr S' (SimpleClasses.classOf (𝟙_ C)) ▷ F.obj S.reprᘁ ≫
        (α_ _ _ _).hom ≫
        F.obj S.repr ◁ counitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V ▷
          F.obj S.reprᘁ := by
  simp only [biproduct.map_π, unitF_comp_π_assoc, unitWedge, counitF,
    inductionHalfBraiding_β_hom, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ (biproduct.ι (inductionSummand F V) S' ▷ 𝟙_ D ≫ inductionObj F V ◁
          (ε F ≫ F.map (η_ S.repr S.reprᘁ) ≫ δ F S.repr S.reprᘁ)) ⊗≫
          inductionβHom k F V S.repr ▷ F.obj S.reprᘁ ⊗≫
          F.obj S.repr ◁ (biproduct.π (inductionSummand F V) (SimpleClasses.classOf (𝟙_ C)) ≫
            counitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V) ▷ F.obj S.reprᘁ := by
      monoidal
    _ = 𝟙 _ ⊗≫ inductionSummand F V S' ◁
          (ε F ≫ F.map (η_ S.repr S.reprᘁ) ≫ δ F S.repr S.reprᘁ) ⊗≫
          (biproduct.ι (inductionSummand F V) S' ▷ F.obj S.repr ≫ inductionβHom k F V S.repr ≫
            F.obj S.repr ◁ biproduct.π (inductionSummand F V) (SimpleClasses.classOf (𝟙_ C))) ▷
            F.obj S.reprᘁ ⊗≫
          F.obj S.repr ◁ counitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V ▷
            F.obj S.reprᘁ := by
      rw [← whisker_exchange (biproduct.ι (inductionSummand F V) S')
        (ε F ≫ F.map (η_ S.repr S.reprᘁ) ≫ δ F S.repr S.reprᘁ)]
      monoidal
    _ = _ := by rw [ι_whiskerRight_inductionβHom_whiskerLeft_π]; monoidal

/-- The triangle identity at induced objects. -/
private theorem unitF_inductionHalfBraiding_comp_inductionMap_counitF (V : D) :
    unitF (inductionHalfBraiding k F V) ≫ inductionMap F (counitF V) = 𝟙 (inductionObj F V) := by
  refine biproduct.hom_ext' _ _ fun S' ↦ biproduct.hom_ext _ _ fun S ↦ ?_
  simp only [Category.assoc, Category.id_comp]
  rw [ι_comp_unitF_comp_inductionMap_counitF_comp_π]
  by_cases h : S' = S
  · subst h
    rw [inductionβComponent_classOf_tensorUnit_self,
      coevaluation_comp_inductionTerm_comp_counitSummand, biproduct.ι_π_self]
  · rw [inductionβComponent_classOf_tensorUnit_of_ne k V h, biproduct.ι_π_ne _ h]
    simp

variable (F)

/-- **The right adjunction for induction into the centre of a tensor functor**:
`forget F ⊣ induction k F`, for a strong monoidal, additive, `k`-linear functor `F` from a fusion
category over an algebraically closed field `k` into a `k`-linear monoidal category with bilinear
tensor product and finite biproducts. No pivotal structure is assumed. -/
def forgetInductionAdjunction : forget F ⊣ induction k F where
  unit :=
    { app Z :=
        { f := unitF Z.halfBraiding
          comm U := by
            simp only [Functor.comp_obj, induction_obj, inductionCenterObj_halfBraiding,
              inductionHalfBraiding_β_hom, Functor.id_obj]
            exact unitF_comm k Z.halfBraiding U }
      naturality _ _ φ := by ext; exact unitF_naturality φ.f φ.comm }
  counit :=
    { app V := counitF V
      naturality _ _ h := counitF_naturality h }
  left_triangle_components Z := by
    simp only [forget_map]
    exact unitF_comp_counitF Z.halfBraiding
  right_triangle_components V := by
    ext
    simp only [comp_f, id_f]
    exact unitF_inductionHalfBraiding_comp_inductionMap_counitF k V

/-- The induction functor into the centre of `F` is a right adjoint. -/
instance instIsRightAdjointInduction : (induction k F).IsRightAdjoint :=
  (forgetInductionAdjunction k F).isRightAdjoint

/-- The component of the unit of `forgetInductionAdjunction` at `Z` on the summand of `S`: insert
the image of the coevaluation of `S` and move `Z` past `F S` with its half-braiding. -/
@[reassoc (attr := simp)]
theorem forgetInductionAdjunction_unit_app_f_comp_π (Z : F.RelativeCenter) (S : SimpleClasses C) :
    ((forgetInductionAdjunction k F).unit.app Z).f ≫ biproduct.π (inductionSummand F Z.obj) S =
      (ρ_ Z.obj).inv ≫ Z.obj ◁ (ε F ≫ F.map (η_ S.repr S.reprᘁ) ≫ δ F S.repr S.reprᘁ) ≫
        (α_ _ _ _).inv ≫ (Z.halfBraiding.β S.repr).hom ▷ F.obj S.reprᘁ ≫ (α_ _ _ _).hom :=
  unitF_comp_π _ _

/-- The counit of `forgetInductionAdjunction` at `V` projects onto the summand of the class `R` of
the unit and removes `F R` and `F Rᘁ` through the isomorphism `R ≅ 𝟙_ C` and the right adjoint
mate of its inverse. -/
@[reassoc, simp]
theorem forgetInductionAdjunction_counit_app (V : D) :
    (forgetInductionAdjunction k F).counit.app V =
      biproduct.π (inductionSummand F V) (SimpleClasses.classOf (𝟙_ C)) ≫ (α_ _ _ _).inv ≫
        F.map (SimpleClasses.classOfReprIso (𝟙_ C)).hom ▷ V ▷
          F.obj (SimpleClasses.classOf (𝟙_ C)).reprᘁ ≫
        η F ▷ V ▷ F.obj (SimpleClasses.classOf (𝟙_ C)).reprᘁ ≫ (α_ _ _ _).hom ≫ (λ_ _).hom ≫
        V ◁ F.map (((SimpleClasses.classOfReprIso (𝟙_ C)).inv)ᘁ) ≫ V ◁ η F ≫ (ρ_ V).hom := by
  -- The counit is by definition the private `counitF V`; `change` states that unfolding. Unfolding
  -- `forgetInductionAdjunction` with `dsimp` instead leaves the two sides equal only up to
  -- definitional unfolding of the objects, which `simp only` does not close.
  change counitF V = _
  simp only [counitF, counitSummand, comp_whiskerRight, whiskerRight_tensor,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Fusion

end CategoryTheory.Functor.RelativeCenter
