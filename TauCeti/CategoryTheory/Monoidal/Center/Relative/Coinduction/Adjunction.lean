/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Coinduction.Basic

/-!
# The left adjunction for coinduction into the centre of a tensor functor

Let `C` be a fusion category over an algebraically closed field `k`: a rigid, `k`-linear, finite
semisimple abelian monoidal category with simple unit, finitely many simple classes and
finite-dimensional morphism spaces. Let `D` be a `k`-linear monoidal category with bilinear tensor
product and finite biproducts, and `F : C ⥤ D` a strong monoidal, additive, `k`-linear functor. In
`TauCeti.CategoryTheory.Monoidal.Center.Relative.Coinduction.Basic` the coinduction functor
`Functor.RelativeCenter.coinduction k F : D ⥤ Z(F)` sends `V` to `⨁ S, F S ⊗ V ⊗ F (ᘁS)` with a
half-braiding built from dual bases of the spaces `S ⟶ U ⊗ T` of `C`. This file shows that it is
left adjoint to the forgetful functor `Z(F) ⥤ D`:
`Functor.RelativeCenter.coinductionForgetAdjunction k F : coinduction k F ⊣ forget F`.

The counit at an object `X` of `Z(F)` with half-braiding `β` is, on the summand of `S`,

`F S ⊗ X ⊗ F (ᘁS) ⟶ X ⊗ F S ⊗ F (ᘁS) ⟶ X`,

which moves `F S` past `X` with `β⁻¹` and contracts `F S ⊗ F (ᘁS)` with the image of the evaluation
of `S` against its left dual. It commutes with the half-braidings because of the completeness
relation `∑ bᵢ* ≫ bᵢ = 𝟙 (U ⊗ T)`, summed over the simple classes `S` and dual bases `bᵢ` of
`S ⟶ U ⊗ T`: the summands of the inverse half-braiding of the coinduced object contract, against
the evaluation of `S`, to the image of `bᵢ* ≫ bᵢ`.

The unit at `V` is the inclusion of the summand `F R ⊗ V ⊗ F (ᘁR)` of the class `R` of the tensor
unit, preceded by the identifications `𝟙_ D ≅ F (𝟙_ C) ≅ F R` and `𝟙_ D ≅ F (𝟙_ C) ⟶ F (ᘁR)`
induced by an isomorphism `u : R ≅ 𝟙_ C`, the second through the left adjoint mate
`ᘁu.hom : 𝟙_ C ⟶ ᘁR`. This uses that the tensor unit is simple. The triangle identity at coinduced
objects reduces, summand by summand, to the zigzag identity of the image of the pairing of `ᘁS` and
`S`: the component of the inverse half-braiding past `F S` from the summand of `R` into that of
`S'` vanishes unless `S' = S`.

No pivotal structure is used, and since the counit contracts with the evaluations of the left
duals, no normalization is needed either, in contrast with
`CategoryTheory.Center.inductionForgetAdjunction`, which exhibits the functor built from *right*
duals as a left adjoint. The composite of the forgetful functor with coinduction carries the
comonad of this adjunction, the central comonad of `F`, whose cohomology is compared with the
Davydov–Yetter cohomology of `F`.

## Main declarations

* `CategoryTheory.Functor.RelativeCenter.coinductionForgetAdjunction`: the adjunction
  `coinduction k F ⊣ forget F`, so that `coinduction k F` is a left adjoint
  (`CategoryTheory.Functor.RelativeCenter.instIsLeftAdjointCoinduction`);
* `CategoryTheory.Functor.RelativeCenter.coinductionForgetAdjunction_unit_app` and
  `CategoryTheory.Functor.RelativeCenter.ι_comp_coinductionForgetAdjunction_counit_app_f`: its
  unit and the components of its counit.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Section 3.2.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§7.13, 9.3
* The argument is the mirror image of the one for the right adjunction
  `CategoryTheory.Functor.RelativeCenter.forgetInductionAdjunction`, with left duals in place of
  right duals and all arrows reversed.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Module TauCeti Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RelativeCenter

section Cowedge

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {F : C ⥤ D} [F.Monoidal]

/-- The `Y`-component `F Y ⊗ X ⊗ F (ᘁY) ⟶ X` of the counit at an object with half-braiding `b`:
move `F Y` past `X` and contract it with `F (ᘁY)` through the image of the evaluation of `Y`. -/
private def counitCowedge {X : D} (b : F.RelativeHalfBraiding X) (Y : C) :
    F.obj Y ⊗ X ⊗ F.obj (ᘁY : C) ⟶ X :=
  (α_ _ _ _).inv ≫ (b.β Y).inv ▷ F.obj (ᘁY : C) ≫ (α_ _ _ _).hom ≫
    X ◁ (μ F Y (ᘁY : C) ≫ F.map (ε_ (ᘁY : C) Y) ≫ η F) ≫ (ρ_ X).hom

/-- The morphism `F U ⊗ F T ⊗ X ⊗ F (ᘁT) ⟶ X ⊗ F U` which moves `F (U ⊗ T)` past `X`, applies the
image of `h : U ⊗ T ⟶ U ⊗ T` and contracts `F T ⊗ F (ᘁT)`. For `h` the identity it is the
`T`-component of the counit followed by the inverse half-braiding (`counitTerm_id`). -/
private def counitTerm {X : D} (b : F.RelativeHalfBraiding X) (U T : C) (h : U ⊗ T ⟶ U ⊗ T) :
    F.obj U ⊗ F.obj T ⊗ X ⊗ F.obj (ᘁT : C) ⟶ X ⊗ F.obj U :=
  (α_ _ _ _).inv ≫ μ F U T ▷ (X ⊗ F.obj (ᘁT : C)) ≫ (α_ _ _ _).inv ≫
    (b.β (U ⊗ T)).inv ▷ F.obj (ᘁT : C) ≫ (α_ _ _ _).hom ≫
    X ◁ (F.map h ▷ F.obj (ᘁT : C) ≫ δ F U T ▷ F.obj (ᘁT : C) ≫ (α_ _ _ _).hom ≫
      F.obj U ◁ (μ F T (ᘁT : C) ≫ F.map (ε_ (ᘁT : C) T) ≫ η F) ≫ (ρ_ (F.obj U)).hom)

private theorem counitTerm_id {X : D} (b : F.RelativeHalfBraiding X) (U T : C) :
    counitTerm b U T (𝟙 _) = F.obj U ◁ counitCowedge b T ≫ (b.β U).inv := by
  calc
    _ = 𝟙 _ ⊗≫ (μ F U T ▷ X ≫ (b.β (U ⊗ T)).inv) ▷ F.obj (ᘁT : C) ⊗≫
          X ◁ δ F U T ▷ F.obj (ᘁT : C) ⊗≫
          X ◁ F.obj U ◁ (μ F T (ᘁT : C) ≫ F.map (ε_ (ᘁT : C) T) ≫ η F) ⊗≫ 𝟙 _ := by
      simp only [counitTerm, Functor.map_id, id_whiskerRight, Category.id_comp]; monoidal
    _ = 𝟙 _ ⊗≫ F.obj U ◁ (b.β T).inv ▷ F.obj (ᘁT : C) ⊗≫
          (b.β U).inv ▷ F.obj T ▷ F.obj (ᘁT : C) ⊗≫ X ◁ (μ F U T ≫ δ F U T) ▷ F.obj (ᘁT : C) ⊗≫
          X ◁ F.obj U ◁ (μ F T (ᘁT : C) ≫ F.map (ε_ (ᘁT : C) T) ≫ η F) ⊗≫ 𝟙 _ := by
      rw [b.monoidal_inv]; monoidal
    _ = 𝟙 _ ⊗≫ F.obj U ◁ (b.β T).inv ▷ F.obj (ᘁT : C) ⊗≫
          ((b.β U).inv ▷ (F.obj T ⊗ F.obj (ᘁT : C)) ≫
            (X ⊗ F.obj U) ◁ (μ F T (ᘁT : C) ≫ F.map (ε_ (ᘁT : C) T) ≫ η F)) ⊗≫ 𝟙 _ := by
      rw [μ_δ]; monoidal
    _ = _ := by
      rw [← whisker_exchange]
      simp only [counitCowedge, MonoidalCategory.whiskerLeft_comp]
      monoidal

variable (F) in
/-- The morphism `V ⟶ F R ⊗ V ⊗ F (ᘁR)` induced by an isomorphism `u : R ≅ 𝟙_ C`: it inserts `F R`
through `u⁻¹` and `F (ᘁR)` through the left adjoint mate `ᘁu.hom : 𝟙_ C ⟶ ᘁR`. -/
private def unitSummand {R : C} (u : R ≅ 𝟙_ C) (V : D) : V ⟶ F.obj R ⊗ V ⊗ F.obj (ᘁR : C) :=
  (ρ_ V).inv ≫ V ◁ (ε F ≫ F.map (ᘁ(u.hom))) ≫ (λ_ _).inv ≫
    (ε F ≫ F.map u.inv) ▷ (V ⊗ F.obj (ᘁR : C))

private theorem unitSummand_naturality {R : C} (u : R ≅ 𝟙_ C) {V V' : D} (h : V ⟶ V') :
    h ≫ unitSummand F u V' = unitSummand F u V ≫ F.obj R ◁ h ▷ F.obj (ᘁR : C) := by
  simp only [unitSummand]
  calc
    _ = 𝟙 _ ⊗≫ (h ▷ 𝟙_ D ≫ V' ◁ (ε F ≫ F.map (ᘁ(u.hom)))) ⊗≫
          (ε F ≫ F.map u.inv) ▷ (V' ⊗ F.obj (ᘁR : C)) := by
      monoidal
    _ = 𝟙 _ ⊗≫ V ◁ (ε F ≫ F.map (ᘁ(u.hom))) ⊗≫
          (𝟙_ D ◁ h ▷ F.obj (ᘁR : C) ≫ (ε F ≫ F.map u.inv) ▷ (V' ⊗ F.obj (ᘁR : C))) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The left adjoint mate `ᘁu.hom`, together with `u⁻¹`, is contracted by the image of the
evaluation of `R` to the identity. -/
private theorem leftAdjointMate_map_comp_evaluation {R : C} (u : R ≅ 𝟙_ C) :
    (ε F ≫ F.map (ᘁ(u.hom))) ≫ (λ_ _).inv ≫ (ε F ≫ F.map u.inv) ▷ F.obj (ᘁR : C) ≫
      μ F R (ᘁR : C) ≫ F.map (ε_ (ᘁR : C) R) ≫ η F = 𝟙 (𝟙_ D) := by
  have hC : (ᘁ(u.hom)) ≫ (λ_ _).inv ≫ u.inv ▷ (ᘁR : C) ≫ ε_ (ᘁR : C) R = 𝟙 (𝟙_ C) := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftAdjointMate_comp_evaluation,
      inv_hom_whiskerRight_assoc]
    -- The chosen left dual of the unit is the unit itself; reduce it for unitor rewriting.
    dsimp only [HasLeftDual.leftDual]
    rw [TauCeti.ExactPairing.unit_evaluation, ← unitors_equal, Iso.inv_hom_id]
  have h := congrArg (fun f ↦ ε F ≫ F.map f ≫ η F) hC
  simp only [Functor.map_comp, map_whiskerRight, map_leftUnitor_inv, Category.assoc, μ_δ_assoc,
    Functor.map_id, Category.id_comp, ε_η] at h
  rw [← h]
  simp only [comp_whiskerRight, Category.assoc]

/-- The unit followed by the counit, at the summand of an object `R ≅ 𝟙_ C`, is the identity. -/
private theorem unitSummand_comp_counitCowedge {R : C} (u : R ≅ 𝟙_ C) {X : D}
    (b : F.RelativeHalfBraiding X) : unitSummand F u X ≫ counitCowedge b R = 𝟙 X := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (ε F ≫ F.map (ᘁ(u.hom))) ⊗≫ ε F ▷ X ▷ F.obj (ᘁR : C) ⊗≫
          (F.map u.inv ▷ X ≫ (b.β R).inv) ▷ F.obj (ᘁR : C) ⊗≫
          X ◁ (μ F R (ᘁR : C) ≫ F.map (ε_ (ᘁR : C) R) ≫ η F) ⊗≫ 𝟙 _ := by
      simp only [unitSummand, counitCowedge]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (ε F ≫ F.map (ᘁ(u.hom))) ⊗≫
          (ε F ▷ X ≫ (b.β (𝟙_ C)).inv) ▷ F.obj (ᘁR : C) ⊗≫ X ◁ F.map u.inv ▷ F.obj (ᘁR : C) ⊗≫
          X ◁ (μ F R (ᘁR : C) ≫ F.map (ε_ (ᘁR : C) R) ≫ η F) ⊗≫ 𝟙 _ := by
      rw [b.naturality_inv]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((ε F ≫ F.map (ᘁ(u.hom))) ≫ (λ_ _).inv ≫
          (ε F ≫ F.map u.inv) ▷ F.obj (ᘁR : C) ≫
          μ F R (ᘁR : C) ≫ F.map (ε_ (ᘁR : C) R) ≫ η F) ⊗≫ 𝟙 _ := by
      rw [b.unit_inv]; simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = _ := by rw [leftAdjointMate_map_comp_evaluation]; monoidal

end Cowedge

section Term

variable (k : Type w) [Field k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable {F : C ⥤ D} [F.Monoidal]

/-- The left adjoint mate `ᘁu.hom : 𝟙_ C ⟶ ᘁR`, followed by the mate of
`ρ⁻¹ ≫ A ◁ u.inv : A ⟶ A ⊗ R`, is the coevaluation of `ᘁA`. -/
private theorem leftAdjointMate_comp_coinductionMate {A R : C} (u : R ≅ 𝟙_ C) :
    (ᘁ(u.hom)) ≫ coinductionMate k A ((ρ_ A).inv ≫ A ◁ u.inv) = η_ (ᘁA : C) A := by
  have hη : (ᘁ(u.hom)) = η_ (ᘁR : C) R ≫ (ᘁR : C) ◁ u.hom ≫ (ρ_ _).hom := by
    rw [← coevaluation_comp_leftAdjointMate_assoc]
    -- The chosen left dual of the unit is the unit itself; reduce it for unitor rewriting.
    dsimp only [HasLeftDual.leftDual]
    rw [TauCeti.ExactPairing.unit_coevaluation, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [hη]
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc,
    reassoc_of% (coevaluation_comp_coinductionMate_whiskerRight k ((ρ_ A).inv ≫ A ◁ u.inv))]
  calc
    _ = 𝟙 _ ⊗≫ η_ (ᘁA : C) A ⊗≫ (ᘁA : C) ◁ A ◁ (u.inv ≫ u.hom) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

omit [Preadditive D] [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The image under `F` of `whiskerLeft_coinductionMate_comp_evaluation`. -/
private theorem whiskerLeft_map_coinductionMate_comp_evaluation {U A T : C} (f : A ⟶ U ⊗ T) :
    F.obj A ◁ (F.map (coinductionMate k U f) ≫ δ F (ᘁA : C) U) ≫ (α_ _ _ _).inv ≫
        (μ F A (ᘁA : C) ≫ F.map (ε_ (ᘁA : C) A) ≫ η F) ▷ F.obj U =
      F.map f ▷ F.obj (ᘁT : C) ≫ δ F U T ▷ F.obj (ᘁT : C) ≫ (α_ _ _ _).hom ≫
        F.obj U ◁ (μ F T (ᘁT : C) ≫ F.map (ε_ (ᘁT : C) T) ≫ η F) ≫ (ρ_ _).hom ≫
          (λ_ _).inv := by
  calc
    _ = μ F A (ᘁT : C) ≫ F.map (A ◁ coinductionMate k U f ≫ (α_ _ _ _).inv ≫
          ε_ (ᘁA : C) A ▷ U ≫ (λ_ U).hom) ≫ (λ_ _).inv := by
      simp only [Functor.map_comp, map_leftUnitor, map_whiskerRight, map_associator_inv,
        map_whiskerLeft, Category.assoc, μ_δ_assoc, Iso.hom_inv_id, Category.comp_id,
        comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    _ = μ F A (ᘁT : C) ≫ F.map (f ▷ (ᘁT : C) ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (ᘁT : C) T ≫
          (ρ_ U).hom) ≫ (λ_ _).inv := by
      rw [reassoc_of% (whiskerLeft_coinductionMate_comp_evaluation k f), Iso.inv_hom_id,
        Category.comp_id]
    _ = _ := by
      simp only [Functor.map_comp, map_rightUnitor, map_whiskerRight, map_associator,
        map_whiskerLeft, Category.assoc, μ_δ_assoc, MonoidalCategory.whiskerLeft_comp]

variable [F.Additive] [F.Linear k]

/-- The building block `coinductionTerm k F X g f` of the inverse half-braiding of the coinduced
object, followed by the `A`-component of the counit, is `counitTerm b U T (g ≫ f)`. -/
private theorem coinductionTerm_comp_counitCowedge_whiskerRight {X : D}
    (b : F.RelativeHalfBraiding X) {U A T : C} (g : U ⊗ T ⟶ A) (f : A ⟶ U ⊗ T) :
    coinductionTerm k F X g f ≫ counitCowedge b A ▷ F.obj U = counitTerm b U T (g ≫ f) := by
  rw [coinductionTerm_apply, counitCowedge, counitTerm]
  calc
    _ = 𝟙 _ ⊗≫ μ F U T ▷ X ▷ F.obj (ᘁT : C) ⊗≫ F.map g ▷ X ▷ F.obj (ᘁT : C) ⊗≫
          ((F.obj A ⊗ X) ◁ (F.map (coinductionMate k U f) ≫ δ F (ᘁA : C) U) ≫
            (b.β A).inv ▷ (F.obj (ᘁA : C) ⊗ F.obj U)) ⊗≫
          X ◁ (μ F A (ᘁA : C) ≫ F.map (ε_ (ᘁA : C) A) ≫ η F) ▷ F.obj U ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ μ F U T ▷ X ▷ F.obj (ᘁT : C) ⊗≫
          (F.map g ▷ X ≫ (b.β A).inv) ▷ F.obj (ᘁT : C) ⊗≫
          X ◁ (F.obj A ◁ (F.map (coinductionMate k U f) ≫ δ F (ᘁA : C) U) ≫ (α_ _ _ _).inv ≫
            (μ F A (ᘁA : C) ≫ F.map (ε_ (ᘁA : C) A) ≫ η F) ▷ F.obj U) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [b.naturality_inv, whiskerLeft_map_coinductionMate_comp_evaluation]
      simp only [Functor.map_comp, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      monoidal

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [CategoryTheory.Linear k D] [MonoidalLinear k D] [F.Linear k] in
private theorem counitTerm_sum {X : D} (b : F.RelativeHalfBraiding X) (U T : C) {ι : Type*}
    (s : Finset ι) (h : ι → (U ⊗ T ⟶ U ⊗ T)) :
    counitTerm b U T (∑ i ∈ s, h i) = ∑ i ∈ s, counitTerm b U T (h i) := by
  simp only [counitTerm, Functor.map_sum, sum_whiskerRight, Preadditive.comp_sum, whiskerLeft_sum,
    Preadditive.sum_comp]

/-- At a coinduced object, the unit followed by the counit on the summand of `S` is the identity:
`coinductionTerm` of `S ⊗ R ≅ S` and its inverse, contracted against the evaluation of `S` and
the identification of `R` with `𝟙_ C`, is a zigzag. -/
private theorem unitSummand_comp_coinductionTerm_comp_evaluation {S R : C} (u : R ≅ 𝟙_ C)
    (V : D) :
    F.obj S ◁ unitSummand F u V ▷ F.obj (ᘁS : C) ≫ (α_ _ _ _).inv ≫
        coinductionTerm k F V (S ◁ u.hom ≫ (ρ_ S).hom) ((ρ_ S).inv ≫ S ◁ u.inv) ▷
          F.obj (ᘁS : C) ≫ (α_ _ _ _).hom ≫
        (F.obj S ⊗ V ⊗ F.obj (ᘁS : C)) ◁
          (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ≫ (ρ_ _).hom = 𝟙 _ := by
  have hP : F.obj S ◁ (ε F ≫ F.map u.inv) ≫ μ F S R ≫ F.map (S ◁ u.hom ≫ (ρ_ S).hom) =
      (ρ_ (F.obj S)).hom := by
    rw [LaxMonoidal.right_unitality F S, F.map_comp, ← μ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, ← F.map_comp, Iso.inv_hom_id,
      F.map_id, Category.comp_id]
  have hQ : ((ε F ≫ F.map (ᘁ(u.hom))) ≫
      F.map (coinductionMate k S ((ρ_ S).inv ≫ S ◁ u.inv)) ≫ δ F (ᘁS : C) S) ▷ F.obj (ᘁS : C) ≫
        (α_ _ _ _).hom ≫ F.obj (ᘁS : C) ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) =
      (λ_ _).hom ≫ (ρ_ _).inv := by
    rw [Category.assoc, ← F.map_comp_assoc, leftAdjointMate_comp_coinductionMate]
    -- The zigzag identity of the image pairing `(F (ᘁS), F S)`, with its coevaluation and
    -- evaluation unfolded to the comparisons of `F`.
    let := F.mapExactPairing (ᘁS : C) S
    have h := ExactPairing.evaluation_coevaluation (F.obj (ᘁS : C)) (F.obj S)
    rw [Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_evaluation] at h
    simpa using h
  calc
    _ = 𝟙 _ ⊗≫ F.obj S ◁ V ◁ (ε F ≫ F.map (ᘁ(u.hom))) ▷ F.obj (ᘁS : C) ⊗≫
          (F.obj S ◁ (ε F ≫ F.map u.inv) ≫ μ F S R ≫ F.map (S ◁ u.hom ≫ (ρ_ S).hom)) ▷ V ▷
            F.obj (ᘁR : C) ▷ F.obj (ᘁS : C) ⊗≫
          F.obj S ◁ V ◁ (F.map (coinductionMate k S ((ρ_ S).inv ≫ S ◁ u.inv)) ≫
            δ F (ᘁS : C) S) ▷ F.obj (ᘁS : C) ⊗≫
          F.obj S ◁ V ◁ F.obj (ᘁS : C) ◁
            (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ⊗≫ 𝟙 _ := by
      simp only [coinductionTerm_apply, unitSummand]; monoidal
    _ = 𝟙 _ ⊗≫ F.obj S ◁ V ◁ (((ε F ≫ F.map (ᘁ(u.hom))) ≫
          F.map (coinductionMate k S ((ρ_ S).inv ≫ S ◁ u.inv)) ≫ δ F (ᘁS : C) S) ▷
            F.obj (ᘁS : C) ≫ (α_ _ _ _).hom ≫
              F.obj (ᘁS : C) ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F)) ⊗≫ 𝟙 _ := by
      rw [hP]; simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]; monoidal
    _ = _ := by rw [hQ]; monoidal

end Term

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Fintype (SimpleClasses C)]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [HasFiniteBiproducts D]
variable {F : C ⥤ D} [F.Monoidal] [F.Additive] [F.Linear k]

/-- The underlying morphism `⨁ S, F S ⊗ X ⊗ F (ᘁS) ⟶ X` of the counit of
`coinductionForgetAdjunction` at an object with half-braiding `b`. -/
private def counitF {X : D} (b : F.RelativeHalfBraiding X) : coinductionObj F X ⟶ X :=
  biproduct.desc fun S ↦ counitCowedge b S.repr

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [F.Additive]
  [F.Linear k] in
@[reassoc]
private theorem ι_comp_counitF {X : D} (b : F.RelativeHalfBraiding X) (S : SimpleClasses C) :
    biproduct.ι (coinductionSummand F X) S ≫ counitF b = counitCowedge b S.repr :=
  biproduct.ι_desc _ _

/-- The counit commutes with the inverse half-braidings. -/
private theorem whiskerLeft_counitF_comp_β_inv {X : D} (b : F.RelativeHalfBraiding X) (U : C) :
    F.obj U ◁ counitF b ≫ (b.β U).inv = coinductionβInv k F X U ≫ counitF b ▷ F.obj U := by
  refine biproduct.hom_ext_whiskerLeft fun T ↦ ?_
  -- On the summand of `T`, both sides are `counitTerm` of the completeness relation for `U ⊗ T`.
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ι_comp_counitF, ← counitTerm_id,
    ← sum_sum_homDual_comp_eq_id (k := k) (U ⊗ T.repr) fun S ↦ Module.finBasis k _, counitF,
    biproduct.desc_eq, sum_whiskerRight]
  simp only [Preadditive.comp_sum, comp_whiskerRight, counitTerm_sum,
    ← coinductionTerm_comp_counitCowedge_whiskerRight k b]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [whiskerLeft_ι_coinductionβInv_whiskerRight_π_assoc,
    coinductionβComponent_eq k F X U _ _ (Module.finBasis k _), Preadditive.sum_comp]

/-- The counit commutes with the half-braidings. -/
private theorem counitF_comm [RightRigidCategory C] {X : D} (b : F.RelativeHalfBraiding X)
    (U : C) :
    counitF b ▷ F.obj U ≫ (b.β U).hom =
      ((coinductionHalfBraiding k F X).β U).hom ≫ F.obj U ◁ counitF b := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv, coinductionHalfBraiding_β_inv]
  exact (whiskerLeft_counitF_comp_β_inv k b U).symm

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [F.Additive]
  [F.Linear k] in
/-- The counit is natural in morphisms commuting with the half-braidings. -/
private theorem counitF_naturality {X X' : D} {b : F.RelativeHalfBraiding X}
    {b' : F.RelativeHalfBraiding X'} (f : X ⟶ X')
    (hf : ∀ U, f ▷ F.obj U ≫ (b'.β U).hom = (b.β U).hom ≫ F.obj U ◁ f) :
    coinductionMap F f ≫ counitF b' = counitF b ≫ f := by
  have hf' (U : C) : F.obj U ◁ f ≫ (b'.β U).inv = (b.β U).inv ≫ f ▷ F.obj U := by
    rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc]
  refine biproduct.hom_ext' _ _ fun S ↦ ?_
  rw [biproduct.ι_map_assoc, ι_comp_counitF, ι_comp_counitF_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (F.obj S.repr ◁ f ≫ (b'.β S.repr).inv) ▷ F.obj (ᘁS.repr : C) ⊗≫
          X' ◁ (μ F S.repr (ᘁS.repr : C) ≫ F.map (ε_ (ᘁS.repr : C) S.repr) ≫ η F) ⊗≫ 𝟙 _ := by
      simp only [counitCowedge]; monoidal
    _ = 𝟙 _ ⊗≫ (b.β S.repr).inv ▷ F.obj (ᘁS.repr : C) ⊗≫
          (f ▷ (F.obj S.repr ⊗ F.obj (ᘁS.repr : C)) ≫
            X' ◁ (μ F S.repr (ᘁS.repr : C) ≫ F.map (ε_ (ᘁS.repr : C) S.repr) ≫ η F)) ⊗≫
          𝟙 _ := by
      rw [hf']; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [counitCowedge]; monoidal

variable [Simple (𝟙_ C)]

/-- The unit of `coinductionForgetAdjunction` at `V`: the inclusion of the summand of the class of
the unit, identified with `V`. -/
private def unitF (V : D) : V ⟶ coinductionObj F V :=
  unitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V ≫
    biproduct.ι (coinductionSummand F V) (SimpleClasses.classOf (𝟙_ C))

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [F.Additive]
  [F.Linear k] in
private theorem unitF_naturality {V V' : D} (h : V ⟶ V') :
    h ≫ unitF V' = unitF V ≫ coinductionMap F h := by
  rw [unitF, unitF, Category.assoc, biproduct.ι_map, reassoc_of% unitSummand_naturality]

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D] [F.Additive]
  [F.Linear k] in
private theorem unitF_comp_counitF {X : D} (b : F.RelativeHalfBraiding X) :
    unitF X ≫ counitF b = 𝟙 X := by
  rw [unitF, Category.assoc, ι_comp_counitF, unitSummand_comp_counitCowedge]

omit [Fintype (SimpleClasses C)] [HasFiniteBiproducts D] in
/-- Off the diagonal, the components of the inverse half-braiding past `F S` out of the summand of
the class of the unit vanish. -/
private theorem coinductionβComponent_classOf_tensorUnit_of_ne (V : D) {S S' : SimpleClasses C}
    (h : S' ≠ S) :
    coinductionβComponent k F V S.repr S' (SimpleClasses.classOf (𝟙_ C)) = 0 := by
  have := SimpleClasses.homOrthogonal_repr (D := C) h
  rw [coinductionβComponent_eq k F V S.repr S' _ (Module.finBasis k _)]
  exact Basis.sum_homDual_eq_zero_of_iso _
    (whiskerLeftIso S.repr (SimpleClasses.classOfReprIso (𝟙_ C)) ≪≫ ρ_ _) _

omit [Fintype (SimpleClasses C)] [HasFiniteBiproducts D] in
/-- On the diagonal, the component of the inverse half-braiding past `F S` out of the summand of
the class of the unit is `coinductionTerm` of `S ⊗ R ≅ S` and its inverse. -/
private theorem coinductionβComponent_classOf_tensorUnit_self (V : D) (S : SimpleClasses C) :
    coinductionβComponent k F V S.repr S (SimpleClasses.classOf (𝟙_ C)) =
      coinductionTerm k F V (S.repr ◁ (SimpleClasses.classOfReprIso (𝟙_ C)).hom ≫ (ρ_ _).hom)
        ((ρ_ _).inv ≫ S.repr ◁ (SimpleClasses.classOfReprIso (𝟙_ C)).inv) := by
  rw [coinductionβComponent_eq k F V S.repr S _ (Module.finBasis k _), Basis.sum_homDual_eq_of_iso _
    ((ρ_ S.repr).symm ≪≫ whiskerLeftIso S.repr (SimpleClasses.classOfReprIso (𝟙_ C)).symm)]
  simp

variable [RightRigidCategory C]

/-- The components of the coinduced unit, followed by the counit at a coinduced object. -/
private theorem ι_comp_coinductionMap_unitF_comp_counitF_comp_π (V : D) (S S' : SimpleClasses C) :
    biproduct.ι (coinductionSummand F V) S ≫ coinductionMap F (unitF V) ≫
        counitF (coinductionHalfBraiding k F V) ≫ biproduct.π (coinductionSummand F V) S' =
      F.obj S.repr ◁ unitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V ▷
          F.obj (ᘁS.repr : C) ≫ (α_ _ _ _).inv ≫
        coinductionβComponent k F V S.repr S' (SimpleClasses.classOf (𝟙_ C)) ▷
          F.obj (ᘁS.repr : C) ≫ (α_ _ _ _).hom ≫
        coinductionSummand F V S' ◁
          (μ F S.repr (ᘁS.repr : C) ≫ F.map (ε_ (ᘁS.repr : C) S.repr) ≫ η F) ≫ (ρ_ _).hom := by
  rw [biproduct.ι_map_assoc, ι_comp_counitF_assoc, counitCowedge, coinductionHalfBraiding_β_inv,
    unitF]
  calc
    _ = 𝟙 _ ⊗≫ F.obj S.repr ◁ unitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V ▷
            F.obj (ᘁS.repr : C) ⊗≫
          (F.obj S.repr ◁ biproduct.ι (coinductionSummand F V) (SimpleClasses.classOf (𝟙_ C)) ≫
            coinductionβInv k F V S.repr) ▷ F.obj (ᘁS.repr : C) ⊗≫
          (coinductionObj F V ◁
              (μ F S.repr (ᘁS.repr : C) ≫ F.map (ε_ (ᘁS.repr : C) S.repr) ≫ η F) ≫
            biproduct.π (coinductionSummand F V) S' ▷ 𝟙_ D) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ F.obj S.repr ◁ unitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V ▷
            F.obj (ᘁS.repr : C) ⊗≫
          (F.obj S.repr ◁ biproduct.ι (coinductionSummand F V) (SimpleClasses.classOf (𝟙_ C)) ≫
            coinductionβInv k F V S.repr ≫
              biproduct.π (coinductionSummand F V) S' ▷ F.obj S.repr) ▷ F.obj (ᘁS.repr : C) ⊗≫
          coinductionSummand F V S' ◁
            (μ F S.repr (ᘁS.repr : C) ≫ F.map (ε_ (ᘁS.repr : C) S.repr) ≫ η F) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whiskerLeft_ι_coinductionβInv_whiskerRight_π]; monoidal

/-- The triangle identity at coinduced objects. -/
private theorem coinductionMap_unitF_comp_counitF_coinductionHalfBraiding (V : D) :
    coinductionMap F (unitF V) ≫ counitF (coinductionHalfBraiding k F V) =
      𝟙 (coinductionObj F V) := by
  refine biproduct.hom_ext' _ _ fun S ↦ biproduct.hom_ext _ _ fun S' ↦ ?_
  simp only [Category.assoc, Category.id_comp]
  rw [ι_comp_coinductionMap_unitF_comp_counitF_comp_π]
  by_cases h : S' = S
  · subst h
    rw [coinductionβComponent_classOf_tensorUnit_self,
      unitSummand_comp_coinductionTerm_comp_evaluation, biproduct.ι_π_self]
  · rw [coinductionβComponent_classOf_tensorUnit_of_ne k V h, biproduct.ι_π_ne _ (Ne.symm h)]
    simp

variable (F)

/-- **The left adjunction for coinduction into the centre of a tensor functor**:
`coinduction k F ⊣ forget F`, for a strong monoidal, additive, `k`-linear functor `F` from a fusion
category over an algebraically closed field `k` into a `k`-linear monoidal category with bilinear
tensor product and finite biproducts. No pivotal structure is assumed. -/
def coinductionForgetAdjunction : coinduction k F ⊣ forget F where
  unit :=
    { app V := unitF V
      naturality _ _ h := unitF_naturality h }
  counit :=
    { app Z :=
        { f := counitF Z.halfBraiding
          comm U := by
            simp only [Functor.comp_obj, coinduction_obj, coinductionCenterObj_halfBraiding,
              Functor.id_obj]
            exact counitF_comm k Z.halfBraiding U }
      naturality _ _ φ := by ext; exact counitF_naturality φ.f φ.comm }
  left_triangle_components V := by
    ext
    simp only [comp_f, id_f]
    exact coinductionMap_unitF_comp_counitF_coinductionHalfBraiding k V
  right_triangle_components Z := by
    simp only [forget_map]
    exact unitF_comp_counitF Z.halfBraiding

/-- The coinduction functor into the centre of `F` is a left adjoint. -/
instance instIsLeftAdjointCoinduction : (coinduction k F).IsLeftAdjoint :=
  (coinductionForgetAdjunction k F).isLeftAdjoint

/-- The component of the counit of `coinductionForgetAdjunction` at `Z` on the summand of `S`: move
`F S` past `Z` with its inverse half-braiding and contract it with `F (ᘁS)` through the image of
the evaluation of `S`. -/
@[simp]
theorem ι_comp_coinductionForgetAdjunction_counit_app_f (Z : F.RelativeCenter)
    (S : SimpleClasses C) :
    biproduct.ι (coinductionSummand F Z.obj) S ≫
        ((coinductionForgetAdjunction k F).counit.app Z).f =
      (α_ _ _ _).inv ≫ (Z.halfBraiding.β S.repr).inv ▷ F.obj (ᘁS.repr : C) ≫ (α_ _ _ _).hom ≫
        Z.obj ◁ (μ F S.repr (ᘁS.repr : C) ≫ F.map (ε_ (ᘁS.repr : C) S.repr) ≫ η F) ≫
          (ρ_ Z.obj).hom :=
  ι_comp_counitF _ _

/-- The unit of `coinductionForgetAdjunction` at `V` inserts `F R` and `F (ᘁR)`, for the class `R`
of the unit, through the inverse of the isomorphism `R ≅ 𝟙_ C` and its left adjoint mate, and
includes the summand of `R`. -/
@[reassoc, simp]
theorem coinductionForgetAdjunction_unit_app (V : D) :
    (coinductionForgetAdjunction k F).unit.app V =
      (ρ_ V).inv ≫ V ◁ ε F ≫ V ◁ F.map (ᘁ((SimpleClasses.classOfReprIso (𝟙_ C)).hom)) ≫
        (λ_ _).inv ≫ (α_ _ _ _).inv ≫
        ε F ▷ V ▷ F.obj (ᘁ(SimpleClasses.classOf (𝟙_ C)).repr : C) ≫
        F.map (SimpleClasses.classOfReprIso (𝟙_ C)).inv ▷ V ▷
          F.obj (ᘁ(SimpleClasses.classOf (𝟙_ C)).repr : C) ≫ (α_ _ _ _).hom ≫
        biproduct.ι (coinductionSummand F V) (SimpleClasses.classOf (𝟙_ C)) := by
  -- The unit is by definition the private `unitF V`; `change` states that unfolding.
  change unitF V = _
  simp only [unitF, unitSummand, comp_whiskerRight, whiskerRight_tensor,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

end Fusion

end CategoryTheory.Functor.RelativeCenter
