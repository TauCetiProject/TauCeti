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

The unit at `V` includes `V` into the summand `F R ⊗ V ⊗ F (ᘁR)` of the class `R` of the tensor
unit, through an isomorphism `u : R ≅ 𝟙_ C`: it inserts `F R` with `u.inv` and `F (ᘁR)` with the
left adjoint mate `ᘁu.hom : 𝟙_ C ⟶ ᘁR`. This uses that the tensor unit is simple.

The counit at an object `X` of `Z(F)` with half-braiding `β` has `S`-component

`F S ⊗ X ⊗ F (ᘁS) ⟶ X ⊗ F S ⊗ F (ᘁS) ⟶ X`,

which moves `X` back past `F S` with the inverse of `β` and contracts `F S ⊗ F (ᘁS)` with the image
of the evaluation `S ⊗ ᘁS ⟶ 𝟙_ C` of the left pairing of `ᘁS` and `S`. This evaluation is part of
the left rigid structure, so, unlike for the left adjunction of induction into the Drinfeld centre
(`CategoryTheory.Center.inductionForgetAdjunction`), no normalization of evaluations is needed. The
counit commutes with the half-braidings because of the completeness relation
`∑ bᵢ* ≫ bᵢ = 𝟙 (U ⊗ T)`, summed over the simple classes `S` and dual bases `bᵢ` of `S ⟶ U ⊗ T`:
evaluating the mate `ᘁT ⟶ ᘁS ⊗ U` of `bᵢ` against `S`
(`CategoryTheory.Functor.RelativeCenter.whiskerLeft_coinductionMate_comp_evaluation`) contracts
each summand of the inverse half-braiding of the coinduced object to the image of `bᵢ* ≫ bᵢ`. The
triangle identities are zigzag identities: at `X` that of the pairing of `ᘁR` and `R ≅ 𝟙_ C`, and
at coinduced objects that of the image pairing of `F (ᘁS)` and `F S`, since the component of the
inverse half-braiding past `F S` out of the summand of `R` vanishes off the summand of `S`.

The comonad of this adjunction on `Z(F)`, with underlying functor the forgetful functor followed by
coinduction, is the central comonad of `F` of Gainutdinov–Haferkamp–Schweigert.

## Main declarations

* `CategoryTheory.Functor.RelativeCenter.coinductionForgetAdjunction`: the adjunction
  `coinduction k F ⊣ forget F`, so that `coinduction k F` is a left adjoint
  (`CategoryTheory.Functor.RelativeCenter.instIsLeftAdjointCoinduction`);
* `CategoryTheory.Functor.RelativeCenter.coinductionForgetAdjunction_unit_app` and
  `CategoryTheory.Functor.RelativeCenter.ι_coinductionForgetAdjunction_counit_app_f`: its unit and
  the components of its counit.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Section 3.2.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.13
* The construction mirrors the right adjunction
  `CategoryTheory.Functor.RelativeCenter.forgetInductionAdjunction` for induction.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Module TauCeti Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RelativeCenter

section Summand

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {F : C ⥤ D} [F.Monoidal]

/-- The `S`-component `F S ⊗ X ⊗ F (ᘁS) ⟶ X` of the counit at an object with half-braiding `b`:
move `X` back past `F S` and evaluate `F S` against `F (ᘁS)` with the image of the evaluation of
the left pairing `(ᘁS, S)`. -/
private def counitSummand {X : D} (b : F.RelativeHalfBraiding X) (S : C) :
    F.obj S ⊗ X ⊗ F.obj (ᘁS : C) ⟶ X :=
  (α_ _ _ _).inv ≫ (b.β S).inv ▷ F.obj (ᘁS : C) ≫ (α_ _ _ _).hom ≫
    X ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ≫ (ρ_ X).hom

private theorem counitSummand_naturality {X X' : D} {b : F.RelativeHalfBraiding X}
    {b' : F.RelativeHalfBraiding X'} (f : X ⟶ X')
    (hf : ∀ U, F.obj U ◁ f ≫ (b'.β U).inv = (b.β U).inv ≫ f ▷ F.obj U) (S : C) :
    F.obj S ◁ f ▷ F.obj (ᘁS : C) ≫ counitSummand b' S = counitSummand b S ≫ f := by
  calc
    _ = 𝟙 _ ⊗≫ (F.obj S ◁ f ≫ (b'.β S).inv) ▷ F.obj (ᘁS : C) ⊗≫
          X' ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ⊗≫ 𝟙 _ := by
      simp only [counitSummand]; monoidal
    _ = 𝟙 _ ⊗≫ (b.β S).inv ▷ F.obj (ᘁS : C) ⊗≫
          (f ▷ (F.obj S ⊗ F.obj (ᘁS : C)) ≫
            X' ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F)) ⊗≫ 𝟙 _ := by
      rw [hf]; monoidal
    _ = 𝟙 _ ⊗≫ (b.β S).inv ▷ F.obj (ᘁS : C) ⊗≫
          X ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ⊗≫ (f ▷ 𝟙_ D ≫ (ρ_ X').hom) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [rightUnitor_naturality]; simp only [counitSummand]; monoidal

variable (F) in
/-- The `R`-component `V ⟶ F R ⊗ V ⊗ F (ᘁR)` of the unit at `V`, for an isomorphism
`u : R ≅ 𝟙_ C`: it inserts `F R` through `u.inv` and `F (ᘁR)` through the left adjoint mate
`ᘁu.hom : 𝟙_ C ⟶ ᘁR`. -/
private def unitSummand {R : C} (u : R ≅ 𝟙_ C) (V : D) : V ⟶ F.obj R ⊗ V ⊗ F.obj (ᘁR : C) :=
  (λ_ V).inv ≫ (ε F ≫ F.map u.inv) ▷ V ≫
    F.obj R ◁ ((ρ_ V).inv ≫ V ◁ (ε F ≫ F.map (ᘁu.hom)))

@[reassoc]
private theorem unitSummand_naturality {R : C} (u : R ≅ 𝟙_ C) {V V' : D} (h : V ⟶ V') :
    h ≫ unitSummand F u V' = unitSummand F u V ≫ F.obj R ◁ h ▷ F.obj (ᘁR : C) := by
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ D ◁ h ≫ (ε F ≫ F.map u.inv) ▷ V') ⊗≫
          F.obj R ◁ V' ◁ (ε F ≫ F.map (ᘁu.hom)) ⊗≫ 𝟙 _ := by
      simp only [unitSummand]; monoidal
    _ = 𝟙 _ ⊗≫ (ε F ≫ F.map u.inv) ▷ V ⊗≫
          F.obj R ◁ (h ▷ 𝟙_ D ≫ V' ◁ (ε F ≫ F.map (ᘁu.hom))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [unitSummand]; monoidal

/-- The unit summand of `𝟙_ D` followed by the image of the evaluation of `(ᘁR, R)` is the
identity: the image under `F` of `TauCeti.whiskerLeft_leftAdjointMate_comp_evaluation`. -/
private theorem unit_comp_counit_map {R : C} (u : R ≅ 𝟙_ C) :
    (λ_ (𝟙_ D)).inv ≫ (ε F ≫ F.map u.inv) ▷ 𝟙_ D ≫ F.obj R ◁ (ε F ≫ F.map (ᘁu.hom)) ≫
      μ F R (ᘁR : C) ≫ F.map (ε_ (ᘁR : C) R) ≫ η F = 𝟙 (𝟙_ D) := by
  calc
    _ = ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫ u.inv ▷ 𝟙_ C ≫ R ◁ (ᘁu.hom) ≫ ε_ (ᘁR : C) R) ≫ η F := by
      simp only [Functor.map_comp, map_leftUnitor_inv, map_whiskerRight, map_whiskerLeft,
        Category.assoc, μ_δ_assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc]
    _ = _ := by rw [TauCeti.whiskerLeft_leftAdjointMate_comp_evaluation]; simp [unitors_inv_equal]

/-- The unit followed by the counit, at the summand of an object `R ≅ 𝟙_ C`, is the identity. -/
private theorem unitSummand_comp_counitSummand {R : C} (u : R ≅ 𝟙_ C) {X : D}
    (b : F.RelativeHalfBraiding X) : unitSummand F u X ≫ counitSummand b R = 𝟙 X := by
  calc
    _ = 𝟙 _ ⊗≫ (ε F ≫ F.map u.inv) ▷ X ⊗≫
          ((F.obj R ⊗ X) ◁ (ε F ≫ F.map (ᘁu.hom)) ≫ (b.β R).inv ▷ F.obj (ᘁR : C)) ⊗≫
          X ◁ (μ F R (ᘁR : C) ≫ F.map (ε_ (ᘁR : C) R) ≫ η F) ⊗≫ 𝟙 _ := by
      simp only [unitSummand, counitSummand]; monoidal
    _ = 𝟙 _ ⊗≫ (ε F ▷ X ≫ F.map u.inv ▷ X ≫ (b.β R).inv) ▷ 𝟙_ D ⊗≫
          (X ⊗ F.obj R) ◁ (ε F ≫ F.map (ᘁu.hom)) ⊗≫
          X ◁ (μ F R (ᘁR : C) ≫ F.map (ε_ (ᘁR : C) R) ≫ η F) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ X ◁ ((λ_ (𝟙_ D)).inv ≫ (ε F ≫ F.map u.inv) ▷ 𝟙_ D ≫
          F.obj R ◁ (ε F ≫ F.map (ᘁu.hom)) ≫
          μ F R (ᘁR : C) ≫ F.map (ε_ (ᘁR : C) R) ≫ η F) ⊗≫ 𝟙 _ := by
      rw [b.naturality_inv, b.unit_inv_assoc]
      monoidal
    _ = _ := by rw [unit_comp_counit_map]; monoidal

/-- The morphism `F U ⊗ F T ⊗ X ⊗ F (ᘁT) ⟶ X ⊗ F U` which applies the image of
`h : U ⊗ T ⟶ U ⊗ T`, moves `X` back past it, and evaluates `F T` against `F (ᘁT)`. For `h` the
identity it is the `T`-component of the counit followed by the inverse half-braiding
(`counitTerm_id`). -/
private def counitTerm {X : D} (b : F.RelativeHalfBraiding X) (U T : C) (h : U ⊗ T ⟶ U ⊗ T) :
    F.obj U ⊗ F.obj T ⊗ X ⊗ F.obj (ᘁT : C) ⟶ X ⊗ F.obj U :=
  (α_ _ _ _).inv ≫ μ F U T ▷ (X ⊗ F.obj (ᘁT : C)) ≫ (α_ _ _ _).inv ≫
    (b.β (U ⊗ T)).inv ▷ F.obj (ᘁT : C) ≫ (α_ _ _ _).hom ≫
    X ◁ (F.map h ▷ F.obj (ᘁT : C) ≫ δ F U T ▷ F.obj (ᘁT : C) ≫ (α_ _ _ _).hom ≫
      F.obj U ◁ (μ F T (ᘁT : C) ≫ F.map (ε_ (ᘁT : C) T) ≫ η F) ≫ (ρ_ _).hom)

private theorem counitTerm_id {X : D} (b : F.RelativeHalfBraiding X) (U T : C) :
    counitTerm b U T (𝟙 _) = F.obj U ◁ counitSummand b T ≫ (b.β U).inv := by
  calc
    _ = 𝟙 _ ⊗≫ (μ F U T ▷ X ≫ (b.β (U ⊗ T)).inv) ▷ F.obj (ᘁT : C) ⊗≫
          X ◁ δ F U T ▷ F.obj (ᘁT : C) ⊗≫
          X ◁ F.obj U ◁ (μ F T (ᘁT : C) ≫ F.map (ε_ (ᘁT : C) T) ≫ η F) ⊗≫ 𝟙 _ := by
      simp only [counitTerm, Functor.map_id, id_whiskerRight, Category.id_comp]; monoidal
    _ = 𝟙 _ ⊗≫ F.obj U ◁ (b.β T).inv ▷ F.obj (ᘁT : C) ⊗≫
          (b.β U).inv ▷ F.obj T ▷ F.obj (ᘁT : C) ⊗≫ X ◁ (μ F U T ≫ δ F U T) ▷ F.obj (ᘁT : C) ⊗≫
          X ◁ F.obj U ◁ (μ F T (ᘁT : C) ≫ F.map (ε_ (ᘁT : C) T) ≫ η F) ⊗≫ 𝟙 _ := by
      rw [b.monoidal_inv]; simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      monoidal
    _ = 𝟙 _ ⊗≫ F.obj U ◁ (b.β T).inv ▷ F.obj (ᘁT : C) ⊗≫
          ((b.β U).inv ▷ (F.obj T ⊗ F.obj (ᘁT : C)) ≫
            (X ⊗ F.obj U) ◁ (μ F T (ᘁT : C) ≫ F.map (ε_ (ᘁT : C) T) ≫ η F)) ⊗≫ 𝟙 _ := by
      rw [μ_δ]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [counitSummand]; monoidal

end Summand

section Term

variable (k : Type w) [Field k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {F : C ⥤ D} [F.Monoidal]

/-- The left adjoint mate `ᘁu.hom : 𝟙_ C ⟶ ᘁR`, followed by the mate of `S ≅ S ⊗ R`, is the
coevaluation of `(ᘁS, S)`. -/
private theorem leftAdjointMate_comp_coinductionMate {R : C} (u : R ≅ 𝟙_ C) (S : C) :
    (ᘁu.hom) ≫ coinductionMate k S ((ρ_ S).inv ≫ S ◁ u.inv) = η_ (ᘁS : C) S := by
  rw [coinductionMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (ᘁu.hom) ≫ η_ (ᘁS : C) S ▷ (ᘁR : C)) ⊗≫
          ((ᘁS : C) ◁ ((ρ_ S).inv ≫ S ◁ u.inv)) ▷ (ᘁR : C) ⊗≫ (ᘁS : C) ◁ S ◁ ε_ (ᘁR : C) R ⊗≫
          𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁS : C) S ▷ (ᘁ(𝟙_ C) : C) ⊗≫
          (((ᘁS : C) ⊗ S) ◁ (ᘁu.hom) ≫ ((ᘁS : C) ◁ ((ρ_ S).inv ≫ S ◁ u.inv)) ▷ (ᘁR : C)) ⊗≫
          (ᘁS : C) ◁ S ◁ ε_ (ᘁR : C) R ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁS : C) S ▷ (ᘁ(𝟙_ C) : C) ⊗≫
          ((ᘁS : C) ◁ ((ρ_ S).inv ≫ S ◁ u.inv)) ▷ (ᘁ(𝟙_ C) : C) ⊗≫
          (ᘁS : C) ◁ S ◁ (R ◁ (ᘁu.hom) ≫ ε_ (ᘁR : C) R) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁS : C) S ▷ 𝟙_ C ⊗≫
          (ᘁS : C) ◁ S ◁ (u.inv ▷ 𝟙_ C ≫ (ρ_ R).hom ≫ u.hom) ⊗≫ 𝟙 _ := by
      rw [TauCeti.whiskerLeft_leftAdjointMate_comp_evaluation]; monoidal
    _ = _ := by rw [rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]; monoidal

/-- The image under `F` of `whiskerLeft_coinductionMate_comp_evaluation`, after `g`. -/
private theorem map_whiskerRight_comp_whiskerLeft_map_coinductionMate {U S T : C}
    (g : U ⊗ T ⟶ S) (f : S ⟶ U ⊗ T) :
    F.map g ▷ F.obj (ᘁT : C) ⊗≫
        F.obj S ◁ (F.map (coinductionMate k U f) ≫ δ F (ᘁS : C) U) ⊗≫
        (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ▷ F.obj U ⊗≫ 𝟙 (F.obj U) =
      F.map (g ≫ f) ▷ F.obj (ᘁT : C) ⊗≫ δ F U T ▷ F.obj (ᘁT : C) ⊗≫
        F.obj U ◁ (μ F T (ᘁT : C) ≫ F.map (ε_ (ᘁT : C) T) ≫ η F) ⊗≫ 𝟙 (F.obj U) := by
  have hC : g ▷ (ᘁT : C) ≫ S ◁ coinductionMate k U f ≫ (α_ _ _ _).inv ≫
      ε_ (ᘁS : C) S ▷ U ≫ (λ_ U).hom =
        (g ≫ f) ▷ (ᘁT : C) ≫ (α_ _ _ _).hom ≫ U ◁ ε_ (ᘁT : C) T ≫ (ρ_ U).hom := by
    rw [whiskerLeft_coinductionMate_comp_evaluation, comp_whiskerRight_assoc]
  calc
    _ = μ F (U ⊗ T) (ᘁT : C) ≫ F.map (g ▷ (ᘁT : C) ≫ S ◁ coinductionMate k U f ≫
          (α_ _ _ _).inv ≫ ε_ (ᘁS : C) S ▷ U ≫ (λ_ U).hom) := by
      simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator_inv,
        map_leftUnitor, Category.assoc, μ_δ_assoc]
      monoidal
    _ = μ F (U ⊗ T) (ᘁT : C) ≫ F.map ((g ≫ f) ▷ (ᘁT : C) ≫ (α_ _ _ _).hom ≫
          U ◁ ε_ (ᘁT : C) T ≫ (ρ_ U).hom) := by
      rw [hC]
    _ = _ := by
      simp only [Functor.map_comp, map_whiskerRight, map_whiskerLeft, map_associator,
        map_rightUnitor, Category.assoc, μ_δ_assoc]
      monoidal

variable [Preadditive D] [CategoryTheory.Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [F.Additive] [F.Linear k]

omit [CategoryTheory.Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [CategoryTheory.Linear k D] [MonoidalLinear k D] in
/-- `counitTerm` is additive in the endomorphism of `U ⊗ T`. -/
private theorem counitTerm_sum {X : D} (b : F.RelativeHalfBraiding X) (U T : C) {ι : Type*}
    (s : Finset ι) (h : ι → (U ⊗ T ⟶ U ⊗ T)) :
    counitTerm b U T (∑ i ∈ s, h i) = ∑ i ∈ s, counitTerm b U T (h i) := by
  simp only [counitTerm, Functor.map_sum, sum_whiskerRight, Preadditive.sum_comp,
    whiskerLeft_sum, Preadditive.comp_sum]

/-- The building block `coinductionTerm` of the inverse half-braiding of the coinduced object,
followed by the `S`-component of the counit, is `counitTerm b U T (g ≫ f)`. -/
private theorem coinductionTerm_comp_counitSummand {X : D} (b : F.RelativeHalfBraiding X)
    {U S T : C} (g : U ⊗ T ⟶ S) (f : S ⟶ U ⊗ T) :
    coinductionTerm k F X g f ≫ counitSummand b S ▷ F.obj U = counitTerm b U T (g ≫ f) := by
  rw [coinductionTerm_apply]
  calc
    _ = 𝟙 _ ⊗≫ (μ F U T ≫ F.map g) ▷ X ▷ F.obj (ᘁT : C) ⊗≫
          ((F.obj S ⊗ X) ◁ (F.map (coinductionMate k U f) ≫ δ F (ᘁS : C) U) ≫
            (b.β S).inv ▷ (F.obj (ᘁS : C) ⊗ F.obj U)) ⊗≫
          X ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ▷ F.obj U ⊗≫ 𝟙 _ := by
      simp only [counitSummand]; monoidal
    _ = 𝟙 _ ⊗≫ (μ F U T ▷ X ≫ F.map g ▷ X ≫ (b.β S).inv) ▷ F.obj (ᘁT : C) ⊗≫
          X ◁ F.obj S ◁ (F.map (coinductionMate k U f) ≫ δ F (ᘁS : C) U) ⊗≫
          X ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ▷ F.obj U ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (μ F U T ▷ X ≫ (b.β (U ⊗ T)).inv) ▷ F.obj (ᘁT : C) ⊗≫
          X ◁ (F.map g ▷ F.obj (ᘁT : C) ⊗≫
            F.obj S ◁ (F.map (coinductionMate k U f) ≫ δ F (ᘁS : C) U) ⊗≫
            (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ▷ F.obj U ⊗≫ 𝟙 (F.obj U)) ⊗≫
          𝟙 _ := by
      rw [b.naturality_inv]; monoidal
    _ = _ := by
      rw [map_whiskerRight_comp_whiskerLeft_map_coinductionMate]
      simp only [counitTerm]; monoidal

/-- At a coinduced object, the unit followed by the counit on the summand of `S` is the identity:
`coinductionTerm` of `S ⊗ R ≅ S` and its inverse, after the unit summand of `R ≅ 𝟙_ C` and before
the evaluation of `(ᘁS, S)`, is a zigzag. -/
private theorem unitSummand_comp_coinductionTerm_comp_evaluation {R : C} (u : R ≅ 𝟙_ C) (V : D)
    (S : C) :
    F.obj S ◁ unitSummand F u V ▷ F.obj (ᘁS : C) ≫ (α_ _ _ _).inv ≫
        coinductionTerm k F V (S ◁ u.hom ≫ (ρ_ S).hom) ((ρ_ S).inv ≫ S ◁ u.inv) ▷
          F.obj (ᘁS : C) ≫ (α_ _ _ _).hom ≫
        (F.obj S ⊗ V ⊗ F.obj (ᘁS : C)) ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ≫
        (ρ_ _).hom = 𝟙 _ := by
  have hP : F.obj S ◁ (ε F ≫ F.map u.inv) ≫ μ F S R ≫ F.map (S ◁ u.hom ≫ (ρ_ S).hom) =
      (ρ_ (F.obj S)).hom := by
    simp
  have hQ : (ε F ≫ F.map (ᘁu.hom)) ≫ F.map (coinductionMate k S ((ρ_ S).inv ≫ S ◁ u.inv)) ≫
      δ F (ᘁS : C) S = ε F ≫ F.map (η_ (ᘁS : C) S) ≫ δ F (ᘁS : C) S := by
    rw [Category.assoc, ← F.map_comp_assoc, leftAdjointMate_comp_coinductionMate]
  -- The zigzag identity of the image pairing `(F (ᘁS), F S)`, with its coevaluation and
  -- evaluation unfolded to the comparisons of `F`.
  have hZ : (ε F ≫ F.map (η_ (ᘁS : C) S) ≫ δ F (ᘁS : C) S) ▷ F.obj (ᘁS : C) ≫ (α_ _ _ _).hom ≫
      F.obj (ᘁS : C) ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) =
        (λ_ _).hom ≫ (ρ_ _).inv := by
    let := F.mapExactPairing (ᘁS : C) S
    have h := ExactPairing.evaluation_coevaluation (F.obj (ᘁS : C)) (F.obj S)
    rwa [Functor.mapExactPairing_coevaluation, Functor.mapExactPairing_evaluation] at h
  calc
    _ = 𝟙 _ ⊗≫ F.obj S ◁ (ε F ≫ F.map u.inv) ▷ V ▷ F.obj (ᘁS : C) ⊗≫
          ((F.obj S ⊗ F.obj R) ◁ V ◁ ((ε F ≫ F.map (ᘁu.hom)) ▷ F.obj (ᘁS : C)) ≫
            (μ F S R ≫ F.map (S ◁ u.hom ≫ (ρ_ S).hom)) ▷
              (V ⊗ F.obj (ᘁR : C) ⊗ F.obj (ᘁS : C))) ⊗≫
          F.obj S ◁ V ◁ (F.map (coinductionMate k S ((ρ_ S).inv ≫ S ◁ u.inv)) ≫
            δ F (ᘁS : C) S) ▷ F.obj (ᘁS : C) ⊗≫
          F.obj S ◁ V ◁ F.obj (ᘁS : C) ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F) ⊗≫
          𝟙 _ := by
      simp only [unitSummand, coinductionTerm_apply]; monoidal
    _ = 𝟙 _ ⊗≫ (F.obj S ◁ (ε F ≫ F.map u.inv) ≫ μ F S R ≫ F.map (S ◁ u.hom ≫ (ρ_ S).hom)) ▷ V ▷
            F.obj (ᘁS : C) ⊗≫
          F.obj S ◁ V ◁ (((ε F ≫ F.map (ᘁu.hom)) ≫
            F.map (coinductionMate k S ((ρ_ S).inv ≫ S ◁ u.inv)) ≫ δ F (ᘁS : C) S) ▷
              F.obj (ᘁS : C) ≫ (α_ _ _ _).hom ≫
            F.obj (ᘁS : C) ◁ (μ F S (ᘁS : C) ≫ F.map (ε_ (ᘁS : C) S) ≫ η F)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [hP, hQ, hZ]; monoidal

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
  biproduct.desc fun S ↦ counitSummand b S.repr

omit [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] [MonoidalPreadditive D]
  [F.Additive] in
@[reassoc]
private theorem ι_counitF {X : D} (b : F.RelativeHalfBraiding X) (S : SimpleClasses C) :
    biproduct.ι (coinductionSummand F X) S ≫ counitF b = counitSummand b S.repr :=
  biproduct.ι_desc _ _

/-- The counit commutes with the inverse half-braidings. -/
private theorem whiskerLeft_counitF_comp_β_inv {X : D} (b : F.RelativeHalfBraiding X) (U : C) :
    F.obj U ◁ counitF b ≫ (b.β U).inv = coinductionβInv k F X U ≫ counitF b ▷ F.obj U := by
  -- On the summand of `T`, both sides are `counitTerm` of the completeness relation for `U ⊗ T`.
  refine biproduct.hom_ext_whiskerLeft fun T ↦ ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ι_counitF, ← counitTerm_id, counitF,
    biproduct.desc_eq, sum_whiskerRight, Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [comp_whiskerRight, whiskerLeft_ι_coinductionβInv_whiskerRight_π_assoc,
    coinductionβComponent_eq k F X U _ _ (Module.finBasis k _), Preadditive.sum_comp,
    coinductionTerm_comp_counitSummand]
  simp only [← counitTerm_sum]
  rw [sum_sum_homDual_comp_eq_id]

omit [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] [MonoidalPreadditive D]
  [F.Additive] in
/-- The counit is natural in morphisms commuting with the half-braidings. -/
private theorem counitF_naturality {X X' : D} {b : F.RelativeHalfBraiding X}
    {b' : F.RelativeHalfBraiding X'} (f : X ⟶ X')
    (hf : ∀ U, F.obj U ◁ f ≫ (b'.β U).inv = (b.β U).inv ≫ f ▷ F.obj U) :
    coinductionMap F f ≫ counitF b' = counitF b ≫ f := by
  refine biproduct.hom_ext' _ _ fun S ↦ ?_
  rw [biproduct.ι_map_assoc, ι_counitF, ι_counitF_assoc, counitSummand_naturality f hf]

variable [Simple (𝟙_ C)]

/-- The underlying morphism `V ⟶ ⨁ S, F S ⊗ V ⊗ F (ᘁS)` of the unit of
`coinductionForgetAdjunction` at `V`: the inclusion of the summand of the class of the unit. -/
private def unitF (V : D) : V ⟶ coinductionObj F V :=
  unitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V ≫
    biproduct.ι (coinductionSummand F V) (SimpleClasses.classOf (𝟙_ C))

omit [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] [MonoidalPreadditive D]
  [F.Additive] in
private theorem unitF_naturality {V V' : D} (h : V ⟶ V') :
    h ≫ unitF V' = unitF V ≫ coinductionMap F h := by
  rw [unitF, unitF, Category.assoc, biproduct.ι_map, unitSummand_naturality_assoc]

omit [MonoidalPreadditive C] [IsFiniteSemisimpleCategory C] [MonoidalPreadditive D]
  [F.Additive] in
private theorem unitF_comp_counitF {X : D} (b : F.RelativeHalfBraiding X) :
    unitF X ≫ counitF b = 𝟙 X := by
  rw [unitF, Category.assoc, ι_counitF, unitSummand_comp_counitSummand]

omit [Fintype (SimpleClasses C)] [HasFiniteBiproducts D] in
/-- Off the diagonal, the components of the inverse half-braiding past `F S'` out of the summand
of the class of the unit vanish. -/
private theorem coinductionβComponent_classOf_tensorUnit_of_ne (V : D) {S S' : SimpleClasses C}
    (h : S ≠ S') :
    coinductionβComponent k F V S'.repr S (SimpleClasses.classOf (𝟙_ C)) = 0 := by
  have := SimpleClasses.homOrthogonal_repr (D := C) h
  rw [coinductionβComponent_eq k F V S'.repr S _ (Module.finBasis k _)]
  exact Basis.sum_homDual_eq_zero_of_iso _
    (whiskerLeftIso S'.repr (SimpleClasses.classOfReprIso (𝟙_ C)) ≪≫ ρ_ _) _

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

omit [Simple (𝟙_ C)] in
/-- The counit commutes with the half-braidings. -/
private theorem counitF_comm {X : D} (b : F.RelativeHalfBraiding X) (U : C) :
    counitF b ▷ F.obj U ≫ (b.β U).hom =
      ((coinductionHalfBraiding k F X).β U).hom ≫ F.obj U ◁ counitF b := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv, coinductionHalfBraiding_β_inv]
  exact (whiskerLeft_counitF_comp_β_inv k b U).symm

/-- The components of the coinduced unit followed by the counit at a coinduced object. -/
private theorem ι_coinductionMap_unitF_comp_counitF_comp_π (V : D) (S' S : SimpleClasses C) :
    biproduct.ι (coinductionSummand F V) S' ≫ coinductionMap F (unitF V) ≫
        counitF (coinductionHalfBraiding k F V) ≫ biproduct.π (coinductionSummand F V) S =
      F.obj S'.repr ◁ unitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V ▷
          F.obj (ᘁS'.repr : C) ≫ (α_ _ _ _).inv ≫
        coinductionβComponent k F V S'.repr S (SimpleClasses.classOf (𝟙_ C)) ▷
          F.obj (ᘁS'.repr : C) ≫ (α_ _ _ _).hom ≫
        coinductionSummand F V S ◁
          (μ F S'.repr (ᘁS'.repr : C) ≫ F.map (ε_ (ᘁS'.repr : C) S'.repr) ≫ η F) ≫ (ρ_ _).hom := by
  rw [biproduct.ι_map_assoc, ι_counitF_assoc, counitSummand, unitF]
  simp only [coinductionHalfBraiding_β_inv, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ F.obj S'.repr ◁ unitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V ▷
            F.obj (ᘁS'.repr : C) ⊗≫
          (F.obj S'.repr ◁ biproduct.ι (coinductionSummand F V) (SimpleClasses.classOf (𝟙_ C)) ≫
            coinductionβInv k F V S'.repr) ▷ F.obj (ᘁS'.repr : C) ⊗≫
          (coinductionObj F V ◁
              (μ F S'.repr (ᘁS'.repr : C) ≫ F.map (ε_ (ᘁS'.repr : C) S'.repr) ≫ η F) ≫
            biproduct.π (coinductionSummand F V) S ▷ 𝟙_ D) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ F.obj S'.repr ◁ unitSummand F (SimpleClasses.classOfReprIso (𝟙_ C)) V ▷
            F.obj (ᘁS'.repr : C) ⊗≫
          (F.obj S'.repr ◁ biproduct.ι (coinductionSummand F V) (SimpleClasses.classOf (𝟙_ C)) ≫
            coinductionβInv k F V S'.repr ≫
              biproduct.π (coinductionSummand F V) S ▷ F.obj S'.repr) ▷ F.obj (ᘁS'.repr : C) ⊗≫
          coinductionSummand F V S ◁
            (μ F S'.repr (ᘁS'.repr : C) ≫ F.map (ε_ (ᘁS'.repr : C) S'.repr) ≫ η F) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whiskerLeft_ι_coinductionβInv_whiskerRight_π]; monoidal

/-- The triangle identity at coinduced objects. -/
private theorem coinductionMap_unitF_comp_counitF (V : D) :
    coinductionMap F (unitF V) ≫ counitF (coinductionHalfBraiding k F V) =
      𝟙 (coinductionObj F V) := by
  refine biproduct.hom_ext' _ _ fun S' ↦ biproduct.hom_ext _ _ fun S ↦ ?_
  simp only [Category.assoc, Category.id_comp]
  rw [ι_coinductionMap_unitF_comp_counitF_comp_π]
  by_cases h : S' = S
  · subst h
    rw [coinductionβComponent_classOf_tensorUnit_self,
      unitSummand_comp_coinductionTerm_comp_evaluation, biproduct.ι_π_self]
  · rw [coinductionβComponent_classOf_tensorUnit_of_ne k V (Ne.symm h), biproduct.ι_π_ne _ h]
    simp

variable (F)

/-- **The left adjunction for coinduction into the centre of a tensor functor**:
`coinduction k F ⊣ forget F`, for a strong monoidal, additive, `k`-linear functor `F` from a fusion
category over an algebraically closed field `k` into a `k`-linear monoidal category with bilinear
tensor product and finite biproducts. Its unit includes `V` into the summand of the class of the
unit object, and its counit moves the object back past `F S` and evaluates against `F (ᘁS)` on
the summand of `S`. No pivotal structure is assumed, and nothing is chosen beyond the
identification of the class of the unit with `𝟙_ C`. -/
def coinductionForgetAdjunction : coinduction k F ⊣ forget F where
  unit :=
    { app V := unitF V
      naturality _ _ h := unitF_naturality h }
  counit :=
    { app Z :=
        { f := counitF Z.halfBraiding
          comm U := counitF_comm k Z.halfBraiding U }
      naturality _ _ φ := by
        ext
        exact counitF_naturality φ.f φ.comm_inv }
  left_triangle_components V := by
    ext
    exact coinductionMap_unitF_comp_counitF k V
  right_triangle_components Z := unitF_comp_counitF Z.halfBraiding

/-- The coinduction functor into the centre of `F` is a left adjoint. -/
instance instIsLeftAdjointCoinduction : (coinduction k F).IsLeftAdjoint :=
  (coinductionForgetAdjunction k F).isLeftAdjoint

/-- The unit of `coinductionForgetAdjunction` at `V` includes `V` into the summand of the class
`R` of the unit object, inserting `F R` through the isomorphism `R ≅ 𝟙_ C` and `F (ᘁR)` through the
left adjoint mate of its forward map. -/
@[reassoc, simp]
theorem coinductionForgetAdjunction_unit_app (V : D) :
    (coinductionForgetAdjunction k F).unit.app V =
      (λ_ V).inv ≫ (ε F ≫ F.map (SimpleClasses.classOfReprIso (𝟙_ C)).inv) ▷ V ≫
        F.obj (SimpleClasses.classOf (𝟙_ C)).repr ◁
          ((ρ_ V).inv ≫ V ◁ (ε F ≫ F.map (ᘁ(SimpleClasses.classOfReprIso (𝟙_ C)).hom))) ≫
        biproduct.ι (coinductionSummand F V) (SimpleClasses.classOf (𝟙_ C)) := by
  -- The unit is by definition the private `unitF V`; `change` states that unfolding, between
  -- objects which agree only up to unfolding `coinduction` and `forget`.
  change unitF V = _
  simp only [unitF, unitSummand, Category.assoc]

/-- The component of the counit of `coinductionForgetAdjunction` at `Z` on the summand of `S`:
move `Z` back past `F S` with the inverse of its half-braiding and evaluate `F S` against
`F (ᘁS)`. -/
@[reassoc, simp]
theorem ι_coinductionForgetAdjunction_counit_app_f (Z : F.RelativeCenter) (S : SimpleClasses C) :
    biproduct.ι (coinductionSummand F Z.obj) S ≫
        ((coinductionForgetAdjunction k F).counit.app Z).f =
      (α_ _ _ _).inv ≫ (Z.halfBraiding.β S.repr).inv ▷ F.obj (ᘁS.repr : C) ≫ (α_ _ _ _).hom ≫
        Z.obj ◁ μ F S.repr (ᘁS.repr : C) ≫ Z.obj ◁ F.map (ε_ (ᘁS.repr : C) S.repr) ≫
        Z.obj ◁ η F ≫ (ρ_ Z.obj).hom :=
  (ι_counitF _ _).trans <| by
    simp only [counitSummand, MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.id_obj]

end Fusion

end CategoryTheory.Functor.RelativeCenter
