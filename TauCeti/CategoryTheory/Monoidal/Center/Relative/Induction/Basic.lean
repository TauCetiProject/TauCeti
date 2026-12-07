/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Induction.Basic
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.OfHom
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Preadditive

/-!
# Induction into the centre of a tensor functor

Let `C` be a rigid, `k`-linear, finite semisimple abelian monoidal category over an algebraically
closed field `k`, with finitely many simple classes and finite-dimensional morphism spaces, as a
fusion category is (simplicity of the unit is not needed). Let `D` be a `k`-linear monoidal
category with bilinear tensor product and finite biproducts, which need be neither rigid nor
abelian, and let
`F : C ⥤ D` be a strong monoidal, additive, `k`-linear functor. For `V : D` the object

`I_F V = ⨁ S, F S ⊗ V ⊗ F Sᘁ`,

summed over the simple classes `S` of `C`, carries a canonical half-braiding relative to `F`, and
`V ↦ I_F V` is a functor `D ⥤ Z(F)` into the centre of `F`
(`CategoryTheory.Functor.RelativeCenter`), the induction functor of `F`. Mathematically it is
right adjoint to the forgetful functor `Z(F) ⥤ D`; for `F` the identity it is the induction
functor `CategoryTheory.Center.induction` into the Drinfeld centre, whose construction this file
follows with `F` inserted. Compared with the coinduction functor, the left adjoint of the
forgetful functor, it shows that every object of `Z(F)` is projective relative to the central
comonad when the global dimension of `C` is nonzero, which is the input for the vanishing of the
Davydov–Yetter cohomology of `F`. This file constructs the functor, not the adjunction.

The component of the half-braiding `I_F V ⊗ F U ⟶ F U ⊗ I_F V` from the summand of `S` to that
of `T` is, up to associators,

`∑ i, (F bᵢ ≫ δ) ▷ V ▷ F Sᘁ ▷ F U ≫ F U ◁ F T ◁ V ◁ (μ ≫ F m(bᵢ*))`,

where `bᵢ` runs over a basis of `S ⟶ U ⊗ T` in `C`, `bᵢ*` over the dual basis of `U ⊗ T ⟶ S`,
`m(g) : Sᘁ ⊗ U ⟶ Tᘁ` is the mate `CategoryTheory.Center.inductionMate` of `g`, and `μ` and `δ`
are the tensor comparisons of `F`. The dual bases live in `C`, so the arguments for the Drinfeld
centre apply: naturality in `U` is the naturality of the canonical element `∑ i, bᵢ* ⊗ bᵢ`, and
compatibility with the tensorator of `F` follows from the computation of the canonical element of
`S ⟶ U ⊗ U' ⊗ R` through the simple constituents of `U' ⊗ R`. At the unit of `C` the
components are the unitors conjugated by the unit of `F`. Since `C` is left rigid, the family is
invertible (`CategoryTheory.Functor.RelativeHalfBraiding.ofHom`).

## Main declarations

* `CategoryTheory.Functor.RelativeCenter.inductionTerm`: the `k`-bilinear building block of the
  half-braiding, with its naturality, tensor and unit identities;
* `CategoryTheory.Functor.RelativeCenter.inductionβComponent`: the components of the
  half-braiding, independent of the chosen basis by
  `CategoryTheory.Functor.RelativeCenter.inductionβComponent_eq`;
* `CategoryTheory.Functor.RelativeCenter.inductionObj` and
  `CategoryTheory.Functor.RelativeCenter.inductionβHom`: the object `⨁ S, F S ⊗ V ⊗ F Sᘁ` and its
  half-braiding, characterized by its components
  (`CategoryTheory.Functor.RelativeCenter.ι_whiskerRight_inductionβHom_whiskerLeft_π`);
* `CategoryTheory.Functor.RelativeCenter.inductionHalfBraiding` and
  `CategoryTheory.Functor.RelativeCenter.inductionCenterObj`: the resulting object of `Z(F)`;
* `CategoryTheory.Functor.RelativeCenter.induction`: the induction functor `D ⥤ Z(F)`, additive
  and `k`-linear.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, Definitions 3.1 and 3.2, for the
  centre of a tensor functor.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.13
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Module TauCeti Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RelativeCenter

/-!
### A string-diagram identity

The compatibility of `inductionTerm` with the tensorator of `F` reduces to the following identity
in `D`, stated for arbitrary morphisms standing for the images of the basis elements and of their
mates, and for the tensorator.
-/

section Coherence

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

private theorem inductionTerm_tensor_aux {V A A' B B' R R' Y Z M : D} (p : A ⟶ Y ⊗ B)
    (p' : B ⟶ Z ⊗ R) (q : A' ⊗ Y ⟶ B') (q' : B' ⊗ Z ⟶ R') (m : Y ⊗ Z ⟶ M) (q'' : A' ⊗ M ⟶ R')
    (hq : A' ◁ m ≫ q'' = (α_ _ _ _).inv ≫ q ▷ Z ≫ q') :
    (A ⊗ V ⊗ A') ◁ m ≫ (𝟙 _ ⊗≫ (p ≫ Y ◁ p' ≫ (α_ Y Z R).inv ≫ m ▷ R) ▷ V ▷ A' ▷ M ⊗≫
        M ◁ R ◁ V ◁ q'') =
      (α_ _ _ _).inv ≫ (𝟙 _ ⊗≫ p ▷ V ▷ A' ▷ Y ⊗≫ Y ◁ B ◁ V ◁ q) ▷ Z ≫ (α_ _ _ _).hom ≫
        Y ◁ (𝟙 _ ⊗≫ p' ▷ V ▷ B' ▷ Z ⊗≫ Z ◁ R ◁ V ◁ q') ≫ (α_ _ _ _).inv ≫
        m ▷ (R ⊗ V ⊗ R') := by
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ ((V ⊗ A') ◁ m) ≫ (p ≫ Y ◁ p' ≫ (α_ Y Z R).inv) ▷ ((V ⊗ A') ⊗ M)) ⊗≫
          (m ▷ (R ⊗ V ⊗ A' ⊗ M) ≫ M ◁ R ◁ V ◁ q'') := by
      monoidal
    _ = 𝟙 _ ⊗≫ (p ≫ Y ◁ p' ≫ (α_ Y Z R).inv) ▷ ((V ⊗ A') ⊗ (Y ⊗ Z)) ⊗≫
          ((Y ⊗ Z) ⊗ R) ◁ ((V ⊗ A') ◁ m) ⊗≫ (m ▷ (R ⊗ V ⊗ A' ⊗ M) ≫ M ◁ R ◁ V ◁ q'') := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (p ≫ Y ◁ p' ≫ (α_ Y Z R).inv) ▷ ((V ⊗ A') ⊗ (Y ⊗ Z)) ⊗≫
          (Y ⊗ Z) ◁ R ◁ V ◁ (A' ◁ m ≫ q'') ⊗≫ m ▷ (R ⊗ V ⊗ R') := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ p ▷ V ▷ A' ▷ Y ▷ Z ⊗≫
          Y ◁ (p' ▷ (V ⊗ (A' ⊗ Y) ⊗ Z) ≫ (Z ⊗ R) ◁ (V ◁ (q ▷ Z))) ⊗≫ Y ◁ Z ◁ R ◁ V ◁ q' ⊗≫
          m ▷ (R ⊗ V ⊗ R') := by
      rw [hq]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Coherence

section Term

variable (k : Type w) [Field k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] (V : D)

/-- The building block of the half-braiding of the induced object: for `g : Y ⊗ B ⟶ A` and
`f : A ⟶ Y' ⊗ B` in `C`, the morphism `(F A ⊗ V ⊗ F Aᘁ) ⊗ F Y ⟶ F Y' ⊗ F B ⊗ V ⊗ F Bᘁ` of `D`
which applies the image of `f` to `F A` and the image of the mate `Aᘁ ⊗ Y ⟶ Bᘁ` of `g`
(`CategoryTheory.Center.inductionMate`) to the remaining factors, through the tensor comparisons
of `F`. It is `k`-bilinear in `g` and `f`. -/
def inductionTerm {A B Y Y' : C} :
    (Y ⊗ B ⟶ A) →ₗ[k] (A ⟶ Y' ⊗ B) →ₗ[k]
      ((F.obj A ⊗ V ⊗ F.obj Aᘁ) ⊗ F.obj Y ⟶ F.obj Y' ⊗ F.obj B ⊗ V ⊗ F.obj Bᘁ) :=
  LinearMap.mk₂ k (fun g f ↦ 𝟙 _ ⊗≫ (F.map f ≫ δ F Y' B) ▷ V ▷ F.obj Aᘁ ▷ F.obj Y ⊗≫
      F.obj Y' ◁ F.obj B ◁ V ◁ (μ F Aᘁ Y ≫ F.map (Center.inductionMate k Y g)))
    (fun g₁ g₂ f ↦ by simp [monoidalComp])
    (fun c g f ↦ by simp [monoidalComp])
    (fun g f₁ f₂ ↦ by simp [monoidalComp])
    (fun c g f ↦ by simp [monoidalComp])

/-- `inductionTerm` applies the image of `f` to `F A` and the image of the mate of `g` to
`F Aᘁ ⊗ F Y`. -/
theorem inductionTerm_apply {A B Y Y' : C} (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) :
    inductionTerm k F V g f = 𝟙 _ ⊗≫ (F.map f ≫ δ F Y' B) ▷ V ▷ F.obj Aᘁ ▷ F.obj Y ⊗≫
      F.obj Y' ◁ F.obj B ◁ V ◁ (μ F Aᘁ Y ≫ F.map (Center.inductionMate k Y g)) :=
  (rfl)

/-- `inductionTerm` is natural in the object braided past from the left. -/
theorem whiskerLeft_comp_inductionTerm {A B Y Y₁ Y' : C} (h : Y ⟶ Y₁) (g : Y₁ ⊗ B ⟶ A)
    (f : A ⟶ Y' ⊗ B) :
    (F.obj A ⊗ V ⊗ F.obj Aᘁ) ◁ F.map h ≫ inductionTerm k F V g f =
      inductionTerm k F V (h ▷ B ≫ g) f := by
  rw [inductionTerm_apply, inductionTerm_apply, ← Center.whiskerLeft_comp_inductionMate,
    F.map_comp, ← μ_natural_right_assoc]
  calc
    _ = 𝟙 _ ⊗≫ ((F.obj A ⊗ V ⊗ F.obj Aᘁ) ◁ F.map h ≫
          ((F.map f ≫ δ F Y' B) ▷ (V ⊗ F.obj Aᘁ)) ▷ F.obj Y₁) ⊗≫
          F.obj Y' ◁ F.obj B ◁ V ◁ (μ F Aᘁ Y₁ ≫ F.map (Center.inductionMate k Y₁ g)) := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- `inductionTerm` is natural in the object braided past to the right. -/
theorem inductionTerm_comp_whiskerRight {A B Y Y' Y'' : C} (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B)
    (h : Y' ⟶ Y'') :
    inductionTerm k F V g f ≫ F.map h ▷ (F.obj B ⊗ V ⊗ F.obj Bᘁ) =
      inductionTerm k F V g (f ≫ h ▷ B) := by
  rw [inductionTerm_apply, inductionTerm_apply, F.map_comp, Category.assoc, ← δ_natural_left]
  calc
    _ = 𝟙 _ ⊗≫ (F.map f ≫ δ F Y' B) ▷ V ▷ F.obj Aᘁ ▷ F.obj Y ⊗≫
          (F.obj Y' ◁ (F.obj B ◁ V ◁ (μ F Aᘁ Y ≫ F.map (Center.inductionMate k Y g))) ≫
            F.map h ▷ (F.obj B ⊗ V ⊗ F.obj Bᘁ)) := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- `inductionTerm` is natural in `V`. -/
theorem whiskerRight_comp_inductionTerm {V' : D} (h : V ⟶ V') {A B Y Y' : C} (g : Y ⊗ B ⟶ A)
    (f : A ⟶ Y' ⊗ B) :
    (F.obj A ◁ h ▷ F.obj Aᘁ) ▷ F.obj Y ≫ inductionTerm k F V' g f =
      inductionTerm k F V g f ≫ F.obj Y' ◁ F.obj B ◁ h ▷ F.obj Bᘁ := by
  rw [inductionTerm_apply, inductionTerm_apply]
  calc
    _ = 𝟙 _ ⊗≫ (F.obj A ◁ (h ▷ (F.obj Aᘁ ⊗ F.obj Y)) ≫
          (F.map f ≫ δ F Y' B) ▷ (V' ⊗ F.obj Aᘁ ⊗ F.obj Y)) ⊗≫
          F.obj Y' ◁ F.obj B ◁ V' ◁ (μ F Aᘁ Y ≫ F.map (Center.inductionMate k Y g)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (F.map f ≫ δ F Y' B) ▷ V ▷ F.obj Aᘁ ▷ F.obj Y ⊗≫
          F.obj Y' ◁ F.obj B ◁ (h ▷ (F.obj Aᘁ ⊗ F.obj Y) ≫
            V' ◁ (μ F Aᘁ Y ≫ F.map (Center.inductionMate k Y g))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- `inductionTerm` of composites through `Y ⊗ T` and `Z ⊗ R` is the composite of the terms for
`Y` and for `Z`, through the tensorator of `F`. -/
theorem whiskerLeft_μ_comp_inductionTerm_tensor {Y Z S T R : C} (g : Y ⊗ T ⟶ S) (f : S ⟶ Y ⊗ T)
    (g' : Z ⊗ R ⟶ T) (f' : T ⟶ Z ⊗ R) :
    (F.obj S ⊗ V ⊗ F.obj Sᘁ) ◁ μ F Y Z ≫
        inductionTerm k F V ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g) (f ≫ Y ◁ f' ≫ (α_ Y Z R).inv) =
      (α_ _ _ _).inv ≫ inductionTerm k F V g f ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        F.obj Y ◁ inductionTerm k F V g' f' ≫ (α_ _ _ _).inv ≫
        μ F Y Z ▷ (F.obj R ⊗ V ⊗ F.obj Rᘁ) := by
  have hl : F.map (f ≫ Y ◁ f' ≫ (α_ Y Z R).inv) ≫ δ F (Y ⊗ Z) R =
      (F.map f ≫ δ F Y T) ≫ F.obj Y ◁ (F.map f' ≫ δ F Z R) ≫ (α_ _ _ _).inv ≫
        μ F Y Z ▷ F.obj R := by
    simp only [Functor.map_comp, map_whiskerLeft, map_associator_inv, Category.assoc, μ_δ,
      μ_δ_assoc, Category.comp_id, MonoidalCategory.whiskerLeft_comp]
  have hr : F.obj Sᘁ ◁ μ F Y Z ≫ μ F Sᘁ (Y ⊗ Z) ≫
      F.map (Center.inductionMate k (Y ⊗ Z) ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g)) =
      (α_ _ _ _).inv ≫ (μ F Sᘁ Y ≫ F.map (Center.inductionMate k Y g)) ▷ F.obj Z ≫
        μ F Tᘁ Z ≫ F.map (Center.inductionMate k Z g') := by
    rw [Center.inductionMate_tensor, F.map_comp, F.map_comp, LaxMonoidal.associativity_inv_assoc,
      ← μ_natural_left_assoc]
    simp
  rw [inductionTerm_apply, inductionTerm_apply, inductionTerm_apply, hl]
  exact inductionTerm_tensor_aux _ _ _ _ _ _ hr

/-- At the unit object, `inductionTerm` of the left unitor and its inverse is the composite of the
unitors, conjugated by the unit of `F`. -/
theorem whiskerLeft_ε_comp_inductionTerm_leftUnitor (A : C) :
    (F.obj A ⊗ V ⊗ F.obj Aᘁ) ◁ ε F ≫ inductionTerm k F V (λ_ A).hom (λ_ A).inv =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ ε F ▷ (F.obj A ⊗ V ⊗ F.obj Aᘁ) := by
  have hl : F.map (λ_ A).inv ≫ δ F (𝟙_ C) A = (λ_ (F.obj A)).inv ≫ ε F ▷ F.obj A := by
    simp only [map_leftUnitor_inv, Category.assoc, μ_δ, Category.comp_id]
  have hr : F.obj Aᘁ ◁ ε F ≫ μ F Aᘁ (𝟙_ C) ≫ F.map (Center.inductionMate k (𝟙_ C) (λ_ A).hom) =
      (ρ_ (F.obj Aᘁ)).hom := by
    rw [Center.inductionMate_leftUnitor, LaxMonoidal.right_unitality]
  rw [inductionTerm_apply, hl]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ D ◁ (F.obj A ⊗ V ⊗ F.obj Aᘁ) ◁ ε F ≫
          ε F ▷ ((F.obj A ⊗ V ⊗ F.obj Aᘁ) ⊗ F.obj (𝟙_ C))) ⊗≫
          F.obj (𝟙_ C) ◁ F.obj A ◁ V ◁ (μ F Aᘁ (𝟙_ C) ≫
            F.map (Center.inductionMate k (𝟙_ C) (λ_ A).hom)) := by
      monoidal
    _ = 𝟙 _ ⊗≫ ε F ▷ (F.obj A ⊗ V ⊗ F.obj Aᘁ) ⊗≫
          F.obj (𝟙_ C) ◁ F.obj A ◁ V ◁ (F.obj Aᘁ ◁ ε F ≫ μ F Aᘁ (𝟙_ C) ≫
            F.map (Center.inductionMate k (𝟙_ C) (λ_ A).hom)) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [hr]; monoidal

end Term

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] (V : D)

/-- The component `(F S ⊗ V ⊗ F Sᘁ) ⊗ F U ⟶ F U ⊗ F T ⊗ V ⊗ F Tᘁ` of the half-braiding of
`inductionObj F V`, for simple classes `S` and `T`: the sum of `inductionTerm` over a basis of
`S ⟶ U ⊗ T` and its dual basis. It does not depend on the basis (`inductionβComponent_eq`). -/
def inductionβComponent (U : C) (S T : SimpleClasses C) :
    (F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ) ⊗ F.obj U ⟶ F.obj U ⊗ F.obj T.repr ⊗ V ⊗ F.obj T.reprᘁ :=
  ∑ i, inductionTerm k F V ((Module.finBasis k (S.repr ⟶ U ⊗ T.repr)).homDual i)
    (Module.finBasis k (S.repr ⟶ U ⊗ T.repr) i)

/-- `inductionβComponent` may be computed with any basis of `S ⟶ U ⊗ T`. -/
theorem inductionβComponent_eq (U : C) (S T : SimpleClasses C) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι k (S.repr ⟶ U ⊗ T.repr)) :
    inductionβComponent k F V U S T = ∑ i, inductionTerm k F V (b.homDual i) (b i) :=
  Basis.sum_homDual_eq _ _ _

/-- The components of the half-braiding are natural in the object braided past. -/
theorem whiskerLeft_comp_inductionβComponent {U U' : C} (f : U ⟶ U') (S T : SimpleClasses C) :
    (F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ) ◁ F.map f ≫ inductionβComponent k F V U' S T =
      inductionβComponent k F V U S T ≫ F.map f ▷ (F.obj T.repr ⊗ V ⊗ F.obj T.reprᘁ) := by
  simp only [inductionβComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerLeft_comp_inductionTerm, inductionTerm_comp_whiskerRight]
  exact (Basis.sum_homDual_comp _ _ (f ▷ T.repr) (inductionTerm k F V)).symm

/-- The components of the half-braiding are natural in `V`. -/
theorem whiskerRight_comp_inductionβComponent {V' : D} (h : V ⟶ V') (U : C)
    (S T : SimpleClasses C) :
    (F.obj S.repr ◁ h ▷ F.obj S.reprᘁ) ▷ F.obj U ≫ inductionβComponent k F V' U S T =
      inductionβComponent k F V U S T ≫ F.obj U ◁ F.obj T.repr ◁ h ▷ F.obj T.reprᘁ := by
  simp only [inductionβComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerRight_comp_inductionTerm]

/-- At the unit object, the diagonal components of the half-braiding are the unitors, conjugated
by the unit of `F`. -/
theorem whiskerLeft_ε_comp_inductionβComponent_tensorUnit_self (S : SimpleClasses C) :
    (F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ) ◁ ε F ≫ inductionβComponent k F V (𝟙_ C) S S =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ ε F ▷ (F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ) := by
  -- Compute with the basis of `S ⟶ 𝟙 ⊗ S` formed by the inverse left unitor alone.
  have hv : (λ_ S.repr).inv ≠ 0 := fun h ↦
    id_ne_zero S.repr (by simpa [h] using (λ_ S.repr).inv_hom_id.symm)
  let b : Basis (Fin 1) k (S.repr ⟶ 𝟙_ C ⊗ S.repr) :=
    Basis.mk (v := fun _ ↦ (λ_ S.repr).inv) (linearIndependent_unique_iff.2 hv) <| by
      rintro f -
      obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (f ≫ (λ_ _).hom)
      rw [Set.range_const, Submodule.mem_span_singleton]
      exact ⟨c, by simpa using hc =≫ (λ_ _).inv⟩
  have hd : b.homDual 0 = (λ_ S.repr).hom :=
    ((b.eq_homDual_iff _ 0).2 fun i ↦ by simp [b, Fin.fin_one_eq_zero i]).symm
  rw [inductionβComponent_eq k F V _ S S b, Fin.sum_univ_one, hd, Basis.mk_apply,
    whiskerLeft_ε_comp_inductionTerm_leftUnitor]

/-- At the unit object, the off-diagonal components of the half-braiding vanish. -/
theorem inductionβComponent_tensorUnit_of_ne {S T : SimpleClasses C} (h : S ≠ T) :
    inductionβComponent k F V (𝟙_ C) S T = 0 := by
  have := SimpleClasses.homOrthogonal_repr (D := C) h
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Category.comp_id (Module.finBasis k _ i), ← (λ_ T.repr).hom_inv_id, ← Category.assoc,
    Subsingleton.elim (_ ≫ (λ_ T.repr).hom) 0, zero_comp, map_zero]

variable [Fintype (SimpleClasses C)]

/-- The components of the half-braiding at `Y ⊗ Z`, after the tensorator of `F`, are composites of
those at `Y` and at `Z`, summed over the intermediate simple class. -/
theorem whiskerLeft_μ_comp_inductionβComponent_tensor (Y Z : C) (S R : SimpleClasses C) :
    (F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ) ◁ μ F Y Z ≫ inductionβComponent k F V (Y ⊗ Z) S R =
      ∑ T, (α_ _ _ _).inv ≫ inductionβComponent k F V Y S T ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        F.obj Y ◁ inductionβComponent k F V Z T R ≫ (α_ _ _ _).inv ≫
        μ F Y Z ▷ (F.obj R.repr ⊗ V ⊗ F.obj R.reprᘁ) := by
  -- Transport the basis of `S ⟶ (Y ⊗ Z) ⊗ R` to one of `S ⟶ Y ⊗ Z ⊗ R` along the associator.
  set c' := Module.finBasis k (S.repr ⟶ Y ⊗ Z ⊗ R.repr)
  have h₁ : inductionβComponent k F V (Y ⊗ Z) S R = ∑ j, inductionTerm k F V
      ((α_ Y Z R.repr).hom ≫ c'.homDual j) (c' j ≫ (α_ Y Z R.repr).inv) := by
    simpa [inductionβComponent] using
      Basis.sum_homDual_comp (Module.finBasis k (S.repr ⟶ (Y ⊗ Z) ⊗ R.repr)) c'
        (α_ Y Z R.repr).hom
        ((inductionTerm k F V).compl₂
          (CategoryTheory.Linear.rightComp k S.repr (α_ Y Z R.repr).inv))
  -- Compute the canonical element of `S ⟶ Y ⊗ Z ⊗ R` through the simple constituents of `Z ⊗ R`.
  have h₂ := sum_homDual_eq_sum_map_homDual (tensorLeft Y) (Z ⊗ R.repr) S.repr c'
    (fun T ↦ Module.finBasis k (T.repr ⟶ Z ⊗ R.repr))
    (fun T ↦ Module.finBasis k (S.repr ⟶ Y ⊗ T.repr))
    (((inductionTerm k F V).comp
      (CategoryTheory.Linear.leftComp k S.repr (α_ Y Z R.repr).hom)).compl₂
        (CategoryTheory.Linear.rightComp k S.repr (α_ Y Z R.repr).inv))
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, CategoryTheory.Linear.leftComp_apply,
    CategoryTheory.Linear.rightComp_apply, curriedTensor_obj_map, Category.assoc] at h₂
  rw [h₁, h₂]
  simp only [inductionβComponent, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp, whiskerLeft_μ_comp_inductionTerm_tensor]

variable [HasFiniteBiproducts D]

/-- The summand `F S ⊗ V ⊗ F Sᘁ` of `inductionObj F V` indexed by the simple class `S`. -/
abbrev inductionSummand (S : SimpleClasses C) : D :=
  F.obj S.repr ⊗ V ⊗ F.obj S.reprᘁ

/-- The object `⨁ S, F S ⊗ V ⊗ F Sᘁ` of `D`, summed over the simple classes `S` of `C`. It
underlies the image of `V` under the induction functor of `F`. -/
abbrev inductionObj : D :=
  ⨁ inductionSummand F V

/-- The half-braiding of `inductionObj F V` at `U`, assembled from the components
`inductionβComponent`. -/
def inductionβHom (U : C) : inductionObj F V ⊗ F.obj U ⟶ F.obj U ⊗ inductionObj F V :=
  ∑ S, ∑ T, biproduct.π (inductionSummand F V) S ▷ F.obj U ≫ inductionβComponent k F V U S T ≫
    F.obj U ◁ biproduct.ι (inductionSummand F V) T

/-- The components of `inductionβHom` are `inductionβComponent`. -/
@[reassoc (attr := simp)]
theorem ι_whiskerRight_inductionβHom_whiskerLeft_π (U : C) (S T : SimpleClasses C) :
    biproduct.ι (inductionSummand F V) S ▷ F.obj U ≫ inductionβHom k F V U ≫
      F.obj U ◁ biproduct.π (inductionSummand F V) T = inductionβComponent k F V U S T := by
  classical
  simp only [inductionβHom, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.comp_whiskerRight_assoc, biproduct.ι_π]
  rw [Finset.sum_eq_single S, Finset.sum_eq_single T]
  · simp
  · intro T' _ hT'
    simp [hT']
  · simp
  · intro S' _ hS'
    simp [Ne.symm hS']
  · simp

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [CategoryTheory.Linear k D] [MonoidalLinear k D]
  [F.Monoidal] [F.Additive] [F.Linear k] in
/-- Morphisms `inductionObj F V ⊗ Y ⟶ Y' ⊗ inductionObj F V'` are determined by their
components. -/
theorem inductionObj_hom_ext {V' Y Y' : D}
    {f g : inductionObj F V ⊗ Y ⟶ Y' ⊗ inductionObj F V'}
    (h : ∀ S T, biproduct.ι (inductionSummand F V) S ▷ Y ≫ f ≫
      Y' ◁ biproduct.π (inductionSummand F V') T =
        biproduct.ι (inductionSummand F V) S ▷ Y ≫ g ≫
          Y' ◁ biproduct.π (inductionSummand F V') T) :
    f = g := by
  have key (φ : inductionObj F V ⊗ Y ⟶ Y' ⊗ inductionObj F V') : φ = ∑ S, ∑ T,
      biproduct.π (inductionSummand F V) S ▷ Y ≫ (biproduct.ι (inductionSummand F V) S ▷ Y ≫ φ ≫
        Y' ◁ biproduct.π (inductionSummand F V') T) ≫
          Y' ◁ biproduct.ι (inductionSummand F V') T := by
    calc
      φ = (∑ S, biproduct.π (inductionSummand F V) S ≫
            biproduct.ι (inductionSummand F V) S) ▷ Y ≫ φ ≫
          Y' ◁ ∑ T, biproduct.π (inductionSummand F V') T ≫
            biproduct.ι (inductionSummand F V') T := by
        simp only [biproduct.total, MonoidalCategory.id_whiskerRight,
          MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
      _ = _ := by
        simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp,
          Preadditive.comp_sum, MonoidalCategory.comp_whiskerRight,
          MonoidalCategory.whiskerLeft_comp, Category.assoc]
        exact Finset.sum_comm
  rw [key f, key g]
  simp only [h]

/-- The half-braiding of `inductionObj F V` is natural in the object braided past. -/
theorem inductionβHom_naturality {U U' : C} (f : U ⟶ U') :
    inductionObj F V ◁ F.map f ≫ inductionβHom k F V U' =
      inductionβHom k F V U ≫ F.map f ▷ inductionObj F V := by
  refine inductionObj_hom_ext F V fun S T ↦ ?_
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
    ← whisker_exchange, ι_whiskerRight_inductionβHom_whiskerLeft_π_assoc,
    whiskerLeft_comp_inductionβComponent]

/-- The half-braiding of `inductionObj F V` is compatible with the tensorator of `F`. -/
theorem inductionβHom_tensor (Y Z : C) :
    inductionObj F V ◁ μ F Y Z ≫ inductionβHom k F V (Y ⊗ Z) =
      (α_ _ _ _).inv ≫ inductionβHom k F V Y ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        F.obj Y ◁ inductionβHom k F V Z ≫ (α_ _ _ _).inv ≫ μ F Y Z ▷ inductionObj F V := by
  refine inductionObj_hom_ext F V fun S R ↦ ?_
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
    whiskerLeft_μ_comp_inductionβComponent_tensor,
    ← whisker_exchange (μ F Y Z) (biproduct.π (inductionSummand F V) R)]
  -- Insert the decomposition of the identity of `inductionObj F V` between the two
  -- half-braidings.
  calc
    _ = ∑ T, (α_ _ _ _).inv ≫ (biproduct.ι (inductionSummand F V) S ▷ F.obj Y ≫
          inductionβHom k F V Y ≫ F.obj Y ◁ biproduct.π (inductionSummand F V) T) ▷ F.obj Z ≫
            (α_ _ _ _).hom ≫ F.obj Y ◁ (biproduct.ι (inductionSummand F V) T ▷ F.obj Z ≫
              inductionβHom k F V Z ≫ F.obj Z ◁ biproduct.π (inductionSummand F V) R) ≫
              (α_ _ _ _).inv ≫ μ F Y Z ▷ inductionSummand F V R := by
      simp only [ι_whiskerRight_inductionβHom_whiskerLeft_π]
    _ = (α_ _ _ _).inv ≫ (biproduct.ι (inductionSummand F V) S ▷ F.obj Y ≫
          inductionβHom k F V Y ≫ F.obj Y ◁ ∑ T, biproduct.π (inductionSummand F V) T ≫
            biproduct.ι (inductionSummand F V) T) ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
            F.obj Y ◁ (inductionβHom k F V Z ≫
              F.obj Z ◁ biproduct.π (inductionSummand F V) R) ≫ (α_ _ _ _).inv ≫
              μ F Y Z ▷ inductionSummand F V R := by
      simp only [whiskerLeft_sum, Preadditive.comp_sum, sum_whiskerRight, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      monoidal
    _ = _ := by
      simp only [biproduct.total, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      monoidal

/-- The half-braiding of `inductionObj F V` is compatible with the unit of `F`. -/
theorem inductionβHom_tensorUnit :
    inductionObj F V ◁ ε F ≫ inductionβHom k F V (𝟙_ C) =
      (ρ_ _).hom ≫ (λ_ _).inv ≫ ε F ▷ inductionObj F V := by
  classical
  refine inductionObj_hom_ext F V fun S T ↦ ?_
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
    rightUnitor_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← MonoidalCategory.whiskerLeft_comp]
  by_cases h : S = T
  · subst h
    rw [biproduct.ι_π_self, MonoidalCategory.whiskerLeft_id, Category.comp_id,
      whiskerLeft_ε_comp_inductionβComponent_tensorUnit_self]
  · rw [biproduct.ι_π_ne _ h, inductionβComponent_tensorUnit_of_ne k F V h]
    simp

/-- The morphism `⨁ S, F S ⊗ V ⊗ F Sᘁ ⟶ ⨁ S, F S ⊗ V' ⊗ F Sᘁ` induced by `h : V ⟶ V'`. -/
abbrev inductionMap {V V' : D} (h : V ⟶ V') : inductionObj F V ⟶ inductionObj F V' :=
  biproduct.map fun S ↦ F.obj S.repr ◁ h ▷ F.obj S.reprᘁ

/-- `inductionMap F h` commutes with the half-braidings of `inductionObj F V` and
`inductionObj F V'`. -/
theorem inductionMap_whiskerRight_comp_inductionβHom {V' : D} (h : V ⟶ V') (U : C) :
    inductionMap F h ▷ F.obj U ≫ inductionβHom k F V' U =
      inductionβHom k F V U ≫ F.obj U ◁ inductionMap F h := by
  refine inductionObj_hom_ext F V fun S T ↦ ?_
  simp only [← MonoidalCategory.comp_whiskerRight_assoc, biproduct.ι_map, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, biproduct.map_π]
  rw [MonoidalCategory.comp_whiskerRight_assoc, ι_whiskerRight_inductionβHom_whiskerLeft_π,
    MonoidalCategory.whiskerLeft_comp, ι_whiskerRight_inductionβHom_whiskerLeft_π_assoc,
    whiskerRight_comp_inductionβComponent]

variable [LeftRigidCategory C]

/-- The half-braiding relative to `F` of `inductionObj F V = ⨁ S, F S ⊗ V ⊗ F Sᘁ`. Its components
are `inductionβHom k F V`, and its inverse components are obtained from them using left duals
(`CategoryTheory.Functor.RelativeHalfBraiding.ofHom`). -/
def inductionHalfBraiding : F.RelativeHalfBraiding (inductionObj F V) :=
  RelativeHalfBraiding.ofHom (inductionβHom_tensorUnit k F V) (inductionβHom_tensor k F V)
    (inductionβHom_naturality k F V)

/-- The components of `inductionHalfBraiding k F V` are `inductionβHom k F V`. -/
@[simp]
theorem inductionHalfBraiding_β_hom (U : C) :
    ((inductionHalfBraiding k F V).β U).hom = inductionβHom k F V U :=
  RelativeHalfBraiding.ofHom_β_hom _ _ _ U

/-- The object `⨁ S, F S ⊗ V ⊗ F Sᘁ` of the centre of `F`, with the half-braiding
`inductionHalfBraiding`. -/
@[expose]
def inductionCenterObj : F.RelativeCenter :=
  ⟨inductionObj F V, inductionHalfBraiding k F V⟩

/-- The object of `D` underlying `inductionCenterObj k F V` is `inductionObj F V`. -/
@[simp]
theorem inductionCenterObj_obj : (inductionCenterObj k F V).obj = inductionObj F V :=
  rfl

/-- The half-braiding of `inductionCenterObj k F V` is `inductionHalfBraiding k F V`. -/
@[simp]
theorem inductionCenterObj_halfBraiding :
    (inductionCenterObj k F V).halfBraiding = inductionHalfBraiding k F V :=
  rfl

/-- The **induction functor** `D ⥤ Z(F)` of a tensor functor `F` out of a fusion category: it
sends `V` to `⨁ S, F S ⊗ V ⊗ F Sᘁ`, summed over the simple classes `S` of `C`, with the
half-braiding `inductionHalfBraiding` built from dual bases of the spaces `S ⟶ U ⊗ T` of `C`. -/
@[expose]
def induction : D ⥤ F.RelativeCenter where
  obj V := inductionCenterObj k F V
  map h :=
    { f := inductionMap F h
      comm U := by simpa using inductionMap_whiskerRight_comp_inductionβHom k F _ h U }
  map_id V := by
    ext : 1
    exact biproduct.hom_ext _ _ fun S ↦ by simp
  map_comp f g := by
    ext : 1
    exact biproduct.hom_ext _ _ fun S ↦ by simp

/-- The induction functor of `F` sends `V` to `inductionCenterObj k F V`. -/
@[simp]
theorem induction_obj : (induction k F).obj V = inductionCenterObj k F V :=
  rfl

/-- The morphism underlying the induction of `h` is `inductionMap F h`. -/
@[simp]
theorem induction_map_f {V' : D} (h : V ⟶ V') : ((induction k F).map h).f = inductionMap F h :=
  rfl

/-- The induction functor of `F` is additive. -/
instance instAdditiveInduction : (induction k F).Additive where
  map_add {V V'} f g := by
    ext : 1
    -- Re-express the underlying morphism equality at `inductionObj F V ⟶ inductionObj F V'`, where
    -- the biproduct projections can be rewritten.
    change inductionMap F (f + g) = inductionMap F f + inductionMap F g
    refine biproduct.hom_ext _ _ fun S ↦ ?_
    simp [Preadditive.add_comp, MonoidalPreadditive.whiskerLeft_add,
      MonoidalPreadditive.add_whiskerRight]

/-- The induction functor of `F` is `k`-linear. -/
instance instLinearInduction : (induction k F).Linear k where
  map_smul {V V'} f r := by
    ext : 1
    -- Re-express the underlying morphism equality at `inductionObj F V ⟶ inductionObj F V'`, where
    -- the biproduct projections can be rewritten.
    change inductionMap F (r • f) = r • inductionMap F f
    refine biproduct.hom_ext _ _ fun S ↦ ?_
    simp [CategoryTheory.Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight]

end Fusion

end CategoryTheory.Functor.RelativeCenter
