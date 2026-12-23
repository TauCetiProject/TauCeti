/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Relative.OfHom
public import TauCeti.CategoryTheory.Monoidal.Center.Relative.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
public import TauCeti.CategoryTheory.Semisimple.DualBasis

/-!
# Coinduction into the centre of a tensor functor

Let `C` be a rigid, `k`-linear, finite semisimple abelian monoidal category over an algebraically
closed field `k`, with finitely many simple classes and finite-dimensional morphism spaces, as a
fusion category is (simplicity of the unit is not needed). Let `D` be a `k`-linear monoidal
category with bilinear tensor product and finite biproducts, which need be neither rigid nor
abelian, and let `F : C ⥤ D` be a strong monoidal, additive, `k`-linear functor. For `V : D` the
object

`L_F V = ⨁ S, F S ⊗ V ⊗ F (ᘁS)`,

summed over the simple classes `S` of `C`, carries a canonical half-braiding relative to `F`, and
`V ↦ L_F V` is a functor `D ⥤ Z(F)` into the centre of `F`
(`CategoryTheory.Functor.RelativeCenter`), the coinduction functor of `F`. It is the
finite-biproduct form of the coend `∫^X F X ⊗ V ⊗ F (ᘁX)`, built from the left duals of the
simple objects, and mathematically it is left adjoint to the forgetful functor `Z(F) ⥤ D`. The
induction functor `CategoryTheory.Functor.RelativeCenter.induction`, the right adjoint, uses the
right duals `Sᘁ` instead, with mates through right pairings. The central comonad
of `F` is the forgetful functor followed by coinduction, and comparing coinduction with induction
is what makes every object of `Z(F)` projective relative to that comonad when the global dimension
of `C` is nonzero. This file constructs the functor; the adjunction is
`CategoryTheory.Functor.RelativeCenter.coinductionForgetAdjunction`.

The natural formula for the half-braiding of a coend runs in the inverse direction,
`F U ⊗ L_F V ⟶ L_F V ⊗ F U`. Its component from the summand of `T` to that of `S` is, up to
associators,

`∑ i, (μ ≫ F bᵢ*) ▷ V ▷ F (ᘁT) ≫ F S ◁ V ◁ (F m(bᵢ) ≫ δ)`,

where `bᵢ` runs over a basis of `S ⟶ U ⊗ T` in `C`, `bᵢ*` over the dual basis of `U ⊗ T ⟶ S`,
`m(f) : ᘁT ⟶ ᘁS ⊗ U` is the mate `coinductionMate` of `f`, obtained by inserting the
coevaluation of `ᘁS` and evaluating against `ᘁT`, and `μ` and `δ` are the tensor comparisons of
`F`. As for induction, naturality in `U` is the naturality of the canonical element
`∑ i, bᵢ* ⊗ bᵢ`, and compatibility with the tensorator of `F` follows from the computation of the
canonical element of `S ⟶ U ⊗ U' ⊗ R` through the simple constituents of `U' ⊗ R`. At the unit
of `C` the components are the unitors conjugated by the unit of `F`. Since `C` is right rigid, the
family is invertible (`CategoryTheory.Functor.RelativeHalfBraiding.ofInv`), and its inverses are
the half-braiding.

## Main declarations

* `CategoryTheory.Functor.RelativeCenter.coinductionMate` and
  `CategoryTheory.Functor.RelativeCenter.coinductionTerm`: the mate `m(f)` and the `k`-bilinear
  building block of the half-braiding, with their naturality, tensor and unit identities, and
  the evaluation of the mate against `A`
  (`CategoryTheory.Functor.RelativeCenter.whiskerLeft_coinductionMate_comp_evaluation`);
* `CategoryTheory.Functor.RelativeCenter.coinductionβComponent`: the components of the inverse
  half-braiding, independent of the chosen basis by
  `CategoryTheory.Functor.RelativeCenter.coinductionβComponent_eq`;
* `CategoryTheory.Functor.RelativeCenter.coinductionObj` and
  `CategoryTheory.Functor.RelativeCenter.coinductionβInv`: the object `⨁ S, F S ⊗ V ⊗ F (ᘁS)` and
  the inverse of its half-braiding, characterized by its components
  (`CategoryTheory.Functor.RelativeCenter.whiskerLeft_ι_coinductionβInv_whiskerRight_π`);
* `CategoryTheory.Functor.RelativeCenter.coinductionHalfBraiding` and
  `CategoryTheory.Functor.RelativeCenter.coinductionCenterObj`: the resulting object of `Z(F)`;
* `CategoryTheory.Functor.RelativeCenter.coinduction`: the coinduction functor `D ⥤ Z(F)`,
  additive and `k`-linear.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, (3.14), for the coend formula.
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §7.13
* The construction mirrors `CategoryTheory.Functor.RelativeCenter.induction`, with left duals in
  place of right duals.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Module TauCeti Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RelativeCenter

section Mate

variable (k : Type w) [Field k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]

/-- The mate `ᘁB ⟶ ᘁA ⊗ Y` of a morphism `f : A ⟶ Y ⊗ B`: insert the coevaluation of `ᘁA`, apply
`f`, and evaluate against `ᘁB`. It is the composite of the two Frobenius reciprocities
`(A ⟶ Y ⊗ B) ≃ (A ⊗ ᘁB ⟶ Y) ≃ (ᘁB ⟶ ᘁA ⊗ Y)`. -/
def coinductionMate (Y : C) {A B : C} : (A ⟶ Y ⊗ B) →ₗ[k] ((ᘁB : C) ⟶ (ᘁA : C) ⊗ Y) :=
  ((tensorRightHomLinearEquiv k A (ᘁB : C) B Y).symm.trans
    (tensorLeftHomLinearEquiv k (ᘁB : C) (ᘁA : C) A Y)).toLinearMap

/-- The mate of `f : A ⟶ Y ⊗ B` inserts the coevaluation of `ᘁA`, applies `f`, and evaluates
against `ᘁB`. -/
theorem coinductionMate_apply {Y A B : C} (f : A ⟶ Y ⊗ B) :
    coinductionMate k Y f =
      𝟙 _ ⊗≫ η_ (ᘁA : C) A ▷ (ᘁB : C) ⊗≫ ((ᘁA : C) ◁ f) ▷ (ᘁB : C) ⊗≫
        (ᘁA : C) ◁ Y ◁ ε_ (ᘁB : C) B ⊗≫ 𝟙 _ := by
  simp only [coinductionMate, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    tensorRightHomLinearEquiv_symm_apply, tensorLeftHomLinearEquiv_apply, tensorRightHomEquiv,
    tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

/-- The mate is natural in `Y`. -/
theorem coinductionMate_comp_whiskerLeft {Y Y' A B : C} (f : A ⟶ Y ⊗ B) (h : Y ⟶ Y') :
    coinductionMate k Y f ≫ (ᘁA : C) ◁ h = coinductionMate k Y' (f ≫ h ▷ B) := by
  rw [coinductionMate_apply, coinductionMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ η_ (ᘁA : C) A ▷ (ᘁB : C) ⊗≫ ((ᘁA : C) ◁ f) ▷ (ᘁB : C) ⊗≫
          (ᘁA : C) ◁ (Y ◁ ε_ (ᘁB : C) B ≫ h ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Inserting the coevaluation of `ᘁB` and applying the mate of `f` is inserting the coevaluation
of `ᘁA` and applying `f`. -/
theorem coevaluation_comp_coinductionMate_whiskerRight {Y A B : C} (f : A ⟶ Y ⊗ B) :
    η_ (ᘁB : C) B ≫ coinductionMate k Y f ▷ B =
      η_ (ᘁA : C) A ≫ (ᘁA : C) ◁ f ≫ (α_ _ _ _).inv := by
  rw [coinductionMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ (ᘁB : C) B ≫ η_ (ᘁA : C) A ▷ ((ᘁB : C) ⊗ B)) ⊗≫
          ((ᘁA : C) ◁ f) ▷ ((ᘁB : C) ⊗ B) ⊗≫ (ᘁA : C) ◁ Y ◁ ε_ (ᘁB : C) B ▷ B ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁA : C) A ⊗≫
          (((ᘁA : C) ⊗ A) ◁ η_ (ᘁB : C) B ≫ ((ᘁA : C) ◁ f) ▷ ((ᘁB : C) ⊗ B)) ⊗≫
          (ᘁA : C) ◁ Y ◁ ε_ (ᘁB : C) B ▷ B ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁA : C) A ⊗≫ (ᘁA : C) ◁ f ⊗≫
          (ᘁA : C) ◁ Y ◁ (B ◁ η_ (ᘁB : C) B ⊗≫ ε_ (ᘁB : C) B ▷ B) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Evaluating the mate of `f : A ⟶ Y ⊗ B` against `A` is evaluating `f` against `ᘁB`. -/
theorem whiskerLeft_coinductionMate_comp_evaluation {Y A B : C} (f : A ⟶ Y ⊗ B) :
    A ◁ coinductionMate k Y f ≫ (α_ _ _ _).inv ≫ ε_ (ᘁA : C) A ▷ Y ≫ (λ_ Y).hom =
      f ▷ (ᘁB : C) ≫ (α_ _ _ _).hom ≫ Y ◁ ε_ (ᘁB : C) B ≫ (ρ_ Y).hom := by
  rw [coinductionMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ η_ (ᘁA : C) A ▷ (ᘁB : C) ⊗≫ A ◁ ((ᘁA : C) ◁ f) ▷ (ᘁB : C) ⊗≫
          ((A ⊗ (ᘁA : C)) ◁ Y ◁ ε_ (ᘁB : C) B ≫ ε_ (ᘁA : C) A ▷ (Y ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ (ᘁA : C) A ▷ (ᘁB : C) ⊗≫
          ((A ⊗ (ᘁA : C)) ◁ f ▷ (ᘁB : C) ≫ ε_ (ᘁA : C) A ▷ ((Y ⊗ B) ⊗ (ᘁB : C))) ⊗≫
          Y ◁ ε_ (ᘁB : C) B ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ η_ (ᘁA : C) A ⊗≫ ε_ (ᘁA : C) A ▷ A) ▷ (ᘁB : C) ⊗≫ f ▷ (ᘁB : C) ⊗≫
          Y ◁ ε_ (ᘁB : C) B ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The mate of a composite `S ⟶ Y ⊗ T ⟶ (Y ⊗ Z) ⊗ R` is the composite of the mates. -/
theorem coinductionMate_tensor {Y Z S T R : C} (f : S ⟶ Y ⊗ T) (f' : T ⟶ Z ⊗ R) :
    coinductionMate k (Y ⊗ Z) (f ≫ Y ◁ f' ≫ (α_ Y Z R).inv) =
      coinductionMate k Z f' ≫ coinductionMate k Y f ▷ Z ≫ (α_ _ _ _).hom := by
  symm
  rw [coinductionMate_apply k f']
  calc
    _ = 𝟙 _ ⊗≫ η_ (ᘁT : C) T ▷ (ᘁR : C) ⊗≫ (ᘁT : C) ◁ f' ▷ (ᘁR : C) ⊗≫
          ((ᘁT : C) ◁ Z ◁ ε_ (ᘁR : C) R ≫ coinductionMate k Y f ▷ (Z ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁT : C) T ▷ (ᘁR : C) ⊗≫
          ((ᘁT : C) ◁ f' ▷ (ᘁR : C) ≫ coinductionMate k Y f ▷ ((Z ⊗ R) ⊗ (ᘁR : C))) ⊗≫
          ((ᘁS : C) ⊗ Y) ◁ Z ◁ ε_ (ᘁR : C) R ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ (ᘁT : C) T ≫ coinductionMate k Y f ▷ T) ▷ (ᘁR : C) ⊗≫
          ((ᘁS : C) ⊗ Y) ◁ f' ▷ (ᘁR : C) ⊗≫ ((ᘁS : C) ⊗ Y) ◁ Z ◁ ε_ (ᘁR : C) R ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [coevaluation_comp_coinductionMate_whiskerRight, coinductionMate_apply]; monoidal

/-- The mate of the inverse of the left unitor `A ⟶ 𝟙_ C ⊗ A` is the inverse of the right unitor
of `ᘁA`. -/
@[simp]
theorem coinductionMate_leftUnitor_inv (A : C) :
    coinductionMate k (𝟙_ C) (λ_ A).inv = (ρ_ (ᘁA : C)).inv := by
  rw [coinductionMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ (η_ (ᘁA : C) A ▷ (ᘁA : C) ⊗≫ (ᘁA : C) ◁ ε_ (ᘁA : C) A) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Mate

/-!
### A string-diagram identity

The compatibility of `coinductionTerm` with the tensorator of `F` reduces to the following
identity in `D`, stated for arbitrary morphisms standing for the images of the basis elements and
of their mates, and for the tensorator.
-/

section Coherence

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

private theorem coinductionTerm_tensor_aux {V S S' T T' R R' Y Z M : D} (m : Y ⊗ Z ⟶ M)
    (p : Y ⊗ T ⟶ S) (p' : Z ⊗ R ⟶ T) (P : M ⊗ R ⟶ S) (q : T' ⟶ S' ⊗ Y) (q' : R' ⟶ T' ⊗ Z)
    (hp : m ▷ R ≫ P = (α_ _ _ _).hom ≫ Y ◁ p' ≫ p) :
    m ▷ (R ⊗ V ⊗ R') ≫ (𝟙 _ ⊗≫ P ▷ V ▷ R' ⊗≫
        S ◁ V ◁ (q' ≫ q ▷ Z ≫ (α_ _ _ _).hom ≫ S' ◁ m) ⊗≫ 𝟙 ((S ⊗ V ⊗ S') ⊗ M)) =
      (α_ _ _ _).hom ≫ Y ◁ (𝟙 _ ⊗≫ p' ▷ V ▷ R' ⊗≫ T ◁ V ◁ q' ⊗≫ 𝟙 ((T ⊗ V ⊗ T') ⊗ Z)) ≫
        (α_ _ _ _).inv ≫ (𝟙 _ ⊗≫ p ▷ V ▷ T' ⊗≫ S ◁ V ◁ q ⊗≫ 𝟙 ((S ⊗ V ⊗ S') ⊗ Y)) ▷ Z ≫
        (α_ _ _ _).hom ≫
        (S ⊗ V ⊗ S') ◁ m := by
  calc
    _ = 𝟙 _ ⊗≫ (m ▷ R ≫ P) ▷ V ▷ R' ⊗≫
          S ◁ V ◁ (q' ≫ q ▷ Z ≫ (α_ _ _ _).hom ≫ S' ◁ m) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ p' ▷ V ▷ R' ⊗≫ (p ▷ (V ⊗ R') ≫ S ◁ V ◁ q') ⊗≫
          S ◁ V ◁ q ▷ Z ⊗≫ S ◁ V ◁ S' ◁ m ⊗≫ 𝟙 _ := by
      rw [hp]; monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ p' ▷ V ▷ R' ⊗≫ ((Y ⊗ T) ◁ V ◁ q' ≫ p ▷ (V ⊗ T' ⊗ Z)) ⊗≫
          S ◁ V ◁ q ▷ Z ⊗≫ S ◁ V ◁ S' ◁ m ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by monoidal

end Coherence

section Term

variable (k : Type w) [Field k]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] (V : D)

/-- The building block of the inverse half-braiding of the coinduced object: for `g : Y ⊗ B ⟶ A`
and `f : A ⟶ Y' ⊗ B` in `C`, the morphism `F Y ⊗ F B ⊗ V ⊗ F (ᘁB) ⟶ (F A ⊗ V ⊗ F (ᘁA)) ⊗ F Y'`
of `D` which applies the image of `g` to `F Y ⊗ F B` and the image of the mate
`ᘁB ⟶ ᘁA ⊗ Y'` of `f` (`coinductionMate`) to `F (ᘁB)`, through the tensor comparisons of `F`.
It is `k`-bilinear in `g` and `f`. -/
def coinductionTerm {A B Y Y' : C} :
    (Y ⊗ B ⟶ A) →ₗ[k] (A ⟶ Y' ⊗ B) →ₗ[k]
      (F.obj Y ⊗ F.obj B ⊗ V ⊗ F.obj (ᘁB : C) ⟶ (F.obj A ⊗ V ⊗ F.obj (ᘁA : C)) ⊗ F.obj Y') :=
  LinearMap.mk₂ k (fun g f ↦ 𝟙 _ ⊗≫ (μ F Y B ≫ F.map g) ▷ V ▷ F.obj (ᘁB : C) ⊗≫
      F.obj A ◁ V ◁ (F.map (coinductionMate k Y' f) ≫ δ F (ᘁA : C) Y') ⊗≫ 𝟙 _)
    (fun g₁ g₂ f ↦ by simp [monoidalComp])
    (fun c g f ↦ by simp [monoidalComp])
    (fun g f₁ f₂ ↦ by simp [monoidalComp])
    (fun c g f ↦ by simp [monoidalComp])

/-- `coinductionTerm` applies the image of `g` to `F Y ⊗ F B` and the image of the mate of `f` to
`F (ᘁB)`. -/
theorem coinductionTerm_apply {A B Y Y' : C} (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B) :
    coinductionTerm k F V g f = 𝟙 _ ⊗≫ (μ F Y B ≫ F.map g) ▷ V ▷ F.obj (ᘁB : C) ⊗≫
      F.obj A ◁ V ◁ (F.map (coinductionMate k Y' f) ≫ δ F (ᘁA : C) Y') ⊗≫ 𝟙 _ :=
  (rfl)

/-- `coinductionTerm` is natural in the object braided past from the left. -/
theorem whiskerRight_comp_coinductionTerm {A B Y₀ Y Y' : C} (h : Y₀ ⟶ Y) (g : Y ⊗ B ⟶ A)
    (f : A ⟶ Y' ⊗ B) :
    F.map h ▷ (F.obj B ⊗ V ⊗ F.obj (ᘁB : C)) ≫ coinductionTerm k F V g f =
      coinductionTerm k F V (h ▷ B ≫ g) f := by
  rw [coinductionTerm_apply, coinductionTerm_apply, F.map_comp, ← μ_natural_left_assoc]
  monoidal

/-- `coinductionTerm` is natural in the object braided past to the right. -/
theorem coinductionTerm_comp_whiskerLeft {A B Y Y' Y'' : C} (g : Y ⊗ B ⟶ A) (f : A ⟶ Y' ⊗ B)
    (h : Y' ⟶ Y'') :
    coinductionTerm k F V g f ≫ (F.obj A ⊗ V ⊗ F.obj (ᘁA : C)) ◁ F.map h =
      coinductionTerm k F V g (f ≫ h ▷ B) := by
  rw [coinductionTerm_apply, coinductionTerm_apply, ← coinductionMate_comp_whiskerLeft,
    F.map_comp, Category.assoc, ← δ_natural_right]
  monoidal

/-- `coinductionTerm` is natural in `V`. -/
theorem whiskerLeft_comp_coinductionTerm {V' : D} (h : V ⟶ V') {A B Y Y' : C} (g : Y ⊗ B ⟶ A)
    (f : A ⟶ Y' ⊗ B) :
    F.obj Y ◁ F.obj B ◁ h ▷ F.obj (ᘁB : C) ≫ coinductionTerm k F V' g f =
      coinductionTerm k F V g f ≫ (F.obj A ◁ h ▷ F.obj (ᘁA : C)) ▷ F.obj Y' := by
  rw [coinductionTerm_apply, coinductionTerm_apply]
  calc
    _ = 𝟙 _ ⊗≫ ((F.obj Y ⊗ F.obj B) ◁ h ▷ F.obj (ᘁB : C) ≫
          (μ F Y B ≫ F.map g) ▷ (V' ⊗ F.obj (ᘁB : C))) ⊗≫
          F.obj A ◁ V' ◁ (F.map (coinductionMate k Y' f) ≫ δ F (ᘁA : C) Y') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (μ F Y B ≫ F.map g) ▷ V ▷ F.obj (ᘁB : C) ⊗≫
          F.obj A ◁ (h ▷ F.obj (ᘁB : C) ≫
            V' ◁ (F.map (coinductionMate k Y' f) ≫ δ F (ᘁA : C) Y')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- `coinductionTerm` of composites through `Y ⊗ T` and `Z ⊗ R` is the composite of the terms for
`Z` and for `Y`, through the tensorator of `F`. -/
theorem whiskerRight_μ_comp_coinductionTerm_tensor {Y Z S T R : C} (g : Y ⊗ T ⟶ S)
    (f : S ⟶ Y ⊗ T) (g' : Z ⊗ R ⟶ T) (f' : T ⟶ Z ⊗ R) :
    μ F Y Z ▷ (F.obj R ⊗ V ⊗ F.obj (ᘁR : C)) ≫
        coinductionTerm k F V ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g) (f ≫ Y ◁ f' ≫ (α_ Y Z R).inv) =
      (α_ _ _ _).hom ≫ F.obj Y ◁ coinductionTerm k F V g' f' ≫ (α_ _ _ _).inv ≫
        coinductionTerm k F V g f ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        (F.obj S ⊗ V ⊗ F.obj (ᘁS : C)) ◁ μ F Y Z := by
  have hl : μ F Y Z ▷ F.obj R ≫ (μ F (Y ⊗ Z) R ≫ F.map ((α_ Y Z R).hom ≫ Y ◁ g' ≫ g)) =
      (α_ _ _ _).hom ≫ F.obj Y ◁ (μ F Z R ≫ F.map g') ≫ (μ F Y T ≫ F.map g) := by
    rw [F.map_comp, F.map_comp, LaxMonoidal.associativity_assoc, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, μ_natural_right_assoc]
  have hr : F.map (coinductionMate k (Y ⊗ Z) (f ≫ Y ◁ f' ≫ (α_ Y Z R).inv)) ≫
      δ F (ᘁS : C) (Y ⊗ Z) = (F.map (coinductionMate k Z f') ≫ δ F (ᘁT : C) Z) ≫
        (F.map (coinductionMate k Y f) ≫ δ F (ᘁS : C) Y) ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
          F.obj (ᘁS : C) ◁ μ F Y Z := by
    rw [coinductionMate_tensor, F.map_comp, F.map_comp, Category.assoc, Category.assoc,
      map_associator]
    simp
  rw [coinductionTerm_apply, coinductionTerm_apply, coinductionTerm_apply, hr]
  exact coinductionTerm_tensor_aux _ _ _ _ _ _ hl

/-- At the unit object, `coinductionTerm` of the left unitor and its inverse is the composite of
the unitors, conjugated by the unit of `F`. -/
theorem whiskerRight_ε_comp_coinductionTerm_leftUnitor (A : C) :
    ε F ▷ (F.obj A ⊗ V ⊗ F.obj (ᘁA : C)) ≫ coinductionTerm k F V (λ_ A).hom (λ_ A).inv =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (F.obj A ⊗ V ⊗ F.obj (ᘁA : C)) ◁ ε F := by
  have hl : ε F ▷ F.obj A ≫ μ F (𝟙_ C) A ≫ F.map (λ_ A).hom = (λ_ (F.obj A)).hom :=
    (LaxMonoidal.left_unitality F A).symm
  have hr : F.map (coinductionMate k (𝟙_ C) (λ_ A).inv) ≫ δ F (ᘁA : C) (𝟙_ C) =
      (ρ_ (F.obj (ᘁA : C))).inv ≫ F.obj (ᘁA : C) ◁ ε F := by
    rw [coinductionMate_leftUnitor_inv, map_rightUnitor_inv, Category.assoc, Category.assoc, μ_δ,
      Category.comp_id]
  rw [coinductionTerm_apply, hr]
  calc
    _ = 𝟙 _ ⊗≫ (ε F ▷ F.obj A ≫ μ F (𝟙_ C) A ≫ F.map (λ_ A).hom) ▷ V ▷ F.obj (ᘁA : C) ⊗≫
          F.obj A ◁ V ◁ ((ρ_ (F.obj (ᘁA : C))).inv ≫ F.obj (ᘁA : C) ◁ ε F) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [hl]; monoidal

end Term

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [CategoryTheory.Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [LeftRigidCategory C]
  [IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] (V : D)

/-- The component `F U ⊗ F T ⊗ V ⊗ F (ᘁT) ⟶ (F S ⊗ V ⊗ F (ᘁS)) ⊗ F U` of the inverse
half-braiding of `coinductionObj F V`, from the summand of the simple class `T` to that of `S`:
the sum of `coinductionTerm` over a basis of `S ⟶ U ⊗ T` and its dual basis. It does not depend
on the basis (`coinductionβComponent_eq`). -/
def coinductionβComponent (U : C) (S T : SimpleClasses C) :
    F.obj U ⊗ F.obj T.repr ⊗ V ⊗ F.obj (ᘁT.repr : C) ⟶
      (F.obj S.repr ⊗ V ⊗ F.obj (ᘁS.repr : C)) ⊗ F.obj U :=
  ∑ i, coinductionTerm k F V ((Module.finBasis k (S.repr ⟶ U ⊗ T.repr)).homDual i)
    (Module.finBasis k (S.repr ⟶ U ⊗ T.repr) i)

/-- `coinductionβComponent` may be computed with any basis of `S ⟶ U ⊗ T`. -/
theorem coinductionβComponent_eq (U : C) (S T : SimpleClasses C) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι k (S.repr ⟶ U ⊗ T.repr)) :
    coinductionβComponent k F V U S T = ∑ i, coinductionTerm k F V (b.homDual i) (b i) :=
  Basis.sum_homDual_eq _ _ _

/-- The components of the inverse half-braiding are natural in the object braided past. -/
theorem whiskerRight_comp_coinductionβComponent {U U' : C} (f : U ⟶ U') (S T : SimpleClasses C) :
    F.map f ▷ (F.obj T.repr ⊗ V ⊗ F.obj (ᘁT.repr : C)) ≫ coinductionβComponent k F V U' S T =
      coinductionβComponent k F V U S T ≫ (F.obj S.repr ⊗ V ⊗ F.obj (ᘁS.repr : C)) ◁ F.map f := by
  simp only [coinductionβComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerRight_comp_coinductionTerm, coinductionTerm_comp_whiskerLeft]
  exact (Basis.sum_homDual_comp _ _ (f ▷ T.repr) (coinductionTerm k F V)).symm

/-- The components of the inverse half-braiding are natural in `V`. -/
theorem whiskerLeft_comp_coinductionβComponent {V' : D} (h : V ⟶ V') (U : C)
    (S T : SimpleClasses C) :
    F.obj U ◁ F.obj T.repr ◁ h ▷ F.obj (ᘁT.repr : C) ≫ coinductionβComponent k F V' U S T =
      coinductionβComponent k F V U S T ≫ (F.obj S.repr ◁ h ▷ F.obj (ᘁS.repr : C)) ▷ F.obj U := by
  simp only [coinductionβComponent, Preadditive.comp_sum, Preadditive.sum_comp,
    whiskerLeft_comp_coinductionTerm]

/-- At the unit object, the diagonal components of the inverse half-braiding are the unitors,
conjugated by the unit of `F`. -/
theorem whiskerRight_ε_comp_coinductionβComponent_tensorUnit_self (S : SimpleClasses C) :
    ε F ▷ (F.obj S.repr ⊗ V ⊗ F.obj (ᘁS.repr : C)) ≫ coinductionβComponent k F V (𝟙_ C) S S =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (F.obj S.repr ⊗ V ⊗ F.obj (ᘁS.repr : C)) ◁ ε F := by
  rw [coinductionβComponent, Basis.sum_homDual_eq_of_iso _ (λ_ S.repr).symm,
    Iso.symm_inv, Iso.symm_hom, whiskerRight_ε_comp_coinductionTerm_leftUnitor]

/-- At the unit object, the off-diagonal components of the inverse half-braiding vanish. -/
theorem coinductionβComponent_tensorUnit_of_ne {S T : SimpleClasses C} (h : S ≠ T) :
    coinductionβComponent k F V (𝟙_ C) S T = 0 := by
  have := SimpleClasses.homOrthogonal_repr (D := C) h
  exact Basis.sum_homDual_eq_zero_of_iso _ (λ_ T.repr) _

variable [Fintype (SimpleClasses C)]

/-- The components of the inverse half-braiding at `Y ⊗ Z`, after the tensorator of `F`, are
composites of those at `Z` and at `Y`, summed over the intermediate simple class. -/
theorem whiskerRight_μ_comp_coinductionβComponent_tensor (Y Z : C) (S R : SimpleClasses C) :
    μ F Y Z ▷ (F.obj R.repr ⊗ V ⊗ F.obj (ᘁR.repr : C)) ≫ coinductionβComponent k F V (Y ⊗ Z) S R =
      ∑ T, (α_ _ _ _).hom ≫ F.obj Y ◁ coinductionβComponent k F V Z T R ≫ (α_ _ _ _).inv ≫
        coinductionβComponent k F V Y S T ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        (F.obj S.repr ⊗ V ⊗ F.obj (ᘁS.repr : C)) ◁ μ F Y Z := by
  rw [coinductionβComponent, sum_homDual_tensor_eq_sum_whiskerLeft_homDual Y Z R.repr _
    (fun T ↦ Module.finBasis k (T.repr ⟶ Z ⊗ R.repr))
    (fun T ↦ Module.finBasis k (S.repr ⟶ Y ⊗ T.repr))]
  simp only [coinductionβComponent, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp, whiskerRight_μ_comp_coinductionTerm_tensor]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

variable [HasFiniteBiproducts D]

/-- The summand `F S ⊗ V ⊗ F (ᘁS)` of `coinductionObj F V` indexed by the simple class `S`. -/
abbrev coinductionSummand (S : SimpleClasses C) : D :=
  F.obj S.repr ⊗ V ⊗ F.obj (ᘁS.repr : C)

/-- The object `⨁ S, F S ⊗ V ⊗ F (ᘁS)` of `D`, summed over the simple classes `S` of `C`. It
underlies the image of `V` under the coinduction functor of `F`. -/
abbrev coinductionObj : D :=
  ⨁ coinductionSummand F V

/-- The inverse of the half-braiding of `coinductionObj F V` at `U`, assembled from the
components `coinductionβComponent`. -/
def coinductionβInv (U : C) : F.obj U ⊗ coinductionObj F V ⟶ coinductionObj F V ⊗ F.obj U :=
  ∑ T, ∑ S, F.obj U ◁ biproduct.π (coinductionSummand F V) T ≫
    coinductionβComponent k F V U S T ≫ biproduct.ι (coinductionSummand F V) S ▷ F.obj U

/-- The components of `coinductionβInv` are `coinductionβComponent`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_ι_coinductionβInv_whiskerRight_π (U : C) (S T : SimpleClasses C) :
    F.obj U ◁ biproduct.ι (coinductionSummand F V) T ≫ coinductionβInv k F V U ≫
      biproduct.π (coinductionSummand F V) S ▷ F.obj U = coinductionβComponent k F V U S T :=
  biproduct.whiskerLeft_ι_sum_sum_whiskerRight_π
    (fun T S ↦ coinductionβComponent k F V U S T) T S

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [CategoryTheory.Linear k D] [MonoidalLinear k D]
  [F.Monoidal] [F.Additive] [F.Linear k] in
/-- Morphisms `Y ⊗ coinductionObj F V ⟶ coinductionObj F V' ⊗ Y'` are determined by their
components. -/
theorem coinductionObj_hom_ext {V' Y Y' : D}
    {f g : Y ⊗ coinductionObj F V ⟶ coinductionObj F V' ⊗ Y'}
    (h : ∀ S T, Y ◁ biproduct.ι (coinductionSummand F V) T ≫ f ≫
      biproduct.π (coinductionSummand F V') S ▷ Y' =
        Y ◁ biproduct.ι (coinductionSummand F V) T ≫ g ≫
          biproduct.π (coinductionSummand F V') S ▷ Y') :
    f = g :=
  biproduct.hom_ext_whiskerLeft_whiskerRight fun T S ↦ h S T

/-- The inverse half-braiding of `coinductionObj F V` is natural in the object braided past. -/
theorem coinductionβInv_naturality {U U' : C} (f : U ⟶ U') :
    F.map f ▷ coinductionObj F V ≫ coinductionβInv k F V U' =
      coinductionβInv k F V U ≫ coinductionObj F V ◁ F.map f := by
  refine coinductionObj_hom_ext F V fun S T ↦ ?_
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, whiskerLeft_ι_coinductionβInv_whiskerRight_π,
    whisker_exchange, whiskerLeft_ι_coinductionβInv_whiskerRight_π_assoc,
    whiskerRight_comp_coinductionβComponent]

/-- The inverse half-braiding of `coinductionObj F V` is compatible with the tensorator of
`F`. -/
theorem coinductionβInv_tensor (Y Z : C) :
    μ F Y Z ▷ coinductionObj F V ≫ coinductionβInv k F V (Y ⊗ Z) =
      (α_ _ _ _).hom ≫ F.obj Y ◁ coinductionβInv k F V Z ≫ (α_ _ _ _).inv ≫
        coinductionβInv k F V Y ▷ F.obj Z ≫ (α_ _ _ _).hom ≫
        coinductionObj F V ◁ μ F Y Z := by
  refine coinductionObj_hom_ext F V fun S R ↦ ?_
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, whiskerLeft_ι_coinductionβInv_whiskerRight_π,
    whiskerRight_μ_comp_coinductionβComponent_tensor,
    whisker_exchange (biproduct.π (coinductionSummand F V) S) (μ F Y Z),
    biproduct.whiskerLeft_whiskerLeft_ι_whiskerRight_whiskerRight_π_assoc]
  simp only [whiskerLeft_ι_coinductionβInv_whiskerRight_π, Preadditive.sum_comp, Category.assoc]

/-- The inverse half-braiding of `coinductionObj F V` is compatible with the unit of `F`. -/
theorem coinductionβInv_tensorUnit :
    ε F ▷ coinductionObj F V ≫ coinductionβInv k F V (𝟙_ C) =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ coinductionObj F V ◁ ε F := by
  classical
  refine coinductionObj_hom_ext F V fun S T ↦ ?_
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, whiskerLeft_ι_coinductionβInv_whiskerRight_π,
    leftUnitor_naturality_assoc, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    ← MonoidalCategory.comp_whiskerRight]
  by_cases h : S = T
  · subst h
    rw [biproduct.ι_π_self, MonoidalCategory.id_whiskerRight, Category.comp_id,
      whiskerRight_ε_comp_coinductionβComponent_tensorUnit_self]
  · rw [biproduct.ι_π_ne _ (Ne.symm h), coinductionβComponent_tensorUnit_of_ne k F V h]
    simp

/-- The morphism `⨁ S, F S ⊗ V ⊗ F (ᘁS) ⟶ ⨁ S, F S ⊗ V' ⊗ F (ᘁS)` induced by `h : V ⟶ V'`. -/
abbrev coinductionMap {V V' : D} (h : V ⟶ V') : coinductionObj F V ⟶ coinductionObj F V' :=
  biproduct.map fun S ↦ F.obj S.repr ◁ h ▷ F.obj (ᘁS.repr : C)

/-- `coinductionMap F h` commutes with the inverse half-braidings of `coinductionObj F V` and
`coinductionObj F V'`. -/
theorem whiskerLeft_coinductionMap_comp_coinductionβInv {V' : D} (h : V ⟶ V') (U : C) :
    F.obj U ◁ coinductionMap F h ≫ coinductionβInv k F V' U =
      coinductionβInv k F V U ≫ coinductionMap F h ▷ F.obj U := by
  refine coinductionObj_hom_ext F V fun S T ↦ ?_
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, biproduct.ι_map, Category.assoc,
    ← MonoidalCategory.comp_whiskerRight, biproduct.map_π]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_ι_coinductionβInv_whiskerRight_π,
    MonoidalCategory.comp_whiskerRight, whiskerLeft_ι_coinductionβInv_whiskerRight_π_assoc,
    whiskerLeft_comp_coinductionβComponent]

variable [RightRigidCategory C]

/-- The half-braiding relative to `F` of `coinductionObj F V = ⨁ S, F S ⊗ V ⊗ F (ᘁS)`. Its inverse
components are `coinductionβInv k F V`, and its components are obtained from them using right
duals (`CategoryTheory.Functor.RelativeHalfBraiding.ofInv`). -/
def coinductionHalfBraiding : F.RelativeHalfBraiding (coinductionObj F V) :=
  RelativeHalfBraiding.ofInv (coinductionβInv_tensorUnit k F V) (coinductionβInv_tensor k F V)
    (coinductionβInv_naturality k F V)

/-- The inverse components of `coinductionHalfBraiding k F V` are `coinductionβInv k F V`. -/
@[simp]
theorem coinductionHalfBraiding_β_inv (U : C) :
    ((coinductionHalfBraiding k F V).β U).inv = coinductionβInv k F V U :=
  RelativeHalfBraiding.ofInv_β_inv _ _ _ U

/-- `coinductionMap F h` commutes with the half-braidings of `coinductionObj F V` and
`coinductionObj F V'`. -/
theorem coinductionMap_whiskerRight_comp_coinductionHalfBraiding_β_hom {V' : D} (h : V ⟶ V')
    (U : C) :
    coinductionMap F h ▷ F.obj U ≫ ((coinductionHalfBraiding k F V').β U).hom =
      ((coinductionHalfBraiding k F V).β U).hom ≫ F.obj U ◁ coinductionMap F h := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv, coinductionHalfBraiding_β_inv,
    coinductionHalfBraiding_β_inv]
  exact (whiskerLeft_coinductionMap_comp_coinductionβInv k F V h U).symm

/-- The object `⨁ S, F S ⊗ V ⊗ F (ᘁS)` of the centre of `F`, with the half-braiding
`coinductionHalfBraiding`. -/
@[expose]
def coinductionCenterObj : F.RelativeCenter :=
  ⟨coinductionObj F V, coinductionHalfBraiding k F V⟩

/-- The object of `D` underlying `coinductionCenterObj k F V` is `coinductionObj F V`. -/
@[simp]
theorem coinductionCenterObj_obj : (coinductionCenterObj k F V).obj = coinductionObj F V :=
  rfl

/-- The half-braiding of `coinductionCenterObj k F V` is `coinductionHalfBraiding k F V`. -/
@[simp]
theorem coinductionCenterObj_halfBraiding :
    (coinductionCenterObj k F V).halfBraiding = coinductionHalfBraiding k F V :=
  rfl

/-- The **coinduction functor** `D ⥤ Z(F)` of a tensor functor `F` out of a fusion category: it
sends `V` to `⨁ S, F S ⊗ V ⊗ F (ᘁS)`, summed over the simple classes `S` of `C`, with the
half-braiding `coinductionHalfBraiding` whose inverse is built from dual bases of the spaces
`S ⟶ U ⊗ T` of `C`. -/
@[expose]
def coinduction : D ⥤ F.RelativeCenter where
  obj V := coinductionCenterObj k F V
  map h :=
    { f := coinductionMap F h
      comm U := coinductionMap_whiskerRight_comp_coinductionHalfBraiding_β_hom k F _ h U }
  map_id V := by
    ext : 1
    exact biproduct.hom_ext _ _ fun S ↦ by simp
  map_comp f g := by
    ext : 1
    exact biproduct.hom_ext _ _ fun S ↦ by simp

/-- The coinduction functor of `F` sends `V` to `coinductionCenterObj k F V`. -/
@[simp]
theorem coinduction_obj : (coinduction k F).obj V = coinductionCenterObj k F V :=
  rfl

/-- The morphism underlying the coinduction of `h` is `coinductionMap F h`. -/
@[simp]
theorem coinduction_map_f {V' : D} (h : V ⟶ V') :
    ((coinduction k F).map h).f = coinductionMap F h :=
  rfl

/-- The coinduction functor of `F` is additive. -/
instance instAdditiveCoinduction : (coinduction k F).Additive where
  map_add {V V'} f g := by
    ext : 1
    -- Re-express the underlying morphism equality at `coinductionObj F V ⟶ coinductionObj F V'`,
    -- where the biproduct projections can be rewritten.
    change coinductionMap F (f + g) = coinductionMap F f + coinductionMap F g
    refine biproduct.hom_ext _ _ fun S ↦ ?_
    simp [Preadditive.add_comp, MonoidalPreadditive.whiskerLeft_add,
      MonoidalPreadditive.add_whiskerRight]

/-- The coinduction functor of `F` is `k`-linear. -/
instance instLinearCoinduction : (coinduction k F).Linear k where
  map_smul {V V'} f r := by
    ext : 1
    -- Re-express the underlying morphism equality at `coinductionObj F V ⟶ coinductionObj F V'`,
    -- where the biproduct projections can be rewritten.
    change coinductionMap F (r • f) = r • coinductionMap F f
    refine biproduct.hom_ext _ _ fun S ↦ ?_
    simp [CategoryTheory.Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight]

end Fusion

end CategoryTheory.Functor.RelativeCenter
