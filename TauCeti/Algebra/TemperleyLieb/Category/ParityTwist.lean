/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.Algebra.TemperleyLieb.Category.Sign
public import TauCeti.CategoryTheory.Monoidal.InvolutionTwist
import Mathlib.Tactic.LinearCombination
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# The Temperley–Lieb category at `-δ` is the parity twist of the one at `δ`

The number of points modulo `2` is a grading of the Temperley–Lieb category: a nonzero morphism
joins objects of the same parity. `TauCeti.TLCat.parityTwist R δ` is the twist of the associator of
`TLCat R δ` by the 3-cocycle `(-1) ^ (a * b * c)` of `ℤ/2`. For `δ + δ' = 0`, the sign functor
`TLCat R δ ⥤ TLCat R δ'`, which multiplies each diagram by its sign, is a monoidal functor to the
twisted category, with tensor comparison `(-1) ^ (n * k.choose 2)` on `of n ⊗ of k`
(`TauCeti.TLCat.signTwistFunctorOfAddEqZero`). It is part of a monoidal equivalence
`TauCeti.TLCat.signTwistEquivalenceOfAddEqZero`, over every commutative ring.

The parity `TauCeti.TLCat.parity`, which is `(-1) ^ n` on `of n`, is a monoidal involution of the
identity functor. When `2` is invertible, `parityTwist` is the twist
`TauCeti.AssociatorTwist.ofInvolution` by this involution.

## Main declarations

* `TauCeti.TLCat.parityTwist`: the twist of the associator by `(-1) ^ (a * b * c)`.
* `TauCeti.TLCat.signTwistFunctorOfAddEqZero`: the sign functor with values in the twisted
  category, with its monoidal and linear structure.
* `TauCeti.TLCat.signTwistEquivalenceOfAddEqZero`: the monoidal equivalence it gives.
* `TauCeti.TLCat.parityTwist_eq_ofInvolution`: the twist by the parity.
* `CategoryTheory.Functor.monoidalMapParityTwist`: an additive monoidal functor that sends the
  parity to a monoidal involution is monoidal between the twists.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Example 2.3.8, for
  the categories `Vec_G^ω` of graded vector spaces with associator given by a 3-cocycle `ω`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe w v u

variable {R : Type u} [CommRing R] {δ δ' : R}

private theorem parity_pow_eq {n n' m m' k k' : ℕ} (h₁ : Even (n + n')) (h₂ : Even (m + m'))
    (h₃ : Even (k + k')) : (-1 : ℤˣ) ^ (n * m * k) = (-1) ^ (n' * m' * k') := by
  refine neg_one_pow_congr ?_
  simp only [Nat.even_mul, Nat.even_add] at *
  tauto

variable (R δ) in
/-- The twist of the associator of the Temperley–Lieb category by the sign `(-1) ^ (a * b * c)` on
`of a ⊗ of b ⊗ of c`. -/
noncomputable def parityTwist : AssociatorTwist (TLCat R δ) where
  app X Y Z := ((-1) ^ (X.as * Y.as * Z.as) : ℤˣ) • Iso.refl (X ⊗ Y ⊗ Z)
  naturality {X X' Y Y' Z Z'} f g h := by
    by_cases h₁ : Even (X.as + X'.as)
    · by_cases h₂ : Even (Y.as + Y'.as)
      · by_cases h₃ : Even (Z.as + Z'.as)
        · simp [Units.smul_def, parity_pow_eq h₁ h₂ h₃]
        · simp [hom_eq_zero_of_not_even h₃ h]
      · simp [hom_eq_zero_of_not_even h₂ g]
    · simp [hom_eq_zero_of_not_even h₁ f]
  pentagon W X Y Z := by
    simp only [Preadditive.smul_iso_hom, Iso.refl_hom, Units.smul_def, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Category.comp_id, zsmul_whiskerRight, whiskerLeft_zsmul, smul_smul,
      tensorObj_as, MonoidalCategory.pentagon]
    congr 1
    simp only [← Units.val_mul, ← pow_add]
    congr 2
    ring
  app_unit X Y := by simp

@[simp]
theorem parityTwist_app_hom (X Y Z : TLCat R δ) :
    ((parityTwist R δ).app X Y Z).hom =
      ((-1) ^ (X.as * Y.as * Z.as) : ℤˣ) • 𝟙 (X ⊗ Y ⊗ Z) := (rfl)

@[simp]
theorem parityTwist_app_inv (X Y Z : TLCat R δ) :
    ((parityTwist R δ).app X Y Z).inv =
      ((-1) ^ (X.as * Y.as * Z.as) : ℤˣ) • 𝟙 (X ⊗ Y ⊗ Z) := by
  rw [parityTwist, Preadditive.smul_iso_inv, Int.units_inv_eq_self, Iso.refl_inv]

/-- On three copies of `of n` the parity twist is multiplication by the unit `(-1) ^ n` of `R`. -/
theorem parityTwist_app_self (X : TLCat R δ) :
    ((parityTwist R δ).app X X X).hom = (((-1) ^ X.as : Rˣ) : R) • 𝟙 _ := by
  have h : Even (X.as * X.as * X.as) ↔ Even X.as := by simp [Nat.even_mul]
  rw [parityTwist_app_hom, neg_one_pow_congr h]
  rcases Nat.even_or_odd X.as with hX | hX <;> simp [hX.neg_one_pow]

/-- Multiplication by the sign `TLDiagram.tensorSign n k = (-1) ^ (n * k.choose 2)` on
`of n ⊗ of k`. -/
private noncomputable def tensorSignIso (X Y : TLCat R δ) : X ⊗ Y ≅ X ⊗ Y :=
  TLDiagram.tensorSign X.as Y.as • Iso.refl (X ⊗ Y)

private theorem tensorSignIso_hom (X Y : TLCat R δ) :
    (tensorSignIso X Y).hom = TLDiagram.tensorSign X.as Y.as • 𝟙 (X ⊗ Y) := (rfl)

private theorem tensorSignIso_inv (X Y : TLCat R δ) :
    (tensorSignIso X Y).inv = TLDiagram.tensorSign X.as Y.as • 𝟙 (X ⊗ Y) := by
  rw [tensorSignIso, Preadditive.smul_iso_inv, Int.units_inv_eq_self, Iso.refl_inv]

/-! ### The monoidal equivalence -/

-- In the five coherence lemmas below, the objects on the two sides agree only by unfolding the sign
-- functor, which keeps the number of points (`signFunctorOfAddEqZero_obj_as`), the unit
-- (`signFunctorOfAddEqZero_obj_tensorUnit`) and tensor products
-- (`signFunctorOfAddEqZero_obj_tensorObj`). `rw` and `simp` do not see through this in the types of
-- the morphisms, so each proof ends with an `exact`, which removes the identities by unification.

section CoreMonoidal

variable (h : δ + δ' = 0)

/-- The sign functor, as `S h`. -/
local notation "S" => signFunctorOfAddEqZero

private theorem natural_left {X Y : TLCat R δ} (f : X ⟶ Y) (Z : TLCat R δ) :
    (S h).map f ▷ (S h).obj Z ≫ (tensorSignIso ((S h).obj Y) ((S h).obj Z)).hom =
      (tensorSignIso ((S h).obj X) ((S h).obj Z)).hom ≫ (S h).map (f ▷ Z) := by
  rw [tensorSignIso_hom, tensorSignIso_hom, Linear.comp_units_smul, Linear.units_smul_comp,
    Category.comp_id]
  -- By unfolding the sign functor on tensor products, as explained above.
  exact (signFunctorOfAddEqZero_map_whiskerRight h f Z).trans
    (congrArg _ (Category.id_comp _).symm)

private theorem natural_right (Z : TLCat R δ) {X Y : TLCat R δ} (f : X ⟶ Y) :
    (S h).obj Z ◁ (S h).map f ≫ (tensorSignIso ((S h).obj Z) ((S h).obj Y)).hom =
      (tensorSignIso ((S h).obj Z) ((S h).obj X)).hom ≫ (S h).map (Z ◁ f) := by
  rw [tensorSignIso_hom, tensorSignIso_hom, Linear.comp_units_smul, Linear.units_smul_comp,
    Category.comp_id]
  -- By unfolding the sign functor on tensor products, as explained above.
  exact (signFunctorOfAddEqZero_map_whiskerLeft h Z f).trans (congrArg _ (Category.id_comp _).symm)

/-- The tensor signs turn the associator into its parity twist. -/
private theorem tensorSignIso_associativity (X Y Z : TLCat R δ) :
    (tensorSignIso X Y).hom ▷ Z ≫ (tensorSignIso (X ⊗ Y) Z).hom ≫ (α_ X Y Z).hom =
      ((α_ X Y Z).hom ≫ ((parityTwist R δ).app X Y Z).hom) ≫
        X ◁ (tensorSignIso Y Z).hom ≫ (tensorSignIso X (Y ⊗ Z)).hom := by
  have hs : TLDiagram.tensorSign X.as Y.as * TLDiagram.tensorSign (X.as + Y.as) Z.as =
      (-1) ^ (X.as * Y.as * Z.as) *
        (TLDiagram.tensorSign Y.as Z.as * TLDiagram.tensorSign X.as (Y.as + Z.as)) := by
    rw [TLDiagram.tensorSign_mul_tensorSign, ← mul_assoc, Int.units_mul_self, one_mul, mul_comm]
  have hs' := congrArg (Units.val (α := ℤ)) hs
  simp only [Units.val_mul] at hs'
  simp only [tensorSignIso_hom, parityTwist_app_hom, Units.smul_def, zsmul_whiskerRight,
    whiskerLeft_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp, id_whiskerRight,
    whiskerLeft_id, Category.comp_id, Category.id_comp, smul_smul, tensorObj_as]
  congr 1
  linear_combination hs'

private theorem associativity (X Y Z : TLCat R δ) :
    (tensorSignIso ((S h).obj X) ((S h).obj Y)).hom ▷ (S h).obj Z ≫
        (tensorSignIso ((S h).obj (X ⊗ Y)) ((S h).obj Z)).hom ≫ (S h).map (α_ X Y Z).hom =
      ((α_ _ _ _).hom ≫ ((parityTwist R δ').app _ _ _).hom) ≫
        (S h).obj X ◁ (tensorSignIso ((S h).obj Y) ((S h).obj Z)).hom ≫
          (tensorSignIso ((S h).obj X) ((S h).obj (Y ⊗ Z))).hom := by
  rw [signFunctorOfAddEqZero_map_associator_hom]
  -- By unfolding the sign functor on tensor products, as explained above.
  exact tensorSignIso_associativity ((S h).obj X) ((S h).obj Y) ((S h).obj Z)

private theorem left_unitality (X : TLCat R δ) :
    (λ_ ((S h).obj X)).hom = 𝟙 (𝟙_ (TLCat R δ')) ▷ (S h).obj X ≫
      (tensorSignIso (𝟙_ (TLCat R δ')) ((S h).obj X)).hom ≫ (S h).map (λ_ X).hom := by
  rw [signFunctorOfAddEqZero_map_leftUnitor_hom, tensorSignIso_hom, tensorUnit_as,
    TLDiagram.tensorSign_zero_left, one_smul, id_whiskerRight]
  -- By unfolding the sign functor on the unit and on tensor products, as explained above.
  exact ((Category.id_comp _).trans (Category.id_comp _)).symm

private theorem right_unitality (X : TLCat R δ) :
    (ρ_ ((S h).obj X)).hom = (S h).obj X ◁ 𝟙 (𝟙_ (TLCat R δ')) ≫
      (tensorSignIso ((S h).obj X) (𝟙_ (TLCat R δ'))).hom ≫ (S h).map (ρ_ X).hom := by
  rw [signFunctorOfAddEqZero_map_rightUnitor_hom, tensorSignIso_hom, tensorUnit_as,
    TLDiagram.tensorSign_zero_right, one_smul, whiskerLeft_id]
  -- By unfolding the sign functor on the unit and on tensor products, as explained above.
  exact ((Category.id_comp _).trans (Category.id_comp _)).symm

end CoreMonoidal

variable (h : δ + δ' = 0)

/-- **The sign functor into the parity twist**: the functor from the Temperley–Lieb category at `δ`
to the twist of the one at `δ'` by `(-1) ^ (a * b * c)`, for `δ + δ' = 0`, which is the identity on
objects and multiplies each diagram by its sign. It is monoidal.

The definition is exposed because the statements about its structure morphisms use that it is the
identity on objects. -/
@[expose]
noncomputable def signTwistFunctorOfAddEqZero : TLCat R δ ⥤ (parityTwist R δ').Twisted :=
  signFunctorOfAddEqZero h ⋙ (parityTwist R δ').toTwisted

/-- On objects the sign functor into the twist is the sign functor, so it sends `of n` to `of n`
(`signFunctorOfAddEqZero_obj_of`). -/
@[simp]
theorem ofTwisted_obj_signTwistFunctorOfAddEqZero_obj (X : TLCat R δ) :
    (parityTwist R δ').ofTwisted.obj ((signTwistFunctorOfAddEqZero h).obj X) =
      (signFunctorOfAddEqZero h).obj X := (rfl)

/-- The sign functor, seen in the untwisted category. In particular the cup goes to the cup and the
cap to `-cap`: `signFunctorOfAddEqZero_map_cup`, `signFunctorOfAddEqZero_map_cap`. -/
@[simp]
theorem ofTwisted_map_signTwistFunctorOfAddEqZero_map {X Y : TLCat R δ} (f : X ⟶ Y) :
    (parityTwist R δ').ofTwisted.map ((signTwistFunctorOfAddEqZero h).map f) =
      (signFunctorOfAddEqZero h).map f := (rfl)

/-- The tensor comparison of the sign functor is `(-1) ^ (n * k.choose 2)` on `of n ⊗ of k`, by
`signTwistFunctorOfAddEqZero_μ`, and the unit comparison is the identity. -/
@[no_expose]
noncomputable instance : (signTwistFunctorOfAddEqZero h).Monoidal :=
  -- The five equations are the lemmas above, read in the type synonym `Twisted`: its composition,
  -- tensor products and unitors are those of `TLCat R δ'`, and its associator is the one of
  -- `TLCat R δ'` followed by the twist (`AssociatorTwist.associator_hom`). `by exact` unfolds this.
  Functor.CoreMonoidal.toMonoidal
    { εIso := (parityTwist R δ').toTwisted.mapIso (Iso.refl (𝟙_ (TLCat R δ')))
      μIso := fun X Y => (parityTwist R δ').toTwisted.mapIso
        (tensorSignIso ((signFunctorOfAddEqZero h).obj X) ((signFunctorOfAddEqZero h).obj Y))
      μIso_hom_natural_left := fun f Z => by exact natural_left h f Z
      μIso_hom_natural_right := fun Z f => by exact natural_right h Z f
      associativity := fun X Y Z => by exact associativity h X Y Z
      left_unitality := fun X => by exact left_unitality h X
      right_unitality := fun X => by exact right_unitality h X }

@[simp]
theorem signTwistFunctorOfAddEqZero_ε :
    (parityTwist R δ').ofTwisted.map (Functor.LaxMonoidal.ε (signTwistFunctorOfAddEqZero h)) =
      𝟙 (𝟙_ (TLCat R δ')) := (rfl)

@[simp]
theorem signTwistFunctorOfAddEqZero_η :
    (parityTwist R δ').ofTwisted.map (Functor.OplaxMonoidal.η (signTwistFunctorOfAddEqZero h)) =
      𝟙 (𝟙_ (TLCat R δ')) := (rfl)

@[simp]
theorem signTwistFunctorOfAddEqZero_μ (X Y : TLCat R δ) :
    (parityTwist R δ').ofTwisted.map (Functor.LaxMonoidal.μ (signTwistFunctorOfAddEqZero h) X Y) =
      TLDiagram.tensorSign X.as Y.as •
        𝟙 ((signFunctorOfAddEqZero h).obj X ⊗ (signFunctorOfAddEqZero h).obj Y) := (rfl)

/-- The tensor comparison of the sign functor is the identity for one strand with itself, since
`Nat.choose 1 2 = 0`. -/
theorem signTwistFunctorOfAddEqZero_μ_one_one :
    (parityTwist R δ').ofTwisted.map
        (Functor.LaxMonoidal.μ (signTwistFunctorOfAddEqZero h) (of 1) (of 1)) =
      𝟙 ((of 1 : TLCat R δ') ⊗ of 1) := by
  rw [signTwistFunctorOfAddEqZero_μ,
    show TLDiagram.tensorSign (of 1 : TLCat R δ).as (of 1 : TLCat R δ).as = 1 by
      simp [TLDiagram.tensorSign_def], one_smul]
  -- The sign functor sends `of 1` to `of 1` (`signFunctorOfAddEqZero_obj_of`).
  rfl

@[simp]
theorem signTwistFunctorOfAddEqZero_δ (X Y : TLCat R δ) :
    (parityTwist R δ').ofTwisted.map (Functor.OplaxMonoidal.δ (signTwistFunctorOfAddEqZero h) X Y) =
      TLDiagram.tensorSign X.as Y.as •
        𝟙 ((signFunctorOfAddEqZero h).obj X ⊗ (signFunctorOfAddEqZero h).obj Y) :=
  -- The comparison is the inverse of the one in `signTwistFunctorOfAddEqZero_μ`.
  tensorSignIso_inv ((signFunctorOfAddEqZero h).obj X) ((signFunctorOfAddEqZero h).obj Y)

instance : (signTwistFunctorOfAddEqZero h).Additive :=
  inferInstanceAs (signFunctorOfAddEqZero h ⋙ (parityTwist R δ').toTwisted).Additive

instance : (signTwistFunctorOfAddEqZero h).Linear R :=
  inferInstanceAs ((signFunctorOfAddEqZero h ⋙ (parityTwist R δ').toTwisted).Linear R)

/-- **The Temperley–Lieb category at `δ` is equivalent to the parity twist of the one at `δ'`**, for
`δ + δ' = 0`, by the monoidal functor `signTwistFunctorOfAddEqZero`. The inverse is the sign
functor at `δ'`, and the equivalence is monoidal.

The definition is exposed because the statements about its unit and counit use that both composites
are the identity on objects. -/
@[expose]
noncomputable def signTwistEquivalenceOfAddEqZero : TLCat R δ ≌ (parityTwist R δ').Twisted where
  functor := signTwistFunctorOfAddEqZero h
  inverse := (parityTwist R δ').ofTwisted ⋙ signFunctorOfAddEqZero ((add_comm δ' δ).trans h)
  -- `Twisted` is a type synonym, so the unit and the counit are those of the sign equivalence.
  unitIso := (signEquivalenceOfAddEqZero h).unitIso
  counitIso := (signEquivalenceOfAddEqZero h).counitIso
  functor_unitIso_comp X := by exact (signEquivalenceOfAddEqZero h).functor_unitIso_comp X

@[simp]
theorem signTwistEquivalenceOfAddEqZero_functor :
    (signTwistEquivalenceOfAddEqZero h).functor = signTwistFunctorOfAddEqZero h := (rfl)

@[simp]
theorem signTwistEquivalenceOfAddEqZero_inverse :
    (signTwistEquivalenceOfAddEqZero h).inverse =
      (parityTwist R δ').ofTwisted ⋙ signFunctorOfAddEqZero ((add_comm δ' δ).trans h) := (rfl)

@[simp]
theorem signTwistEquivalenceOfAddEqZero_unitIso_hom_app (X : TLCat R δ) :
    (signTwistEquivalenceOfAddEqZero h).unitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem signTwistEquivalenceOfAddEqZero_unitIso_inv_app (X : TLCat R δ) :
    (signTwistEquivalenceOfAddEqZero h).unitIso.inv.app X = 𝟙 X := (rfl)

@[simp]
theorem signTwistEquivalenceOfAddEqZero_counitIso_hom_app (X : (parityTwist R δ').Twisted) :
    (signTwistEquivalenceOfAddEqZero h).counitIso.hom.app X = 𝟙 X := (rfl)

@[simp]
theorem signTwistEquivalenceOfAddEqZero_counitIso_inv_app (X : (parityTwist R δ').Twisted) :
    (signTwistEquivalenceOfAddEqZero h).counitIso.inv.app X = 𝟙 X := (rfl)

instance : (signTwistFunctorOfAddEqZero h).IsEquivalence :=
  (signTwistEquivalenceOfAddEqZero h).isEquivalence_functor

noncomputable instance : (signTwistEquivalenceOfAddEqZero h).functor.Monoidal :=
  inferInstanceAs (signTwistFunctorOfAddEqZero h).Monoidal

noncomputable instance : (signTwistEquivalenceOfAddEqZero h).inverse.Monoidal :=
  (signTwistEquivalenceOfAddEqZero h).inverseMonoidal

instance : (signTwistEquivalenceOfAddEqZero h).IsMonoidal :=
  inferInstanceAs (letI := (signTwistEquivalenceOfAddEqZero h).inverseMonoidal
    (signTwistEquivalenceOfAddEqZero h).IsMonoidal)

/-! ### Comparison with the twist by an involution -/

variable (R δ) in
/-- **When `2` is invertible, the parity twist is the twist by the involution `parity`.** -/
theorem parityTwist_eq_ofInvolution [Invertible (2 : R)] :
    parityTwist R δ = AssociatorTwist.ofInvolution R (parity R δ) parity_comp_parity := by
  refine AssociatorTwist.ext fun X Y Z => ?_
  rw [AssociatorTwist.ofInvolution_app_hom, parityTwist_app_hom]
  rcases Nat.even_or_odd X.as with hX | hX
  · rw [oddPart_eq_zero_of_app_eq_id R (parity_app_of_even hX), MonoidalPreadditive.zero_tensor,
      smul_zero, add_zero, ((hX.mul_right _).mul_right _).neg_one_pow, one_smul]
  rcases Nat.even_or_odd Y.as with hY | hY
  · rw [oddPart_eq_zero_of_app_eq_id R (parity_app_of_even hY), MonoidalPreadditive.zero_tensor,
      MonoidalPreadditive.tensor_zero, smul_zero, add_zero,
      ((hY.mul_left _).mul_right _).neg_one_pow, one_smul]
  rcases Nat.even_or_odd Z.as with hZ | hZ
  · rw [oddPart_eq_zero_of_app_eq_id R (parity_app_of_even hZ), MonoidalPreadditive.tensor_zero,
      MonoidalPreadditive.tensor_zero, smul_zero, add_zero, (hZ.mul_left _).neg_one_pow, one_smul]
  rw [((hX.mul hY).mul hZ).neg_one_pow, Units.neg_smul, one_smul,
    ← AssociatorTwist.ofInvolution_app_hom R parity_comp_parity]
  exact (AssociatorTwist.ofInvolution_app_hom_eq_neg_id_of_odd R parity_comp_parity
    (parity_app_of_odd hX) (parity_app_of_odd hY) (parity_app_of_odd hZ)).symm

end TauCeti.TLCat

/-! ### Functors between the twists -/

namespace CategoryTheory.Functor

open TauCeti TauCeti.TLCat TauCeti.AssociatorTwist Functor.LaxMonoidal Functor.OplaxMonoidal

variable {R : Type w} [CommRing R] [Invertible (2 : R)] {δ : R} {C : Type u} [Category.{v} C]
  [Preadditive C] [CategoryTheory.Linear R C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear R C] {z : 𝟭 C ⟶ 𝟭 C} [NatTrans.IsMonoidal z] (hz : z ≫ z = 𝟙 _)

variable (F : TLCat R δ ⥤ C)

section Lax

variable [F.LaxMonoidal] [F.Additive]
  (hF : ∀ X : TLCat R δ, F.map ((parity R δ).app X) = z.app (F.obj X))

include hF in
private theorem parityTwist_app_hom_comp_μ (X Y Z : TLCat R δ) :
    ((ofInvolution R z hz).app (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) =
      F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) ≫ F.map ((parityTwist R δ).app X Y Z).hom := by
  rw [parityTwist_eq_ofInvolution]
  exact ofInvolution_app_hom_comp_μ R parity_comp_parity hz F hF X Y Z

end Lax

variable [F.Monoidal] [F.Additive]
  (hF : ∀ X : TLCat R δ, F.map ((parity R δ).app X) = z.app (F.obj X))

/-- **An additive monoidal functor that sends the parity to an involution `z` is monoidal from the
parity twist to the twist by `z`**, with the same structure morphisms. -/
@[implicit_reducible]
noncomputable def monoidalMapParityTwist :
    (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F).Monoidal :=
  F.monoidalMapTwisted (parityTwist_app_hom_comp_μ hz F hF)

/-- The unit comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapParityTwist_ε :
    letI := F.monoidalMapParityTwist hz hF
    ε (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) = ε F :=
  F.monoidalMapTwisted_ε (parityTwist_app_hom_comp_μ hz F hF)

/-- The tensor comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapParityTwist_μ (X Y : TLCat R δ) :
    letI := F.monoidalMapParityTwist hz hF
    μ (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) X Y = μ F X Y :=
  F.monoidalMapTwisted_μ (parityTwist_app_hom_comp_μ hz F hF) X Y

/-- The inverse unit comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapParityTwist_η :
    letI := F.monoidalMapParityTwist hz hF
    η (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) = η F :=
  F.monoidalMapTwisted_η (parityTwist_app_hom_comp_μ hz F hF)

/-- The inverse tensor comparison of the functor between the twists is that of `F`. -/
theorem monoidalMapParityTwist_δ (X Y : TLCat R δ) :
    letI := F.monoidalMapParityTwist hz hF
    Functor.OplaxMonoidal.δ (mapTwisted (parityTwist R δ) (ofInvolution R z hz) F) X Y =
      Functor.OplaxMonoidal.δ F X Y :=
  F.monoidalMapTwisted_δ (parityTwist_app_hom_comp_μ hz F hF) X Y

end CategoryTheory.Functor
