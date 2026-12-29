/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.ParityTwist
import Mathlib.Tactic.LinearCombination
import TauCeti.CategoryTheory.GradedObject.Twisted.ParityCocycle
import TauCeti.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braidings of the parity twist of the Temperley–Lieb category

Let `s` be an element of `R` with `s ^ 2 = -1`. A braiding of the Temperley–Lieb category
`TauCeti.TLCat R δ`, multiplied by `s` on `of n ⊗ of m` for `n` and `m` odd, is a braiding of the
twist `TauCeti.TLCat.parityTwist R δ` of its associator by `(-1) ^ (a * b * c)`. This is
`TauCeti.TLCat.parityTwistBraidedCategory`. It holds over every commutative ring `R`: the parity is
defined on objects, so `2` need not be invertible, as it must be for the braiding
`TauCeti.AssociatorTwist.ofInvolutionBraidedCategory` of the twist by a general involution. When `2`
is invertible, the two braidings agree
(`TauCeti.TLCat.parityTwistBraidedCategory_braiding_hom_eq_oddScale`).

If the braiding of `TLCat R δ` is symmetric, then the square of the new braiding is `-1` on two odd
objects, so the new braiding is not symmetric unless `2 = 0` in `R`.

## Main declarations

* `TauCeti.TLCat.parityTwistBraidedCategory`: the braiding of the twist.
* `TauCeti.TLCat.parityTwistBraidedCategory_braiding_hom_of_even_left`,
  `TauCeti.TLCat.parityTwistBraidedCategory_braiding_hom_of_even_right`,
  `TauCeti.TLCat.parityTwistBraidedCategory_braiding_hom_of_odd`: its values. The lemmas with `inv`
  for `hom` give the values of the inverse.
* `TauCeti.TLCat.parityTwistBraidedCategory_braiding_comp_braiding_of_odd`: its square on two odd
  objects, for a symmetric braiding of `TLCat R δ`.
* `TauCeti.TLCat.parityTwistBraidedCategory_braiding_comp_braiding_eq_id_iff`,
  `TauCeti.TLCat.parityTwistBraidedCategory_not_symmetric`: for a symmetric braiding of `TLCat R δ`
  the new braiding is not symmetric if `2 ≠ 0` in `R`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §8.4, for abelian
  3-cocycles.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

open GradedObject

universe u

variable {R : Type u} [CommRing R] {δ : R}

section Braided

variable [BraidedCategory (TLCat R δ)]

/-- The braiding of `TLCat R δ` multiplied by `s` on odd tensor odd. -/
private noncomputable def scaled (s : R) (X Y : TLCat R δ) : X ⊗ Y ⟶ Y ⊗ X :=
  oddScalar s X.as Y.as • (β_ X Y).hom

private theorem scaled_natural_left (s : R) {X Y : TLCat R δ} (f : X ⟶ Y) (Z : TLCat R δ) :
    f ▷ Z ≫ scaled s Y Z = scaled s X Z ≫ Z ◁ f := by
  by_cases h : Even (X.as + Y.as)
  · rw [scaled, scaled, Linear.comp_smul, Linear.smul_comp,
      BraidedCategory.braiding_naturality_left, oddScalar_congr s (Nat.even_add.mp h) Iff.rfl]
  · simp [hom_eq_zero_of_not_even h f]

private theorem scaled_natural_right (s : R) (X : TLCat R δ) {Y Z : TLCat R δ} (f : Y ⟶ Z) :
    X ◁ f ≫ scaled s X Z = scaled s X Y ≫ f ▷ X := by
  by_cases h : Even (Y.as + Z.as)
  · rw [scaled, scaled, Linear.comp_smul, Linear.smul_comp,
      BraidedCategory.braiding_naturality_right, oddScalar_congr s Iff.rfl (Nat.even_add.mp h)]
  · simp [hom_eq_zero_of_not_even h f]

/-- The braiding of `TLCat R δ` multiplied by `s` on odd tensor odd, as an isomorphism, for `s` with
inverse `t`. -/
private noncomputable def scaledIso {s t : R} (h : s * t = 1) (X Y : TLCat R δ) :
    X ⊗ Y ≅ Y ⊗ X where
  hom := scaled s X Y
  inv := oddScalar t X.as Y.as • (β_ X Y).inv
  hom_inv_id := by
    have h' : t * s = 1 := by rw [mul_comm, h]
    simp [scaled, smul_smul, ← oddScalar_mul, h']
  inv_hom_id := by
    simp [scaled, smul_smul, ← oddScalar_mul, h]

/-- The inverse is the reverse braiding multiplied by `t` on odd tensor odd. -/
private theorem scaledIso_inv {s t : R} (h : s * t = 1) (X Y : TLCat R δ) :
    (scaledIso h X Y).inv = (letI := reverseBraiding (TLCat R δ); scaled t Y X) :=
  -- The reverse braiding of `Y` and `X` is `(β_ X Y).symm`, by definition.
  congrArg (· • (β_ X Y).inv) (oddScalar_comm t X.as Y.as)

private theorem hexagon_forward {s : R} (hs : s ^ 2 = -1) (X Y Z : TLCat R δ) :
    ((α_ X Y Z).hom ≫ ((parityTwist R δ).app X Y Z).hom) ≫ scaled s X (Y ⊗ Z) ≫
        (α_ Y Z X).hom ≫ ((parityTwist R δ).app Y Z X).hom =
      scaled s X Y ▷ Z ≫ ((α_ Y X Z).hom ≫ ((parityTwist R δ).app Y X Z).hom) ≫
        Y ◁ scaled s X Z := by
  have hu (n : ℕ) {V W : TLCat R δ} (f : V ⟶ W) : ((-1) ^ n : ℤˣ) • f = ((-1) ^ n : R) • f := by
    rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow]
  simp only [parityTwist_app_hom, scaled, hu, tensorObj_as, Linear.comp_smul, Linear.smul_comp,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Category.comp_id, smul_smul]
  rw [BraidedCategory.hexagon_forward]
  congr 1
  linear_combination oddScalar_hexagon hs X.as Y.as Z.as

/-- The scaled braiding, as an isomorphism in the twist, whose category structure and tensor product
are those of `TLCat R δ`. -/
private noncomputable def twistIso {s : R} (hs : s ^ 2 = -1) (X Y : (parityTwist R δ).Twisted) :
    X ⊗ Y ≅ Y ⊗ X :=
  (parityTwist R δ).toTwisted.mapIso
    (scaledIso (s := s) (t := -s) (by linear_combination -hs) (X : TLCat R δ) (Y : TLCat R δ))

private theorem hexagon_reverse {s : R} (hs : s ^ 2 = -1) (X Y Z : (parityTwist R δ).Twisted) :
    (α_ X Y Z).inv ≫ (twistIso hs (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (twistIso hs Y Z).hom ≫ (α_ X Z Y).inv ≫ (twistIso hs X Z).hom ▷ Y := by
  refine BraidedCategory.hexagon_reverse_of_inv (twistIso hs) X Y Z ?_
  have h (X Y : (parityTwist R δ).Twisted) : (twistIso hs X Y).inv =
      (letI := reverseBraiding (TLCat R δ); scaled (R := R) (δ := δ) (-s) Y X) :=
    -- `toTwisted` is the identity on morphisms, by definition.
    scaledIso_inv (R := R) (δ := δ) (by linear_combination -hs) X Y
  rw [h, h, h]
  -- The two sides are composites in `TLCat R δ`, by `AssociatorTwist.associator_hom`.
  exact letI := reverseBraiding (TLCat R δ); hexagon_forward (by rw [neg_sq, hs]) Z X Y

variable (δ) in
/-- **The braiding of the parity twist.** If `s ^ 2 = -1`, then the braiding of `TLCat R δ`
multiplied by `s` on `of n ⊗ of m` for `n` and `m` odd is a braiding of the twist of `TLCat R δ` by
the sign `(-1) ^ (a * b * c)`.

It depends on `s`, and on the braiding of `TLCat R δ`, so it is a definition and not an instance. -/
@[implicit_reducible]
noncomputable def parityTwistBraidedCategory {s : R} (hs : s ^ 2 = -1) :
    BraidedCategory (parityTwist R δ).Twisted where
  braiding X Y := twistIso hs X Y
  -- The category structure, the tensor product and the whiskerings of the twist are those of
  -- `TLCat R δ`, and its associator is given by `AssociatorTwist.associator_hom`. So the fields are
  -- statements about morphisms of `TLCat R δ`.
  braiding_naturality_right X _ _ f := by exact scaled_natural_right (δ := δ) s X f
  braiding_naturality_left f Z := by exact scaled_natural_left (δ := δ) s f Z
  hexagon_forward X Y Z := by exact hexagon_forward (δ := δ) hs X Y Z
  hexagon_reverse X Y Z := by exact hexagon_reverse hs X Y Z

variable {s : R} (hs : s ^ 2 = -1)

/-- The braiding of the parity twist is that of `TLCat R δ`, multiplied by `s` on two odd
objects. -/
@[simp]
theorem parityTwistBraidedCategory_braiding_hom (X Y : TLCat R δ) :
    ((parityTwistBraidedCategory δ hs).braiding X Y).hom =
      (if Even X.as ∨ Even Y.as then 1 else s) • (β_ X Y).hom :=
  -- The braiding is defined with the scalar `oddScalar`.
  congrArg (· • (β_ X Y).hom) (oddScalar_def s X.as Y.as)

/-- The inverse braiding of the parity twist is that of `TLCat R δ`, multiplied by `-s`, which is
the inverse of `s`, on two odd objects. -/
@[simp]
theorem parityTwistBraidedCategory_braiding_inv (X Y : TLCat R δ) :
    ((parityTwistBraidedCategory δ hs).braiding X Y).inv =
      (if Even X.as ∨ Even Y.as then 1 else -s) • (β_ X Y).inv :=
  -- The braiding is defined with the scalar `oddScalar`.
  congrArg (· • (β_ X Y).inv) (oddScalar_def (-s) X.as Y.as)

/-- The braiding of the parity twist is that of `TLCat R δ` if the first object is even. -/
theorem parityTwistBraidedCategory_braiding_hom_of_even_left {X : TLCat R δ} (hX : Even X.as)
    (Y : TLCat R δ) : ((parityTwistBraidedCategory δ hs).braiding X Y).hom = (β_ X Y).hom := by
  rw [parityTwistBraidedCategory_braiding_hom, ite_eq_left (.inl hX)]
  -- The scalar action of the twist is that of `TLCat R δ`, by definition.
  exact one_smul R (β_ X Y).hom

/-- The braiding of the parity twist is that of `TLCat R δ` if the second object is even. -/
theorem parityTwistBraidedCategory_braiding_hom_of_even_right (X : TLCat R δ) {Y : TLCat R δ}
    (hY : Even Y.as) :
    ((parityTwistBraidedCategory δ hs).braiding X Y).hom = (β_ X Y).hom := by
  rw [parityTwistBraidedCategory_braiding_hom, ite_eq_left (.inr hY)]
  -- The scalar action of the twist is that of `TLCat R δ`, by definition.
  exact one_smul R (β_ X Y).hom

/-- **The braiding of the parity twist on two odd objects** is `s` times that of `TLCat R δ`. -/
theorem parityTwistBraidedCategory_braiding_hom_of_odd {X Y : TLCat R δ} (hX : Odd X.as)
    (hY : Odd Y.as) :
    ((parityTwistBraidedCategory δ hs).braiding X Y).hom = s • (β_ X Y).hom := by
  rw [parityTwistBraidedCategory_braiding_hom, ite_eq_right (by simp [hX, hY])]

/-- The inverse braiding of the parity twist is that of `TLCat R δ` if the first object is even. -/
theorem parityTwistBraidedCategory_braiding_inv_of_even_left {X : TLCat R δ} (hX : Even X.as)
    (Y : TLCat R δ) : ((parityTwistBraidedCategory δ hs).braiding X Y).inv = (β_ X Y).inv := by
  rw [parityTwistBraidedCategory_braiding_inv, ite_eq_left (.inl hX)]
  -- The scalar action of the twist is that of `TLCat R δ`, by definition.
  exact one_smul R (β_ X Y).inv

/-- The inverse braiding of the parity twist is that of `TLCat R δ` if the second object is even. -/
theorem parityTwistBraidedCategory_braiding_inv_of_even_right (X : TLCat R δ) {Y : TLCat R δ}
    (hY : Even Y.as) :
    ((parityTwistBraidedCategory δ hs).braiding X Y).inv = (β_ X Y).inv := by
  rw [parityTwistBraidedCategory_braiding_inv, ite_eq_left (.inr hY)]
  -- The scalar action of the twist is that of `TLCat R δ`, by definition.
  exact one_smul R (β_ X Y).inv

/-- The inverse braiding of the parity twist on two odd objects is `-s` times that of
`TLCat R δ`. -/
theorem parityTwistBraidedCategory_braiding_inv_of_odd {X Y : TLCat R δ} (hX : Odd X.as)
    (hY : Odd Y.as) :
    ((parityTwistBraidedCategory δ hs).braiding X Y).inv = -s • (β_ X Y).inv := by
  rw [parityTwistBraidedCategory_braiding_inv, ite_eq_right (by simp [hX, hY])]

/-- **When `2` is invertible, the braiding of the parity twist is that of the twist by the
involution `parity`**, `TauCeti.AssociatorTwist.ofInvolutionBraidedCategory`: this is the formula
`TauCeti.AssociatorTwist.ofInvolutionBraidedCategory_braiding_hom` for the latter. The two twists
are equal by `parityTwist_eq_ofInvolution`. -/
theorem parityTwistBraidedCategory_braiding_hom_eq_oddScale [Invertible (2 : R)]
    (X Y : TLCat R δ) :
    ((parityTwistBraidedCategory δ hs).braiding X Y).hom =
      (β_ X Y).hom ≫ (parity R δ).oddScale s Y X := by
  -- The left-hand side is a morphism of the twist and the right-hand side one of `TLCat R δ`. The
  -- identities, the composition and the scalar action are the same by definition, which the `exact`
  -- at the end of each case uses.
  rcases Nat.even_or_odd X.as with hX | hX
  · rw [parityTwistBraidedCategory_braiding_hom_of_even_left hs hX, NatTrans.oddScale_def,
      oddPart_eq_zero_of_app_eq_id R (parity_app_of_even hX), MonoidalPreadditive.tensor_zero,
      smul_zero, add_zero]
    exact (Category.comp_id _).symm
  rcases Nat.even_or_odd Y.as with hY | hY
  · rw [parityTwistBraidedCategory_braiding_hom_of_even_right hs X hY, NatTrans.oddScale_def,
      oddPart_eq_zero_of_app_eq_id R (parity_app_of_even hY), MonoidalPreadditive.zero_tensor,
      smul_zero, add_zero]
    exact (Category.comp_id _).symm
  rw [parityTwistBraidedCategory_braiding_hom_of_odd hs hX hY,
    NatTrans.oddScale_eq_smul_id_of_odd s (parity_app_of_odd hY) (parity_app_of_odd hX),
    Linear.comp_smul]
  exact congrArg (s • ·) (Category.comp_id _).symm

end Braided

/-- **The square of the braiding of the parity twist on two odd objects is `-1`**, for a symmetric
braiding of `TLCat R δ`. So the braiding of the twist is not symmetric, unless `2 = 0` in `R`. -/
theorem parityTwistBraidedCategory_braiding_comp_braiding_of_odd [SymmetricCategory (TLCat R δ)]
    {s : R} (hs : s ^ 2 = -1) {X Y : TLCat R δ} (hX : Odd X.as) (hY : Odd Y.as) :
    ((parityTwistBraidedCategory δ hs).braiding X Y).hom ≫
      ((parityTwistBraidedCategory δ hs).braiding Y X).hom = -𝟙 (X ⊗ Y) := by
  have h : (s • (β_ X Y).hom) ≫ (s • (β_ Y X).hom) = -𝟙 (X ⊗ Y) := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, ← sq, hs, SymmetricCategory.symmetry,
      neg_one_smul]
  rw [parityTwistBraidedCategory_braiding_hom_of_odd hs hX hY,
    parityTwistBraidedCategory_braiding_hom_of_odd hs hY hX]
  -- The composition and the identities of the twist are those of `TLCat R δ`.
  exact h

/-- For a symmetric braiding of `TLCat R δ`, the braiding of the parity twist satisfies the symmetry
equation on two odd objects if and only if `2 = 0` in `R`. -/
theorem parityTwistBraidedCategory_braiding_comp_braiding_eq_id_iff [SymmetricCategory (TLCat R δ)]
    {s : R} (hs : s ^ 2 = -1) {X Y : TLCat R δ} (hX : Odd X.as) (hY : Odd Y.as) :
    ((parityTwistBraidedCategory δ hs).braiding X Y).hom ≫
      ((parityTwistBraidedCategory δ hs).braiding Y X).hom = 𝟙 (X ⊗ Y) ↔ (2 : R) = 0 := by
  have h : -𝟙 (X ⊗ Y) = 𝟙 (X ⊗ Y) ↔ (2 : R) = 0 := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R, smul_id_eq_zero_iff]
  rw [parityTwistBraidedCategory_braiding_comp_braiding_of_odd hs hX hY]
  -- The identities and the negation of morphisms of the twist are those of `TLCat R δ`.
  exact h

/-- **The braiding of the parity twist is not symmetric** if `2 ≠ 0` in `R`, for a symmetric
braiding of `TLCat R δ`: the symmetry equation fails on `of 1 ⊗ of 1`. -/
theorem parityTwistBraidedCategory_not_symmetric [SymmetricCategory (TLCat R δ)]
    {s : R} (hs : s ^ 2 = -1) (h2 : (2 : R) ≠ 0) :
    ¬ ∀ X Y : TLCat R δ, ((parityTwistBraidedCategory δ hs).braiding X Y).hom ≫
      ((parityTwistBraidedCategory δ hs).braiding Y X).hom = 𝟙 (X ⊗ Y) := fun h ↦
  h2 <| (parityTwistBraidedCategory_braiding_comp_braiding_eq_id_iff hs (by simp) (by simp)).mp
    (h (of 1) (of 1))

end TauCeti.TLCat
