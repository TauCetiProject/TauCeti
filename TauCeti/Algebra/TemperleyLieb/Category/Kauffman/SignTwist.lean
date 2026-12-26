/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.BraidedFunctor
public import TauCeti.Algebra.TemperleyLieb.Category.Kauffman.Braiding
public import TauCeti.Algebra.TemperleyLieb.Category.TwistedBraiding

/-!
# The sign functor into the parity twist is braided for the Kauffman braidings

Let `s` and `A` be units of `R` with `s ^ 2 = -1`. The loop values of the Kauffman braidings at `A`
and at `s * A` are opposite (`TauCeti.TemperleyLieb.jonesDelta_mul_of_sq_eq_neg_one`). So for
`δ' = TauCeti.TemperleyLieb.jonesDelta A` and `δ + δ' = 0`, the category `TLCat R δ` has the
Kauffman braiding at `s * A`, and the parity twist of `TLCat R δ'` has the Kauffman braiding at `A`
multiplied by `s` on two odd objects (`TauCeti.TLCat.parityTwistBraidedCategory`). The sign functor
`TauCeti.TLCat.signTwistFunctorOfAddEqZero`, which is a monoidal equivalence between the two
categories, is braided for these two braidings.

On two strands the Kauffman braiding at `s * A` is `(s * A) • 𝟙 + (s * A)⁻¹ • (cap ≫ cup)`. The sign
functor sends `cap ≫ cup` to `-(cap ≫ cup)`, and `s⁻¹ = -s`, so the image is
`s • (A • 𝟙 + A⁻¹ • (cap ≫ cup))`.

## Main declarations

* `TauCeti.TLCat.signFunctorOfAddEqZero_map_kauffmanBraiding_one_one`: the image of the braiding of
  two strands.
* `TauCeti.TLCat.signTwistFunctorBraided`: the sign functor into the parity twist is braided.

## References

* P. Tingley, *A minus sign that used to annoy me but now I know why it is there*, Definition 2.1,
  for the Kauffman braiding.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace TauCeti

open TemperleyLieb

variable {R : Type u} [CommRing R] {s A : Rˣ}

namespace TLCat

variable {δ δ' : R}

variable (h : δ + δ' = 0) (hs : (s : R) ^ 2 = -1) (hA : δ' = jonesDelta A)

/-- The sign functor sends the Kauffman braiding at `s * A` on two strands to `s` times that at
`A`. -/
theorem signFunctorOfAddEqZero_map_kauffmanBraiding_one_one :
    (signFunctorOfAddEqZero h).map
        (((s * A).kauffmanBraiding (eq_jonesDelta_mul_of_add_eq_zero hs hA h)).braiding
          (of 1) (of 1)).hom =
      (s : R) • ((A.kauffmanBraiding hA).braiding (of 1) (of 1)).hom := by
  have hinv : ((s⁻¹ : Rˣ) : R) = -s :=
    Units.inv_eq_of_mul_eq_one_right (by linear_combination -hs)
  have key : (signFunctorOfAddEqZero h).map
      (((s * A : Rˣ) : R) • 𝟙 (of 2) + (↑(s * A)⁻¹ : R) • (cap ≫ cup)) =
        (s : R) • ((A : R) • 𝟙 (of 2) + (↑A⁻¹ : R) • (cap ≫ cup)) := by
    -- The sign functor sends `of 2` to `of 2` (`signFunctorOfAddEqZero_obj_of`).
    have hid : (signFunctorOfAddEqZero h).map (𝟙 (of 2)) = 𝟙 (of 2) :=
      (signFunctorOfAddEqZero h).map_id (of 2)
    have he : (signFunctorOfAddEqZero h).map (cap ≫ cup : (of 2 : TLCat R δ) ⟶ of 2) =
        -(cap ≫ cup) := by
      rw [CategoryTheory.Functor.map_comp, signFunctorOfAddEqZero_map_cap,
        signFunctorOfAddEqZero_map_cup, Preadditive.neg_comp]
    rw [Functor.map_add, Functor.map_smul, Functor.map_smul, hid, he, mul_inv, Units.val_mul,
      Units.val_mul, hinv, smul_add, smul_smul, smul_smul, smul_neg, neg_mul, neg_smul, neg_neg]
  -- `of 2` is `of 1 ⊗ of 1`, by definition (`tensorObj_of`).
  exact (congrArg (signFunctorOfAddEqZero h).map (Units.kauffmanBraiding_one_one _)).trans
    (key.trans (congrArg ((s : R) • ·) (Units.kauffmanBraiding_one_one hA).symm))

/-- **The sign functor into the parity twist is braided**, from the Kauffman braiding at `s * A` to
the braiding of the parity twist given by the Kauffman braiding at `A` and by `s`, for
`s ^ 2 = -1`. -/
@[implicit_reducible]
noncomputable def signTwistFunctorBraided :
    letI := (s * A).kauffmanBraiding (eq_jonesDelta_mul_of_add_eq_zero hs hA h)
    letI := A.kauffmanBraiding hA
    letI := parityTwistBraidedCategory δ' hs
    (signTwistFunctorOfAddEqZero h).Braided :=
  letI := (s * A).kauffmanBraiding (eq_jonesDelta_mul_of_add_eq_zero hs hA h)
  letI := A.kauffmanBraiding hA
  letI := parityTwistBraidedCategory δ' hs
  braidedOfOne <| by
    -- The tensor comparison on `of 1 ⊗ of 1` is the identity, since `Nat.choose 1 2 = 0`.
    have hμ : (parityTwist R δ').ofTwisted.map
        (Functor.LaxMonoidal.μ (signTwistFunctorOfAddEqZero h) (of 1) (of 1)) =
          𝟙 ((of 1 : TLCat R δ') ⊗ of 1) := by
      rw [signTwistFunctorOfAddEqZero_μ,
        show TLDiagram.tensorSign (of 1 : TLCat R δ).as (of 1 : TLCat R δ).as = 1 by
        simp [TLDiagram.tensorSign_def], one_smul]
      -- The sign functor sends `of 1` to `of 1` (`signFunctorOfAddEqZero_obj_of`).
      rfl
    have hβ := (signFunctorOfAddEqZero_map_kauffmanBraiding_one_one h hs hA).trans
      (parityTwistBraidedCategory_braiding_hom_of_odd hs (X := of 1) (Y := of 1) (by simp)
        (by simp)).symm
    -- `ofTwisted` is the identity on morphisms, and the composition and the identities of the twist
    -- are those of `TLCat R δ'`, by definition, so these are equations in the twist.
    exact (congrArg (· ≫ _) hμ).trans ((Category.id_comp _).trans
      (hβ.trans ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hμ.symm))))

/-- The monoidal structure of `signTwistFunctorBraided` is that of the sign functor. -/
@[simp]
theorem signTwistFunctorBraided_toMonoidal :
    letI := (s * A).kauffmanBraiding (eq_jonesDelta_mul_of_add_eq_zero hs hA h)
    letI := A.kauffmanBraiding hA
    letI := parityTwistBraidedCategory δ' hs
    (signTwistFunctorBraided h hs hA).toMonoidal =
      (inferInstance : (signTwistFunctorOfAddEqZero h).Monoidal) :=
  (rfl)

end TLCat

end TauCeti
