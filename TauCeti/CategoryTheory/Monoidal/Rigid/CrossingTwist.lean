/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.InvolutionTwist
public import TauCeti.CategoryTheory.Monoidal.Rigid.AssociatorTwist
public import TauCeti.CategoryTheory.Monoidal.Rigid.KauffmanCrossing
import Mathlib.Tactic.LinearCombination

/-!
# The Kauffman crossing in the twist by an involution

Let `C` be a braided `R`-linear monoidal category with a monoidal involution `z` of its identity
functor, where `2` is invertible in `R`, and let `V` be a self-dual object on which `z` acts by
`-1`. Let `s` be a unit of `R` with `s ^ 2 = -1`. Twisting the associator of `C` by `z` changes the
sign of the evaluation of `V`, and the braiding of `V` with itself is multiplied by `s`. So if this
braiding is the Kauffman crossing at `A` in `C`, then it is the Kauffman crossing at `s * A` in the
twist (`TauCeti.AssociatorTwist.ofInvolution_braiding_hom_eq_kauffmanCrossing`).
-/

public section

open CategoryTheory MonoidalCategory

universe v u w

namespace TauCeti.AssociatorTwist

variable {C : Type u} [Category.{v} C] [Preadditive C] {R : Type w} [CommRing R] [Linear R C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C] [Invertible (2 : R)]
  {z : 𝟭 C ⟶ 𝟭 C} [NatTrans.IsMonoidal z]

/-- **The twisted braiding of an odd self-dual object is a Kauffman crossing.** If the braiding of
`V` with itself is the Kauffman crossing at `A`, and `z` acts on `V` by `-1`, then the braiding of
`V` with itself in the twist, given by `s` with `s ^ 2 = -1`, is the Kauffman crossing at `s * A`
for the twisted self-duality. -/
theorem ofInvolution_braiding_hom_eq_kauffmanCrossing [BraidedCategory C] (hz : z ≫ z = 𝟙 _)
    {V : C} [ExactPairing V V] (hV : z.app V = -𝟙 V) {s A : Rˣ} (hs : (s : R) ^ 2 = -1)
    (hA : (β_ V V).hom = kauffmanCrossing V A) :
    letI := ofInvolutionExactPairing R hz V V
    ((ofInvolutionBraidedCategory R z hz hs).braiding ((ofInvolution R z hz).toTwisted.obj V)
        ((ofInvolution R z hz).toTwisted.obj V)).hom =
      kauffmanCrossing ((ofInvolution R z hz).toTwisted.obj V) (s * A) := by
  have hinv : ((s⁻¹ : Rˣ) : R) = -s :=
    Units.inv_eq_of_mul_eq_one_right (by linear_combination -hs)
  have key : (β_ V V).hom ≫ z.oddScale (s : R) V V =
      ((s * A : Rˣ) : R) • 𝟙 (V ⊗ V) + ((s * A)⁻¹ : Rˣ).val • ((-ε_ V V) ≫ η_ V V) := by
    rw [NatTrans.oddScale_eq_smul_id_of_odd _ hV hV, Linear.comp_smul, Category.comp_id, hA,
      kauffmanCrossing_def]
    simp only [smul_add, smul_smul, mul_inv, Units.val_mul, hinv, neg_mul, neg_smul,
      Preadditive.neg_comp, smul_neg, neg_neg]
  rw [ofInvolutionBraidedCategory_braiding_hom, kauffmanCrossing_def,
    ofInvolutionExactPairing_evaluation_of_odd R hz V V hV, ofInvolutionExactPairing_coevaluation]
  -- The composition, the identities and the linear structure of the twist are those of `C`.
  exact key

end TauCeti.AssociatorTwist
