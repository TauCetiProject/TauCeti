/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AlgebraicValues
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding

/-!
# `p`-adic units among the values of base changes from the norm-one torus

Let `E` be a CM field and `μ` a character of the norm-one ideles, trivial on the rational points,
of weight `e`. If `y / conj y` is a unit at every prime above `p`, then the value
`μ(y / conj y)` of the base change of `μ` at the finite idele `y` is a `p`-adic unit under every
ring homomorphism `ι : ℂ →+* F` into a normed `ℚ_[p]`-algebra division ring. The `p`-adic
absolute value is the product of `|(ι ∘ τ)(y)|^{-n_τ}` over the embeddings `τ`
(`HeckeCharacter.norm_map_finitePart_ofNormOne_eq_prod`); the factors at `τ` and at its conjugate
are equal, because `y` and `conj y` have the same absolute values above `p`, while their exponents
are opposite, so the product is `1`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.norm_map_finitePart_ofNormOne_eq_one_of_div_star`.
* `TauCeti.CMType.HasWeightTamePart.coe_apply_of_toFiniteIdele_eq_one`: a character of weight `e`
  for the CM type `Φ` has the weight `Φ.weightToDefault e` in the embeddings `w.embedding`.

## Attribution

Adapted from `New.AutChar.HasWeight.norm_apply_detFin_eq_one` in
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean); the argument by pairing conjugate
embeddings is new.
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {χ : normOneIdeles (maximalRealSubfield E) E →ₜ* ℂˣ}
variable (hχ : ∀ x : normOneIdeles (maximalRealSubfield E) E,
  x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → χ x = 1)
variable {e : InfinitePlace E → ℤ}
variable (he : ∀ x : normOneIdeles (maximalRealSubfield E) E,
  IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1 →
  (χ x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^ e w)

include he in
/-- **Values of the base change at finite ideles whose quotient by the conjugate is a unit above
`p`.** If `y / conj y` is a unit at every prime above `p`, then `‖ι (μ(y / conj y))‖ = 1` for every
ring homomorphism `ι : ℂ →+* F` into a normed `ℚ_[p]`-algebra division ring. -/
theorem norm_map_finitePart_ofNormOne_eq_one_of_div_star {F : Type*} [NormedDivisionRing F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F) (y : (FiniteAdeleRing (𝓞 E) E)ˣ)
    (hy : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal →
      Valued.v (((y / star y : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) v) = 1) :
    ‖ι ((ofNormOne χ hχ).finitePart y : ℂ)‖ = 1 := by
  set n := normOneInfinityType e
  set f : (E →+* ℂ) → ℝ := fun τ ↦
    ‖(ι.comp τ).finiteAdeleRingExtension p (y : FiniteAdeleRing (𝓞 E) E)‖
  -- `‖τ(y)‖ = ‖τ(conj y)‖` at every embedding, since `y / conj y` is a unit above `p`.
  have hstar (τ : E →+* ℂ) :
      ‖(ι.comp τ).finiteAdeleRingExtension p (star y : (FiniteAdeleRing (𝓞 E) E)ˣ)‖ = f τ := by
    have h1 : ‖(ι.comp τ).finiteAdeleRingExtension p
        ((y / star y : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E)‖ = 1 :=
      ((ι.comp τ).norm_finiteAdeleRingExtension_eq_one_iff p _).2
        (hy _ ((ι.comp τ).natCast_p_mem_padicPrime p))
    have h2 : (y : FiniteAdeleRing (𝓞 E) E) =
        ((y / star y : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) *
          ((star y : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) := by
      rw [← Units.val_mul, div_mul_cancel]
    simp only [f, h2, map_mul, norm_mul, h1, one_mul]
  have hconj (τ : E →+* ℂ) : f (ComplexEmbedding.conjugate τ) = f τ := by
    have : ι.comp (ComplexEmbedding.conjugate τ) = (ι.comp τ).comp (complexConj E : E →+* E) := by
      ext x
      simp [ComplexEmbedding.conjugate_coe_eq]
    simp only [f, this, RingHom.finiteAdeleRingExtension_comp_complexConj_apply]
    exact hstar τ
  have hf0 (τ : E →+* ℂ) : f τ ≠ 0 := by
    simp only [f, ne_eq, norm_eq_zero]
    exact ((Units.map ((ι.comp τ).finiteAdeleRingExtension p).toMonoidHom) y).ne_zero
  have hX := norm_map_finitePart_ofNormOne_eq_prod hχ he p ι y
  -- Reindexing by `τ ↦ conj τ` turns every exponent `-n τ` into `n τ`.
  have hX' : ‖ι ((ofNormOne χ hχ).finitePart y : ℂ)‖ = ∏ τ : E →+* ℂ, f τ ^ n τ := by
    rw [hX, ← Equiv.prod_comp (ComplexEmbedding.involutive_conjugate E).toPerm]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    change f (ComplexEmbedding.conjugate τ) ^ (-normOneInfinityType e
      (ComplexEmbedding.conjugate τ)) = f τ ^ normOneInfinityType e τ
    rw [hconj, neg_eq_of_add_eq_zero_left (normOneInfinityType_add_conjugate e τ)]
  have hsq : ‖ι ((ofNormOne χ hχ).finitePart y : ℂ)‖ ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 1 [hX]
    rw [hX', ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun τ _ ↦ by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (hf0 τ))]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.CMType

variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {Q : Finset (HeightOneSpectrum (𝓞 E))} {Φ : CMType E} {e : InfinitePlace E → ℤ}
  {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}

/-- A character of weight `e` for the CM type `Φ` is, at norm-one ideles with trivial finite
part, the product of the powers `Φ.weightToDefault e` of the coordinates read through the
embeddings `w.embedding`. -/
theorem HasWeightTamePart.coe_apply_of_toFiniteIdele_eq_one
    {χ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
      (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle}
    (h : Φ.HasWeightTamePart e ψ χ) (x) (hx : IdeleGroup.toFiniteIdele (𝓞 E) E x.val = 1) :
    (χ x : ℂ) = ∏ w, extensionEmbedding w (w.ideleInfiniteCoord x.val : w.Completion) ^
      Φ.weightToDefault e w := by
  rw [h.apply_of_toFiniteIdele_eq_one x hx, normOneWeightCharacter_def,
    GlobalNumberFields.normOneWeightCharacter_apply]
  refine (map_prod Circle.coeHom _ _).trans (Finset.prod_congr rfl fun w _ ↦ ?_)
  change ((w.normOneCircleCoord x ^ Φ.weightToDefault e w : Circle) : ℂ) = _
  rw [Circle.coe_zpow, coe_normOneCircleCoord]

end TauCeti.CMType
