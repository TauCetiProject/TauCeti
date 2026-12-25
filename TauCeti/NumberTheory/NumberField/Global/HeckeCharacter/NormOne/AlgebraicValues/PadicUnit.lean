/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AlgebraicValues
import TauCeti.NumberTheory.NumberField.Global.Ideles.CM

/-!
# `p`-adic units among the values of base changes from the norm-one torus

Let `E` be a CM field and `μ` a character of the norm-one ideles, trivial on the rational points, of
weight `e`: `μ(u) = ∏_w w.embedding(u_w)^{e(w)}` when the finite part of `u` is `1`. If `y / conj y`
is a unit at every prime above `p`, then the value `μ(y / conj y)` of the base change of `μ` at the
finite idele `y` is a `p`-adic unit under every ring homomorphism `ι : ℂ →+* F` into a normed
`ℚ_[p]`-algebra division ring. Indeed `y / conj y` is a unit above `p` and the base change has an
algebraic infinity type, so its value there is a `p`-adic unit
(`HeckeCharacter.norm_map_finitePart_eq_one`); since conjugation inverts the values of the base
change, that value is the square of `μ(y / conj y)`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.norm_map_finitePart_ofNormOne_eq_one_of_div_star`.

## Attribution

Adapted from `New.AutChar.HasWeight.norm_apply_detFin_eq_one` in
`src/New/UpperBound/Seesaw/AdmissibleCombinations.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean); the argument through the square is new.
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
`p`.** Let `μ` be a character of the norm-one ideles, trivial on the rational points, with
`μ(u) = ∏_w w.embedding(u_w)^{e(w)}` when the finite part of `u` is `1`. If `y / conj y` is a unit
at every prime above `p`, then `‖ι (μ(y / conj y))‖ = 1` for every ring homomorphism
`ι : ℂ →+* F` into a normed `ℚ_[p]`-algebra division ring. -/
theorem norm_map_finitePart_ofNormOne_eq_one_of_div_star {F : Type*} [NormedDivisionRing F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F) (y : (FiniteAdeleRing (𝓞 E) E)ˣ)
    (hy : ∀ v : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ v.asIdeal →
      Valued.v (((y / star y : (FiniteAdeleRing (𝓞 E) E)ˣ) : FiniteAdeleRing (𝓞 E) E) v) = 1) :
    ‖ι ((ofNormOne χ hχ).finitePart y : ℂ)‖ = 1 := by
  have hz := norm_map_finitePart_eq_one p (ofNormOne χ hχ)
    (infinityType_ofNormOne_eq_toContinuous hχ he) ι hy
  -- Conjugation inverts the values of the base change, so its value at `y / conj y` is the
  -- square of its value at `y`.
  have hstar : (ofNormOne χ hχ).finitePart (star y) = ((ofNormOne χ hχ).finitePart y)⁻¹ := by
    simp only [finitePart_apply, ofFiniteIdele_star, ofNormOne_apply_mk,
      IdeleGroup.ideleDivConj_complexConj_smul, map_inv]
  rw [map_div, hstar, div_inv_eq_mul, ← sq, Units.val_pow_eq_pow_val, map_pow, norm_pow] at hz
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hz

end TauCeti.GlobalNumberFields.HeckeCharacter
