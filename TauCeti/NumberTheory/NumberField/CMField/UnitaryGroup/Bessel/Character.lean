/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.BesselFunction
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.RootSum
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMType.AddChar

/-!
# The finite and archimedean Bessel characters

Let `γ` be a rational Bessel element and `u` its finite adelic image, and let `k` have the same
reduction as `h⁻¹ u h` at level `M`. At each embedding `φ` of a CM type, rescale `γ` by the level
dilation with parameter `φ(Mδ)/(2πi)`, where `δ⁻¹` lies in the inverse different. The product of
the phases `ψ(σ)` of the simple-root sums of these rescaled matrices is `ψ̄_f(-σ(k)/(Mδ))`
(`TauCeti.prod_besselAddChar_eq_conj_finiteAdeleAddChar_of_conj_congruent`). The inverse
different makes the finite character insensitive to the choice of lift
(`TauCeti.finiteAdeleAddChar_besselSimpleRootSum_eq_of_conj_congruent`).

## References

* The main theorem follows `New.Filling.prod_wave_eq_star_unipotentChar` in grh-lean
  (https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), in the file
  `grh/src/New/Spanning/Unfolding/BesselLevelStructure.lean`. The generalisation from `besselU`
  to `besselS` is Tau Ceti's.
* Adapted from [Tau Ceti PR #51784](https://github.com/TauCetiProject/TauCeti/pull/51784)
  by sqrt-of-2.
-/

public section

open Complex Matrix NumberField IsDedekindDomain.FiniteAdeleRing
open scoped ComplexConjugate NumberField.AdeleRing nonZeroDivisors

namespace TauCeti

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The finite Bessel character `ψ_f(c σ / g)`, with shift `c` in the inverse different and level
`g`, takes the same value at two Bessel elements that agree modulo `g` after conjugation. -/
theorem finiteAdeleAddChar_besselSimpleRootSum_eq_of_conj_congruent
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝔸ᶠ[E]} {g : 𝔸ᶠ[E]ˣ}
    {u k h : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselS ϱ T) (hk : k ∈ besselS ϱ T)
    (hh : h ∈ besselS ϱ T)
    (hcong : k⁻¹ * (h⁻¹ * u * h) ∈
      besselCongruenceSubgroup ϱ T (integralAdeles (𝓞 E) E).toSubring g)
    {c : E} (hc : c ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E)) :
    finiteAdeleAddChar E (algebraMap E _ c * ((↑g⁻¹ : 𝔸ᶠ[E]) * besselSimpleRootSum u)) =
      finiteAdeleAddChar E (algebraMap E _ c * ((↑g⁻¹ : 𝔸ᶠ[E]) * besselSimpleRootSum k)) := by
  have hdual := (algebraMap_mem_finiteAdelicIdeal_iff
    (Units.mk0 (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) c).mpr hc
  have hz := (forall_finiteAdeleAddChar_mul_eq_one_iff _).mpr hdual _
    (inv_mul_sub_besselSimpleRootSum_mem_of_conj_congruent hu hk hh hcong)
  rwa [mul_sub, mul_sub, AddChar.map_sub_eq_div, div_eq_one] at hz

/-- **The Bessel character on a rational term.** Let `δ⁻¹` lie in the inverse different and let
`M` be the level. For each `φ ∈ Φ`, conjugate the image of `γ` under `φ` by the level dilation
with parameter `φ(Mδ)/(2πi)`. The product over `Φ` of `ψ(σ)`, for `σ` the simple-root sums of
these matrices, is `ψ̄_f(-σ(k)/(Mδ))`. Here `u` is the finite adelic image of `γ`, and `k` agrees
with `h⁻¹ u h` modulo the principal congruence subgroup of level `M`. -/
theorem prod_besselAddChar_eq_conj_finiteAdeleAddChar_of_conj_congruent
    (Φ : CMType E) (M δ : Eˣ)
    (hδ : (↑δ⁻¹ : E) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) E} {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝔸ᶠ[E]}
    {γ : unitaryGroupOf (splitGram ϱ T)} (hγ : γ ∈ besselS ϱ T)
    {u k h : unitaryGroupOf (splitGram ϱ T')}
    (hmat : ((u : GL (BesselIndex ϱ κ) 𝔸ᶠ[E]) : Matrix (BesselIndex ϱ κ) _ 𝔸ᶠ[E]) =
      ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).map
        (algebraMap E 𝔸ᶠ[E]))
    (hk : k ∈ besselS ϱ T') (hh : h ∈ besselS ϱ T')
    (hcong : k⁻¹ * (h⁻¹ * u * h) ∈ besselCongruenceSubgroup ϱ T'
      (integralAdeles (𝓞 E) E).toSubring (unitEmbedding (𝓞 E) E M)) :
    ∏ φ ∈ (Φ : Set (E →+* ℂ)).toFinite.toFinset, besselAddChar (∑ a : Fin ϱ,
      ((((levelDilation ϱ (κ ⊕ Unit) (Units.map (φ : E →* ℂ) (M * δ) /
          Units.mk0 (2 * Real.pi * I) two_pi_I_ne_zero))⁻¹ : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).map φ *
        levelDilation ϱ (κ ⊕ Unit) (Units.map (φ : E →* ℂ) (M * δ) /
          Units.mk0 (2 * Real.pi * I) two_pi_I_ne_zero))
        (besselFrame a.castSucc) (besselFrame a.succ)) =
      conj (finiteAdeleAddChar E (algebraMap E _ (-(↑(M * δ)⁻¹ : E)) *
        besselSimpleRootSum k) : ℂ) := by
  have hfin := finiteAdeleAddChar_besselSimpleRootSum_eq_of_conj_congruent
    (mem_besselS_of_coe_eq_map hmat hγ) hk hh hcong
    (FractionalIdeal.mem_coeToSubmodule.mp
      (Submodule.neg_mem _ (FractionalIdeal.mem_coeToSubmodule.mpr hδ)))
  have hscale : algebraMap E 𝔸ᶠ[E] (-(↑(M * δ)⁻¹ : E)) =
      algebraMap E _ (-(↑δ⁻¹ : E)) * (↑(unitEmbedding (𝓞 E) E M)⁻¹ : 𝔸ᶠ[E]) := by
    rw [← map_inv, unitEmbedding_apply]
    simp [mul_comm]
  have hphase (φ : E →+* ℂ) : (↑(Units.map (φ : E →* ℂ) (M * δ) /
      Units.mk0 (2 * Real.pi * I) two_pi_I_ne_zero)⁻¹ : ℂ) * φ (besselSimpleRootSum γ) =
      2 * Real.pi * I * φ (↑(M * δ)⁻¹ * besselSimpleRootSum γ) := by
    simp only [Units.val_inv_eq_inv_val, Units.coe_map, Units.val_mk0, Units.val_mul, map_mul,
      map_inv₀, MonoidHom.coe_ofClass, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  simp only [sum_inv_levelDilation_mul_mul_apply_besselFrame, hphase, besselAddChar_apply]
  rw [Φ.prod_exp_sub_conj_eq_finiteAdeleAddChar, hscale, mul_assoc, ← hfin, ← mul_assoc,
    ← hscale, besselSimpleRootSum_eq_of_coe_eq_map hmat, ← map_mul, neg_mul, map_neg,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, conj_conj]

end TauCeti
