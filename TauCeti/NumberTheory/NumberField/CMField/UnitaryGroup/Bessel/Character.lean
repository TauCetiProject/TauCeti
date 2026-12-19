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

Let `γ` be a rational matrix, `u ∈ besselS` a finite adelic Bessel element with the same
simple-root sum, and let `k ∈ besselS` have the same reduction as `h⁻¹ u h` at level `M`, for a
conjugating element `h ∈ besselS`. At each embedding `φ` of a CM type,
rescale `γ` by the level dilation with parameter `φ(Mδ)/(2πi)` (`RingHom.levelScale`), where `δ⁻¹`
lies in the inverse different. The product of the phases `ψ(σ)` of the simple-root sums of these
rescaled matrices is `ψ_f(σ(k)/(Mδ))`, the conjugate of `ψ_f(-σ(k)/(Mδ))`
(`TauCeti.prod_besselAddChar_eq_finiteAdeleAddChar_of_conj_congruent`). Because of the inverse
different, the finite character takes the same value at `u` and at `k` (all three of `u`, `k`, `h`
in `besselS`)
(`TauCeti.finiteAdeleAddChar_besselSimpleRootSum_eq_of_conj_congruent`).

## References

* The main theorem follows `New.Filling.prod_wave_eq_star_unipotentChar`, through
  `New.Filling.prod_wave_simpleRootSum_ratToInf` and
  `New.Filling.unipotentChar_eq_of_mem_principalLevel`, in grh-lean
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

namespace RingHom

/-- The unit `φ(x)/(2πi)` of `ℂ`, the parameter of the archimedean level dilation at `φ`. -/
noncomputable def levelScale {E : Type*} [Semiring E] (φ : E →+* ℂ) (x : Eˣ) : ℂˣ :=
  Units.map (φ : E →* ℂ) x / Units.mk0 (2 * Real.pi * I) two_pi_I_ne_zero

@[simp]
theorem coe_levelScale {E : Type*} [Semiring E] (φ : E →+* ℂ) (x : Eˣ) :
    (levelScale φ x : ℂ) = φ x / (2 * Real.pi * I) := by
  simp [levelScale]

end RingHom

namespace TauCeti

open GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The finite Bessel character `ψ_f(c σ / g)`, with finite adelic shift `c` in the adelic ideal
of the inverse different and level `g`, takes the same value at two Bessel elements
`u, k ∈ besselS` such that `k` agrees with `h⁻¹ u h` modulo `g` for some `h ∈ besselS`. -/
theorem finiteAdeleAddChar_besselSimpleRootSum_eq_of_conj_congruent
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝔸ᶠ[E]} {g : 𝔸ᶠ[E]ˣ}
    {u k h : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselS ϱ T) (hk : k ∈ besselS ϱ T)
    (hh : h ∈ besselS ϱ T)
    (hcong : k⁻¹ * (h⁻¹ * u * h) ∈
      besselCongruenceSubgroup ϱ T (integralAdeles (𝓞 E) E).toSubring g)
    {c : 𝔸ᶠ[E]} (hc : c ∈ finiteAdelicIdeal (Units.mk0
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero))) :
    finiteAdeleAddChar E (c * ((↑g⁻¹ : 𝔸ᶠ[E]) * besselSimpleRootSum u)) =
      finiteAdeleAddChar E (c * ((↑g⁻¹ : 𝔸ᶠ[E]) * besselSimpleRootSum k)) := by
  have hz := (forall_finiteAdeleAddChar_mul_eq_one_iff _).mpr hc _
    (inv_mul_sub_besselSimpleRootSum_mem_of_conj_congruent hu hk hh hcong)
  rwa [mul_sub, mul_sub, AddChar.map_sub_eq_div, div_eq_one] at hz

/-- **The Bessel character on a rational term.** Let `δ⁻¹` lie in the inverse different and let
`M` be the level. For each `φ ∈ Φ`, conjugate the image of `γ` under `φ` by the level dilation
with parameter `φ(Mδ)/(2πi)`. The product over `Φ` of `ψ(σ)`, for `σ` the simple-root sums of
these matrices, is `ψ_f(σ(k)/(Mδ))`. Here `u ∈ besselS` has the simple-root sum of `γ`, and
`k ∈ besselS` agrees with `h⁻¹ u h`, for some `h ∈ besselS`, modulo the principal congruence
subgroup of level `M`. For `u` the
finite adelic image of `γ`, `hσ` follows from `TauCeti.besselSimpleRootSum_eq_of_coe_eq_map`; if
moreover `γ ∈ besselS ϱ T`, then `hu` follows from
`TauCeti.mem_partialUnitriangularSubgroup_of_coe_eq_map`. -/
theorem prod_besselAddChar_eq_finiteAdeleAddChar_of_conj_congruent
    (Φ : CMType E) (M δ : Eˣ)
    (hδ : (↑δ⁻¹ : E) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))
    {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) E} {T' : Matrix (κ ⊕ Unit) (κ ⊕ Unit) 𝔸ᶠ[E]}
    (γ : unitaryGroupOf (splitGram ϱ T)) {u k h : unitaryGroupOf (splitGram ϱ T')}
    (hu : u ∈ besselS ϱ T')
    (hσ : besselSimpleRootSum u = algebraMap E 𝔸ᶠ[E] (besselSimpleRootSum γ))
    (hk : k ∈ besselS ϱ T') (hh : h ∈ besselS ϱ T')
    (hcong : k⁻¹ * (h⁻¹ * u * h) ∈ besselCongruenceSubgroup ϱ T'
      (integralAdeles (𝓞 E) E).toSubring (unitEmbedding (𝓞 E) E M)) :
    ∏ φ ∈ (Φ : Set (E →+* ℂ)).toFinite.toFinset, besselAddChar (∑ a : Fin ϱ,
      ((((levelDilation ϱ (κ ⊕ Unit) (φ.levelScale (M * δ)))⁻¹ : GL (BesselIndex ϱ κ) ℂ) :
        Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) *
        ((γ : GL (BesselIndex ϱ κ) E) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) E).map φ *
        levelDilation ϱ (κ ⊕ Unit) (φ.levelScale (M * δ)))
        (besselFrame a.castSucc) (besselFrame a.succ)) =
      finiteAdeleAddChar E (algebraMap E _ (↑(M * δ)⁻¹ : E) * besselSimpleRootSum k) := by
  have hfin := finiteAdeleAddChar_besselSimpleRootSum_eq_of_conj_congruent hu hk hh hcong
    ((algebraMap_mem_finiteAdelicIdeal_iff (Units.mk0
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 E)⁰ E))
      (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)) _).mpr hδ)
  have hscale : algebraMap E 𝔸ᶠ[E] (↑(M * δ)⁻¹ : E) =
      algebraMap E _ (↑δ⁻¹ : E) * (↑(unitEmbedding (𝓞 E) E M)⁻¹ : 𝔸ᶠ[E]) := by
    rw [← map_inv, unitEmbedding_apply]
    simp [mul_comm]
  have hphase (φ : E →+* ℂ) : (↑(φ.levelScale (M * δ))⁻¹ : ℂ) * φ (besselSimpleRootSum γ) =
      2 * Real.pi * I * φ (↑(M * δ)⁻¹ * besselSimpleRootSum γ) := by
    simp only [Units.val_inv_eq_inv_val, RingHom.coe_levelScale, Units.val_mul, map_mul, map_inv₀,
      div_eq_mul_inv, mul_inv, inv_inv]
    ring
  simp only [sum_inv_levelDilation_mul_mul_apply_besselFrame, hphase, besselAddChar_apply]
  rw [Φ.prod_exp_sub_conj_eq_finiteAdeleAddChar, map_mul, ← hσ, hscale]
  simpa only [mul_assoc] using congrArg ((↑) : Circle → ℂ) hfin

end TauCeti
