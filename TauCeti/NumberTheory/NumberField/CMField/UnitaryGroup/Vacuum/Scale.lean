/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Combination
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FiniteThetaBound

/-!
# Vacuum scales

Let `W` be Weil data for a CM type of a CM field `E`, `s : n → ℤˣ` a signature, `vac` the vacuum
of the space of data `𝒮(V)` and `θ : 𝒮(V) → ℂ` a continuous complex-linear functional, in the
construction a theta functional. The *values* of a datum `f` are its theta values
`θ(ϱ(finVec x) f)` at the finite points `finVec x` (archimedean part `0`, finite part `α x`). A
*vacuum scale* for `θ` with constants `C` and `q₁` is a nonzero `c : ℂ` such that every value
`c * θ(ϱ(finVec x) vac)` is an algebraic integer whose conjugates under the automorphisms of `ℂ`
all have absolute value at most `exp (C * q₁ ^ 2)`. `IsVacuumScale` accepts any continuous
complex-linear `θ`; only the nonvanishing theorem requires `θ` to be a theta functional
(`ReproducingModel.IsThetaFunctional`), and for `θ = 0` every nonzero `c` is a scale.

`IsVacuumScale` checks one level `q₁` at a time. The construction that uses it fixes a theta
functional of the standard line and needs, at every level `q₁`, a vacuum scale for one common
constant `C`, depending only on the fixed parameters; a vacuum scale at each level, each for its
own constant, does not by itself give such a common constant. A theta functional
is unique only up to a scalar, and the scalar changes which `c` are scales, so `θ` is part of the
data. In rank one the values of the integral vacuum `vac° = c • vac` are exactly the values
`c * θ(ϱ(finVec x) vac)`, so a vacuum scale makes them integral and bounded.

Requiring the bound for every automorphism of `ℂ` implies it over the reflex field; the two
conditions agree when that field has a single infinite place, as every automorphism of `ℂ` then has
the absolute values of one over it (`RingEquiv.exists_algEquiv_complex_norm_eq`). The values are
required to be algebraic integers (`IsIntegral ℤ`); for an algebraic number `z` this is
integrality of `z` under every embedding of `ℚ(z)` into an algebraic closure of `ℚ_p`, for every
prime `p`.

## Main definitions

* `TauCeti.WeilData.IsVacuumScale W θ C q₁ c`: `c` is a vacuum scale for `θ` with constants `C`
  and `q₁`.

## Main results

* `TauCeti.WeilData.IsVacuumScale.mono`: the bound can be raised.
* `TauCeti.WeilData.apply_dataHeisenbergRep_integralVacuum`: every translate `θ(ϱ(y) vac°)` of the
  integral vacuum is `c ^ #n` times that of the vacuum; in rank one
  (`TauCeti.WeilData.apply_dataHeisenbergRep_integralVacuum_of_card_eq_one`) they are the scaled
  values.
* `TauCeti.WeilData.exists_apply_dataHeisenbergRep_finVec_integralVacuum_ne_zero`: for a theta
  functional and `c ≠ 0`, some value of the integral vacuum is nonzero, in every rank.
* `TauCeti.WeilData.isVacuumScale_iff_of_card_eq_one`: in rank one, a vacuum scale is a nonzero `c`
  for which the values of the integral vacuum are integral, with bounded conjugates.
* `TauCeti.WeilData.IsVacuumScale.isIntegral_integralVacuum`,
  `TauCeti.WeilData.IsVacuumScale.norm_integralVacuum_le`: in rank one the values of the integral
  vacuum of a vacuum scale are integral, with conjugates at most `exp (C * q₁ ^ 2)`.

## Provenance

Adapted from `New.Parameters.IsVacuumScale` and `New.Parameters.intVacuum` in
`grh/src/New/Derivatives/Vacuum/IntegralVacuum.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). There the theta functional of the standard line is
fixed, integrality is stated through `p`-adic embeddings and conjugates are taken over the reflex
field; here the theta functional and the signature are parameters, integrality is `IsIntegral ℤ`
and conjugates are taken under all automorphisms of `ℂ`. The existence of a vacuum scale with `C`
independent of the level is not proved here.
-/

public section

noncomputable section

open NumberField MeasureTheory
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- **Vacuum scales.** `c` is a vacuum scale for the functional `θ` with constants `C` and `q₁`
if `c ≠ 0` and every value `c * θ(ϱ(finVec x) vac)` of the scaled vacuum at a finite point is an
algebraic integer whose conjugates under all automorphisms of `ℂ` have absolute value at most
`exp (C * q₁ ^ 2)`. -/
structure IsVacuumScale (θ : W.spaceOfData s →L[ℂ] ℂ) (C q₁ : ℝ) (c : ℂ) : Prop where
  ne_zero : c ≠ 0
  isIntegral (x : n → 𝔸ᶠ[E]) :
    IsIntegral ℤ (c * θ (W.dataHeisenbergRep s (W.finVec x) (W.dataVacuum s)))
  norm_le (σ : ℂ ≃+* ℂ) (x : n → 𝔸ᶠ[E]) :
    ‖σ (c * θ (W.dataHeisenbergRep s (W.finVec x) (W.dataVacuum s)))‖ ≤ Real.exp (C * q₁ ^ 2)

variable {W} {θ : W.spaceOfData s →L[ℂ] ℂ} {C q₁ : ℝ} {c : ℂ}

/-- A vacuum scale with constant `C` is one with any larger constant `C'`. -/
theorem IsVacuumScale.mono (hc : W.IsVacuumScale θ C q₁ c) {C' : ℝ} (hC : C ≤ C') :
    W.IsVacuumScale θ C' q₁ c where
  ne_zero := hc.ne_zero
  isIntegral := hc.isIntegral
  norm_le σ x := (hc.norm_le σ x).trans <| Real.exp_le_exp.2 <|
    mul_le_mul_of_nonneg_right hC (sq_nonneg q₁)

variable (W) in
/-- **The translates of the integral vacuum**: for every adelic vector `y`, the value
`θ(ϱ(y) vac°)` of the integral vacuum `vac° = c ^ #n • vac` is `c ^ #n * θ(ϱ(y) vac)`. -/
@[simp]
theorem apply_dataHeisenbergRep_integralVacuum (θ : W.spaceOfData s →L[ℂ] ℂ) (c : ℂ)
    (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    θ (W.dataHeisenbergRep s y (W.integralVacuum c s)) =
      c ^ Fintype.card n * θ (W.dataHeisenbergRep s y (W.dataVacuum s)) := by
  simp only [integralVacuum_def, map_smul, smul_eq_mul]

variable (W) in
/-- **The translates of the integral vacuum in rank one**: for a signature of rank one and every
adelic vector `y`, the value `θ(ϱ(y) vac°)` of the integral vacuum `vac° = c • vac` is
`c * θ(ϱ(y) vac)`. -/
theorem apply_dataHeisenbergRep_integralVacuum_of_card_eq_one (hn : Fintype.card n = 1)
    (θ : W.spaceOfData s →L[ℂ] ℂ) (c : ℂ) (y : (n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) :
    θ (W.dataHeisenbergRep s y (W.integralVacuum c s)) =
      c * θ (W.dataHeisenbergRep s y (W.dataVacuum s)) := by
  simp only [apply_dataHeisenbergRep_integralVacuum, hn, pow_one]

/-- **The integral vacuum has a nonzero value**: for `c ≠ 0` and a theta functional `θ` of `Λ_V`,
some value `θ(ϱ(finVec x) vac°)` of the integral vacuum `vac° = c ^ #n • vac` is nonzero. -/
theorem exists_apply_dataHeisenbergRep_finVec_integralVacuum_ne_zero (hc : c ≠ 0)
    {V : FramedHermitianSpace E s}
    {ν : Measure (((n → InfiniteAdeleRing E) × (n → 𝔸ᶠ[E])) ⧸ V.rationalVectors.range)}
    (hθ : ReproducingModel.IsThetaFunctional V.rationalVectors ν θ) :
    ∃ x, θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s)) ≠ 0 := by
  obtain ⟨x, hx⟩ := W.exists_apply_dataHeisenbergRep_finVec_dataVacuum_ne_zero hθ
  exact ⟨x, by rw [apply_dataHeisenbergRep_integralVacuum]; exact mul_ne_zero (pow_ne_zero _ hc) hx⟩

/-- In rank one, the values of the integral vacuum of a vacuum scale are algebraic integers. -/
theorem IsVacuumScale.isIntegral_integralVacuum (hn : Fintype.card n = 1)
    (hc : W.IsVacuumScale θ C q₁ c) (x : n → 𝔸ᶠ[E]) :
    IsIntegral ℤ (θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s))) := by
  rw [apply_dataHeisenbergRep_integralVacuum_of_card_eq_one W hn]
  exact hc.isIntegral x

/-- In rank one, the conjugates of the values of the integral vacuum of a vacuum scale have
absolute value at most `exp (C * q₁ ^ 2)`. -/
theorem IsVacuumScale.norm_integralVacuum_le (hn : Fintype.card n = 1)
    (hc : W.IsVacuumScale θ C q₁ c) (σ : ℂ ≃+* ℂ) (x : n → 𝔸ᶠ[E]) :
    ‖σ (θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s)))‖ ≤
      Real.exp (C * q₁ ^ 2) := by
  rw [apply_dataHeisenbergRep_integralVacuum_of_card_eq_one W hn]
  exact hc.norm_le σ x

/-- **Vacuum scales in rank one**: for a signature of rank one, `c` is a vacuum scale for `θ` if
and only if `c ≠ 0` and the values `θ(ϱ(finVec x) vac°)` of the integral vacuum are algebraic
integers whose conjugates have absolute value at most `exp (C * q₁ ^ 2)`. -/
theorem isVacuumScale_iff_of_card_eq_one (hn : Fintype.card n = 1) :
    W.IsVacuumScale θ C q₁ c ↔ c ≠ 0 ∧
      (∀ x, IsIntegral ℤ (θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s)))) ∧
      ∀ (σ : ℂ ≃+* ℂ) x,
        ‖σ (θ (W.dataHeisenbergRep s (W.finVec x) (W.integralVacuum c s)))‖ ≤
          Real.exp (C * q₁ ^ 2) := by
  simp only [apply_dataHeisenbergRep_integralVacuum_of_card_eq_one W hn]
  exact ⟨fun hc ↦ ⟨hc.ne_zero, hc.isIntegral, hc.norm_le⟩, fun ⟨h₀, h₁, h₂⟩ ↦ ⟨h₀, h₁, h₂⟩⟩

end TauCeti.WeilData
