/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Planar
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Holder

/-!
# Hölder's inequality combined with the Gagliardo–Nirenberg inequality

Let `E` be a real inner product space of dimension `d ≥ 2` with its Lebesgue measure, and let
`d ≤ p ≤ ∞` with `2 < p`. For a field `u ∈ L²` with a weak derivative `U ∈ L²` and a measurable
`v`, Hölder's inequality with the exponents `2p / (p - 2)`, `2` and `p` bounds `∫ ‖u‖ ‖U‖ ‖v‖` by
`‖u‖_{2p/(p-2)} ‖U‖₂ ‖v‖_p`, and the Gagliardo–Nirenberg inequality
`‖u‖_{2p/(p-2)} ≤ C ‖u‖₂ ^ (1 - d / p) ‖U‖₂ ^ (d / p)` gives

`∫ ‖u‖ ‖U‖ ‖v‖ ≤ C ‖v‖_p ‖u‖₂ ^ (1 - d / p) ‖U‖₂ ^ (1 + d / p)`.

The Gagliardo–Nirenberg inequality is taken from
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/Planar.lean` in dimension two and from
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/L2.lean` in dimension at least three. This is the
trilinear estimate behind the Prodi–Serrin condition for the Navier–Stokes equations, applied in
`TauCeti/Analysis/PDE/Incompressible/Convective/ProdiSerrin.lean`.

## Main declarations

* `TauCeti.exists_lintegral_enorm_mul_enorm_mul_enorm_le_of_hasWeakFDerivOn`: the bound
  `∫ ‖u‖ ‖U‖ ‖v‖ ≤ C ‖v‖_p ‖u‖₂ ^ (1 - d / p) ‖U‖₂ ^ (1 + d / p)`.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G]

/-- **Hölder and Gagliardo–Nirenberg** for fields with a weak derivative. Let `E` have
dimension `d ≥ 2`, and let `d ≤ p ≤ ∞` with `2 < p`. There is a constant `C` such that every
field `u ∈ L²` with values in a real inner product space and with a weak derivative `U ∈ L²`, and
every measurable `v`, satisfy

`∫ ‖u‖ ‖U‖ ‖v‖ ≤ C ‖v‖_p ‖u‖₂ ^ (1 - d / p) ‖U‖₂ ^ (1 + d / p)`,

where `d / p = 0` for `p = ∞`. -/
theorem exists_lintegral_enorm_mul_enorm_mul_enorm_le_of_hasWeakFDerivOn (hd : 2 ≤ finrank ℝ E)
    {p : ℝ≥0∞} (hdp : (finrank ℝ E : ℝ≥0∞) ≤ p) (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {u : E → F} {U : E → E →L[ℝ] F} {v : E → G}, HasWeakFDerivOn volume ⊤ u U →
      MemLp u 2 → MemLp U 2 → AEStronglyMeasurable v →
      ∫⁻ x, ‖u x‖ₑ * (‖U x‖ₑ * ‖v x‖ₑ) ≤ C * eLpNorm v p volume *
        eLpNorm u 2 volume ^ (1 - finrank ℝ E / p.toReal) *
        eLpNorm U 2 volume ^ (1 + finrank ℝ E / p.toReal) := by
  set d := finrank ℝ E
  set θ : ℝ := d / p.toReal
  -- The exponent `r = 2p / (p - 2)` of `u` in Hölder's inequality: `1 / r + 1 / p = 1 / 2`.
  set r : ℝ≥0∞ := (2⁻¹ - p⁻¹)⁻¹
  have hp2 : p⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 hp
  have : r.HolderTriple p 2 := ⟨by rw [inv_inv, tsub_add_cancel_of_le hp2.le]⟩
  have hr : r ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hp2).ne'
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ENNReal.natCast_div_toReal_mem_Icc hdp
  have hrinv : ((r.toNNReal : ℝ))⁻¹ = 2⁻¹ - θ / d := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ← ENNReal.toReal_inv, inv_inv,
      ENNReal.toReal_sub_of_le hp2.le (by simp), ENNReal.toReal_inv, div_div_cancel_left₀ hd0]
    norm_num
  -- The Gagliardo–Nirenberg inequality `‖u‖_r ≤ C ‖u‖₂ ^ (1 - θ) ‖U‖₂ ^ θ`.
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ {u : E → F} {U : E → E →L[ℝ] F}, HasWeakFDerivOn volume ⊤ u U →
      MemLp u 2 → MemLp U 2 →
      eLpNorm u r volume ≤ C * eLpNorm u 2 volume ^ (1 - θ) * eLpNorm U 2 volume ^ θ := by
    rcases hd.eq_or_lt with h2 | h3
    · have h2r : 2 / (r.toNNReal : ℝ) = 1 - θ := by
        rw [div_eq_mul_inv, hrinv, ← h2]
        ring
      have hr2 : (2 : ℝ≥0) ≤ r.toNNReal := by
        have h : (2 : ℝ≥0∞) ≤ r := ENNReal.inv_le_inv.1 (by rw [inv_inv]; exact tsub_le_self)
        simpa [ENNReal.toNNReal_ofNat] using ENNReal.toNNReal_mono hr h
      refine ⟨planarGagliardoNirenbergConst r.toNNReal, fun hu hu2 hU ↦ ?_⟩
      have h := hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_two h2.symm hr2 hu2
        hU
      rwa [ENNReal.coe_toNNReal hr, h2r, sub_sub_cancel] at h
    · refine ⟨sobolevConst d 2 ^ θ, fun hu hu2 hU ↦ ?_⟩
      have h := hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow h3 hθ hrinv hu2 hU
      rwa [ENNReal.coe_toNNReal hr, ← ENNReal.coe_rpow_of_nonneg _ hθ.1] at h
  refine ⟨C, fun {u U v} hu hu2 hU hv ↦ ?_⟩
  calc ∫⁻ x, ‖u x‖ₑ * (‖U x‖ₑ * ‖v x‖ₑ)
      ≤ eLpNorm u r volume * (eLpNorm U 2 volume * eLpNorm v p volume) :=
        lintegral_enorm_mul_enorm_mul_enorm_le (s := 2) hu2.aestronglyMeasurable
          hU.aestronglyMeasurable hv
    _ ≤ C * eLpNorm u 2 volume ^ (1 - θ) * eLpNorm U 2 volume ^ θ *
        (eLpNorm U 2 volume * eLpNorm v p volume) := by
        gcongr
        exact hC hu hu2 hU
    _ = _ := by
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hθ.1, ENNReal.rpow_one]
        ring

end TauCeti
