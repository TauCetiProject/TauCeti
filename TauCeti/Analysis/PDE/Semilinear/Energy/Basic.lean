/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Analysis.Sobolev.Homogeneous.H1.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The energy of the energy-critical equations on `\dot H^1`

On a Euclidean space `E` of dimension `n > 2`, with `pₙ = 2n / (n - 2)` the critical Sobolev
exponent, this file defines for `f` in the complex homogeneous space `\dot H^1(E)`:

* the **potential energy** `∫ |f| ^ pₙ` (`TauCeti.HomogeneousH1.potentialEnergy`), where `f` is
  read in `L^{pₙ}(E; ℂ)` through the Sobolev embedding; it is `‖f‖_{pₙ} ^ pₙ`
  (`TauCeti.HomogeneousH1.potentialEnergy_eq_norm_rpow`) and is homogeneous of degree `pₙ`
  (`TauCeti.HomogeneousH1.potentialEnergy_smul`);
* the **energy** `E_μ(f) = ½ ‖∇f‖₂² + (μ / pₙ) ∫ |f| ^ pₙ` (`TauCeti.HomogeneousH1.energy`),
  conserved by the energy-critical Schrödinger equation `i∂ₜu + Δu = μ |u| ^ (pₙ - 2) u`; the sign
  `μ = 1` is defocusing and `μ = -1` focusing.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Yamabe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace HomogeneousH1

/-! ### The potential energy -/

/-- The **potential energy** `∫ |f| ^ pₙ` of `f ∈ \dot H^1(E)`, `pₙ = 2n / (n - 2)` the critical
Sobolev exponent of `n = dim E > 2`, where `f` is read as a function in `L^{pₙ}(E; ℂ)` through the
Sobolev embedding `TauCeti.HomogeneousH1.sobolevEmbeddingL`. -/
def potentialEnergy (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) : ℝ :=
  ∫ x, ‖sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) f x‖ ^
    criticalExponent (finrank ℝ E)

/-- Unfolding lemma for `TauCeti.HomogeneousH1.potentialEnergy`. -/
theorem potentialEnergy_def (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    potentialEnergy hn f =
      ∫ x, ‖sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) f x‖ ^
        criticalExponent (finrank ℝ E) :=
  (rfl)

/-- The potential energy is the `pₙ`-th power of the `L^{pₙ}` norm of `f`. -/
theorem potentialEnergy_eq_norm_rpow (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    potentialEnergy hn f =
      ‖sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) f‖ ^
        criticalExponent (finrank ℝ E) := by
  have hp := criticalExponent_pos hn
  have h := Lp.integral_norm_rpow_eq_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    (sobolevEmbeddingL (inv_ofReal_criticalExponent_add_inv_eq_inv hn) f)
  rwa [ENNReal.toReal_ofReal hp.le] at h

/-- The potential energy is nonnegative. -/
theorem potentialEnergy_nonneg (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    0 ≤ potentialEnergy hn f :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- The potential energy of `0` is `0`. -/
@[simp]
theorem potentialEnergy_zero (hn : 2 < finrank ℝ E) :
    potentialEnergy hn (0 : HomogeneousH1 E) = 0 := by
  let := Fact.mk (one_le_of_inv_add_eq_inv (inv_ofReal_criticalExponent_add_inv_eq_inv hn))
  rw [potentialEnergy_eq_norm_rpow, map_zero, norm_zero,
    Real.zero_rpow (criticalExponent_pos hn).ne']

/-- The potential energy is homogeneous of degree `pₙ`: `∫ |c f| ^ pₙ = |c| ^ pₙ ∫ |f| ^ pₙ`. -/
theorem potentialEnergy_smul (hn : 2 < finrank ℝ E) (c : ℂ) (f : HomogeneousH1 E) :
    potentialEnergy hn (c • f) = ‖c‖ ^ criticalExponent (finrank ℝ E) * potentialEnergy hn f := by
  let := Fact.mk (one_le_of_inv_add_eq_inv (inv_ofReal_criticalExponent_add_inv_eq_inv hn))
  rw [potentialEnergy_eq_norm_rpow, potentialEnergy_eq_norm_rpow, map_smul, norm_smul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-! ### The energy -/

/-- The **energy** `E_μ(f) = ½ ‖∇f‖₂² + (μ / pₙ) ∫ |f| ^ pₙ` of `f ∈ \dot H^1(E)`, conserved by the
energy-critical Schrödinger equation `i∂ₜu + Δu = μ |u| ^ (pₙ - 2) u`, where
`pₙ = 2n / (n - 2)` and `n = dim E > 2`. The sign `μ = 1` is defocusing and `μ = -1` focusing. -/
def energy (hn : 2 < finrank ℝ E) (μ : ℝ) (f : HomogeneousH1 E) : ℝ :=
  ‖f‖ ^ 2 / 2 + μ / criticalExponent (finrank ℝ E) * potentialEnergy hn f

/-- Unfolding lemma for `TauCeti.HomogeneousH1.energy`. -/
theorem energy_def (hn : 2 < finrank ℝ E) (μ : ℝ) (f : HomogeneousH1 E) :
    energy hn μ f = ‖f‖ ^ 2 / 2 + μ / criticalExponent (finrank ℝ E) * potentialEnergy hn f :=
  (rfl)

/-- The energy of `0` is `0`. -/
@[simp]
theorem energy_zero (hn : 2 < finrank ℝ E) (μ : ℝ) : energy hn μ (0 : HomogeneousH1 E) = 0 := by
  simp [energy_def]

/-- The energy of a scalar multiple: the kinetic part scales by `|c|²` and the potential part by
`|c| ^ pₙ`. -/
theorem energy_smul (hn : 2 < finrank ℝ E) (μ : ℝ) (c : ℂ) (f : HomogeneousH1 E) :
    energy hn μ (c • f) = ‖c‖ ^ 2 * (‖f‖ ^ 2 / 2) +
      μ / criticalExponent (finrank ℝ E) *
        (‖c‖ ^ criticalExponent (finrank ℝ E) * potentialEnergy hn f) := by
  rw [energy_def, potentialEnergy_smul, norm_smul, mul_pow, mul_div_assoc]

/-- For a nonpositive sign `μ ≤ 0`, the energy is at most the half kinetic energy
`‖∇f‖₂² / 2`. -/
theorem energy_le_norm_sq_div_two (hn : 2 < finrank ℝ E) {μ : ℝ} (hμ : μ ≤ 0)
    (f : HomogeneousH1 E) : energy hn μ f ≤ ‖f‖ ^ 2 / 2 := by
  rw [energy_def]
  have := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg hμ (criticalExponent_pos hn).le) (potentialEnergy_nonneg hn f)
  linarith

/-- The potential energy in terms of the focusing energy:
`∫ |f| ^ pₙ = pₙ (‖∇f‖₂² / 2 - E_{-1}(f))`. -/
theorem potentialEnergy_eq_criticalExponent_mul (hn : 2 < finrank ℝ E) (f : HomogeneousH1 E) :
    potentialEnergy hn f = criticalExponent (finrank ℝ E) * (‖f‖ ^ 2 / 2 - energy hn (-1) f) := by
  have hp := (criticalExponent_pos hn).ne'
  rw [energy_def]
  field_simp
  ring

end HomogeneousH1

end TauCeti
