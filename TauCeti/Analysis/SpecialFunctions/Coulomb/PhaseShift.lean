/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Contour.Argument.Lift
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.EulerSequencePhase
import TauCeti.Analysis.SpecialFunctions.Gamma.ModulusProduct
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Basic.Complex.Basic
import TauCeti.Data.Nat.Factorial.NatCast

/-!
# The Coulomb phase shift and the Coulomb normalising constant

The Coulomb phase shift is the continuous phase `σ_ℓ(η)` of `Γ(ℓ + 1 + iη)` that vanishes at
`η = 0`. Here it is defined by the argument of Weierstrass's product for `Γ` (DLMF 33.2.10),

`σ_ℓ(η) = −γη + ∑_{n≥1} (η/n − arctan(η/n)) + ∑_{k=1}^{ℓ} arctan(η/k)`,

and the Coulomb normalising constant by `C_ℓ(η) = 2^ℓ e^{−πη/2} |Γ(ℓ + 1 + iη)| / (2ℓ + 1)!`
(DLMF 33.2.5), for `ℓ ∈ ℕ` and real `η`.

## Main results

* `TauCeti.coulombPhase_spec`: `σ_ℓ` is continuous, `σ_ℓ(0) = 0`, and
  `Γ(ℓ + 1 + iη) = |Γ(ℓ + 1 + iη)| e^{iσ_ℓ(η)}`.
* `TauCeti.Gamma_natCast_add_one_sub_mul_I_eq_norm_mul_exp_neg_coulombPhase_mul_I`:
  `Γ(ℓ + 1 − iη) = |Γ(ℓ + 1 + iη)| e^{−iσ_ℓ(η)}`.
* `TauCeti.coulombPhase_succ`, `TauCeti.coulombPhase_neg`: `σ_{ℓ+1}(η) = σ_ℓ(η) + arctan(η/(ℓ + 1))`
  and `σ_ℓ(−η) = −σ_ℓ(η)`.
* `TauCeti.coulombPhase_unique`: the normalized continuous Gamma phase is unique.
* `TauCeti.isEquivalent_coulombPhase_zero_nhds_zero`: `σ_0(η) ∼ −γη` as `η → 0` (DLMF 33.5.7),
  with the quantitative bound `TauCeti.abs_coulombPhase_zero_add_le`, `|σ_0(η) + γη| ≤ |η|³ ∑ n⁻³`.
* `TauCeti.coulombC_sq`: `C_ℓ(η)² = 4^ℓ · 2πη/(e^{2πη} − 1) · ∏_{k=1}^{ℓ} (η² + k²) / ((2ℓ + 1)!)²`
  for `η ≠ 0` (DLMF 33.2.6).
* `TauCeti.coulombC_succ`: `C_{ℓ+1}(η) = ((ℓ + 1)² + η²)^{1/2} / ((ℓ + 1)(2ℓ + 3)) · C_ℓ(η)`
  (DLMF 33.4.1 with 33.13.2).
* `TauCeti.coulombC_pos`, `TauCeti.coulombC_zero_right`: `C_ℓ(η) > 0` and
  `C_ℓ(0) = 1/(2ℓ + 1)!!` (DLMF 33.5.6).
* `TauCeti.isEquivalent_coulombC_atTop`, `TauCeti.isEquivalent_coulombC_succ_div_atTop`:
  the large-order asymptotics of the normalising constant and its successive ratio.

The phase is identified through Euler's limit `Complex.GammaSeq_tendsto_Gamma`: the phase of
`GammaSeq (1 + iη) n` is `η log n − ∑_{j ≤ n} arctan(η/(j + 1))`, which tends to `σ_0(η)`;
the functional equation then adds `arctan(η/(k + 1))` at each step in `ℓ`.

Adapted from `DLMF/Coulomb/RhoEtaEquation.lean` (`phaseShift_spec`) and
`DLMF/Coulomb/Basic/Properties.lean` (`coulombC_pos`, `coulombC_sq_eq_prod`,
`norm_Gamma_nat_add_one_add_I_mul_sq`) in lean-DLMF (<https://github.com/bjbraams/lean-DLMF>).

## References

The large-order estimate follows B. Braams, `lean-DLMF`,
`DLMF/Coulomb/RhoEtaLimits/SmallParameterAndLargeOrder.lean` (`coulombC_isEquivalent_large_ell`).


* *NIST Digital Library of Mathematical Functions*, §§33.2, 33.4, 33.5,
  <https://dlmf.nist.gov/33.2>.
* N. M. Temme, *Special Functions*, Wiley, 1996, p. 178.
-/

public section

noncomputable section

open Asymptotics Complex Filter Topology
open scoped Real Nat ComplexConjugate

namespace TauCeti

/-! ### The Coulomb phase shift -/

/-- The Coulomb phase shift `σ_ℓ(η)` (DLMF 33.2.10), by the argument of Weierstrass's product:
`σ_ℓ(η) = −γη + ∑_{n≥1} (η/n − arctan(η/n)) + ∑_{k=1}^{ℓ} arctan(η/k)`. It is the continuous
phase of `Γ(ℓ + 1 + iη)` that vanishes at `η = 0` (`TauCeti.coulombPhase_spec`). -/
def coulombPhase (ℓ : ℕ) (η : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant * η +
      ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))) +
    ∑ k ∈ Finset.range ℓ, Real.arctan (η / ((k : ℝ) + 1))

/-- The defining formula of the Coulomb phase shift. -/
theorem coulombPhase_def (ℓ : ℕ) (η : ℝ) :
    coulombPhase ℓ η = -Real.eulerMascheroniConstant * η +
      ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))) +
    ∑ k ∈ Finset.range ℓ, Real.arctan (η / ((k : ℝ) + 1)) :=
  (rfl)

/-- The Coulomb phase shift is continuous in `η`. -/
@[fun_prop]
theorem continuous_coulombPhase (ℓ : ℕ) : Continuous (coulombPhase ℓ) := by
  have hT : Continuous fun η : ℝ =>
      ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hc : ContinuousOn (fun η : ℝ =>
        ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))))
        (Set.Icc (-(|x| + 1)) (|x| + 1)) := by
      refine continuousOn_tsum (fun n => by fun_prop)
        (Real.summable_div_natCast_add_one_pow_three ((|x| + 1) ^ 3)) fun n η hη => ?_
      refine (Real.norm_div_add_one_sub_arctan_le η n).trans ?_
      have : |η| ≤ |x| + 1 := abs_le.2 ⟨hη.1, hη.2⟩
      gcongr
    exact hc.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x]))
  exact ((continuous_const.mul continuous_id).add hT).add
    (by fun_prop : Continuous fun η : ℝ => ∑ k ∈ Finset.range ℓ, Real.arctan (η / ((k : ℝ) + 1)))

/-- The Coulomb phase shift vanishes at `η = 0`. -/
@[simp]
theorem coulombPhase_zero_right (ℓ : ℕ) : coulombPhase ℓ 0 = 0 := by
  simp [coulombPhase_def]

/-- The step in `ℓ`: `σ_{ℓ+1}(η) = σ_ℓ(η) + arctan(η/(ℓ + 1))`. -/
theorem coulombPhase_succ (ℓ : ℕ) (η : ℝ) :
    coulombPhase (ℓ + 1) η = coulombPhase ℓ η + Real.arctan (η / ((ℓ : ℝ) + 1)) := by
  simp only [coulombPhase_def, Finset.sum_range_succ]
  ring

/-- The Coulomb phase shift is odd in `η`: `σ_ℓ(−η) = −σ_ℓ(η)`. -/
@[simp]
theorem coulombPhase_neg (ℓ : ℕ) (η : ℝ) : coulombPhase ℓ (-η) = -coulombPhase ℓ η := by
  have h (n : ℕ) : -η / ((n : ℝ) + 1) - Real.arctan (-η / ((n : ℝ) + 1)) =
      -(η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))) := by
    rw [neg_div, Real.arctan_neg]
    ring
  simp_rw [coulombPhase_def, h, tsum_neg, neg_div, Real.arctan_neg, Finset.sum_neg_distrib]
  ring

/-- The phases of `GammaSeq (1 + iη) n` tend to `σ_0(η)`:
`η log n − ∑_{j ≤ n} arctan(η/(j + 1)) → −γη + ∑_{n≥1} (η/n − arctan(η/n))`. -/
theorem tendsto_mul_log_sub_sum_arctan (η : ℝ) :
    Tendsto (fun n : ℕ => η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1))) atTop
      (𝓝 (coulombPhase 0 η)) := by
  have hH : Tendsto (fun n : ℕ => (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1)) atTop
      (𝓝 Real.eulerMascheroniConstant) :=
    (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).congr fun n => by simp
  have hS := (Real.summable_div_add_one_sub_arctan η).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have h := ((hH.add Real.tendsto_log_nat_add_one_sub_log).const_mul (-η)).add hS
  rw [coulombPhase_def, Finset.sum_range_zero, add_zero]
  convert h using 1
  · funext n
    simp only [Function.comp_apply, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      Finset.sum_sub_distrib]
    have hs : ∑ x ∈ Finset.range (n + 1), η / ((x : ℝ) + 1) =
        η * ∑ x ∈ Finset.range (n + 1), (((x + 1 : ℕ) : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      push_cast
      simp [div_eq_mul_inv]
    rw [hs]
    ring
  · ring_nf

/-- **DLMF 33.2.10 at `ℓ = 0`**: `Γ(1 + iη) = |Γ(1 + iη)| e^{iσ_0(η)}`. -/
theorem Gamma_one_add_mul_I_eq_norm_mul_exp_coulombPhase_mul_I (η : ℝ) :
    Gamma (1 + η * I) = ‖Gamma (1 + η * I)‖ * exp ((coulombPhase 0 η : ℂ) * I) := by
  have hlim := GammaSeq_tendsto_Gamma (1 + η * I)
  have h2 : Tendsto (fun n : ℕ => (‖GammaSeq (1 + η * I) n‖ : ℂ) * exp ((η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1)) : ℝ) * I)) atTop
      (𝓝 ((‖Gamma (1 + η * I)‖ : ℂ) * exp ((coulombPhase 0 η : ℂ) * I))) :=
    ((continuous_ofReal.tendsto _).comp hlim.norm).mul
      (((continuous_exp.comp (continuous_ofReal.mul continuous_const)).tendsto _).comp
        (tendsto_mul_log_sub_sum_arctan η))
  exact tendsto_nhds_unique hlim
    (h2.congr fun n => (Real.GammaSeq_one_add_mul_I_eq_norm_mul_exp η n).symm)

/-- **DLMF 33.2.10**: `Γ(ℓ + 1 + iη) = |Γ(ℓ + 1 + iη)| e^{iσ_ℓ(η)}`. -/
theorem Gamma_natCast_add_one_add_mul_I_eq_norm_mul_exp_coulombPhase_mul_I (ℓ : ℕ) (η : ℝ) :
    Gamma ((ℓ : ℂ) + 1 + η * I) =
      ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ * exp ((coulombPhase ℓ η : ℂ) * I) := by
  induction ℓ with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    exact Gamma_one_add_mul_I_eq_norm_mul_exp_coulombPhase_mul_I η
  | succ n ih =>
    rw [Nat.Gamma_natCast_succ_add_one_add_mul_I, norm_mul, coulombPhase_succ]
    push_cast
    rw [add_mul (coulombPhase n η : ℂ), exp_add]
    generalize Gamma ((n : ℂ) + 1 + η * I) = g at ih ⊢
    conv_lhs => rw [← norm_mul_exp_arctan_natCast_add_one_add_mul_I n η, ih]
    ring

/-- The conjugate polar form of DLMF 33.2.10:
`Γ(ℓ + 1 − iη) = |Γ(ℓ + 1 + iη)| e^{−iσ_ℓ(η)}`. -/
theorem Gamma_natCast_add_one_sub_mul_I_eq_norm_mul_exp_neg_coulombPhase_mul_I (ℓ : ℕ) (η : ℝ) :
    Gamma ((ℓ : ℂ) + 1 - η * I) =
      ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ * exp (-((coulombPhase ℓ η : ℂ) * I)) := by
  have hc : (ℓ : ℂ) + 1 - η * I = conj ((ℓ : ℂ) + 1 + η * I) := by
    simp [conj_ofReal, sub_eq_add_neg]
  rw [hc, Gamma_conj, Gamma_natCast_add_one_add_mul_I_eq_norm_mul_exp_coulombPhase_mul_I, map_mul,
    ← exp_conj]
  simp [conj_ofReal]

/-- **The Coulomb phase shift** (DLMF 33.2.10): `σ_ℓ` is continuous, vanishes at `η = 0`, and is
a phase of `Γ(ℓ + 1 + iη)`: `Γ(ℓ + 1 + iη) = |Γ(ℓ + 1 + iη)| e^{iσ_ℓ(η)}`. -/
theorem coulombPhase_spec (ℓ : ℕ) :
    Continuous (coulombPhase ℓ) ∧ coulombPhase ℓ 0 = 0 ∧
      ∀ η : ℝ, Gamma ((ℓ : ℂ) + 1 + (η : ℂ) * I) =
        ‖Gamma ((ℓ : ℂ) + 1 + (η : ℂ) * I)‖ * cexp ((coulombPhase ℓ η : ℂ) * I) :=
  ⟨continuous_coulombPhase ℓ, coulombPhase_zero_right ℓ,
    Gamma_natCast_add_one_add_mul_I_eq_norm_mul_exp_coulombPhase_mul_I ℓ⟩

/-- A continuous phase of `Γ(ℓ + 1 + iη)` that vanishes at zero is the Coulomb phase shift. -/
theorem coulombPhase_unique (ℓ : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ) (hzero : σ 0 = 0)
    (hphase : ∀ η : ℝ, Gamma ((ℓ : ℂ) + 1 + η * I) =
      ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ * exp ((σ η : ℂ) * I)) :
    σ = coulombPhase ℓ := by
  funext η
  -- Two continuous phases of the nonvanishing `Γ(ℓ + 1 + iη)` differ by a constant.
  have h := Contour.sub_eq_sub_of_eq_norm_mul_exp (f := fun p : ℝ => Gamma ((ℓ : ℂ) + 1 + p * I))
    isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ η)
    (fun p _ => Gamma_ne_zero_of_re_pos (re_natCast_add_one_add_mul_I_pos ℓ p))
    hσ.continuousOn (continuous_coulombPhase ℓ).continuousOn
    (fun p _ => by rw [mul_comm I]; exact hphase p)
    (fun p _ => by
      rw [mul_comm I]
      exact Gamma_natCast_add_one_add_mul_I_eq_norm_mul_exp_coulombPhase_mul_I ℓ p)
  rwa [hzero, coulombPhase_zero_right, sub_zero, sub_zero] at h

/-! ### The phase shift near zero coupling -/

/-- Near zero coupling the phase shift of order zero is linear up to a cubic error:
`|σ_0(η) + γη| ≤ |η|³ ∑_{n≥1} n⁻³` for every real `η`. -/
theorem abs_coulombPhase_zero_add_le (η : ℝ) :
    |coulombPhase 0 η + Real.eulerMascheroniConstant * η| ≤
      |η| ^ 3 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 := by
  have hσ : coulombPhase 0 η + Real.eulerMascheroniConstant * η =
      ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))) := by
    rw [coulombPhase_def, Finset.sum_range_zero]
    ring
  simp only [hσ, ← tsum_mul_left, mul_one_div, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (Real.summable_div_natCast_add_one_pow_three _).hasSum
    (Real.norm_div_add_one_sub_arctan_le η)

/-- **The phase shift for small coupling** (DLMF 33.5.7): `σ_0(η) ∼ −γη` as `η → 0`, with `γ`
Euler's constant. -/
theorem isEquivalent_coulombPhase_zero_nhds_zero :
    coulombPhase 0 ~[𝓝 0] fun η => -Real.eulerMascheroniConstant * η := by
  have hγ : -Real.eulerMascheroniConstant ≠ 0 :=
    neg_ne_zero.2 (Real.one_half_lt_eulerMascheroniConstant.trans' (by norm_num)).ne'
  have hO : (coulombPhase 0 - fun η => -Real.eulerMascheroniConstant * η) =O[𝓝 0]
      fun η : ℝ => η ^ 3 :=
    IsBigO.of_bound _ (Eventually.of_forall fun η => by
      rw [Pi.sub_apply, neg_mul, sub_neg_eq_add, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      exact (abs_coulombPhase_zero_add_le η).trans_eq (mul_comm _ _))
  exact (hO.trans_isLittleO ((isLittleO_pow_id (by norm_num)).trans_isBigO
    ((isBigO_refl _ _).const_mul_right hγ))).isEquivalent

/-! ### The Coulomb normalising constant -/

/-- The Coulomb normalising constant `C_ℓ(η) = 2^ℓ e^{−πη/2} |Γ(ℓ + 1 + iη)| / (2ℓ + 1)!`
(DLMF 33.2.5). -/
def coulombC (ℓ : ℕ) (η : ℝ) : ℝ :=
  2 ^ ℓ * Real.exp (-(π * η) / 2) * ‖Gamma ((ℓ : ℂ) + 1 + (η : ℂ) * I)‖ / ((2 * ℓ + 1)! : ℝ)

/-- The defining formula of the Coulomb normalising constant. -/
theorem coulombC_def (ℓ : ℕ) (η : ℝ) :
    coulombC ℓ η =
      2 ^ ℓ * Real.exp (-(π * η) / 2) * ‖Gamma ((ℓ : ℂ) + 1 + (η : ℂ) * I)‖ /
        ((2 * ℓ + 1)! : ℝ) :=
  (rfl)

/-- The Coulomb normalising constant is positive. -/
theorem coulombC_pos (ℓ : ℕ) (η : ℝ) : 0 < coulombC ℓ η := by
  have := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (re_natCast_add_one_add_mul_I_pos ℓ η))
  rw [coulombC_def]
  positivity

/-- The Coulomb normalising constant never vanishes. -/
@[simp]
theorem coulombC_ne_zero (ℓ : ℕ) (η : ℝ) : coulombC ℓ η ≠ 0 :=
  (coulombC_pos ℓ η).ne'

/-- **The closed form of `C_ℓ(η)²`** (DLMF 33.2.6): for `η ≠ 0`,
`C_ℓ(η)² = 4^ℓ · 2πη/(e^{2πη} − 1) · ∏_{k=1}^{ℓ} (η² + k²) / ((2ℓ + 1)!)²`. -/
theorem coulombC_sq (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) :
    coulombC ℓ η ^ 2 =
      4 ^ ℓ * (2 * π * η / (Real.exp (2 * π * η) - 1)) *
          (∏ k ∈ Finset.Icc 1 ℓ, (η ^ 2 + (k : ℝ) ^ 2)) / ((2 * ℓ + 1)! : ℝ) ^ 2 := by
  have hkey : Real.exp (-(π * η) / 2) ^ 2 * (π * η / Real.sinh (π * η)) =
      2 * π * η / (Real.exp (2 * π * η) - 1) := by
    -- Write both exponentials through `exp (π η)`.
    have hsq : Real.exp (-(π * η) / 2) ^ 2 = (Real.exp (π * η))⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]
      congr 1
      ring
    have hdouble : Real.exp (2 * π * η) = Real.exp (π * η) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    rw [hsq, hdouble, Real.sinh_eq, Real.exp_neg]
    field_simp
  have h4 : ((2 : ℝ) ^ ℓ) ^ 2 = 4 ^ ℓ := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [coulombC_def]
  simp only [div_pow, mul_pow]
  rw [Nat.norm_Gamma_natCast_add_one_add_mul_I_sq, norm_Gamma_one_add_mul_I_sq hη, h4, ← hkey]
  ring

/-- **The ratio of successive normalising constants** (DLMF 33.4.1 with 33.13.2):
`C_{ℓ+1}(η) = ((ℓ + 1)² + η²)^{1/2} / ((ℓ + 1)(2ℓ + 3)) · C_ℓ(η)`. -/
theorem coulombC_succ (ℓ : ℕ) (η : ℝ) :
    coulombC (ℓ + 1) η =
      Real.sqrt (((ℓ : ℝ) + 1) ^ 2 + η ^ 2) / (((ℓ : ℝ) + 1) * (2 * ℓ + 3)) * coulombC ℓ η := by
  have hn : ‖(ℓ : ℂ) + 1 + η * I‖ = Real.sqrt (((ℓ : ℝ) + 1) ^ 2 + η ^ 2) := by
    simpa using Complex.norm_add_mul_I ((ℓ : ℝ) + 1) η
  rw [coulombC_def, coulombC_def, Nat.cast_factorial_two_mul_succ_add_one,
    Nat.Gamma_natCast_succ_add_one_add_mul_I, norm_mul, hn]
  field_simp
  ring

/-- The factor in the consecutive-order cross-product in terms of normalising constants. -/
theorem coulombC_div_mul_succ (ℓ : ℕ) (η : ℝ) :
    coulombC ℓ η / ((2 * ℓ + 3) * coulombC (ℓ + 1) η) =
      (ℓ + 1) / Real.sqrt (((ℓ : ℝ) + 1) ^ 2 + η ^ 2) := by
  rw [coulombC_succ]
  have := coulombC_pos ℓ η
  field_simp

/-- The value at `η = 0` (DLMF 33.5.6): `C_ℓ(0) = 2^ℓ ℓ!/(2ℓ + 1)! = 1/(2ℓ + 1)!!`. -/
@[simp]
theorem coulombC_zero_right (ℓ : ℕ) : coulombC ℓ 0 = ((2 * ℓ + 1)‼ : ℝ)⁻¹ := by
  have hfac : ((2 * ℓ + 1)! : ℝ) = (2 * ℓ + 1)‼ * (2 ^ ℓ * ℓ !) := by
    rw [Nat.factorial_eq_mul_doubleFactorial, Nat.doubleFactorial_two_mul]
    push_cast
    ring
  have hd : ((2 * ℓ + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hk : (ℓ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ℓ.factorial_ne_zero
  rw [coulombC_def, hfac]
  simp only [ofReal_zero, zero_mul, add_zero, mul_zero, neg_zero, zero_div, Real.exp_zero,
    mul_one, Gamma_nat_eq_factorial, norm_natCast]
  field_simp

/-! ### The normalising constant -/

/-- **The normalising constant for large order** (DLMF 33.5.9): for every real `η`,
`C_ℓ(η) ∼ e^{-πη/2}/(2ℓ + 1)!!` as `ℓ → ∞`. -/
theorem isEquivalent_coulombC_atTop (η : ℝ) :
    (fun ℓ : ℕ ↦ coulombC ℓ η) ~[atTop] fun ℓ ↦ Real.exp (-(π * η) / 2) / ((2 * ℓ + 1)‼ : ℝ) := by
  -- `|Γ(ℓ + 1 + iη)|/ℓ! → 1` by Euler's limit formula.
  have hΓ : Tendsto (fun ℓ : ℕ ↦ ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ / ℓ !) atTop (𝓝 1) := by
    have h := (tendsto_inv_Gamma_add_natCast_mul_factorial_mul_cpow (1 + η * I)).norm.inv₀
      (by simp)
    rw [norm_one, inv_one] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun ℓ hℓ ↦ ?_)
    rw [norm_mul, norm_mul, norm_inv, norm_natCast, norm_natCast_cpow_of_pos hℓ,
      show (1 : ℂ) + η * I + ℓ = ℓ + 1 + η * I by ring]
    simp [div_eq_inv_mul]
  refine isEquivalent_of_tendsto_one (hΓ.congr fun ℓ ↦ ?_)
  -- Compare with the value at `η = 0`.
  have h0 := coulombC_def ℓ 0
  rw [coulombC_zero_right] at h0
  simp only [ofReal_zero, zero_mul, add_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
    Gamma_nat_eq_factorial, Complex.norm_natCast] at h0
  have hf : (ℓ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ℓ.factorial_ne_zero
  rw [Pi.div_apply, div_eq_mul_inv (Real.exp _), h0, coulombC_def]
  field_simp

/-- The ratio of consecutive normalising constants for large order: for every real `η`,
`C_{ℓ+1}(η)/C_ℓ(η) ∼ 1/(2ℓ)` as `ℓ → ∞`. -/
theorem isEquivalent_coulombC_succ_div_atTop (η : ℝ) :
    (fun ℓ : ℕ ↦ coulombC (ℓ + 1) η / coulombC ℓ η) ~[atTop] fun ℓ ↦ 1 / (2 * (ℓ : ℝ)) := by
  have h := isEquivalent_coulombC_atTop η
  have h3 : (fun ℓ : ℕ ↦ 2 * (ℓ : ℝ) + 3) ~[atTop] fun ℓ ↦ 2 * (ℓ : ℝ) :=
    IsEquivalent.refl.add_isLittleO (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))))
  refine (((h.comp_tendsto (tendsto_add_atTop_nat 1)).div h).congr_right
    (.of_forall fun ℓ ↦ ?_)).trans (IsEquivalent.refl.div h3)
  have hd : ((2 * ℓ + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  simp only [Function.comp_apply, Pi.div_apply]
  rw [show 2 * (ℓ + 1) + 1 = 2 * ℓ + 1 + 2 by ring, Nat.doubleFactorial_add_two]
  push_cast
  field_simp
  ring

end TauCeti
