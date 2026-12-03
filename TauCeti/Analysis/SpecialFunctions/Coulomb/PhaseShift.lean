/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.ModulusProduct
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan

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
* `TauCeti.coulombPhase_succ`, `TauCeti.coulombPhase_neg`: `σ_{ℓ+1}(η) = σ_ℓ(η) + arctan(η/(ℓ + 1))`
  and `σ_ℓ(−η) = −σ_ℓ(η)`.
* `TauCeti.coulombC_sq`: `C_ℓ(η)² = 4^ℓ · 2πη/(e^{2πη} − 1) · ∏_{k=1}^{ℓ} (η² + k²) / ((2ℓ + 1)!)²`
  for `η ≠ 0` (DLMF 33.2.6).
* `TauCeti.coulombC_succ`: `C_{ℓ+1}(η) = ((ℓ + 1)² + η²)^{1/2} / ((ℓ + 1)(2ℓ + 3)) · C_ℓ(η)`
  (DLMF 33.4.1 with 33.13.2).
* `TauCeti.coulombC_pos`, `TauCeti.coulombC_zero_right`: `C_ℓ(η) > 0` and
  `C_ℓ(0) = 1/(2ℓ + 1)!!` (DLMF 33.5.6).

The phase is identified through Euler's limit `Complex.GammaSeq_tendsto_Gamma`: the phase of
`GammaSeq (1 + iη) n` is `η log n − ∑_{j ≤ n} arctan(η/(j + 1))`, which tends to `σ_0(η)`;
the functional equation then adds `arctan(η/(k + 1))` at each step in `ℓ`.

Adapted from `DLMF/Coulomb/RhoEtaEquation.lean` (`phaseShift_spec`) and
`DLMF/Coulomb/Basic/Properties.lean` (`coulombC_pos`, `coulombC_sq_eq_prod`,
`norm_Gamma_nat_add_one_add_I_mul_sq`) in lean-DLMF (<https://github.com/bjbraams/lean-DLMF>).

## References

* *NIST Digital Library of Mathematical Functions*, §§33.2, 33.4, 33.5,
  <https://dlmf.nist.gov/33.2>.
* N. M. Temme, *Special Functions*, Wiley, 1996, p. 178.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real Nat

namespace Complex

/-- On the right half-plane the principal argument is an arctangent:
`arg w = arctan (im w / re w)` for `re w > 0`. -/
theorem arg_eq_arctan_of_re_pos {w : ℂ} (hw : 0 < w.re) : arg w = Real.arctan (w.im / w.re) := by
  have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  rw [← tan_arg, Real.arctan_tan h.1 h.2]

/-- The polar form on the right half-plane: `w = |w| e^{i arctan(im w / re w)}` for
`re w > 0`. -/
theorem norm_mul_exp_arctan_mul_I {w : ℂ} (hw : 0 < w.re) :
    (‖w‖ : ℂ) * exp ((Real.arctan (w.im / w.re) : ℂ) * I) = w := by
  rw [← arg_eq_arctan_of_re_pos hw]
  exact norm_mul_exp_arg_mul_I w

end Complex

namespace TauCeti

/-! ### The Coulomb phase shift -/

/-- The Coulomb phase shift `σ_ℓ(η)` (DLMF 33.2.10), by the argument of Weierstrass's product:
`σ_ℓ(η) = −γη + ∑_{n≥1} (η/n − arctan(η/n)) + ∑_{k=1}^{ℓ} arctan(η/k)`. It is the continuous
phase of `Γ(ℓ + 1 + iη)` that vanishes at `η = 0` (`TauCeti.coulombPhase_spec`). -/
@[expose] def coulombPhase (ℓ : ℕ) (η : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant * η +
      ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))) +
    ∑ k ∈ Finset.range ℓ, Real.arctan (η / ((k : ℝ) + 1))

/-- The defining formula of the Coulomb phase shift. -/
theorem coulombPhase_def (ℓ : ℕ) (η : ℝ) :
    coulombPhase ℓ η = -Real.eulerMascheroniConstant * η +
      ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))) +
    ∑ k ∈ Finset.range ℓ, Real.arctan (η / ((k : ℝ) + 1)) :=
  rfl

/-- The terms of the series in `coulombPhase` are bounded by `|η|³/(n + 1)³`. -/
theorem norm_div_add_one_sub_arctan_le (η : ℝ) (n : ℕ) :
    ‖η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))‖ ≤ |η| ^ 3 / ((n : ℝ) + 1) ^ 3 := by
  rw [Real.norm_eq_abs, abs_sub_comm]
  refine (Real.abs_arctan_sub_self_le _).trans_eq ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), div_pow]

/-- The series `∑_{n≥1} (η/n − arctan(η/n))` in `coulombPhase` converges. -/
theorem summable_div_add_one_sub_arctan (η : ℝ) :
    Summable fun n : ℕ => η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1)) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3))
  exact Summable.of_norm_bounded (by simpa [div_eq_mul_inv] using h.mul_left (|η| ^ 3))
    (norm_div_add_one_sub_arctan_le η)

/-- The Coulomb phase shift is continuous in `η`. -/
theorem continuous_coulombPhase (ℓ : ℕ) : Continuous (coulombPhase ℓ) := by
  have hT : Continuous fun η : ℝ =>
      ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3))
    have hc : ContinuousOn (fun η : ℝ =>
        ∑' n : ℕ, (η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))))
        (Set.Icc (-(|x| + 1)) (|x| + 1)) := by
      refine continuousOn_tsum (fun n => by fun_prop)
        (by simpa [div_eq_mul_inv] using h.mul_left ((|x| + 1) ^ 3)) fun n η hη => ?_
      refine (norm_div_add_one_sub_arctan_le η n).trans ?_
      have : |η| ≤ |x| + 1 := abs_le.2 ⟨hη.1, hη.2⟩
      rw [← div_eq_mul_inv]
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
theorem coulombPhase_neg (ℓ : ℕ) (η : ℝ) : coulombPhase ℓ (-η) = -coulombPhase ℓ η := by
  have h (n : ℕ) : -η / ((n : ℝ) + 1) - Real.arctan (-η / ((n : ℝ) + 1)) =
      -(η / ((n : ℝ) + 1) - Real.arctan (η / ((n : ℝ) + 1))) := by
    rw [neg_div, Real.arctan_neg]
    ring
  simp_rw [coulombPhase_def, h, tsum_neg, neg_div, Real.arctan_neg, Finset.sum_neg_distrib]
  ring

/-- The polar form of Euler's sequence at `1 + iη`: `GammaSeq (1 + iη) n` has the phase
`η log n − ∑_{j ≤ n} arctan(η/(j + 1))` (at `n = 0` the sequence vanishes). -/
theorem GammaSeq_one_add_mul_I_eq_norm_mul_exp (η : ℝ) (n : ℕ) :
    GammaSeq (1 + η * I) n = ‖GammaSeq (1 + η * I) n‖ * exp ((η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1)) : ℝ) * I) := by
  have hre (j : ℕ) : 0 < (1 + η * I + j : ℂ).re := by
    simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, natCast_re]
    positivity
  have hfac (j : ℕ) : (1 + η * I + j : ℂ) =
      ‖(1 + η * I + j : ℂ)‖ * exp ((Real.arctan (η / ((j : ℝ) + 1)) : ℂ) * I) := by
    have h := (norm_mul_exp_arctan_mul_I (hre j)).symm
    rwa [show (1 + η * I + j : ℂ).im / (1 + η * I + j : ℂ).re = η / ((j : ℝ) + 1) by
      simp [add_comm]] at h
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : (1 + η * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    simp [GammaSeq, zero_cpow h0]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hpow : (n : ℂ) ^ (1 + η * I) = n * exp ((η * Real.log n : ℝ) * I) := by
    rw [cpow_add _ _ hn0, cpow_one, cpow_def_of_ne_zero hn0, ← ofReal_natCast,
      ← ofReal_log (Nat.cast_nonneg n)]
    push_cast
    ring_nf
  have hP : (∏ j ∈ Finset.range (n + 1), (‖(1 + η * I + j : ℂ)‖ : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ =>
      ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h => by simpa [h] using hre j)
  set r : ℝ := n * n ! / ∏ j ∈ Finset.range (n + 1), ‖(1 + η * I + j : ℂ)‖ with hr
  have hG : GammaSeq (1 + η * I) n = r * exp ((η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1)) : ℝ) * I) := by
    rw [GammaSeq, hpow, Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib,
      ← Complex.exp_sum, ofReal_sub, sub_mul, ofReal_sum, Finset.sum_mul, exp_sub, hr]
    push_cast
    field_simp
  rw [hG, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (by positivity)]

/-- The phases of `GammaSeq (1 + iη) n` tend to `σ_0(η)`:
`η log n − ∑_{j ≤ n} arctan(η/(j + 1)) → −γη + ∑_{n≥1} (η/n − arctan(η/n))`. -/
theorem tendsto_mul_log_sub_sum_arctan (η : ℝ) :
    Tendsto (fun n : ℕ => η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1))) atTop
      (𝓝 (coulombPhase 0 η)) := by
  have hH : Tendsto (fun n : ℕ => (harmonic (n + 1) : ℝ) - Real.log ((n : ℝ) + 1)) atTop
      (𝓝 Real.eulerMascheroniConstant) :=
    (Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)).congr fun n => by simp
  have hS := (summable_div_add_one_sub_arctan η).hasSum.tendsto_sum_nat.comp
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
theorem Gamma_one_add_mul_I_eq_norm_mul_exp (η : ℝ) :
    Gamma (1 + η * I) = ‖Gamma (1 + η * I)‖ * exp ((coulombPhase 0 η : ℂ) * I) := by
  have hlim := GammaSeq_tendsto_Gamma (1 + η * I)
  have h2 : Tendsto (fun n : ℕ => (‖GammaSeq (1 + η * I) n‖ : ℂ) * exp ((η * Real.log n -
      ∑ j ∈ Finset.range (n + 1), Real.arctan (η / ((j : ℝ) + 1)) : ℝ) * I)) atTop
      (𝓝 ((‖Gamma (1 + η * I)‖ : ℂ) * exp ((coulombPhase 0 η : ℂ) * I))) :=
    ((continuous_ofReal.tendsto _).comp hlim.norm).mul
      (((continuous_exp.comp (continuous_ofReal.mul continuous_const)).tendsto _).comp
        (tendsto_mul_log_sub_sum_arctan η))
  exact tendsto_nhds_unique hlim
    (h2.congr fun n => (GammaSeq_one_add_mul_I_eq_norm_mul_exp η n).symm)

/-- **DLMF 33.2.10**: `Γ(ℓ + 1 + iη) = |Γ(ℓ + 1 + iη)| e^{iσ_ℓ(η)}`. -/
theorem Gamma_natCast_add_one_add_mul_I_eq_norm_mul_exp (ℓ : ℕ) (η : ℝ) :
    Gamma ((ℓ : ℂ) + 1 + η * I) =
      ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ * exp ((coulombPhase ℓ η : ℂ) * I) := by
  induction ℓ with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    exact Gamma_one_add_mul_I_eq_norm_mul_exp η
  | succ n ih =>
    have hre : 0 < ((n : ℂ) + 1 + η * I).re := by
      simp only [add_re, natCast_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      positivity
    have ha := (norm_mul_exp_arctan_mul_I hre).symm
    rw [show ((n : ℂ) + 1 + η * I).im / ((n : ℂ) + 1 + η * I).re = η / ((n : ℝ) + 1) by
      simp] at ha
    rw [show ((n + 1 : ℕ) : ℂ) + 1 + η * I = ((n : ℂ) + 1 + η * I) + 1 by push_cast; ring,
      Gamma_add_one _ (fun h => by simp [h] at hre), norm_mul, coulombPhase_succ, ofReal_add,
      add_mul (coulombPhase n η : ℂ), exp_add]
    generalize Gamma ((n : ℂ) + 1 + η * I) = g at ih ⊢
    conv_lhs => rw [ha, ih]
    push_cast
    ring

/-- **The Coulomb phase shift** (DLMF 33.2.10): `σ_ℓ` is continuous, vanishes at `η = 0`, and is
a phase of `Γ(ℓ + 1 + iη)`: `Γ(ℓ + 1 + iη) = |Γ(ℓ + 1 + iη)| e^{iσ_ℓ(η)}`. -/
theorem coulombPhase_spec (ℓ : ℕ) :
    Continuous (coulombPhase ℓ) ∧ coulombPhase ℓ 0 = 0 ∧
      ∀ η : ℝ, Gamma ((ℓ : ℂ) + 1 + (η : ℂ) * I) =
        ‖Gamma ((ℓ : ℂ) + 1 + (η : ℂ) * I)‖ * cexp ((coulombPhase ℓ η : ℂ) * I) :=
  ⟨continuous_coulombPhase ℓ, coulombPhase_zero_right ℓ,
    Gamma_natCast_add_one_add_mul_I_eq_norm_mul_exp ℓ⟩

/-! ### The Coulomb normalising constant -/

/-- The Coulomb normalising constant `C_ℓ(η) = 2^ℓ e^{−πη/2} |Γ(ℓ + 1 + iη)| / (2ℓ + 1)!`
(DLMF 33.2.5). -/
@[expose] def coulombC (ℓ : ℕ) (η : ℝ) : ℝ :=
  2 ^ ℓ * Real.exp (-(π * η) / 2) * ‖Gamma ((ℓ : ℂ) + 1 + (η : ℂ) * I)‖ / ((2 * ℓ + 1)! : ℝ)

/-- The defining formula of the Coulomb normalising constant. -/
theorem coulombC_def (ℓ : ℕ) (η : ℝ) :
    coulombC ℓ η =
      2 ^ ℓ * Real.exp (-(π * η) / 2) * ‖Gamma ((ℓ : ℂ) + 1 + (η : ℂ) * I)‖ /
        ((2 * ℓ + 1)! : ℝ) :=
  rfl

/-- `Γ(ℓ + 1 + iη) ≠ 0`. -/
theorem Gamma_natCast_add_one_add_mul_I_ne_zero (ℓ : ℕ) (η : ℝ) :
    Gamma ((ℓ : ℂ) + 1 + η * I) ≠ 0 :=
  Gamma_ne_zero_of_re_pos (by
      simp only [add_re, natCast_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      positivity)

/-- The Coulomb normalising constant is positive. -/
theorem coulombC_pos (ℓ : ℕ) (η : ℝ) : 0 < coulombC ℓ η := by
  have := norm_pos_iff.2 (Gamma_natCast_add_one_add_mul_I_ne_zero ℓ η)
  rw [coulombC_def]
  positivity

/-- `|Γ(ℓ + 1 + iη)|² = |Γ(1 + iη)|² ∏_{k=1}^{ℓ} (η² + k²)`. -/
theorem norm_Gamma_natCast_add_one_add_mul_I_sq (ℓ : ℕ) (η : ℝ) :
    ‖Gamma ((ℓ : ℂ) + 1 + η * I)‖ ^ 2 =
      ‖Gamma (1 + η * I)‖ ^ 2 * ∏ k ∈ Finset.Icc 1 ℓ, (η ^ 2 + (k : ℝ) ^ 2) := by
  induction ℓ with
  | zero => simp
  | succ n ih =>
    have hre : 0 < ((n : ℂ) + 1 + η * I).re := by
      simp only [add_re, natCast_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      positivity
    rw [show ((n + 1 : ℕ) : ℂ) + 1 + η * I = ((n : ℂ) + 1 + η * I) + 1 by push_cast; ring,
      Gamma_add_one _ (fun h => by simp [h] at hre), norm_mul, mul_pow, ih,
      Finset.prod_Icc_succ_top (by omega)]
    have hn : ‖(n : ℂ) + 1 + η * I‖ ^ 2 = η ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp
      ring
    rw [hn]
    ring

/-- **The closed form of `C_ℓ(η)²`** (DLMF 33.2.6): for `η ≠ 0`,
`C_ℓ(η)² = 4^ℓ · 2πη/(e^{2πη} − 1) · ∏_{k=1}^{ℓ} (η² + k²) / ((2ℓ + 1)!)²`. -/
theorem coulombC_sq (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) :
    coulombC ℓ η ^ 2 =
      4 ^ ℓ * (2 * π * η / (Real.exp (2 * π * η) - 1)) *
          (∏ k ∈ Finset.Icc 1 ℓ, (η ^ 2 + (k : ℝ) ^ 2)) / ((2 * ℓ + 1)! : ℝ) ^ 2 := by
  have hkey : Real.exp (-(π * η) / 2) ^ 2 * (π * η / Real.sinh (π * η)) =
      2 * π * η / (Real.exp (2 * π * η) - 1) := by
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (-(π * η) / 2) = -(π * η) by push_cast; ring,
      Real.sinh_eq, show 2 * π * η = π * η + π * η by ring, Real.exp_add, Real.exp_neg]
    field_simp
    ring
  have h4 : ((2 : ℝ) ^ ℓ) ^ 2 = 4 ^ ℓ := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [coulombC_def, div_pow, mul_pow, mul_pow, norm_Gamma_natCast_add_one_add_mul_I_sq,
    norm_Gamma_one_add_mul_I_sq hη, h4, ← hkey]
  ring

/-- **The ratio of successive normalising constants** (DLMF 33.4.1 with 33.13.2):
`C_{ℓ+1}(η) = ((ℓ + 1)² + η²)^{1/2} / ((ℓ + 1)(2ℓ + 3)) · C_ℓ(η)`. -/
theorem coulombC_succ (ℓ : ℕ) (η : ℝ) :
    coulombC (ℓ + 1) η =
      Real.sqrt (((ℓ : ℝ) + 1) ^ 2 + η ^ 2) / (((ℓ : ℝ) + 1) * (2 * ℓ + 3)) * coulombC ℓ η := by
  have hre : 0 < ((ℓ : ℂ) + 1 + η * I).re := by
      simp only [add_re, natCast_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
      positivity
  have hn : ‖(ℓ : ℂ) + 1 + η * I‖ = Real.sqrt (((ℓ : ℝ) + 1) ^ 2 + η ^ 2) := by
    rw [norm_eq_sqrt_sq_add_sq]
    simp
  rw [coulombC_def, coulombC_def,
    show ((ℓ + 1 : ℕ) : ℂ) + 1 + η * I = ((ℓ : ℂ) + 1 + η * I) + 1 by push_cast; ring,
    Gamma_add_one _ (fun h => by simp [h] at hre), norm_mul, hn,
    show 2 * (ℓ + 1) + 1 = 2 * ℓ + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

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

end TauCeti
