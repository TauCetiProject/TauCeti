/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Analysis.Fourier.Torus.ApproximationNumber
public import TauCeti.Analysis.InnerProductSpace.Euclidean.LatticeCount
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Diagonal
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecificLimits.CountingFunction
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Order.Northcott.Enumeration

/-!
# Sharp asymptotics for the isotropic Sobolev embedding on the torus

In positive dimension `d` the approximation numbers `aₙ` of the Sobolev multiplier satisfy
`n ^ (s / d) aₙ → ω_d ^ (s / d)`, where `ω_d` is the volume of the Euclidean unit ball.
This form of Weyl's law uses the squared frequency weight `1 + |k|²`.

Order the frequencies by nondecreasing Euclidean length, with repetitions of each length.
If the frequency at index `n` has length `rₙ`, the lattice-point count gives
`n / rₙ ^ d → ω_d`. The diagonal rearrangement theorem
`lp.singularValue_diagonalCLM_of_equiv` identifies `aₙ` with `(1 + rₙ²) ^ (-s / 2)`.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti.UnitAddTorus

/-- A single enumeration of the frequencies in order of length gives the approximation
numbers for every nonnegative Sobolev order, starting with the zero frequency at index zero. -/
theorem exists_equiv_singularValue_sobolevMultiplier {d : ℕ} (hd : 1 ≤ d) :
    ∃ e : ℕ ≃ (Fin d → ℤ), Monotone (fun n ↦ ‖latticePoint (e n)‖) ∧
      ∀ (s : ℝ≥0) (n : ℕ), ((sobolevMultiplier d s).singularValue n : ℝ) =
        (1 + ‖latticePoint (e n)‖ ^ 2) ^ (-((s : ℝ) / 2)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨e, he⟩ := exists_equiv_monotone_comp_of_finite_setOf_le
    (fun k : Fin d → ℤ ↦ ‖latticePoint k‖) finite_setOf_norm_latticePoint_le
  refine ⟨e, he, fun s n ↦ ?_⟩
  let w := boundedSymbol (sobolevWeight d s) (abs_sobolevWeight_le_one d s)
  have hw : Antitone fun i ↦ ‖w (e i)‖ := by
    intro i j hij
    simp only [w, norm_boundedSymbol_sobolevWeight]
    apply sobolevWeight_le_sobolevWeight
    have hij' : ‖latticePoint (e i)‖ ≤ ‖latticePoint (e j)‖ := he hij
    simpa only [EuclideanSpace.real_norm_sq_eq, latticePoint_apply] using
      pow_le_pow_left₀ (norm_nonneg _) hij' 2
  rw [sobolevMultiplier_def, singularValue_fourierMultiplier,
    lp.singularValue_diagonalCLM_of_equiv _ e hw]
  simp only [w, coe_nnNorm, norm_boundedSymbol_sobolevWeight, sobolevWeight_def,
    EuclideanSpace.real_norm_sq_eq, latticePoint_apply]

/-- **Sharp Sobolev asymptotics on the torus.** For every dimension `d ≥ 1` and order `s ≥ 0`,
the approximation numbers of the embedding from `Hˢ` to `L²`, multiplied by `n ^ (s / d)`,
tend to the volume of the Euclidean unit ball raised to the power `s / d`. -/
theorem tendsto_singularValue_sobolevMultiplier {d : ℕ} (hd : 1 ≤ d) (s : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((s : ℝ) / d) * (sobolevMultiplier d s).singularValue n)
      atTop (𝓝 ((Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) ^ ((s : ℝ) / d))) := by
  obtain ⟨e, he, hval⟩ := exists_equiv_singularValue_sobolevMultiplier hd
  let r (n : ℕ) := ‖latticePoint (e n)‖
  have hr : Tendsto r atTop atTop :=
    tendsto_comp_atTop_of_finite_setOf_le finite_setOf_norm_latticePoint_le e.injective
  have hcount := tendsto_ncard_norm_latticePoint_le_div_pow (Fin d)
  rw [volume_real_unitBall, finrank_euclideanSpace_fin, Fintype.card_fin] at hcount
  have hmain := tendsto_natCast_div_pow_of_tendsto_ncard
    finite_setOf_norm_latticePoint_le (e := e) he hcount
  -- The inhomogeneous weight contributes a factor tending to one.
  have hratio : Tendsto (fun n ↦ r n ^ 2 / (1 + r n ^ 2)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, add_zero, add_comm] using
      (tendsto_add_div_add_atTop (0 : ℝ) 1).comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hr)
  have hlim := (hmain.rpow_const (p := (s : ℝ) / d) (.inr (by positivity))).mul
    (hratio.rpow_const (p := (s : ℝ) / 2) (.inr (by positivity)))
  rw [Real.one_rpow, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (r n ^ d) ^ ((s : ℝ) / d) = r n ^ (s : ℝ) := by
    rw [← Real.rpow_natCast_mul hn.le, mul_div_cancel₀ _ hd']
  rw [hval, Real.div_rpow n.cast_nonneg (pow_nonneg hn.le d),
    Real.div_rpow (sq_nonneg _) (by positivity), hpow, Real.sq_rpow_div_two hn.le]
  rw [div_mul_div_cancel₀ (Real.rpow_pos_of_pos hn _).ne', Real.rpow_neg (by positivity),
    div_eq_mul_inv]

end TauCeti.UnitAddTorus
