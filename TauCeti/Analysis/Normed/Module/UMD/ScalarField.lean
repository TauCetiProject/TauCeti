/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
import TauCeti.Probability.Martingale.PaleyWalsh.ScalarField
import Mathlib.Analysis.Normed.Ring.Int

/-!
# Real and complex optimal UMD cube constants

For a complex seminormed space, the real-sign cube constant of its underlying real space
is at most its complex-phase constant. For `1 ≤ p ≤ ∞`, the reverse comparison costs at
most `π / 2`. Thus finiteness of the optimal cube constant is unchanged by restriction
of scalars from complex to real.

The estimates include infinite optimal constants and zero fibres. They use the deterministic
complex contraction estimate for Paley–Walsh paths; no comparison of the individual
one-sided randomized constants is asserted.

For `1 ≤ p ≤ ∞`, a real-sign cube bound obtained from the two randomized cube bounds
therefore controls the complex-phase cube constant with an additional factor of `π / 2`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, especially the real/complex comparison on p. 301.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace TauCeti.UMD

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] {p : ℝ≥0∞} {C : ℝ≥0}

/-- A complex-phase cube bound restricts to a real-sign cube bound with the same constant,
at every exponent, for any compatible real action. -/
theorem CubeBound.real [IsScalarTower ℝ ℂ E] (h : CubeBound ℂ E p C) :
    CubeBound ℝ E p C := by
  rw [cubeBound_iff] at h ⊢
  intro n v c hc
  simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ) (E := E),
    RCLike.ofReal_eq_complex_ofReal] using
    h n v (fun k ↦ (c k : ℂ)) (fun k ↦ by simpa using hc k)

/-- A real-sign cube bound gives a complex-phase cube bound at cost `π / 2`, for
`1 ≤ p ≤ ∞`. No completeness or nonzero-fibre hypothesis is needed. -/
theorem CubeBound.complex (h : CubeBound ℝ E p C) (hp : 1 ≤ p) :
    CubeBound ℂ E p (NNReal.pi / 2 * C) := by
  rw [cubeBound_iff]
  intro n v c hc
  let r : ℕ → (Fin n → Bool) → Bool := fun k e ↦
    Function.extend Fin.val e (fun _ ↦ false) k
  have hprefix : bitPrefix r n = id := by
    ext e i
    simp only [bitPrefix_apply, r, id_eq]
    exact Fin.val_injective.extend_apply e (fun _ ↦ false) i
  have hnorm (a : (k : ℕ) → (Fin k → Bool) → E) :
      eLpNorm (paleyWalshProcess r 0 a n) p (uniformOn Set.univ) =
        eLpNorm (paleyWalshCube 0 a n) p (uniformOn Set.univ) := by
    exact eLpNorm_paleyWalshProcess_eq_cube 0 a n p .of_discrete
      (by rw [hprefix, Measure.map_id])
  have hsign (ε : ℕ → ℤˣ) :
      eLpNorm (paleyWalshProcess r 0 (fun k e ↦ ε k • v k e) n) p (uniformOn Set.univ) ≤
        C * eLpNorm (paleyWalshProcess r 0 v n) p (uniformOn Set.univ) := by
    simpa only [Int.cast_smul_eq_zsmul, Units.smul_def] using
      h.eLpNorm_paleyWalshProcess_le n v (fun k ↦ ((ε k : ℤ) : ℝ))
        (fun k ↦ by rw [Int.norm_cast_real, Int.norm_coe_units]) .of_discrete
        (by rw [hprefix, Measure.map_id])
  have htest := eLpNorm_paleyWalshProcess_smul_le_pi_div_two_mul hp n v hsign
    (fun k _ ↦ (hc k).le)
  simp only [hnorm] at htest
  simpa [ENNReal.coe_nnreal_eq (NNReal.pi / 2)] using htest

/-- Restricting a complex space to real scalars cannot increase its optimal cube constant. -/
theorem beta_real_le_complex [IsScalarTower ℝ ℂ E] : beta ℝ E p ≤ beta ℂ E p :=
  le_beta_iff.mpr fun _ h ↦ h.real.beta_le

/-- The optimal complex-phase cube constant is at most `π / 2` times the real-sign
constant, for `1 ≤ p ≤ ∞`. This also holds when the real constant is infinite. -/
theorem beta_complex_le_pi_div_two_mul_real (hp : 1 ≤ p) :
    beta ℂ E p ≤ ENNReal.ofReal (π / 2) * beta ℝ E p := by
  by_cases hfin : beta ℝ E p = ∞
  · have hπ : ENNReal.ofReal (π / 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < π / 2)).ne'
    simp [hfin, hπ]
  · have h := ((cubeBound_beta_toNNReal hfin).complex hp).beta_le
    simpa [ENNReal.coe_nnreal_eq (NNReal.pi / 2), hfin] using h

/-- Finiteness of the optimal cube constant on a complex space is equivalent to finiteness
on its underlying real space, for `1 ≤ p ≤ ∞`. -/
@[simp] theorem beta_complex_ne_top_iff_real [IsScalarTower ℝ ℂ E] (hp : 1 ≤ p) :
    beta ℂ E p ≠ ∞ ↔ beta ℝ E p ≠ ∞ := by
  constructor
  · intro h
    exact ne_top_of_le_ne_top h beta_real_le_complex
  · intro h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h)
      (beta_complex_le_pi_div_two_mul_real hp)

end TauCeti.UMD
