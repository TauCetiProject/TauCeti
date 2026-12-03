/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.NormSq

/-!
# Checks for quasi-invariant measures

Worked examples of the densities `ρ` of quasi-invariant measures,
`Measure.map (g • ·) μ = μ.withDensity (ρ g)`.

* *Left Haar measure.* For a group acting on itself by left multiplication, a left Haar measure
  is quasi-invariant with density `1` (`isQuasiInvariantWith_one_of_isMulLeftInvariant`).
* *Translation on `ℝ`.* The measure `eˣ dx` on `ℝ`, with `ℝ` acting on itself by translation
  (written multiplicatively as `Multiplicative ℝ`), is quasi-invariant with the densities
  `ρ(g, x) = e^{-g}`, constant in `x` (`isQuasiInvariantWith_withDensity_exp`), and the cocycle
  identity reads `e^{-(g + h)} = e^{-g} e^{-h}`.
* *The upper half-plane.* For `g = [[2, 3], [1, 2]] ∈ SL(2, ℝ)` and `z = 0.4 + 1.3 i`, the
  density `|a - c z|⁻⁴` of the Lebesgue measure on `ℍ` is `|2 - z|⁻⁴ = 16/289 ≈ 0.05536`
  (`density_specialLinearGroup_example`); the value `|c z + d|⁻⁴ = |z + 2|⁻⁴ = 400/22201 ≈ 0.01802`,
  the Jacobian factor of `g` rather than of `g⁻¹`, is a different number
  (`density_specialLinearGroup_example_ne`).
-/

public section

open MeasureTheory Measure

open scoped ENNReal MatrixGroups

namespace TauCeti.QuasiInvariantChecks

/-- A left Haar measure of `G`, acting on itself by left multiplication, is quasi-invariant with
density `1`. -/
theorem isQuasiInvariantWith_one_of_isMulLeftInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] :
    μ.IsQuasiInvariantWith (1 : G → G → ℝ≥0∞) :=
  isQuasiInvariantWith_one

/-- The measure `eˣ dx` on `ℝ`, with `ℝ` acting on itself by translation, is quasi-invariant with
the constant densities `ρ(g, x) = e^{-g}`. -/
theorem isQuasiInvariantWith_withDensity_exp :
    (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.exp x)).IsQuasiInvariantWith
      fun (g : Multiplicative ℝ) _ ↦ ENNReal.ofReal (Real.exp (-g.toAdd)) := by
  -- `g • x = g.toAdd + x` for `g : Multiplicative ℝ` acting on `ℝ`.
  have : MeasurableConstSMul (Multiplicative ℝ) ℝ :=
    ⟨fun g ↦ by simpa only [← toAdd_vadd, vadd_eq_add] using measurable_const_add g.toAdd⟩
  have : SMulInvariantMeasure (Multiplicative ℝ) ℝ volume :=
    ⟨fun g s _ ↦ by
      simpa only [← toAdd_vadd, vadd_eq_add] using measure_preimage_add volume g.toAdd s⟩
  refine (isQuasiInvariantWith_withDensity (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ ENNReal.ofReal_ne_top)).congr fun g ↦ ae_of_all _ fun x ↦ ?_
  · simp [Real.exp_pos]
  · dsimp only
    rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos x), ← Real.exp_sub, ← toAdd_vadd, vadd_eq_add,
      toAdd_inv]
    ring_nf

/-- The element `[[2, 3], [1, 2]]` of `SL(2, ℝ)`. -/
def g₀ : SL(2, ℝ) :=
  ⟨!![2, 3; 1, 2], by norm_num [Matrix.det_fin_two]⟩

/-- The point `0.4 + 1.3 i` of the upper half-plane. -/
def z₀ : UpperHalfPlane :=
  ⟨⟨0.4, 1.3⟩, by norm_num⟩

/-- The density `|a - c z|⁻⁴` of the Lebesgue measure on `ℍ` at `g₀ = [[2, 3], [1, 2]]` and
`z₀ = 0.4 + 1.3 i` is `|2 - z₀|⁻⁴ = 16/289`. -/
theorem density_specialLinearGroup_example :
    (‖(g₀ 0 0 : ℂ) - g₀ 1 0 * z₀‖ₑ ^ 4)⁻¹ = ENNReal.ofReal (16 / 289) := by
  rw [(by norm_num : 4 = 2 * 2), pow_mul, Complex.enorm_sq_eq_ofReal_normSq]
  norm_num [g₀, z₀, Complex.normSq_apply, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_inv_of_pos]

/-- Negative control: the Jacobian factor `|c z + d|⁻⁴` of `g₀` itself, instead of `g₀⁻¹`, is not
the density at `z₀`. -/
theorem density_specialLinearGroup_example_ne :
    (‖(g₀ 1 0 : ℂ) * z₀ + g₀ 1 1‖ₑ ^ 4)⁻¹ ≠ ENNReal.ofReal (16 / 289) := by
  rw [(by norm_num : 4 = 2 * 2), pow_mul, Complex.enorm_sq_eq_ofReal_normSq]
  norm_num [g₀, z₀, Complex.normSq_apply, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_inv_of_pos]

end TauCeti.QuasiInvariantChecks
