/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.DAlembert.Duhamel
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.Parallelogram
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.LpNorm

/-!
# Energy and finite-time bounds for the forced wave equation on the line

For the one-dimensional wave equation with forcing,

`∂ₜ²u = ∂ₓ²u + G`, `u(0, x) = f(x)`, `∂ₜu(0, x) = g(x)`,

every classical solution is `dAlembert f g + dAlembertDuhamel G`
(`TauCeti.PDE.eq_dAlembert_add_dAlembertDuhamel_of_deriv_deriv_eq`). This file derives from these
formulas the bounds of the equation in `Lʳ` at a fixed time, and its energy inequality.

* **Finite-time bounds.** For `1 ≤ r ≤ ∞`,
  `‖dAlembert f g t‖_r ≤ ‖f‖_r + |t| ‖g‖_r` (`TauCeti.PDE.eLpNorm_dAlembert_le`) and
  `‖dAlembertDuhamel G t‖_r ≤ ∫_{Ι 0 t} |t - s| ‖G(s)‖_r ds`
  (`TauCeti.PDE.eLpNorm_dAlembertDuhamel_le`), hence for a classical solution
  `‖u(t)‖_r ≤ ‖u(0)‖_r + |t| ‖∂ₜu(0)‖_r + ∫_{Ι 0 t} |t - s| ‖G(s)‖_r ds`
  (`TauCeti.PDE.eLpNorm_le_of_deriv_deriv_eq_add`). The bounds grow with `|t|`, since on the line
  the equation does not disperse.
* **The energy inequality.** For a classical solution with values in a real Hilbert space, the
  energy `E(t) = ∫ ‖∂ₜu(t, x)‖² + ‖∂ₓu(t, x)‖² dx` satisfies
  `E(t)^{1/2} ≤ E(0)^{1/2} + ∫_{Ι 0 t} ‖G(s)‖₂ ds`
  (`TauCeti.PDE.lintegral_enorm_deriv_sq_add_enorm_deriv_sq_rpow_le`). Without forcing this is
  the conservation of energy, `TauCeti.PDE.lintegral_enorm_deriv_sq_add_enorm_deriv_sq_eq`. The
  inequality holds in `ℝ≥0∞`, with no integrability or decay assumption on the solution.

## The argument

The `Lʳ` bounds are Minkowski's integral inequality: d'Alembert's formula averages two
translates of `f` and integrates `g` over the window `[x - t, x + t]`
(`TauCeti.eLpNorm_intervalIntegral_sub_add_le`), and Duhamel's formula integrates such windows
of `G(s)` over `s` between `0` and `t` (`TauCeti.eLpNorm_intervalIntegral_le_lintegral_eLpNorm`).

For the energy, write `∂ₜu = P + Q` and `∂ₓu = P - Q`, where `P = (∂ₜu + ∂ₓu) / 2` and
`Q = (∂ₜu - ∂ₓu) / 2` are the components of the velocity along the two characteristics. The
derivatives of d'Alembert's and Duhamel's formulas give

`P(t, x) = P(0, x + t) + (1 / 2) ∫_0^t G(s, x + (t - s)) ds`,
`Q(t, x) = Q(0, x - t) + (1 / 2) ∫_0^t G(s, x - (t - s)) ds`,

so `‖P(t)‖₂ ≤ ‖P(0)‖₂ + (1 / 2) ∫_{Ι 0 t} ‖G(s)‖₂ ds` by translation invariance and Minkowski's
inequality, and the same for `Q`. By the parallelogram law, `E(t) = 2 ‖P(t)‖₂² + 2 ‖Q(t)‖₂²`, and
Minkowski's inequality in `ℝ²` combines the two bounds.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 2.4.3 (energy methods).
* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3 (energy estimates for the wave equation).
-/

public section

namespace TauCeti

namespace PDE

open Set Function MeasureTheory intervalIntegral
open scoped ENNReal Interval

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Bounds in `Lʳ` at a fixed time -/

section Lp

variable {r : ℝ≥0∞}

/-- **The finite-time bound for d'Alembert's formula.** For `1 ≤ r ≤ ∞`, at every time `t`,
`‖dAlembert f g t‖_r ≤ ‖f‖_r + |t| ‖g‖_r`. -/
theorem eLpNorm_dAlembert_le {f g : ℝ → F} (hg : AEStronglyMeasurable g volume) (hr : 1 ≤ r)
    (t : ℝ) :
    eLpNorm (dAlembert f g t) r volume ≤
      eLpNorm f r volume + ENNReal.ofReal |t| * eLpNorm g r volume := by
  have h₁ : eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t))) r volume ≤
      eLpNorm f r volume :=
    calc eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t))) r volume
        = ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (fun x ↦ f (x + t) + f (x - t)) r volume :=
          eLpNorm_const_smul _ (fun x ↦ f (x + t) + f (x - t)) r volume
      _ ≤ ‖(2 : ℝ)⁻¹‖ₑ * (eLpNorm (fun x ↦ f (x + t)) r volume +
            eLpNorm (fun x ↦ f (x - t)) r volume) := by
          gcongr
          exact eLpNorm_add_le (f := fun x ↦ f (x + t)) (g := fun x ↦ f (x - t)) hr
      _ = eLpNorm f r volume := by
          rw [eLpNorm_comp_add_right, eLpNorm_comp_sub_right, ← two_mul, ← mul_assoc]
          simp [ENNReal.inv_mul_cancel]
  have h₂ : eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • ∫ y in x - t..x + t, g y) r volume ≤
      ENNReal.ofReal |t| * eLpNorm g r volume :=
    calc eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • ∫ y in x - t..x + t, g y) r volume
        = ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (fun x ↦ ∫ y in x - t..x + t, g y) r volume :=
          eLpNorm_const_smul _ (fun x ↦ ∫ y in x - t..x + t, g y) r volume
      _ ≤ ‖(2 : ℝ)⁻¹‖ₑ * (ENNReal.ofReal (2 * |t|) * eLpNorm g r volume) := by
          gcongr
          exact eLpNorm_intervalIntegral_sub_add_le hg hr t
      _ = ENNReal.ofReal |t| * eLpNorm g r volume := by
          simp [ENNReal.ofReal_mul, ← mul_assoc, ENNReal.inv_mul_cancel]
  rw [show dAlembert f g t = fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t)) +
      (2 : ℝ)⁻¹ • ∫ y in x - t..x + t, g y from funext (dAlembert_def f g t)]
  exact (eLpNorm_add_le (f := fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t)))
    (g := fun x ↦ (2 : ℝ)⁻¹ • ∫ y in x - t..x + t, g y) hr).trans (add_le_add h₁ h₂)

/-- **The finite-time bound for Duhamel's formula.** For a continuous forcing `G` and
`1 ≤ r ≤ ∞`, `‖dAlembertDuhamel G t‖_r ≤ ∫_{Ι 0 t} |t - s| ‖G(s)‖_r ds`. -/
theorem eLpNorm_dAlembertDuhamel_le {G : ℝ → ℝ → F} (hG : Continuous (uncurry G)) (hr : 1 ≤ r)
    (t : ℝ) :
    eLpNorm (dAlembertDuhamel G t) r volume ≤
      ∫⁻ s in Ι 0 t, ENNReal.ofReal |t - s| * eLpNorm (G s) r volume := by
  set K : ℝ → ℝ → F := fun x s ↦ ∫ y in x - (t - s)..x + (t - s), G s y
  have hGs (s : ℝ) : Continuous (G s) := hG.comp (Continuous.prodMk_right s)
  -- `K` is the difference of two values of the spatial primitive of `G`, which is continuous.
  have hK : Continuous (uncurry K) := by
    have hP := continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := 0) hG
    have hKP : uncurry K = fun p : ℝ × ℝ ↦
        (∫ y in 0..p.1 + (t - p.2), G p.2 y) - ∫ y in 0..p.1 - (t - p.2), G p.2 y := by
      ext ⟨x, s⟩
      exact (integral_interval_sub_left ((hGs s).intervalIntegrable _ _)
        ((hGs s).intervalIntegrable _ _)).symm
    rw [hKP]
    exact (hP.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1 + (t - p.2)))).sub
      (hP.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1 - (t - p.2))))
  rw [show dAlembertDuhamel G t = fun x ↦ (2 : ℝ)⁻¹ • ∫ s in 0..t, K x s from
    funext (dAlembertDuhamel_def G t)]
  calc eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • ∫ s in 0..t, K x s) r volume
      = ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (fun x ↦ ∫ s in 0..t, K x s) r volume :=
        eLpNorm_const_smul _ (fun x ↦ ∫ s in 0..t, K x s) r volume
    _ ≤ ‖(2 : ℝ)⁻¹‖ₑ * ∫⁻ s in Ι 0 t, eLpNorm (fun x ↦ K x s) r volume := by
        gcongr
        exact eLpNorm_intervalIntegral_le_lintegral_eLpNorm hK.aestronglyMeasurable
          (fun s ↦ hK.comp (Continuous.prodMk_left s)) hr
    _ ≤ ‖(2 : ℝ)⁻¹‖ₑ * ∫⁻ s in Ι 0 t, ENNReal.ofReal (2 * |t - s|) * eLpNorm (G s) r volume := by
        gcongr with s
        exact eLpNorm_intervalIntegral_sub_add_le (hGs s).aestronglyMeasurable hr (t - s)
    _ = ∫⁻ s in Ι 0 t, ENNReal.ofReal |t - s| * eLpNorm (G s) r volume := by
        rw [← lintegral_const_mul' _ _ (by simp)]
        refine lintegral_congr fun s ↦ ?_
        simp [ENNReal.ofReal_mul, ← mul_assoc, ENNReal.inv_mul_cancel]

/-- The initial velocity, and more generally the velocity at any time, of a `C²` function on
space-time is continuous in space. -/
private theorem continuous_deriv_time {u : ℝ → ℝ → F} (hu : ContDiff ℝ 2 (uncurry u)) (t : ℝ) :
    Continuous fun y ↦ deriv (fun s ↦ u s y) t := by
  have hv : (fun y ↦ deriv (fun s ↦ u s y) t) = fun y ↦ fderiv ℝ (uncurry u) (t, y) (1, 0) :=
    funext fun y ↦
      (hasDerivAt_parameterCurve_uncurry (hu.differentiable two_ne_zero (t, y))).deriv
  have hD := hu.continuous_fderiv two_ne_zero
  rw [hv]
  fun_prop

variable [CompleteSpace F]

/-- **The finite-time bound for the forced wave equation on the line.** For a `C²` solution of
`∂ₜ²u = ∂ₓ²u + G` and `1 ≤ r ≤ ∞`, at every time `t`,
`‖u(t)‖_r ≤ ‖u(0)‖_r + |t| ‖∂ₜu(0)‖_r + ∫_{Ι 0 t} |t - s| ‖G(s)‖_r ds`. -/
theorem eLpNorm_le_of_deriv_deriv_eq_add {u G : ℝ → ℝ → F} (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x)
    (hr : 1 ≤ r) (t : ℝ) :
    eLpNorm (u t) r volume ≤ eLpNorm (u 0) r volume +
      ENNReal.ofReal |t| * eLpNorm (fun y ↦ deriv (fun s ↦ u s y) 0) r volume +
        ∫⁻ s in Ι 0 t, ENNReal.ofReal |t - s| * eLpNorm (G s) r volume := by
  rw [show u t = fun x ↦ dAlembert (u 0) (fun y ↦ deriv (fun s ↦ u s y) 0) t x +
      dAlembertDuhamel G t x from funext (eq_dAlembert_add_dAlembertDuhamel_of_deriv_deriv_eq hu
        hwave t)]
  exact (eLpNorm_add_le (f := dAlembert (u 0) (fun y ↦ deriv (fun s ↦ u s y) 0) t)
    (g := dAlembertDuhamel G t) hr).trans (add_le_add
      (eLpNorm_dAlembert_le (continuous_deriv_time hu 0).aestronglyMeasurable hr t)
      (eLpNorm_dAlembertDuhamel_le (continuous_uncurry_of_deriv_deriv_eq_add hu hwave) hr t))

end Lp

/-! ### The energy inequality -/

section Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The integrated parallelogram law: `∫ ‖P + Q‖² + ‖P - Q‖² = 2 ‖P‖₂² + 2 ‖Q‖₂²`. -/
private theorem lintegral_enorm_add_sq_add_enorm_sub_sq {P Q : ℝ → H}
    (hP : AEStronglyMeasurable P volume) (hQ : AEStronglyMeasurable Q volume) :
    ∫⁻ x, (‖P x + Q x‖ₑ ^ 2 + ‖P x - Q x‖ₑ ^ 2) =
      2 * eLpNorm P 2 volume ^ 2 + 2 * eLpNorm Q 2 volume ^ 2 := by
  have hsq {R : ℝ → H} (hR : AEStronglyMeasurable R volume) :
      ∫⁻ x, ‖R x‖ₑ ^ 2 = eLpNorm R 2 volume ^ 2 := by
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hR).symm
  simp_rw [parallelogram_law_with_enorm ℝ, mul_add]
  rw [lintegral_add_left' ((hP.eNorm.pow_const 2).const_mul 2),
    lintegral_const_mul'' _ (hP.eNorm.pow_const 2), lintegral_const_mul'' _ (hQ.eNorm.pow_const 2),
    hsq hP, hsq hQ]

/-- Minkowski's inequality in `ℝ²`, in the form that combines the bounds on the two
characteristic components of the velocity. -/
private theorem two_mul_sq_add_two_mul_sq_rpow_le {a b a' b' c : ℝ≥0∞} (ha : a' ≤ a + c)
    (hb : b' ≤ b + c) :
    (2 * a' ^ 2 + 2 * b' ^ 2) ^ (1 / 2 : ℝ) ≤ (2 * a ^ 2 + 2 * b ^ 2) ^ (1 / 2 : ℝ) + 2 * c := by
  have key := ENNReal.Lp_add_le Finset.univ ![a, b] ![c, c] (p := 2) one_le_two
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.rpow_two] at key
  have h2 : ∀ z : ℝ≥0∞, (2 * z) ^ (1 / 2 : ℝ) = 2 ^ (1 / 2 : ℝ) * z ^ (1 / 2 : ℝ) := fun z ↦
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  have hc : 2 ^ (1 / 2 : ℝ) * (c ^ 2 + c ^ 2) ^ (1 / 2 : ℝ) = 2 * c := by
    rw [← h2, ← two_mul, ← mul_assoc, show (2 : ℝ≥0∞) * 2 * c ^ 2 = (2 * c) ^ 2 by ring,
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  calc (2 * a' ^ 2 + 2 * b' ^ 2) ^ (1 / 2 : ℝ)
      ≤ (2 * (a + c) ^ 2 + 2 * (b + c) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = 2 ^ (1 / 2 : ℝ) * ((a + c) ^ 2 + (b + c) ^ 2) ^ (1 / 2 : ℝ) := by rw [← mul_add, h2]
    _ ≤ 2 ^ (1 / 2 : ℝ) * ((a ^ 2 + b ^ 2) ^ (1 / 2 : ℝ) + (c ^ 2 + c ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = (2 * a ^ 2 + 2 * b ^ 2) ^ (1 / 2 : ℝ) + 2 * c := by rw [mul_add, hc, ← h2, mul_add]

/-- A translate of `A` plus half the time integral, from `0` to `t`, of translates of the slices of
`G` has `L²` norm at most `‖A‖₂ + (1 / 2) ∫_{Ι 0 t} ‖G(s)‖₂ ds`. -/
private theorem eLpNorm_comp_add_add_smul_intervalIntegral_le {A : ℝ → H} {G : ℝ → ℝ → H}
    (hG : Continuous (uncurry G)) {c : ℝ → ℝ} (hc : Continuous c) (a t : ℝ) :
    eLpNorm (fun x ↦ A (x + a) + (2 : ℝ)⁻¹ • ∫ s in 0..t, G s (x + c s)) 2 volume ≤
      eLpNorm A 2 volume + 2⁻¹ * ∫⁻ s in Ι 0 t, eLpNorm (G s) 2 volume := by
  have hGc : Continuous (uncurry fun x s ↦ G s (x + c s)) :=
    hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1 + c p.2))
  calc eLpNorm (fun x ↦ A (x + a) + (2 : ℝ)⁻¹ • ∫ s in 0..t, G s (x + c s)) 2 volume
      ≤ eLpNorm (fun x ↦ A (x + a)) 2 volume +
          eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • ∫ s in 0..t, G s (x + c s)) 2 volume :=
        eLpNorm_add_le (f := fun x ↦ A (x + a))
          (g := fun x ↦ (2 : ℝ)⁻¹ • ∫ s in 0..t, G s (x + c s)) one_le_two
    _ = eLpNorm A 2 volume +
          ‖(2 : ℝ)⁻¹‖ₑ * eLpNorm (fun x ↦ ∫ s in 0..t, G s (x + c s)) 2 volume := by
        rw [eLpNorm_comp_add_right]
        exact congrArg _ (eLpNorm_const_smul _ (fun x ↦ ∫ s in 0..t, G s (x + c s)) 2 volume)
    _ ≤ eLpNorm A 2 volume +
          ‖(2 : ℝ)⁻¹‖ₑ * ∫⁻ s in Ι 0 t, eLpNorm (fun x ↦ G s (x + c s)) 2 volume := by
        gcongr
        exact eLpNorm_intervalIntegral_le_lintegral_eLpNorm hGc.aestronglyMeasurable
          (fun s ↦ hGc.comp (Continuous.prodMk_left s)) one_le_two
    _ = eLpNorm A 2 volume + 2⁻¹ * ∫⁻ s in Ι 0 t, eLpNorm (G s) 2 volume := by
        simp [eLpNorm_comp_add_right]

variable [CompleteSpace H]

/-- The energy of a `C²` solution of `∂ₜ²u = ∂ₓ²u + G` is `2 ‖P(t)‖₂² + 2 ‖Q(t)‖₂²`, where
`P = (∂ₜu + ∂ₓu) / 2` and `Q = (∂ₜu - ∂ₓu) / 2` are given by d'Alembert's and Duhamel's formulas
as translates of their initial values plus integrals of `G / 2` along the characteristics. -/
private theorem lintegral_enorm_deriv_sq_add_enorm_deriv_sq_eq_characteristic {u G : ℝ → ℝ → H}
    (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x)
    (t : ℝ) :
    ∫⁻ x, (‖deriv (fun s ↦ u s x) t‖ₑ ^ 2 + ‖deriv (u t) x‖ₑ ^ 2) =
      2 * eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • (deriv (u 0) (x + t) + deriv (fun s ↦ u s (x + t)) 0) +
        (2 : ℝ)⁻¹ • ∫ s in 0..t, G s (x + (t - s))) 2 volume ^ 2 +
      2 * eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • (deriv (fun s ↦ u s (x + -t)) 0 - deriv (u 0) (x + -t)) +
        (2 : ℝ)⁻¹ • ∫ s in 0..t, G s (x + -(t - s))) 2 volume ^ 2 := by
  have hG := continuous_uncurry_of_deriv_deriv_eq_add hu hwave
  set f := u 0
  set g : ℝ → H := fun y ↦ deriv (fun s ↦ u s y) 0
  have hg : Continuous g := continuous_deriv_time hu 0
  have hf : ContDiff ℝ 1 f := (hu.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hf' : Continuous (deriv f) := hf.continuous_deriv_one
  have hfd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hrep (t x : ℝ) : u t x = dAlembert f g t x + dAlembertDuhamel G t x :=
    eq_dAlembert_add_dAlembertDuhamel_of_deriv_deriv_eq hu hwave t x
  set P : ℝ → H := fun x ↦ (2 : ℝ)⁻¹ • (deriv f (x + t) + g (x + t)) +
    (2 : ℝ)⁻¹ • ∫ s in 0..t, G s (x + (t - s))
  set Q : ℝ → H := fun x ↦ (2 : ℝ)⁻¹ • (g (x + -t) - deriv f (x + -t)) +
    (2 : ℝ)⁻¹ • ∫ s in 0..t, G s (x + -(t - s))
  -- `∂ₜu = P + Q` and `∂ₓu = P - Q`.
  have hderiv (x : ℝ) : deriv (fun s ↦ u s x) t = P x + Q x ∧ deriv (u t) x = P x - Q x := by
    have hp : IntervalIntegrable (fun s ↦ G s (x + (t - s))) volume 0 t :=
      (hG.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, x + (t - s)))).intervalIntegrable _ _
    have hm : IntervalIntegrable (fun s ↦ G s (x - (t - s))) volume 0 t :=
      (hG.comp (by fun_prop : Continuous fun s : ℝ ↦ (s, x - (t - s)))).intervalIntegrable _ _
    rw [show (fun s ↦ u s x) = fun s ↦ dAlembert f g s x + dAlembertDuhamel G s x from
        funext fun s ↦ hrep s x,
      show u t = fun y ↦ dAlembert f g t y + dAlembertDuhamel G t y from funext (hrep t)]
    refine ⟨((hasDerivAt_dAlembert_time hfd hg t x).add
      (hasDerivAt_dAlembertDuhamel_time hG t x)).deriv.trans ?_,
      ((hasDerivAt_dAlembert_space hfd hg t x).add
        (hasDerivAt_dAlembertDuhamel_space hG t x)).deriv.trans ?_⟩
    · rw [integral_add hp hm]
      simp only [P, Q, ← sub_eq_add_neg]
      module
    · rw [integral_sub hp hm]
      simp only [P, Q, ← sub_eq_add_neg]
      module
  have hPc : Continuous P := by
    have := continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun x s ↦ G s (x + (t - s)))
      (hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1 + (t - p.2)))) 0 t
    exact (((hf'.add hg).const_smul _).comp (continuous_id.add continuous_const)).add
      (this.const_smul _)
  have hQc : Continuous Q := by
    have := continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun x s ↦ G s (x + -(t - s)))
      (hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1 + -(t - p.2)))) 0 t
    exact (((hg.sub hf').const_smul _).comp (continuous_id.add continuous_const)).add
      (this.const_smul _)
  rw [← lintegral_enorm_add_sq_add_enorm_sub_sq hPc.aestronglyMeasurable
    hQc.aestronglyMeasurable]
  exact lintegral_congr fun x ↦ by rw [(hderiv x).1, (hderiv x).2]

/-- **The energy inequality for the forced wave equation on the line.** For a `C²` solution `u`
of `∂ₜ²u = ∂ₓ²u + G` with values in a real Hilbert space, the energy
`E(t) = ∫ ‖∂ₜu(t, x)‖² + ‖∂ₓu(t, x)‖² dx` satisfies
`E(t)^{1/2} ≤ E(0)^{1/2} + ∫_{Ι 0 t} ‖G(s)‖₂ ds`. The inequality holds in `ℝ≥0∞`, so solutions
of infinite energy are included. -/
theorem lintegral_enorm_deriv_sq_add_enorm_deriv_sq_rpow_le {u G : ℝ → ℝ → H}
    (hu : ContDiff ℝ 2 (uncurry u))
    (hwave : ∀ t x, deriv (fun s ↦ deriv (fun r ↦ u r x) s) t = deriv (deriv (u t)) x + G t x)
    (t : ℝ) :
    (∫⁻ x, (‖deriv (fun s ↦ u s x) t‖ₑ ^ 2 + ‖deriv (u t) x‖ₑ ^ 2)) ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, (‖deriv (fun s ↦ u s x) 0‖ₑ ^ 2 + ‖deriv (u 0) x‖ₑ ^ 2)) ^ (1 / 2 : ℝ) +
        ∫⁻ s in Ι 0 t, eLpNorm (G s) 2 volume := by
  have hG := continuous_uncurry_of_deriv_deriv_eq_add hu hwave
  have hE := lintegral_enorm_deriv_sq_add_enorm_deriv_sq_eq_characteristic hu hwave
  have hE0 := hE 0
  simp only [add_zero, neg_zero, integral_same, smul_zero] at hE0
  have hI : 2 * (2⁻¹ * ∫⁻ s in Ι 0 t, eLpNorm (G s) 2 volume) =
      ∫⁻ s in Ι 0 t, eLpNorm (G s) 2 volume :=
    ENNReal.mul_inv_cancel_left two_ne_zero ENNReal.ofNat_ne_top
  rw [hE t, hE0, ← hI]
  exact two_mul_sq_add_two_mul_sq_rpow_le
    (eLpNorm_comp_add_add_smul_intervalIntegral_le
      (A := fun z ↦ (2 : ℝ)⁻¹ • (deriv (u 0) z + deriv (fun s ↦ u s z) 0)) hG
      (c := fun s ↦ t - s) (by fun_prop) t t)
    (eLpNorm_comp_add_add_smul_intervalIntegral_le
      (A := fun z ↦ (2 : ℝ)⁻¹ • (deriv (fun s ↦ u s z) 0 - deriv (u 0) z)) hG
      (c := fun s ↦ -(t - s)) (by fun_prop) (-t) t)

end Energy

end PDE

end TauCeti
