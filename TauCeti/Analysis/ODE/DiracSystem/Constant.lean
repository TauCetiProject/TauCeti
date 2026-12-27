/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.Basic
import TauCeti.Analysis.ODE.Propagator.CoshSinh

/-!
# The fundamental matrix of a constant potential

For the constant potential `q = c` and a spectral parameter `z`, the Dirac coefficient `K`
(`TauCeti.diracCoeff`) is constant in time (`TauCeti.diracCoeff_const_apply`), so the fundamental
matrix is the propagator of the constant coefficient `K`
(`TauCeti.toEuclideanCLM_diracFundamentalMatrix_const`). Since `K² = |c|² - z²`
(`TauCeti.diracCoeff_mul_self`), for `κ ≠ 0` with `κ² = |c|² - z²` the fundamental matrix is
`M_c(t, z) = cosh(tκ) + (sinh(tκ) / κ) K` (`TauCeti.diracFundamentalMatrix_const`), and for
`z² = |c|²` it is `1 + t K` (`TauCeti.diracFundamentalMatrix_const_of_sq_eq`). At `z = 0` and
`κ = |c|` this is `M_c(t, 0) = cosh(t|c|) + (sinh(t|c|) / |c|) K` with
`K = [[Re c, -Im c], [-Im c, -Re c]]` (`TauCeti.diracFundamentalMatrix_const_zero`). For a real
constant `c` the four entries of `M_c(t, z)` are written out in
`TauCeti.diracFundamentalMatrix_ofReal_const_apply_zero_zero` and its three siblings.
-/

public section

open Complex Matrix

namespace TauCeti

/-- For a constant potential the fundamental matrix is the propagator of the constant Dirac
coefficient. -/
theorem toEuclideanCLM_diracFundamentalMatrix_const (c z : ℂ) (t : ℝ) :
    toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracFundamentalMatrix (fun _ ↦ c) t z) =
      propagator (fun _ ↦ toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diracCoeff (fun _ ↦ c) z 0))
        t 0 := by
  rw [toEuclideanCLM_diracFundamentalMatrix]
  exact congrArg (propagator · t 0) (funext fun s ↦ by rw [diracCoeff_const_apply])

/-- **The fundamental matrix of a constant potential.** If `κ ≠ 0` and `κ² = |c|² - z²`, then
`M_c(t, z) = cosh(tκ) + (sinh(tκ) / κ) K` for the constant Dirac coefficient `K`. -/
theorem diracFundamentalMatrix_const (c z : ℂ) {κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (‖c‖ : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ c) t z =
      cosh (t * κ) • 1 + (sinh (t * κ) / κ) • diracCoeff (fun _ ↦ c) z 0 := by
  apply EquivLike.injective (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  rw [toEuclideanCLM_diracFundamentalMatrix_const, propagator_const_eq_ccosh_add_csinh hκ
    (by rw [← map_mul, diracCoeff_mul_self, hκ2, map_smul, map_one]), sub_zero]
  simp only [map_add, map_smul, map_one]

/-- **The fundamental matrix of a constant potential at `z² = |c|²`.** Then the Dirac coefficient
`K` squares to zero and `M_c(t, z) = 1 + t K`. -/
theorem diracFundamentalMatrix_const_of_sq_eq (c z : ℂ) (hz : z ^ 2 = (‖c‖ : ℂ) ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ c) t z = 1 + (t : ℂ) • diracCoeff (fun _ ↦ c) z 0 := by
  apply EquivLike.injective (toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  rw [toEuclideanCLM_diracFundamentalMatrix_const,
    propagator_const_eq_one_add_of_mul_self_eq_zero
      (by rw [← map_mul, diracCoeff_mul_self, hz, sub_self, zero_smul, map_zero]), sub_zero]
  simp only [map_add, map_smul, map_one, RCLike.ofReal_eq_complex_ofReal]

/-- `TauCeti.diracFundamentalMatrix_const` for a real constant `c`, with `κ² = c² - z²`. -/
private theorem diracFundamentalMatrix_ofReal_const {c : ℝ} {z κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ (c : ℂ)) t z =
      cosh (t * κ) • 1 + (sinh (t * κ) / κ) • diracCoeff (fun _ ↦ (c : ℂ)) z 0 := by
  refine diracFundamentalMatrix_const _ _ hκ ?_ t
  rw [hκ2, norm_real, Real.norm_eq_abs, ← ofReal_pow |c|, sq_abs, ofReal_pow]

/-- **The `(0, 0)` entry for a real constant potential.** For a real constant `c`, `κ ≠ 0` and
`κ² = c² - z²`, `M_c(t, z)₀₀ = cosh(tκ) + (sinh(tκ) / κ) c`. -/
theorem diracFundamentalMatrix_ofReal_const_apply_zero_zero {c : ℝ} {z κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ (c : ℂ)) t z 0 0 = cosh (t * κ) + sinh (t * κ) / κ * c := by
  simp [diracFundamentalMatrix_ofReal_const hκ hκ2, diracCoeff_def]

/-- **The `(1, 0)` entry for a real constant potential.** For a real constant `c`, `κ ≠ 0` and
`κ² = c² - z²`, `M_c(t, z)₁₀ = (sinh(tκ) / κ) z`. -/
theorem diracFundamentalMatrix_ofReal_const_apply_one_zero {c : ℝ} {z κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ (c : ℂ)) t z 1 0 = sinh (t * κ) / κ * z := by
  simp [diracFundamentalMatrix_ofReal_const hκ hκ2, diracCoeff_def]

/-- **The `(0, 1)` entry for a real constant potential.** For a real constant `c`, `κ ≠ 0` and
`κ² = c² - z²`, `M_c(t, z)₀₁ = -(sinh(tκ) / κ) z`. -/
theorem diracFundamentalMatrix_ofReal_const_apply_zero_one {c : ℝ} {z κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ (c : ℂ)) t z 0 1 = -(sinh (t * κ) / κ * z) := by
  simp [diracFundamentalMatrix_ofReal_const hκ hκ2, diracCoeff_def]

/-- **The `(1, 1)` entry for a real constant potential.** For a real constant `c`, `κ ≠ 0` and
`κ² = c² - z²`, `M_c(t, z)₁₁ = cosh(tκ) - (sinh(tκ) / κ) c`. -/
theorem diracFundamentalMatrix_ofReal_const_apply_one_one {c : ℝ} {z κ : ℂ} (hκ : κ ≠ 0)
    (hκ2 : κ ^ 2 = (c : ℂ) ^ 2 - z ^ 2) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ (c : ℂ)) t z 1 1 = cosh (t * κ) - sinh (t * κ) / κ * c := by
  simp [diracFundamentalMatrix_ofReal_const hκ hκ2, diracCoeff_def, sub_eq_add_neg]

/-- **A constant potential at `z = 0`.** For a constant `c`,
`M_c(t, 0) = cosh(t|c|) + (sinh(t|c|)/|c|) Ω Q_c`, with
`Ω Q_c = [[Re c, -Im c], [-Im c, -Re c]]`; for `c = 0` both sides are `1`. -/
theorem diracFundamentalMatrix_const_zero (c : ℂ) (t : ℝ) :
    diracFundamentalMatrix (fun _ ↦ c) t 0 =
      (Real.cosh (t * ‖c‖) : ℂ) • 1 + ((Real.sinh (t * ‖c‖) / ‖c‖ : ℝ) : ℂ) •
        !![(c.re : ℂ), -(c.im : ℂ); -(c.im : ℂ), -(c.re : ℂ)] := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [← Pi.zero_def, diracFundamentalMatrix_zero_potential, ← Matrix.one_fin_two]
  rw [diracFundamentalMatrix_const c 0 (κ := ‖c‖) (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    (by ring), diracCoeff_const_zero]
  norm_cast

end TauCeti
