/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle.Spectrum

/-!
# Checks for the Laplacian of the circle and of its cyclic quotients

Concrete computations testing the sign and normalization conventions of the self-adjoint Laplacian
`Δ⁺ = -div grad` on `L²` of a closed manifold (`TauCeti.Manifold.SobolevH1.negLaplacian`), its
weak eigenspaces and its energy form `q(f, g) = ∫ ⟪grad f, grad g⟫`
(`TauCeti.Manifold.SobolevH1.dirichletForm`), on the round circle `S¹` and on its quotient
`S¹ / μ_d` by the rotations by `d`-th roots of unity (`TauCeti.CircleQuotient d`).

* **The constant mode.** The constant function `1` is the mode `k = 0`, and the Laplacian kills
  it: `Δ 1 = 0` (`smoothLaplaceBeltrami_circleFourierMode_re_zero`), and its energy is `0`
  (`dirichletForm_ofSmooth_one_one`).
* **The sign of the realization.** For the mode `cos (kx)`, both the energy-form eigenvalue and the
  operator eigenvalue are `k² ≥ 0`, not `-k²`
  (`TauCeti.dirichletForm_ofSmooth_circleFourierMode_self`,
  `TauCeti.toLp_ofSmooth_circleFourierMode_mem_ker_subScalar_negLaplacian`). For `k = 2`
  the energy of `cos (2x)` is `4` times its squared `L²` norm
  (`dirichletForm_ofSmooth_circleFourierMode_re_two`). In particular `1` is an eigenvalue of `Δ⁺`
  on the circle while `-1` is not (`one_mem_spectrum_negLaplacian_circle`,
  `neg_one_not_mem_spectrum_negLaplacian_circle`).
* **Invariant modes on the cyclic quotient.** The mode `z ^ k` descends to the quotient by the
  rotations by `d`-th roots of unity exactly when `d ∣ k`
  (`TauCeti.CircleQuotient.exists_comp_mk_eq_zpow_iff`), so `k = d j`; the first mode `z` does not
  descend for `d > 1` (`TauCeti.CircleQuotient.not_exists_comp_mk_eq_coe`). The invariant mode has
  the eigenvalue `d² j²` both on the circle and on the quotient
  (`sq_mul_sq_mem_spectrum_negLaplacian_circle_and_circleQuotient`). For `d = 2` and `j = 1`, the
  quotient is a circle of length `π` and its first nonconstant mode `cos (2x)` has eigenvalue `4`
  (`four_mem_spectrum_negLaplacian_circleQuotient_two`).
-/

public section

noncomputable section

open TauCeti TauCeti.Manifold
open scoped ContDiff Manifold TauCeti.RoundCircle

namespace TauCeti.CircleSpectrumExample

/-! ### The circle -/

/-- The constant mode `cos (0 x) = 1` is killed by the Laplacian of the circle: `Δ 1 = 0`. -/
theorem smoothLaplaceBeltrami_circleFourierMode_re_zero :
    smoothLaplaceBeltrami (𝓡 1) Circle (circleFourierMode Complex.reCLM 0) = 0 := by
  rw [Module.End.mem_eigenspace_iff.1 (circleFourierMode_mem_eigenspace Complex.reCLM 0)]
  simp

/-- The energy `∫ ‖grad 1‖²` of the constant function `1` on the circle is `0`. -/
theorem dirichletForm_ofSmooth_one_one :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth (1 : C^∞⟮𝓡 1, Circle; ℝ⟯))
        (SobolevH1.ofSmooth (1 : C^∞⟮𝓡 1, Circle; ℝ⟯)) = 0 :=
  SobolevH1.dirichletForm_ofSmooth_one _

/-- The energy of `cos (2x)` on the circle is `4` times its squared `L²` norm. -/
theorem dirichletForm_ofSmooth_circleFourierMode_re_two :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth (circleFourierMode Complex.reCLM 2))
        (SobolevH1.ofSmooth (circleFourierMode Complex.reCLM 2)) =
      4 * ‖SobolevH1.toLp (SobolevH1.ofSmooth (circleFourierMode Complex.reCLM 2))‖ ^ 2 := by
  rw [dirichletForm_ofSmooth_circleFourierMode_self]
  norm_num

/-- `1`, the eigenvalue of `cos x`, lies in the spectrum of the self-adjoint Laplacian `Δ⁺` of the
circle. -/
theorem one_mem_spectrum_negLaplacian_circle :
    (1 : ℝ) ∈ (SobolevH1.negLaplacian (𝓡 1) Circle).spectrum := by
  have h := sq_mem_spectrum_negLaplacian_circle 1
  rwa [Int.cast_one, one_pow] at h

/-- `-1` does not lie in the spectrum of the self-adjoint Laplacian `Δ⁺` of the circle: the
realization is the nonnegative Laplacian `-div grad`, not `div grad`. -/
theorem neg_one_not_mem_spectrum_negLaplacian_circle :
    (-1 : ℝ) ∉ (SobolevH1.negLaplacian (𝓡 1) Circle).spectrum := fun h ↦ by
  have := SobolevH1.spectrum_negLaplacian_subset_Ici h
  norm_num at this

/-! ### The cyclic quotients -/

/-- **The invariant mode of frequency `d j` has eigenvalue `d² j²` on both sides**: on the circle
and on its quotient by the rotations by `d`-th roots of unity. -/
theorem sq_mul_sq_mem_spectrum_negLaplacian_circle_and_circleQuotient (d : ℕ) [NeZero d]
    (j : ℤ) :
    ((d : ℝ) ^ 2 * j ^ 2) ∈ (SobolevH1.negLaplacian (𝓡 1) Circle).spectrum ∧
      ((d : ℝ) ^ 2 * j ^ 2) ∈ (SobolevH1.negLaplacian (𝓡 1) (CircleQuotient d)).spectrum := by
  have h : (((d * j : ℤ) : ℝ) ^ 2) = (d : ℝ) ^ 2 * j ^ 2 := by push_cast; ring
  exact ⟨h ▸ sq_mem_spectrum_negLaplacian_circle (d * j),
    CircleQuotient.sq_mul_sq_mem_spectrum_negLaplacian d j⟩

/-- On the quotient of the circle by the rotation by `π`, a circle of length `π`, the descended
mode `cos (2x)` gives the eigenvalue `4` of the self-adjoint Laplacian. -/
theorem four_mem_spectrum_negLaplacian_circleQuotient_two :
    (4 : ℝ) ∈ (SobolevH1.negLaplacian (𝓡 1) (CircleQuotient 2)).spectrum := by
  have h := CircleQuotient.sq_mul_sq_mem_spectrum_negLaplacian 2 1
  rwa [show ((2 : ℕ) : ℝ) ^ 2 * ((1 : ℤ) : ℝ) ^ 2 = 4 by norm_num] at h

end TauCeti.CircleSpectrumExample
