/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative

/-!
# Symmetric squares of second-order modular differential equations

The products of two solutions of one monic second-order Serre equation satisfy an explicit
monic third-order equation.  The determinant of the three product rows is twice the cube of the
original two-solution Wronskian.  All derivatives below are the native scalar Serre derivative.
-/

public section
noncomputable section

open Filter UpperHalfPlane Derivative EisensteinSeries
open scoped Manifold Matrix MatrixGroups ModularForm Topology

namespace TauCeti.ModularCovariantDifferentialEquations

/-- The weight-two coefficient of the symmetric-square equation. -/
def symmetricSquareCoeffTwo (b₁ : ℍ → ℂ) : ℍ → ℂ :=
  fun τ => 3 * b₁ τ

/-- The weight-four coefficient of the symmetric-square equation. -/
def symmetricSquareCoeffOne (b₁ b₀ : ℍ → ℂ) : ℍ → ℂ :=
  fun τ => serreDerivative 2 b₁ τ + 2 * b₁ τ ^ 2 + 4 * b₀ τ

/-- The weight-six coefficient of the symmetric-square equation. -/
def symmetricSquareCoeffZero (b₁ b₀ : ℍ → ℂ) : ℍ → ℂ :=
  fun τ => 2 * serreDerivative 4 b₀ τ + 4 * b₁ τ * b₀ τ

/-- The actual cusp constant of the weight-four symmetric-square coefficient. -/
theorem tendsto_symmetricSquareCoeffOne_atImInfty {b₁ b₀ : ℍ → ℂ} {c₁ c₀ : ℂ}
    (holo_b₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) b₁)
    (hb₁ : Tendsto b₁ atImInfty (𝓝 c₁)) (hb₀ : Tendsto b₀ atImInfty (𝓝 c₀)) :
    Tendsto (symmetricSquareCoeffOne b₁ b₀) atImInfty
      (𝓝 (-c₁ / 6 + 2 * c₁ ^ 2 + 4 * c₀)) := by
  have hD : Tendsto (normalizedDerivOfComplex b₁) atImInfty (𝓝 0) :=
    isZeroAtImInfty_normalizedDerivOfComplex holo_b₁ (hb₁.isBigO_one ℝ)
  have hSerre : Tendsto (serreDerivative 2 b₁) atImInfty (𝓝 (-c₁ / 6)) := by
    have hlim := hD.sub ((tendsto_E2_atImInfty.const_mul ((2 : ℂ) * 12⁻¹)).mul hb₁)
    convert hlim using 1
    · funext τ
      simp only [serreDerivative_apply]
    · norm_num [div_eq_mul_inv]
      ring
  have hlim := hSerre.add ((hb₁.mul hb₁).const_mul 2) |>.add (hb₀.const_mul 4)
  convert hlim using 1
  · funext τ
    simp only [symmetricSquareCoeffOne]
    ring
  · congr 1
    ring

/-- The actual cusp constant of the weight-six symmetric-square coefficient. -/
theorem tendsto_symmetricSquareCoeffZero_atImInfty {b₁ b₀ : ℍ → ℂ} {c₁ c₀ : ℂ}
    (holo_b₀ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) b₀)
    (hb₁ : Tendsto b₁ atImInfty (𝓝 c₁)) (hb₀ : Tendsto b₀ atImInfty (𝓝 c₀)) :
    Tendsto (symmetricSquareCoeffZero b₁ b₀) atImInfty
      (𝓝 (-2 / 3 * c₀ + 4 * c₁ * c₀)) := by
  have hD : Tendsto (normalizedDerivOfComplex b₀) atImInfty (𝓝 0) :=
    isZeroAtImInfty_normalizedDerivOfComplex holo_b₀ (hb₀.isBigO_one ℝ)
  have hSerre : Tendsto (serreDerivative 4 b₀) atImInfty (𝓝 (-c₀ / 3)) := by
    have hlim := hD.sub ((tendsto_E2_atImInfty.const_mul ((4 : ℂ) * 12⁻¹)).mul hb₀)
    convert hlim using 1
    · funext τ
      simp only [serreDerivative_apply]
    · norm_num [div_eq_mul_inv]
      ring
  have hlim := (hSerre.const_mul 2).add ((hb₁.mul hb₀).const_mul 4)
  convert hlim using 1
  · funext τ
    simp only [symmetricSquareCoeffZero]
    ring
  · congr 1
    ring

/-- The monic third-order operator attached to a second-order Serre equation. -/
def symmetricSquareOperator (k : ℤ) (b₁ b₀ u : ℍ → ℂ) : ℍ → ℂ :=
  fun τ =>
    serreDerivative (2 * (k : ℂ) + 4)
        (serreDerivative (2 * (k : ℂ) + 2) (serreDerivative (2 * (k : ℂ)) u)) τ +
      symmetricSquareCoeffTwo b₁ τ *
        serreDerivative (2 * (k : ℂ) + 2) (serreDerivative (2 * (k : ℂ)) u) τ +
      symmetricSquareCoeffOne b₁ b₀ τ * serreDerivative (2 * (k : ℂ)) u τ +
      symmetricSquareCoeffZero b₁ b₀ τ * u τ

/-- A holomorphic function satisfying the supplied monic second-order Serre equation. -/
def IsSecondOrderSerreSolution (k : ℤ) (b₁ b₀ f : ℍ → ℂ) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f ∧
    ∀ τ, serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) f) τ +
      b₁ τ * serreDerivative (k : ℂ) f τ + b₀ τ * f τ = 0

private theorem productJet_two (k : ℤ) {f g : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) g) :
    serreDerivative (2 * (k : ℂ) + 2)
        (serreDerivative (2 * (k : ℂ)) (f * g)) =
      serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) f) * g +
        (2 : ℂ) • (serreDerivative (k : ℂ) f * serreDerivative (k : ℂ) g) +
        f * serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) g) := by
  have hdf := serreDerivative_mdifferentiable (k : ℂ) hf
  have hdg := serreDerivative_mdifferentiable (k : ℂ) hg
  rw [show 2 * (k : ℂ) = (k : ℂ) + k by ring,
    serreDerivative_mul (k : ℂ) (k : ℂ) hf hg]
  rw [serreDerivative_add _ (hdf.mul hg) (hf.mul hdg)]
  rw [show (k : ℂ) + k + 2 = ((k : ℂ) + 2) + k by ring,
    serreDerivative_mul _ _ hdf hg]
  rw [show ((k : ℂ) + 2) + k = (k : ℂ) + ((k : ℂ) + 2) by ring,
    serreDerivative_mul _ _ hf hdg]
  ext τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem productJet_three (k : ℤ) {f g : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) g) :
    serreDerivative (2 * (k : ℂ) + 4)
        (serreDerivative (2 * (k : ℂ) + 2)
          (serreDerivative (2 * (k : ℂ)) (f * g))) =
      serreDerivative ((k : ℂ) + 4)
          (serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) f)) * g +
        (3 : ℂ) • (serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) f) *
          serreDerivative (k : ℂ) g) +
        (3 : ℂ) • (serreDerivative (k : ℂ) f *
          serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) g)) +
        f * serreDerivative ((k : ℂ) + 4)
          (serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) g)) := by
  have hdf := serreDerivative_mdifferentiable (k : ℂ) hf
  have hdg := serreDerivative_mdifferentiable (k : ℂ) hg
  have hddf := serreDerivative_mdifferentiable ((k : ℂ) + 2) hdf
  have hddg := serreDerivative_mdifferentiable ((k : ℂ) + 2) hdg
  rw [productJet_two k hf hg]
  rw [serreDerivative_add _ ((hddf.mul hg).add ((hdf.mul hdg).const_smul 2))
    (hf.mul hddg)]
  rw [serreDerivative_add _ (hddf.mul hg) ((hdf.mul hdg).const_smul 2)]
  rw [show 2 * (k : ℂ) + 4 = ((k : ℂ) + 4) + k by ring,
    serreDerivative_mul _ _ hddf hg]
  rw [serreDerivative_smul _ _ (hdf.mul hdg)]
  rw [show ((k : ℂ) + 4) + k = ((k : ℂ) + 2) + ((k : ℂ) + 2) by ring,
    serreDerivative_mul _ _ hdf hdg]
  rw [show ((k : ℂ) + 2) + ((k : ℂ) + 2) = (k : ℂ) + ((k : ℂ) + 4) by ring,
    serreDerivative_mul _ _ hf hddg]
  ext τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem solutionJet_two (k : ℤ) {b₁ b₀ f : ℍ → ℂ}
    (hf : IsSecondOrderSerreSolution k b₁ b₀ f) :
    serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) f) =
      -(b₁ * serreDerivative (k : ℂ) f + b₀ * f) := by
  ext τ
  have h := hf.2 τ
  change serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) f) τ =
    -(b₁ τ * serreDerivative (k : ℂ) f τ + b₀ τ * f τ)
  linear_combination h

private theorem solutionJet_three (k : ℤ) {b₁ b₀ f : ℍ → ℂ}
    (hb₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) b₁)
    (hb₀ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) b₀)
    (hf : IsSecondOrderSerreSolution k b₁ b₀ f) :
    serreDerivative ((k : ℂ) + 4)
        (serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) f)) =
      -(serreDerivative 2 b₁ * serreDerivative (k : ℂ) f +
        b₁ * serreDerivative ((k : ℂ) + 2) (serreDerivative (k : ℂ) f) +
        serreDerivative 4 b₀ * f + b₀ * serreDerivative (k : ℂ) f) := by
  have hdf := serreDerivative_mdifferentiable (k : ℂ) hf.1
  conv_lhs => rw [solutionJet_two k hf]
  have hneg : -(b₁ * serreDerivative (k : ℂ) f + b₀ * f) =
      (-1 : ℂ) • (b₁ * serreDerivative (k : ℂ) f + b₀ * f) := by
    ext τ
    simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  rw [hneg]
  rw [serreDerivative_smul _ (-1) ((hb₁.mul hdf).add (hb₀.mul hf.1))]
  simp only [neg_one_smul]
  rw [serreDerivative_add _ (hb₁.mul hdf) (hb₀.mul hf.1)]
  rw [show (k : ℂ) + 4 = 2 + ((k : ℂ) + 2) by ring,
    serreDerivative_mul _ _ hb₁ hdf]
  rw [show 2 + ((k : ℂ) + 2) = 4 + k by ring, serreDerivative_mul _ _ hb₀ hf.1]
  ext τ
  simp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply]
  ring

/-- The product of any two solutions satisfies the exact symmetric-square third-order equation. -/
theorem symmetricSquareOperator_mul_eq_zero (k : ℤ) {b₁ b₀ f g : ℍ → ℂ}
    (hb₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) b₁)
    (hb₀ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) b₀)
    (hf : IsSecondOrderSerreSolution k b₁ b₀ f)
    (hg : IsSecondOrderSerreSolution k b₁ b₀ g) :
    symmetricSquareOperator k b₁ b₀ (f * g) = 0 := by
  let df := serreDerivative (k : ℂ) f
  let dg := serreDerivative (k : ℂ) g
  let ddf := serreDerivative ((k : ℂ) + 2) df
  let ddg := serreDerivative ((k : ℂ) + 2) dg
  let dddf := serreDerivative ((k : ℂ) + 4) ddf
  let dddg := serreDerivative ((k : ℂ) + 4) ddg
  have hf₂ : ddf = -(b₁ * df + b₀ * f) := by
    simpa only [df, ddf] using solutionJet_two k hf
  have hg₂ : ddg = -(b₁ * dg + b₀ * g) := by
    simpa only [dg, ddg] using solutionJet_two k hg
  have hf₃ : dddf = -(serreDerivative 2 b₁ * df + b₁ * ddf +
      serreDerivative 4 b₀ * f + b₀ * df) := by
    simpa only [df, ddf, dddf] using solutionJet_three k hb₁ hb₀ hf
  have hg₃ : dddg = -(serreDerivative 2 b₁ * dg + b₁ * ddg +
      serreDerivative 4 b₀ * g + b₀ * dg) := by
    simpa only [dg, ddg, dddg] using solutionJet_three k hb₁ hb₀ hg
  ext τ
  change serreDerivative (2 * (k : ℂ) + 4)
      (serreDerivative (2 * (k : ℂ) + 2) (serreDerivative (2 * (k : ℂ)) (f * g))) τ +
        symmetricSquareCoeffTwo b₁ τ *
          serreDerivative (2 * (k : ℂ) + 2) (serreDerivative (2 * (k : ℂ)) (f * g)) τ +
        symmetricSquareCoeffOne b₁ b₀ τ * serreDerivative (2 * (k : ℂ)) (f * g) τ +
        symmetricSquareCoeffZero b₁ b₀ τ * (f * g) τ = 0
  rw [show serreDerivative (2 * (k : ℂ) + 4)
      (serreDerivative (2 * (k : ℂ) + 2) (serreDerivative (2 * (k : ℂ)) (f * g))) =
        dddf * g + (3 : ℂ) • (ddf * dg) + (3 : ℂ) • (df * ddg) + f * dddg by
      simpa only [df, dg, ddf, ddg, dddf, dddg] using productJet_three k hf.1 hg.1]
  rw [show serreDerivative (2 * (k : ℂ) + 2) (serreDerivative (2 * (k : ℂ)) (f * g)) =
      ddf * g + (2 : ℂ) • (df * dg) + f * ddg by
      simpa only [df, dg, ddf, ddg] using productJet_two k hf.1 hg.1]
  rw [show serreDerivative (2 * (k : ℂ)) (f * g) = df * g + f * dg by
      rw [show 2 * (k : ℂ) = (k : ℂ) + k by ring]
      simpa only [df, dg] using serreDerivative_mul (k : ℂ) (k : ℂ) hf.1 hg.1]
  have hf₂τ := congrFun hf₂ τ
  have hg₂τ := congrFun hg₂ τ
  have hf₃τ := congrFun hf₃ τ
  have hg₃τ := congrFun hg₃ τ
  simp only [symmetricSquareCoeffTwo, symmetricSquareCoeffOne, symmetricSquareCoeffZero,
    Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hf₂τ hg₂τ hf₃τ hg₃τ ⊢
  rw [hf₃τ, hg₃τ, hf₂τ, hg₂τ]
  ring

/-- The square of a solution satisfies the symmetric-square equation, without independence. -/
theorem symmetricSquareOperator_sq_eq_zero (k : ℤ) {b₁ b₀ f : ℍ → ℂ}
    (hb₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) b₁)
    (hb₀ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) b₀)
    (hf : IsSecondOrderSerreSolution k b₁ b₀ f) :
    symmetricSquareOperator k b₁ b₀ (f * f) = 0 :=
  symmetricSquareOperator_mul_eq_zero k hb₁ hb₀ hf hf

/-- The two-row covariant Wronskian of a pair of functions. -/
def secondOrderWronskian (k : ℤ) (f g : ℍ → ℂ) : ℍ → ℂ :=
  fun τ => f τ * serreDerivative (k : ℂ) g τ -
    g τ * serreDerivative (k : ℂ) f τ

/-- The three product rows and their first two actual covariant jets. -/
def symmetricSquareJetMatrix (k : ℤ) (f g : ℍ → ℂ) (τ : ℍ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![f τ * f τ,
      serreDerivative (2 * (k : ℂ)) (f * f) τ,
      serreDerivative (2 * (k : ℂ) + 2) (serreDerivative (2 * (k : ℂ)) (f * f)) τ],
    ![f τ * g τ,
      serreDerivative (2 * (k : ℂ)) (f * g) τ,
      serreDerivative (2 * (k : ℂ) + 2) (serreDerivative (2 * (k : ℂ)) (f * g)) τ],
    ![g τ * g τ,
      serreDerivative (2 * (k : ℂ)) (g * g) τ,
      serreDerivative (2 * (k : ℂ) + 2) (serreDerivative (2 * (k : ℂ)) (g * g)) τ]]

/-- The rank-three product-jet determinant is twice the cube of the original Wronskian. -/
theorem det_symmetricSquareJetMatrix (k : ℤ) {f g : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) g) (τ : ℍ) :
    Matrix.det (symmetricSquareJetMatrix k f g τ) =
      2 * secondOrderWronskian k f g τ ^ 3 := by
  have hff₁ : serreDerivative (2 * (k : ℂ)) (f * f) τ =
      (serreDerivative (k : ℂ) f * f + f * serreDerivative (k : ℂ) f) τ := by
    rw [show 2 * (k : ℂ) = (k : ℂ) + k by ring]
    exact congrFun (serreDerivative_mul (k : ℂ) (k : ℂ) hf hf) τ
  have hfg₁ : serreDerivative (2 * (k : ℂ)) (f * g) τ =
      (serreDerivative (k : ℂ) f * g + f * serreDerivative (k : ℂ) g) τ := by
    rw [show 2 * (k : ℂ) = (k : ℂ) + k by ring]
    exact congrFun (serreDerivative_mul (k : ℂ) (k : ℂ) hf hg) τ
  have hgg₁ : serreDerivative (2 * (k : ℂ)) (g * g) τ =
      (serreDerivative (k : ℂ) g * g + g * serreDerivative (k : ℂ) g) τ := by
    rw [show 2 * (k : ℂ) = (k : ℂ) + k by ring]
    exact congrFun (serreDerivative_mul (k : ℂ) (k : ℂ) hg hg) τ
  have hff₂ := congrFun (productJet_two k hf hf) τ
  have hfg₂ := congrFun (productJet_two k hf hg) τ
  have hgg₂ := congrFun (productJet_two k hg hg) τ
  rw [Matrix.det_fin_three]
  simp only [symmetricSquareJetMatrix, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
  rw [hff₁, hfg₁, hgg₁, hff₂, hfg₂, hgg₂]
  simp only [secondOrderWronskian, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Pointwise nonvanishing of the two-row and three-row determinants is equivalent. -/
theorem secondOrderWronskian_ne_zero_iff_det_ne_zero (k : ℤ) {f g : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) g) (τ : ℍ) :
    secondOrderWronskian k f g τ ≠ 0 ↔
      Matrix.det (symmetricSquareJetMatrix k f g τ) ≠ 0 := by
  rw [det_symmetricSquareJetMatrix k hf hg]
  simp

/-- The weight-two symmetric-square coefficient inherits the supplied scalar slash law. -/
theorem symmetricSquareCoeffTwo_slash {b₁ : ℍ → ℂ}
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hb₁ : (b₁ ∣[(2 : ℤ)] γ) = b₁) :
    (symmetricSquareCoeffTwo b₁ ∣[(2 : ℤ)] γ) = symmetricSquareCoeffTwo b₁ := by
  change (((3 : ℂ) • b₁) ∣[(2 : ℤ)] γ) = (3 : ℂ) • b₁
  rw [ModularForm.SL_smul_slash, hb₁]

/-- The weight-four symmetric-square coefficient inherits the supplied scalar slash laws. -/
theorem symmetricSquareCoeffOne_slash {b₁ b₀ : ℍ → ℂ}
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (holo_b₁ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) b₁)
    (hb₁ : (b₁ ∣[(2 : ℤ)] γ) = b₁) (hb₀ : (b₀ ∣[(4 : ℤ)] γ) = b₀) :
    (symmetricSquareCoeffOne b₁ b₀ ∣[(4 : ℤ)] γ) = symmetricSquareCoeffOne b₁ b₀ := by
  have hform : symmetricSquareCoeffOne b₁ b₀ =
      serreDerivative 2 b₁ + (2 : ℂ) • (b₁ * b₁) + (4 : ℂ) • b₀ := by
    ext τ
    simp only [symmetricSquareCoeffOne, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hder : (serreDerivative (2 : ℂ) b₁ ∣[(4 : ℤ)] γ) = serreDerivative 2 b₁ := by
    simpa using serreDerivative_slash_invariant (k := (2 : ℤ)) holo_b₁ hb₁
  have hmul : ((b₁ * b₁) ∣[(4 : ℤ)] γ) = b₁ * b₁ := by
    simpa using (ModularForm.mul_slash_SL2 2 2 γ b₁ b₁).trans
      (congrArg₂ (· * ·) hb₁ hb₁)
  rw [hform, SlashAction.add_slash, SlashAction.add_slash,
    ModularForm.SL_smul_slash, ModularForm.SL_smul_slash,
    hder, hmul, hb₀]

/-- The weight-six symmetric-square coefficient inherits the supplied scalar slash laws. -/
theorem symmetricSquareCoeffZero_slash {b₁ b₀ : ℍ → ℂ}
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (holo_b₀ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, ℂ) b₀)
    (hb₁ : (b₁ ∣[(2 : ℤ)] γ) = b₁) (hb₀ : (b₀ ∣[(4 : ℤ)] γ) = b₀) :
    (symmetricSquareCoeffZero b₁ b₀ ∣[(6 : ℤ)] γ) = symmetricSquareCoeffZero b₁ b₀ := by
  have hform : symmetricSquareCoeffZero b₁ b₀ =
      (2 : ℂ) • serreDerivative 4 b₀ + (4 : ℂ) • (b₁ * b₀) := by
    ext τ
    simp only [symmetricSquareCoeffZero, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hder : (serreDerivative (4 : ℂ) b₀ ∣[(6 : ℤ)] γ) = serreDerivative 4 b₀ := by
    simpa using serreDerivative_slash_invariant (k := (4 : ℤ)) holo_b₀ hb₀
  have hmul : ((b₁ * b₀) ∣[(6 : ℤ)] γ) = b₁ * b₀ := by
    simpa using (ModularForm.mul_slash_SL2 2 4 γ b₁ b₀).trans
      (congrArg₂ (· * ·) hb₁ hb₀)
  rw [hform, SlashAction.add_slash, ModularForm.SL_smul_slash,
    ModularForm.SL_smul_slash, hder, hmul]

/-- The explicit three product coordinates induced by a supplied two-coordinate transformation. -/
theorem productCoordinates_transform (a b c d x y : ℂ) :
    ((a * x + b * y) ^ 2,
      (a * x + b * y) * (c * x + d * y),
      (c * x + d * y) ^ 2) =
    (a ^ 2 * x ^ 2 + 2 * a * b * (x * y) + b ^ 2 * y ^ 2,
      a * c * x ^ 2 + (a * d + b * c) * (x * y) + b * d * y ^ 2,
      c ^ 2 * x ^ 2 + 2 * c * d * (x * y) + d ^ 2 * y ^ 2) := by
  apply Prod.ext
  · ring
  apply Prod.ext <;> ring

/-- The three product functions obey the symmetric-square slash transport law. -/
theorem productFunctions_slash_transform (k : ℤ) {f g : ℍ → ℂ}
    {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ} (a b c d : ℂ)
    (hf : (f ∣[k] γ) = a • f + b • g)
    (hg : (g ∣[k] γ) = c • f + d • g) :
    ((f * f) ∣[2 * k] γ) =
        a ^ 2 • (f * f) + (2 * a * b) • (f * g) + b ^ 2 • (g * g) ∧
      ((f * g) ∣[2 * k] γ) =
        (a * c) • (f * f) + (a * d + b * c) • (f * g) + (b * d) • (g * g) ∧
      ((g * g) ∣[2 * k] γ) =
        c ^ 2 • (f * f) + (2 * c * d) • (f * g) + d ^ 2 • (g * g) := by
  have hweight : 2 * k = k + k := by ring
  constructor
  · rw [hweight, ModularForm.mul_slash_SL2 k k γ f f, hf]
    ext τ
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · rw [hweight, ModularForm.mul_slash_SL2 k k γ f g, hf, hg]
    ext τ
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [hweight, ModularForm.mul_slash_SL2 k k γ g g, hg]
    ext τ
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The second-order cusp indicial polynomial after shifting by the initial Serre weight. -/
def secondOrderShiftedIndicial (b₁ b₀ X : ℂ) : ℂ :=
  X * (X - 1 / 6) + b₁ * X + b₀

/-- The symmetric-square third-order cusp indicial polynomial in the shifted coordinate. -/
def symmetricSquareShiftedIndicial (b₁ b₀ X : ℂ) : ℂ :=
  X * (X - 1 / 6) * (X - 1 / 3) +
    3 * b₁ * (X * (X - 1 / 6)) +
    (-b₁ / 6 + 2 * b₁ ^ 2 + 4 * b₀) * X +
    (-2 / 3 * b₀ + 4 * b₁ * b₀)

/-- The actual third-order indicial polynomial has roots twice each original root and their sum. -/
theorem symmetricSquareShiftedIndicial_factor (b₁ b₀ α β X : ℂ)
    (hsum : α + β = 1 / 6 - b₁) (hprod : α * β = b₀) :
    symmetricSquareShiftedIndicial b₁ b₀ X =
      (X - 2 * α) * (X - (α + β)) * (X - 2 * β) := by
  simp only [symmetricSquareShiftedIndicial]
  have hb₁ : b₁ = 1 / 6 - (α + β) := by linear_combination hsum
  rw [hb₁, ← hprod]
  ring

/-- In the repeated-root case all three symmetric-square roots coincide, with multiplicity three. -/
theorem symmetricSquareShiftedIndicial_repeated (b₁ b₀ α X : ℂ)
    (hsum : α + α = 1 / 6 - b₁) (hprod : α * α = b₀) :
    symmetricSquareShiftedIndicial b₁ b₀ X = (X - 2 * α) ^ 3 := by
  rw [symmetricSquareShiftedIndicial_factor b₁ b₀ α α X hsum hprod]
  ring

end TauCeti.ModularCovariantDifferentialEquations
