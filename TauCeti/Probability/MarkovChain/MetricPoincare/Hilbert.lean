/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Probability.MarkovChain.MetricPoincare.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Moments.Variance

/-!
# Poincaré constants for real and Hilbert space targets

For maps into the real line, the Poincaré constant `γ_2(Q, π; ℝ)` of a finite Markov chain, for the
squared distance, is the reciprocal of its spectral gap. For maps into a real inner product space
`H ≠ 0` it is the same number: the squared distance in `H` is the sum of the squared distances of
the coordinates in an orthonormal basis, so the inequality for real functions, applied to each
coordinate, gives the inequality for maps into `H`. Hence every finite Markov chain satisfies the
same Poincaré inequality for all Hilbert spaces, with a constant that does not depend on the
dimension.

## Main results

* `Matrix.poincareConst_innerProductSpace_eq_real`: `γ_2(Q, π; H) = γ_2(Q, π; ℝ)` for every real
  inner product space `H ≠ 0`, every real square matrix `Q` and all real weights `π`.
* `ProbabilityTheory.Kernel.poincareConst_real_eq_inv_spectralGap`: `γ_2(Q, π; ℝ) = 1 / γ`, where
  `Q` is the transition matrix of a kernel, `π` is a probability measure that is not a point mass
  and `γ` is the spectral gap, with `1 / 0 = ∞`.
* `ProbabilityTheory.Kernel.poincareConst_innerProductSpace_eq_inv_spectralGap`: the same formula
  for every real inner product space `H ≠ 0`.

## References

* M. Mendel and A. Naor, *Nonlinear spectral calculus and super-expanders*, Publications
  mathématiques de l'IHÉS 119 (2014), 1–95; arXiv:1207.4705, equations (1) and (2), for symmetric
  stochastic matrices and the uniform weights.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace

namespace Matrix

open TauCeti

variable {V H ι : Type*} [Fintype V] [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The energy of two maps into a finite-dimensional real inner product space, for the squared
distance, is the sum of the energies of their coordinates in an orthonormal basis. -/
theorem kernelEnergy_distPow_two_eq_sum_inner (Q : Matrix V V ℝ) (π : V → ℝ)
    (b : OrthonormalBasis ι ℝ H) (f g : V → H) :
    Q.kernelEnergy π (distPow H 2) f g =
      ∑ i, Q.kernelEnergy π (distPow ℝ 2) (fun x => ⟪b i, f x⟫_ℝ) (fun x => ⟪b i, g x⟫_ℝ) := by
  simp only [kernelEnergy_def, distPow_two]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [← Finset.mul_sum, dist_eq_norm, ← inner_sub_right, b.sum_sq_norm_inner_right]

/-- The pairwise energy of two maps into a finite-dimensional real inner product space, for the
squared distance, is the sum of the pairwise energies of their coordinates in an orthonormal
basis. -/
theorem _root_.TauCeti.pairEnergy_distPow_two_eq_sum_inner (π : V → ℝ) (b : OrthonormalBasis ι ℝ H)
    (f g : V → H) :
    pairEnergy π (distPow H 2) f g =
      ∑ i, pairEnergy π (distPow ℝ 2) (fun x => ⟪b i, f x⟫_ℝ) (fun x => ⟪b i, g x⟫_ℝ) := by
  simpa only [kernelEnergy_replicateRow] using
    kernelEnergy_distPow_two_eq_sum_inner (replicateRow V π) π b f g

/-- **Hilbert space targets.** For the exponent `2`, the Poincaré constant for maps into a real
inner product space `H ≠ 0` equals the constant for real functions. This holds for every real
square matrix `Q` and all real weights `π`. -/
theorem poincareConst_innerProductSpace_eq_real (Q : Matrix V V ℝ) (π : V → ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] :
    Q.poincareConst π H 2 = Q.poincareConst π ℝ 2 := by
  refine le_antisymm ?_ ?_
  · rw [poincareConst_def, poincareConst_def]
    refine le_poincareConstKernel fun γ hγ => poincareConstKernel_le fun f => ?_
    -- Regard `f` as a map into the finite-dimensional span of its values.
    set W : Submodule ℝ H := Submodule.span ℝ (Set.range f)
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
    let g : V → W := fun x => ⟨f x, Submodule.subset_span (Set.mem_range_self x)⟩
    have hg : pairEnergy π (distPow W 2) g g ≤ γ * Q.kernelEnergy π (distPow W 2) g g := by
      rw [pairEnergy_distPow_two_eq_sum_inner π (stdOrthonormalBasis ℝ W),
        kernelEnergy_distPow_two_eq_sum_inner Q π (stdOrthonormalBasis ℝ W), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hγ _
    -- The kernel of `W` is the pullback of the kernel of `H` along the inclusion.
    have hW : distPow W 2 = fun a b : W => distPow H 2 (a : H) (b : H) := by
      ext a b
      simp only [distPow_apply, Subtype.dist_eq]
    have hgf : Subtype.val ∘ g = f := rfl
    rw [hW, ← pairEnergy_comp, ← kernelEnergy_comp, hgf] at hg
    exact hg
  · obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    exact Q.poincareConst_le_of_isometry π (LinearIsometry.toSpanSingleton ℝ H he).isometry 2

end Matrix

namespace ProbabilityTheory.Kernel

open MeasureTheory Matrix TauCeti

variable {V : Type*} [Fintype V] [MeasurableSpace V]

/-- The energy of a real function along the transition matrix of a kernel, for the squared
distance, is twice its Dirichlet form. -/
theorem kernelEnergy_transitionMatrix_distPow_two_eq_two_mul_dirichletForm (κ : Kernel V V)
    (π : Measure V) (f : V → ℝ) :
    κ.transitionMatrix.kernelEnergy (fun x => π.real {x}) (distPow ℝ 2) f f =
      2 * κ.dirichletForm π f := by
  simp only [← sum_sum_mul_sub_sq_eq_two_mul_dirichletForm, kernelEnergy_def,
    transitionMatrix_apply, distPow_two, Real.dist_eq, sq_abs]

variable [MeasurableSingletonClass V]

/-- The pairwise energy of a real function, for the squared distance and the masses of a
probability measure, is twice its variance. -/
theorem _root_.TauCeti.pairEnergy_distPow_two_eq_two_mul_variance (π : Measure V)
    [IsProbabilityMeasure π] (f : V → ℝ) :
    pairEnergy (fun x => π.real {x}) (distPow ℝ 2) f f = 2 * Var[f; π] := by
  simp only [← dirichletForm_const_kernel,
    ← kernelEnergy_transitionMatrix_distPow_two_eq_two_mul_dirichletForm, pairEnergy_def,
    kernelEnergy_def, transitionMatrix_apply, const_apply]

/-- **Real targets.** Let `π` be a probability measure on a finite set that is not a point mass,
for instance one that charges every point of a set with at least two points. For the exponent `2`,
the Poincaré constant of a kernel for real functions is the reciprocal of its spectral gap, and it
is `∞` when the spectral gap is `0`. -/
theorem poincareConst_real_eq_inv_spectralGap (κ : Kernel V V) (π : Measure V)
    [IsProbabilityMeasure π] (hπ : ∀ x, π.real {x} < 1) :
    κ.transitionMatrix.poincareConst (fun x => π.real {x}) ℝ 2 =
      (ENNReal.ofReal (κ.spectralGap π))⁻¹ := by
  -- A function `f` that attains the spectral gap shows that no smaller constant is admissible.
  obtain ⟨f, hf, hgap⟩ := exists_dirichletForm_div_variance_eq_spectralGap (κ := κ)
    (exists_variance_ne_zero_of_forall_measureReal_singleton_lt_one π hπ)
  have hvar : 0 < Var[f; π] := (variance_nonneg f π).lt_of_ne' hf
  rw [poincareConst_def]
  refine le_antisymm ?_ (le_poincareConstKernel fun γ hγ => ?_)
  · rcases (spectralGap_nonneg (κ := κ) (π := π)).eq_or_lt with h0 | hpos
    · simp [← h0]
    · rw [← ENNReal.ofReal_inv_of_pos hpos]
      refine poincareConstKernel_le fun g => ?_
      have hg : Var[g; π] ≤ (κ.spectralGap π)⁻¹ * κ.dirichletForm π g :=
        (le_inv_mul_iff₀ hpos).2 (spectralGap_mul_variance_le_dirichletForm g)
      rw [pairEnergy_distPow_two_eq_two_mul_variance,
        kernelEnergy_transitionMatrix_distPow_two_eq_two_mul_dirichletForm,
        Real.coe_toNNReal _ (inv_nonneg.2 hpos.le)]
      linarith
  · have hone : 1 ≤ γ * κ.spectralGap π := by
      have h := hγ f
      rw [pairEnergy_distPow_two_eq_two_mul_variance,
        kernelEnergy_transitionMatrix_distPow_two_eq_two_mul_dirichletForm,
        (div_eq_iff hf).1 hgap] at h
      refine le_of_mul_le_mul_right ?_ hvar
      linarith
    have hpos : 0 < κ.spectralGap π :=
      pos_of_mul_pos_right (zero_lt_one.trans_le hone) γ.coe_nonneg
    rw [← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_le_coe]
    exact (inv_le_iff_one_le_mul₀ hpos).2 hone

/-- **Real and Hilbert space targets.** Let `π` be a probability measure on a finite set that is
not a point mass. For the exponent `2` and every real inner product space `H ≠ 0`, the Poincaré
constant of a kernel for maps into `H` is the reciprocal of its spectral gap, and it is `∞` when
the spectral gap is `0`. -/
theorem poincareConst_innerProductSpace_eq_inv_spectralGap (κ : Kernel V V) (π : Measure V)
    [IsProbabilityMeasure π] (hπ : ∀ x, π.real {x} < 1) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    κ.transitionMatrix.poincareConst (fun x => π.real {x}) H 2 =
      (ENNReal.ofReal (κ.spectralGap π))⁻¹ := by
  rw [poincareConst_innerProductSpace_eq_real, poincareConst_real_eq_inv_spectralGap κ π hπ]

end ProbabilityTheory.Kernel
