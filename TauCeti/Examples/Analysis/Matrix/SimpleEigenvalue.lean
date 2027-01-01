/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import TauCeti.Analysis.Matrix.Eigenvalues.ConditionNumber
public import TauCeti.Analysis.Matrix.Eigenvalues.Perturbation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Analysis.Complex.Sqrt

/-!
# Perturbing a simple and a double eigenvalue

Perturbing the lower left entry in `!![1, 100; 0, 2]` gives derivative `-100` at the simple
eigenvalue `1`. The Euclidean condition number is `√10001`. Substituting the zero left vector
would give the incorrect derivative zero. The first variation and its sharp bound are
`Matrix.exists_eigenvalue_branch_hasDerivAt` and `TauCeti.isGreatest_norm_eigenvalueVariation`.

For the same perturbation of the nilpotent Jordan block the characteristic equation becomes
`z² = t`, so there is no differentiable branch at the double eigenvalue.
-/

public section

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

namespace TauCeti.Examples.SimpleEigenvalue

/-- The upper triangular example perturbed in its lower left entry. -/
noncomputable def pencil (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 100; 0, 2] + t • !![0, 0; 1, 0]

/-- The pencil as a line in the direction of the lower left matrix unit. -/
theorem pencil_def (t : ℂ) : pencil t = !![1, 100; 0, 2] + t • !![0, 0; 1, 0] :=
  (rfl)

/-- The perturbation changes only the lower left entry. -/
@[simp] theorem pencil_apply (t : ℂ) : pencil t = !![1, 100; t, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pencil_def]

/-- The eigenvalues are `3/2 ± √(1/4 + 100t)`, allowing the two values to coincide. -/
theorem isRoot_charpoly_pencil_iff (t z : ℂ) :
    (pencil t).charpoly.IsRoot z ↔
      z = 3 / 2 + Complex.sqrt (1 / 4 + 100 * t) ∨
      z = 3 / 2 - Complex.sqrt (1 / 4 + 100 * t) := by
  rw [sub_eq_add_neg (3 / 2 : ℂ), ← sub_eq_iff_eq_add', ← sub_eq_iff_eq_add',
    ← sq_eq_sq_iff_eq_or_eq_neg, Complex.sq_sqrt]
  rw [pencil_apply, Polynomial.IsRoot.def, eval_charpoly, det_fin_two]
  simp only [Matrix.sub_apply, scalar_apply, diagonal_apply, zero_ne_one, one_ne_zero,
    ↓reduceIte, of_apply, cons_val_zero, cons_val_one]
  constructor <;> intro h <;> linear_combination h

/-- The locally unique branch through one has derivative `-100`. -/
theorem exists_eigenvalue_branch_hasDerivAt_neg_one_hundred :
    ∃ f : ℂ → ℂ, f 0 = 1 ∧ AnalyticAt ℂ f 0 ∧ HasDerivAt f (-100) 0 ∧
      (∀ᶠ t in 𝓝 0, (pencil t).charpoly.IsRoot (f t)) ∧
      ∀ᶠ p in 𝓝 (0, 1), (pencil p.1).charpoly.IsRoot p.2 ↔ f p.1 = p.2 := by
  have hμ : (!![1, 100; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ).charpoly.rootMultiplicity 1 = 1 := by
    rw [charpoly_fin_two, Polynomial.rootMultiplicity_eq_one_iff]
    norm_num [Polynomial.IsRoot.def, trace_fin_two, det_fin_two]
  obtain ⟨f, hf, ha, hd, hr⟩ :=
    exists_eigenvalue_branch_hasDerivAt hμ (x := ![1, 0]) (y := ![1, -100])
      (by ext i; fin_cases i <;> norm_num [mulVec])
      (cons_ne_zero_iff.mpr (.inl one_ne_zero))
      (by ext i; fin_cases i <;> norm_num [vecMul, dotProduct, map_ofNat])
      (cons_ne_zero_iff.mpr (.inl one_ne_zero)) !![0, 0; 1, 0]
  simp only [pencil_def]
  refine ⟨f, hf, ha, ?_, hr⟩
  simpa [mulVec, dotProduct, map_ofNat] using hd

/-- The zero derivative obtained by using the zero left vector is impossible. -/
theorem not_exists_eigenvalue_branch_hasDerivAt_zero :
    ¬ ∃ f : ℂ → ℂ, f 0 = 1 ∧ HasDerivAt f 0 0 ∧
      ∀ᶠ t in 𝓝 0, (pencil t).charpoly.IsRoot (f t) := by
  rintro ⟨f, hf₀, hf, hr⟩
  obtain ⟨g, -, -, hg, -, hgraph⟩ := exists_eigenvalue_branch_hasDerivAt_neg_one_hundred
  have ht : Tendsto (fun t ↦ (t, f t)) (𝓝 0) (𝓝 (0, 1)) := by
    simpa only [id_eq, hf₀] using tendsto_id.prodMk_nhds hf.continuousAt.tendsto
  have he : g =ᶠ[𝓝 0] f := by
    filter_upwards [ht.eventually hgraph, hr] with t h₁ h₂ using h₁.mp h₂
  exact (by norm_num : (-100 : ℂ) ≠ 0) (hg.unique (hf.congr_of_eventuallyEq he))

/-- The condition number of the simple eigenvalue `1` of the triangular matrix. -/
theorem eigenvalueConditionNumber_eq_sqrt :
    eigenvalueConditionNumber ![(1 : ℂ), 0] ![1, -100] = Real.sqrt 10001 := by
  norm_num [eigenvalueConditionNumber_def, EuclideanSpace.norm_eq, dotProduct]

/-- For the right eigenvector `(1, 0)` and the left eigenvector `(1, -100)`, the largest absolute
first variation over the closed spectral unit ball is `√10001`. -/
theorem isGreatest_norm_eigenvalueVariation_sqrt :
    IsGreatest ((fun E ↦ ‖eigenvalueVariation ![(1 : ℂ), 0] ![1, -100] E‖) ''
      {E | ‖E‖ ≤ 1}) (Real.sqrt 10001) := by
  rw [← eigenvalueConditionNumber_eq_sqrt]
  exact isGreatest_norm_eigenvalueVariation _ _

private theorem isRoot_charpoly_jordan_iff_sq_eq (t z : ℂ) :
    (!![0, 1; t, 0] : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot z ↔ z ^ 2 = t := by
  simp [Polynomial.IsRoot.def, eval_charpoly, det_fin_two, scalar_apply, sub_eq_zero, sq]

/-- The perturbed Jordan block has eigenvalues `±√t`. -/
theorem isRoot_charpoly_jordan_iff (t z : ℂ) :
    (!![0, 1; t, 0] : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot z ↔
      z = Complex.sqrt t ∨ z = -Complex.sqrt t := by
  rw [isRoot_charpoly_jordan_iff_sq_eq, ← sq_eq_sq_iff_eq_or_eq_neg, Complex.sq_sqrt]

/-- No differentiable eigenvalue branch exists at zero for the perturbed Jordan block. -/
theorem not_exists_differentiableAt_eigenvalue_jordan :
    ¬ ∃ f : ℂ → ℂ, DifferentiableAt ℂ f 0 ∧
      ∀ᶠ t in 𝓝 0, (!![0, 1; t, 0] : Matrix (Fin 2) (Fin 2) ℂ).charpoly.IsRoot (f t) := by
  rintro ⟨f, hf, hr⟩
  have he : (fun t ↦ f t * f t) =ᶠ[𝓝 0] (fun t ↦ t) := by
    filter_upwards [hr] with t ht
    simpa only [isRoot_charpoly_jordan_iff_sq_eq, sq] using ht
  have hf₀ : f 0 = 0 := by simpa using he.eq_of_nhds
  have h := (hf.hasDerivAt.mul hf.hasDerivAt).unique
    ((hasDerivAt_id' (0 : ℂ)).congr_of_eventuallyEq he)
  simp [hf₀] at h

end TauCeti.Examples.SimpleEigenvalue
