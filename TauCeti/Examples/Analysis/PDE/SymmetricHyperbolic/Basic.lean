/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Linear symmetric hyperbolic systems: checks

* The predicate is satisfiable and not vacuous: `A⁰ = 1`, `Aʲ = 0`, `B = 0` is symmetric hyperbolic
  with constant `λ` exactly when `0 < λ ≤ 1` (for `N ≥ 1`), and `A⁰ = 0` is not, for any `λ`.
* The one-dimensional wave system `A¹ = [[0, −1], [−1, 0]]` is symmetric, with eigenvectors
  `(1, 1)` and `(1, −1)` for the eigenvalues `−1` and `1`.
* The Jordan block `A¹ = [[0, 1], [0, 0]]` is not symmetric and has no symmetrizer: if `A⁰` and
  `A⁰A¹` are symmetric, the `(0, 0)` entry of `A⁰` vanishes, so `A⁰` is not positive definite.
* Junk values: for `M(t) = |t| • 1`, `matDt M 0 = 0`.
* For `T < 0` every `u` is a classical solution.
* The predicate does not fix `u 0`: with `A⁰ = 1` and `Aʲ = B = F = 0`, every `u(t, x) = g(x)`
  with `g` of class `C¹` is a classical solution.
-/

public noncomputable section

open Matrix Set Function TauCeti.SymmetricHyperbolic

namespace TauCeti.Examples.SymmetricHyperbolic

/-- The system `A⁰ = 1`, `Aʲ = 0`, `B = 0`. -/
def trivialSystem (n N : ℕ) : LinearSystem n N where
  A0 _ _ := 1
  A _ _ _ := 0
  B _ _ := 0

/-- `A⁰ = 1`, `Aʲ = 0`, `B = 0` is symmetric hyperbolic with constant `λ` exactly when
`0 < λ ≤ 1`, as soon as `N ≥ 1`. -/
example (n N : ℕ) [NeZero N] (lam : ℝ) :
    (trivialSystem n N).IsSymmetricHyperbolic lam ↔ 0 < lam ∧ lam ≤ 1 := by
  refine ⟨fun ⟨hlam, h⟩ ↦ ⟨hlam, ?_⟩,
    fun ⟨hlam, _h1⟩ ↦ ⟨hlam, fun t x ↦ ⟨?_, fun _ ↦ ?_, fun ξ ↦ ?_⟩⟩⟩
  · have := (h 0 0).2.2 (Pi.single 0 1)
    simpa [trivialSystem] using this
  · simp [trivialSystem, IsSymm]
  · simp [trivialSystem, IsSymm]
  · simp only [trivialSystem, one_mulVec]
    have : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ i)
    nlinarith

/-- `A⁰ = 0` is symmetric hyperbolic for no constant, as soon as `N ≥ 1`. -/
example (n N : ℕ) [NeZero N] (lam : ℝ) :
    ¬(⟨fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun _ _ ↦ 0⟩ : LinearSystem n N).IsSymmetricHyperbolic lam := by
  rintro ⟨hlam, h⟩
  have := (h 0 0).2.2 (Pi.single 0 1)
  simp at this
  linarith

/-- The wave system `A¹ = [[0, −1], [−1, 0]]` is symmetric, with eigenvectors `(1, 1)` and
`(1, −1)` for the eigenvalues `−1` and `1`. -/
example :
    (!![0, -1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
      !![0, -1; -1, 0] *ᵥ (![1, 1] : Fin 2 → ℝ) = (-1 : ℝ) • ![1, 1] ∧
      !![0, -1; -1, 0] *ᵥ (![1, -1] : Fin 2 → ℝ) = (1 : ℝ) • ![1, -1] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp

/-- The Jordan block is not symmetric, and has no symmetrizer: if `A⁰` and `A⁰ A¹` are symmetric,
then `A⁰ 0 0 = 0`, so `A⁰` is not positive definite. -/
example :
    ¬(!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm ∧
      ∀ A0 : Matrix (Fin 2) (Fin 2) ℝ, (A0 * !![0, 1; 0, 0]).IsSymm → A0 0 0 = 0 := by
  refine ⟨fun h ↦ ?_, fun A0 h ↦ ?_⟩
  · have := congrFun (congrFun h 0) 1
    simp at this
  · have := congrFun (congrFun h 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this.symm

/-- Junk values: `matDt` of `|t| • 1` at `t = 0` is `0`, Mathlib's derivative of a function that
is not differentiable there. -/
example (x : EuclideanSpace ℝ (Fin 1)) :
    matDt (N := 1) (fun t _ ↦ |t| • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 x = 0 := by
  have hnd : ¬DifferentiableAt ℝ
      (fun s : ℝ ↦ Matrix.of.symm (|s| • (1 : Matrix (Fin 1) (Fin 1) ℝ))) 0 := by
    intro h
    have h' := differentiableAt_pi.1 (differentiableAt_pi.1 h 0) 0
    exact not_differentiableAt_abs_zero (by simpa using h')
  rw [matDt, deriv_zero_of_not_differentiableAt hnd]
  rfl

/-- For `T < 0` the slab `[0, T] × ℝⁿ` is empty, so every `u` is a classical solution. -/
example {n N : ℕ} (S : LinearSystem n N) (F u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ)
    {T : ℝ} (hT : T < 0) : S.IsClassicalSolution F T u := by
  refine ⟨?_, fun t ht ↦ absurd (ht.1.trans ht.2) hT.not_gt⟩
  rw [Icc_eq_empty (by linarith), empty_prod]
  exact contDiffOn_empty

/-- The predicate does not fix `u 0`: with `A⁰ = 1` and `Aʲ = B = F = 0`, every `u(t, x) = g(x)`
with `g` of class `C¹` is a classical solution. -/
example {n N : ℕ} (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ) (hg : ContDiff ℝ 1 g) (T : ℝ) :
    (trivialSystem n N).IsClassicalSolution 0 T (fun _ x ↦ g x) := by
  refine ⟨(hg.comp contDiff_snd).contDiffOn, fun t _ x ↦ ?_⟩
  simp [LinearSystem.apply, trivialSystem]

end TauCeti.Examples.SymmetricHyperbolic

end
