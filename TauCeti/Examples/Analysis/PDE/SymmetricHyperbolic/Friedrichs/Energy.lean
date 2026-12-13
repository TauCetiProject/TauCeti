/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Energy

/-!
# Checks for the one-step energy inequality

* The positive-weights inequality fails without positivity: the scalar weights `2` and `-1` sum
  to `1`, and for `v = (1, -1)` the square of the weighted sum is `|2 + 1|² = 9`, while the sum
  of the weighted squares is `2 - 1 = 1`.
* Constant coefficients with `B = 0` and `F = 0`: the Lipschitz and zeroth-order constants vanish,
  and under the CFL condition one step does not increase the discrete norm; for the iterates the
  exponent in the stability bound is `0`, so `‖u^m‖_h ≤ ‖u⁰‖_h + k Σ_{l < m} ‖g l‖_h`.
* Uniformly in the mesh: for constant coefficients with `B = 0`, `F = 0` and initial value the
  grid restriction of `f₀`, vanishing outside `‖x‖_∞ ≤ R` with `|f₀|² ≤ M₀`, every iterate has
  `‖u^m‖_h ≤ √((2R + 2)ⁿ M₀)` for `0 < h ≤ 1`.
-/

open Matrix TauCeti.SymmetricHyperbolic.LatticeGrid

example :
    let W : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![!![2], !![-1]]
    let v : Fin 2 → Fin 1 → ℝ := ![![1], ![-1]]
    ∑ i, W i = 1 ∧
      (∑ i, W i *ᵥ v i) ⬝ᵥ (∑ i, W i *ᵥ v i) = 9 ∧ ∑ i, v i ⬝ᵥ (W i *ᵥ v i) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    fin_cases a; fin_cases b
    norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two, dotProduct, mulVec]
  · norm_num [Fin.sum_univ_two, dotProduct, mulVec]

example {n N : ℕ} {h k : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {A : Fin n → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i, (A i).IsSymm)
    (hcfl : ∀ i (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (A i *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ) (v : State n N) :
    gridNorm h (friedrichsStep h k (fun i _ ↦ A i) 0 0 v) ≤ gridNorm h v := by
  have := gridNorm_friedrichsStep_le (L := 0) (M := 0) (b := 0) hh hk hn (fun i _ ↦ hsymm i)
    (fun i _ ↦ hcfl i) le_rfl (fun _ _ _ ↦ by simp) le_rfl (fun _ _ ↦ by simp) 0 v
  simpa using this

example {n N : ℕ} {h k : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {A : Fin n → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i, (A i).IsSymm)
    (hcfl : ∀ i (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (A i *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (g : ℕ → State n N) (u₀ : State n N) (m : ℕ) :
    gridNorm h (friedrichsIter h k (fun _ i _ ↦ A i) 0 g u₀ m) ≤
      gridNorm h u₀ + k * ∑ l ∈ Finset.range m, gridNorm h (g l) := by
  have := gridNorm_friedrichsIter_le (L := 0) (M := 0) (b := 0) hh hk hn (fun _ i _ ↦ hsymm i)
    (fun _ i _ ↦ hcfl i) le_rfl (fun _ _ _ _ ↦ by simp) le_rfl (fun _ _ _ ↦ by simp) g u₀ m
  simpa using this

example {n N : ℕ} {h k R M₀ : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (hk : 0 ≤ k) (hn : n ≠ 0)
    {A : Fin n → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i, (A i).IsSymm)
    (hcfl : ∀ i (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (A i *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ) (hR : 0 ≤ R)
    {f₀ : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf₀ : ∀ x, f₀ x ≠ 0 → ∀ i, |x i| ≤ R)
    (hM₀ : ∀ x, f₀ x ⬝ᵥ f₀ x ≤ M₀) (m : ℕ) :
    gridNorm h (friedrichsIter h k (fun _ i _ ↦ A i) 0
        (fun _ ↦ Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh (R := R)
          (f := fun _ ↦ 0) fun _ hx ↦ (hx rfl).elim))
        (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf₀)) m) ≤
      √((2 * R + 2) ^ n * M₀) := by
  have := gridNorm_friedrichsIter_le_of_comp_gridPoint (L := 0) (M := 0) (M_F := 0) (b := 0)
    (F := fun _ _ ↦ 0) (T := m * k) hh hh1 hk hn (fun _ i _ ↦ hsymm i) (fun _ i _ ↦ hcfl i)
    le_rfl (fun _ _ _ _ ↦ by simp) le_rfl (fun _ _ _ ↦ by simp) hR hf₀ hM₀
    (fun _ _ hx ↦ (hx rfl).elim) (fun _ _ ↦ by simp) le_rfl
  simpa using this
