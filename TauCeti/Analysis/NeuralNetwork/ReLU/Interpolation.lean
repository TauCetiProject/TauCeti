/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ReLU.DeepNarrow
public import TauCeti.Analysis.Convex.Sequence.Interpolation

/-!
# Width-three ReLU interpolation

A network with three units in each of `n` hidden layers interpolates arbitrary scalar data on
the uniform grid with `n` intervals. The construction also passes the input through to the
output, so that a subsequent network can evaluate a correction at the same point.

This is the coarse interpolant in R. DeVore, B. Hanin and G. Petrova, *Neural network
approximation*, Proposition 3.9 and the proof of Theorem 8.11 (p. 414).
-/

public section

open Set

namespace TauCeti

/-- A width-three network with `n` hidden layers returns both the input and the polygonal
interpolant through the values `a k` at `k / n` on the unit interval. For `n = 0` the second
output is constant. -/
theorem exists_reluNetRealizes_three_input_linearInterpolate (n : ℕ) (a : ℕ → ℝ) :
    ∃ g : (Fin 1 → ℝ) → Fin 2 → ℝ,
      ReLUNetRealizes (fun i : Fin (n + 2) ↦
        if i = 0 then 1 else if i = Fin.last (n + 1) then 2 else 3) g ∧
      ∀ x, x 0 ∈ Icc (0 : ℝ) 1 → g x = ![x 0, linearInterpolate a (n * x 0)] := by
  have hK : Bornology.IsBounded (Icc (0 : Fin 1 → ℝ) 1) := isCompact_Icc.isBounded
  obtain ⟨g, hg, he⟩ := exists_reluNetRealizes_three_eqOn_add_sum_mul_max_zero hK
    (fun _ => (a 1 - a 0) * n) (fun _ => 1) (a 0)
    (fun i : Fin n => (i.val + 1 : ℝ) / n)
    (fun i => (a (i.val + 2) - 2 * a (i.val + 1) + a i) * n)
  refine ⟨g, hg, fun x hx => ?_⟩
  have hx' : x ∈ Icc (0 : Fin 1 → ℝ) 1 := by
    simpa [Set.mem_Icc, Pi.le_def, Fin.forall_fin_one] using hx
  have ht : (n : ℝ) * x 0 ≤ n + 1 :=
    (mul_le_of_le_one_right n.cast_nonneg hx.2).trans (by simp)
  have hscale (i : Fin n) :
      (n : ℝ) * max 0 (x 0 - (i.val + 1 : ℝ) / n) = max 0 (n * x 0 - (i.val + 1 : ℝ)) := by
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
    rw [mul_max_of_nonneg _ _ n.cast_nonneg, mul_zero, mul_sub, mul_div_cancel₀ _ hn]
  rw [he hx', linearInterpolate_eq_add_sum_mul_max_zero a ht]
  simp [dotProduct, mul_assoc, hscale]

/-- The piecewise linear interpolant of `n + 1` samples on the unit interval belongs, after
extension to the line, to the class with `n` hidden layers of width three. -/
theorem exists_mem_reluClass_three_eq_linearInterpolate (n : ℕ) (a : ℕ → ℝ) :
    ∃ F ∈ reluClass 3 n 1, ∀ x ∈ Icc (0 : ℝ) 1,
      F (fun _ ↦ x) = linearInterpolate a (n * x) := by
  obtain ⟨g, hg, he⟩ := exists_reluNetRealizes_three_input_linearInterpolate n a
  refine ⟨_, hg.apply_mem_reluClass ?_ 1, fun x hx ↦ by simp [he (fun _ ↦ x) hx]⟩
  intro i hi
  obtain ⟨hi₀, hi₁⟩ := mem_hiddenLayers.mp hi
  simp [hi₀, hi₁]

end TauCeti
