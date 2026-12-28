/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.SymbolicDynamics.FiniteType.TwoSided.Sinai

/-!
# Worked examples: Sinai's lemma

The potential `φ x = p (x (-1))` on a two-sided subshift of finite type reads a negative coordinate.
For every `p` it has the explicit decomposition `φ = ψ + u ∘ σ - u` for the function `ψ x = p (x 0)`
of the future and `u = -φ`. If `p` is bounded, for instance if the alphabet is finite, then `φ` is
Lipschitz for every `d_θ`, `θ > 0`, and this is a decomposition as in Sinai's lemma. On the full
shift over an alphabet with two symbols that `p` separates, `φ` itself is not a function of the
future, so the coboundary cannot be omitted.
-/

public section

namespace TauCeti.SinaiLemmaExamples

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- The potential `x ↦ p (x (-1))` on a two-sided subshift of finite type. -/
def evalNegOne (A : α → α → Bool) (p : α → ℝ) : C(sftTwoSided A, ℝ) :=
  ⟨fun x ↦ p (x.val (-1)), continuous_of_discreteTopology.comp
    ((continuous_apply (-1)).comp continuous_subtypeVal)⟩

variable {A : α → α → Bool} {p : α → ℝ}

@[simp]
theorem evalNegOne_apply (x : sftTwoSided A) : evalNegOne A p x = p (x.val (-1)) :=
  (rfl)

/-- For a bounded `p`, the potential `x ↦ p (x (-1))` is Lipschitz for `d_θ`, `θ > 0`. -/
theorem evalNegOne_mem_sftTwoSidedLipschitz {θ C : ℝ} (hθ : 0 < θ) (hp : ∀ a b, |p a - p b| ≤ C) :
    evalNegOne A p ∈ sftTwoSidedLipschitz A θ := by
  refine mem_sftTwoSidedLipschitz_iff.2 ⟨C * (1 + θ⁻¹), fun m x y h ↦ ?_⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hp (x.val 0) (x.val 0))
  rw [evalNegOne_apply, evalNegOne_apply]
  match m with
  | 0 =>
    rw [pow_zero, mul_one]
    exact (hp _ _).trans (le_mul_of_one_le_right hC (le_add_of_nonneg_right (by positivity)))
  | 1 =>
    rw [pow_one, mul_assoc, add_mul, one_mul, inv_mul_cancel₀ hθ.ne']
    exact (hp _ _).trans (le_mul_of_one_le_right hC (le_add_of_nonneg_left hθ.le))
  | m + 2 =>
    rw [h (-1) (by simp), sub_self, abs_zero]
    positivity

/-- The decomposition of Sinai's lemma for `φ x = p (x (-1))`: with `u = -φ`,
`φ x = p (x 0) + u (σ x) - u x`. -/
theorem evalNegOne_eq_add_coboundary (x : sftTwoSided A) :
    evalNegOne A p x =
      p ((sftFuture x).val 0) + (-evalNegOne A p) (sftTwoSidedShift A x) - (-evalNegOne A p) x := by
  simp

/-- On the full shift, `x ↦ p (x (-1))` is not a function of the future if `p` is not constant. -/
theorem not_exists_evalNegOne_eq_sftFuture {a b : α} (hab : p a ≠ p b) :
    ¬ ∃ ψ : sftOneSided (fun _ _ : α ↦ true) → ℝ, ∀ x, evalNegOne _ p x = ψ (sftFuture x) := by
  rintro ⟨ψ, hψ⟩
  -- The constant sequence `b`, and the sequence that is `a` at the negative coordinates.
  let x : sftTwoSided (fun _ _ : α ↦ true) := ⟨fun _ ↦ b, by simp⟩
  let y : sftTwoSided (fun _ _ : α ↦ true) := ⟨fun k ↦ if 0 ≤ k then b else a, by simp⟩
  have hxy : sftFuture y = sftFuture x := sftFuture_eq_iff.2 fun k ↦ by simp [x, y]
  have h := (hψ y).trans ((congrArg ψ hxy).trans (hψ x).symm)
  exact hab (by simpa [x, y] using h)

end TauCeti.SinaiLemmaExamples
