/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Analysis.Calculus.Hadamard.Basic

/-!
# Hadamard division in the coordinates of a vector variable

A smooth family `Φ : P × D → F` that vanishes on `P × {0}` is a combination of the coordinates of
its second variable with smooth coefficients: for a basis `b` of `D`,

`Φ (p, y) - Φ (p, 0) = ∑ i, b.repr y i • G i (p, y)`,

with each `G i` one order less smooth than `Φ`, jointly in `p` and `y`
(`ContDiff.exists_contDiff_sub_eq_sum_smul`). This is Hadamard division with parameters along a
finite-dimensional variable, the several-variable form of
`ContDiff.exists_contDiff_sub_eq_smul`. The coefficients are the averaged derivative
`hadamardFactor Φ (p, 0) (p, y)` evaluated on the basis vectors `(0, b i)`. Restricting a
distribution to `P × {0}` commutes with multiplication by smooth functions because of this
expansion (`Distribution.pullbackInl_smulLeftCLMOfContDiffOn`).
-/

public section

open scoped ContDiff

variable {P D F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup D]
  [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Hadamard division in a vector variable, with parameters.** If `Φ : P × D → F` is
`C^(k + 1)` and `b` is a basis of `D`, then `Φ (p, y) - Φ (p, 0) = ∑ i, b.repr y i • G i (p, y)`
for functions `G i` that are `C^k` jointly in the parameter `p` and the variable `y`. -/
theorem ContDiff.exists_contDiff_sub_eq_sum_smul {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ D)
    {k : ℕ∞} {Φ : P × D → F} (hΦ : ContDiff ℝ (k + 1 : ℕ∞) Φ) :
    ∃ G : ι → P × D → F, (∀ i, ContDiff ℝ k (G i)) ∧
      ∀ p y, Φ (p, y) - Φ (p, 0) = ∑ i, b.repr y i • G i (p, y) := by
  refine ⟨fun i q ↦ hadamardFactor Φ (q.1, 0) q ((0 : P), b i), fun i ↦ ?_, fun p y ↦ ?_⟩
  · exact ((ContDiff.contDiff_hadamardFactor_uncurry_of_succ k Φ hΦ).comp
      (by fun_prop : ContDiff ℝ k fun q : P × D ↦ ((q.1, (0 : D)), q))).clm_apply contDiff_const
  · have hd : ((p, y) : P × D) - (p, 0) = ∑ i, b.repr y i • ((0 : P), b i) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, b.sum_repr]
    rw [ContDiff.sub_eq_hadamardFactor_apply Φ (hΦ.of_le (by exact_mod_cast le_add_self)) (p, 0)
      (p, y), hd, map_sum]
    simp_rw [map_smul]
