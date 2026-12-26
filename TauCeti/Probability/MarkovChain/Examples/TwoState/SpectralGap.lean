/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Probability.MarkovChain.AbsoluteSpectralGap
public import TauCeti.Probability.MarkovChain.Bottleneck
public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Probability.Moments.Variance

/-!
# The spectral gaps and the bottleneck of the two-state chain

The chain `twoStateChain a b` on `Bool` moves from `false` to `true` with probability `a` and back
with probability `b`. The eigenvalues of its transition matrix are `1` and `1 - a - b`. Unless the
chain is the identity, its absolute spectral gap is therefore `γ⋆ = 1 - |1 - a - b|`.

Under the equilibrium law, the Dirichlet form of a function `f` is
`a b / (a + b) (f false - f true)²`, which is `a + b` times its variance. So for `a, b ≠ 0` the
spectral gap is `γ = a + b`. It is larger than `γ⋆` when `a + b > 1`, where the eigenvalue
`1 - a - b` is negative. The bottleneck ratio is `Φ⋆ = max a b`, the probability of leaving the
state of smaller mass.

## Main statements

* `TauCeti.Probability.twoStateChain_transitionMatrix_charpoly`: the characteristic polynomial is
  `(X - 1) (X - (1 - a - b))`.
* `TauCeti.Probability.twoStateChain_spectrum_transitionMatrix`,
  `TauCeti.Probability.twoStateChain_spectrum_map_transitionMatrix`: the real and the complex
  spectrum.
* `TauCeti.Probability.twoStateChain_absSpectralGap`: `γ⋆ = 1 - |1 - a - b|` if `a + b ≠ 0`.
* `TauCeti.Probability.twoStateChain_dirichletForm`: the Dirichlet form.
* `TauCeti.Probability.twoStateChain_spectralGap`: `γ = a + b` if `a, b ≠ 0`.
* `TauCeti.Probability.twoStateChain_bottleneckRatio`: `Φ⋆ = max a b` if `a, b ≠ 0`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Example 1.1 and Remark 1.2.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial

namespace TauCeti.Probability

variable (a b : unitInterval)

/-! ### The spectrum -/

/-- The characteristic polynomial of the transition matrix of the two-state chain is
`(X - 1) (X - (1 - a - b))`. -/
theorem twoStateChain_transitionMatrix_charpoly :
    (twoStateChain a b).transitionMatrix.charpoly = (X - C 1) * (X - C (1 - a - b : ℝ)) := by
  have h₀ : finTwoEquiv 0 = false := rfl
  have h₁ : finTwoEquiv 1 = true := rfl
  rw [← Matrix.charpoly_reindex finTwoEquiv.symm, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, h₀, h₁,
    Kernel.transitionMatrix_apply, twoStateChain_false_real_false, twoStateChain_false_real_true,
    twoStateChain_true_real_false, twoStateChain_true_real_true, map_add, map_sub, map_mul, map_one]
  ring

/-- The eigenvalues of the transition matrix of the two-state chain are `1` and `1 - a - b`. -/
theorem twoStateChain_spectrum_transitionMatrix :
    spectrum ℝ (twoStateChain a b).transitionMatrix = {1, 1 - (a : ℝ) - b} := by
  ext r
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, twoStateChain_transitionMatrix_charpoly]
  simp [sub_eq_zero]

/-- The complex eigenvalues of the transition matrix of the two-state chain are its real eigenvalues
`1` and `1 - a - b`. -/
theorem twoStateChain_spectrum_map_transitionMatrix :
    spectrum ℂ ((twoStateChain a b).transitionMatrix.map (algebraMap ℝ ℂ)) =
      {1, ((1 - a - b : ℝ) : ℂ)} := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map,
    twoStateChain_transitionMatrix_charpoly]
  simp [sub_eq_zero]

/-- **The absolute spectral gap of the two-state chain** is `1 - |1 - a - b|`, unless the chain is
the identity. For `a = b = 0` the only eigenvalue is `1`, and the absolute spectral gap is `1`. -/
theorem twoStateChain_absSpectralGap (hab : (a : ℝ) + b ≠ 0) :
    (twoStateChain a b).absSpectralGap = 1 - |1 - (a : ℝ) - b| := by
  have h : ((1 - a - b : ℝ) : ℂ) ≠ 1 := by
    rw [Complex.ofReal_ne_one]
    exact fun h ↦ hab (by linarith)
  rw [Kernel.absSpectralGap_def, twoStateChain_spectrum_map_transitionMatrix,
    Set.insert_sdiff_of_mem _ (Set.mem_singleton _),
    Set.sdiff_singleton_eq_self (by simpa using h.symm), Set.image_singleton, csSup_singleton,
    Complex.norm_real, Real.norm_eq_abs]

/-! ### The Dirichlet form and the spectral gap -/

/-- The Dirichlet form of the two-state chain with respect to its equilibrium law is
`a b / (a + b) (f false - f true)²`. For `a = b = 0` both sides are `0`. -/
theorem twoStateChain_dirichletForm (f : Bool → ℝ) :
    (twoStateChain a b).dirichletForm (twoStateEquilibrium a b) f =
      a * b / (a + b) * (f false - f true) ^ 2 := by
  have h := (twoStateChain_isReversible_iff a b _).1
    (twoStateChain_isReversible_twoStateEquilibrium a b)
  rw [Kernel.dirichletForm_bool, twoStateChain_false_real_true, twoStateChain_true_real_false, h,
    twoStateEquilibrium_real_true]
  ring

/-- The variance of a function under the equilibrium law of the two-state chain. For `a = b = 0`
both sides are `0`. -/
private theorem variance_twoStateEquilibrium (f : Bool → ℝ) :
    Var[f; twoStateEquilibrium a b] = a * b / (a + b) ^ 2 * (f false - f true) ^ 2 := by
  by_cases hab : (a : ℝ) + b = 0
  · simp [Measure.variance_bool, twoStateEquilibrium_real_true, hab]
  rw [Measure.variance_bool, twoStateEquilibrium_real_true,
    twoStateEquilibrium_real_false_of_add_ne_zero a b hab]
  field_simp

variable {a b}

/-- **The spectral gap of the two-state chain** with respect to its equilibrium law is `a + b`, if
`a` and `b` are nonzero. If one of them is zero, the equilibrium law is a point mass and the
spectral gap is `0`. -/
theorem twoStateChain_spectralGap (ha : a ≠ 0) (hb : b ≠ 0) :
    (twoStateChain a b).spectralGap (twoStateEquilibrium a b) = a + b := by
  have ha' : (0 : ℝ) < a := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 ha)
  have hb' : (0 : ℝ) < b := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 hb)
  have hab : (a : ℝ) + b ≠ 0 := by positivity
  -- The Dirichlet form is `a + b` times the variance.
  have hquot (f : Bool → ℝ) (hf : Var[f; twoStateEquilibrium a b] ≠ 0) :
      (twoStateChain a b).dirichletForm (twoStateEquilibrium a b) f /
        Var[f; twoStateEquilibrium a b] = a + b := by
    rw [div_eq_iff hf, twoStateChain_dirichletForm, variance_twoStateEquilibrium]
    field_simp
  have hf : Var[fun x ↦ bif x then 1 else 0; twoStateEquilibrium a b] ≠ 0 := by
    rw [variance_twoStateEquilibrium]
    have : (a * b / (a + b) ^ 2 : ℝ) ≠ 0 := by positivity
    simpa using this
  exact le_antisymm ((Kernel.spectralGap_le_dirichletForm_div_variance hf).trans_eq (hquot _ hf))
    (Kernel.le_spectralGap ⟨_, hf⟩ fun f hf ↦ (hquot f hf).ge)

/-! ### The bottleneck ratio -/

/-- The sets of states of the two-state chain with equilibrium mass in `(0, 1/2]` have bottleneck
ratio `max a b`: such a set consists of a single state, the one of smaller mass. -/
private theorem bottleneckRatioOf_twoStateChain {A : Set Bool}
    (h₀ : 0 < (twoStateEquilibrium a b).real A) (h₁ : (twoStateEquilibrium a b).real A ≤ 1 / 2) :
    (twoStateChain a b).bottleneckRatioOf (twoStateEquilibrium a b) A = max (a : ℝ) b := by
  have htrue := twoStateEquilibrium_real_true a b
  have hA : A = ∅ ∨ A = {false} ∨ A = {true} ∨ A = Set.univ := by
    by_cases hf : false ∈ A <;> by_cases ht : true ∈ A <;> simp [Set.ext_iff, hf, ht]
  -- For `a = b = 0` the equilibrium law is a point mass, so no set has mass in `(0, 1/2]`.
  have hab : (0 : ℝ) < a + b := by
    refine (add_nonneg (unitInterval.nonneg a) (unitInterval.nonneg b)).lt_of_ne' fun h ↦ ?_
    rw [h, div_zero] at htrue
    have hfalse : (twoStateEquilibrium a b).real {false} = 1 := by
      linarith [probReal_singleton_true_eq_one_sub (μ := twoStateEquilibrium a b)]
    rcases hA with rfl | rfl | rfl | rfl
    · simp at h₀
    · norm_num [hfalse] at h₁
    · simp [htrue] at h₀
    · rw [probReal_univ] at h₁
      norm_num at h₁
  have hfalse := twoStateEquilibrium_real_false_of_add_ne_zero a b hab.ne'
  rw [Kernel.bottleneckRatioOf_def,
    ← (twoStateChain_invariant_twoStateEquilibrium a b).dirichletForm_indicator_one,
    twoStateChain_dirichletForm]
  rcases hA with rfl | rfl | rfl | rfl
  · simp at h₀
  · have hb : (0 : ℝ) < b := (div_pos_iff_of_pos_right hab).1 (hfalse ▸ h₀)
    rw [hfalse, div_le_div_iff₀ hab two_pos] at h₁
    rw [hfalse, max_eq_left (by linarith)]
    simp
    field_simp
  · have ha : (0 : ℝ) < a := (div_pos_iff_of_pos_right hab).1 (htrue ▸ h₀)
    rw [htrue, div_le_div_iff₀ hab two_pos] at h₁
    rw [htrue, max_eq_right (by linarith)]
    simp
    field_simp
  · rw [probReal_univ] at h₁
    norm_num at h₁

/-- **The bottleneck ratio of the two-state chain** with respect to its equilibrium law is
`max a b`, if `a` and `b` are nonzero: the state of smaller mass is left with probability
`max a b`. -/
theorem twoStateChain_bottleneckRatio (ha : a ≠ 0) (hb : b ≠ 0) :
    (twoStateChain a b).bottleneckRatio (twoStateEquilibrium a b) = max (a : ℝ) b := by
  have ha' : (0 : ℝ) < a := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 ha)
  have hb' : (0 : ℝ) < b := unitInterval.coe_pos.2 (unitInterval.pos_iff_ne_zero.2 hb)
  have hab : (0 : ℝ) < a + b := by positivity
  have hfalse := twoStateEquilibrium_real_false_of_add_ne_zero a b hab.ne'
  have htrue := twoStateEquilibrium_real_true a b
  have hex : ∃ A, MeasurableSet A ∧ 0 < (twoStateEquilibrium a b).real A ∧
      (twoStateEquilibrium a b).real A ≤ 1 / 2 := by
    rcases le_total (a : ℝ) b with h | h
    · refine ⟨{true}, measurableSet_singleton _, ?_, ?_⟩
      · rw [htrue]
        positivity
      · rw [htrue, div_le_div_iff₀ hab two_pos]
        linarith
    · refine ⟨{false}, measurableSet_singleton _, ?_, ?_⟩
      · rw [hfalse]
        positivity
      · rw [hfalse, div_le_div_iff₀ hab two_pos]
        linarith
  refine le_antisymm ?_ ((Kernel.le_bottleneckRatio_iff hex).2 fun A _ h₀ h₁ ↦
    (bottleneckRatioOf_twoStateChain h₀ h₁).ge)
  obtain ⟨A, hA, h₀, h₁⟩ := hex
  exact (Kernel.bottleneckRatio_le_bottleneckRatioOf hA h₀ h₁).trans_eq
    (bottleneckRatioOf_twoStateChain h₀ h₁)

end TauCeti.Probability
