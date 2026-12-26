/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Semiconcave weak solutions of the Hamilton–Jacobi equation

For a Hamiltonian `H : E → ℝ` on a finite-dimensional real inner product space, an initial datum
`g : E → ℝ` and a time horizon `T`, a *semiconcave weak solution* of the initial value problem

`∂ₜu + H(∇ₓu) = 0` on `(0, T) × E`, `u(0, ·) = g`

is a function `u : ℝ → E → ℝ` such that

* `(t, x) ↦ u t x` is Lipschitz on `[0, T] × E`;
* `u 0 = g`;
* `deriv (fun s ↦ u s x) t + H (gradient (u t) x) = 0` for almost every `(t, x) ∈ (0, T) × E`;
* there is a constant `C` such that `u t` is semiconcave with constant `C (1 + t⁻¹)` for every
  `t ∈ (0, T]`.

Semiconcavity with constant `C` is the signed strong concavity `StrongConcaveOn univ (-C)`, as in
`TauCeti.Analysis.Convex.Semiconcave.Basic`. Lipschitz functions solving the equation almost
everywhere are far from unique: for `d = 1`, `H(p) = p²` and `g = 0`, both `0` and
`min (|x| - t) 0` are such solutions. The one-sided bound on second derivatives rules out the
convex kinks of the second, and Evans's Theorem 7 shows that it singles out at most one solution.

## Main definitions

* `TauCeti.IsSemiconcaveWeakSolution H g T u`: `u` is a semiconcave weak solution of
  `∂ₜu + H(∇ₓu) = 0` on `[0, T]` with initial datum `g`.

## Main statements

* `TauCeti.IsSemiconcaveWeakSolution.mono`: a semiconcave weak solution on `[0, T]` is one on
  `[0, T']` for `T' ≤ T`.
* `TauCeti.IsSemiconcaveWeakSolution.exists_nonneg_strongConcaveOn`: the semiconcavity constant can
  be taken nonnegative.

## Provenance

Adapted from `HamiltonJacobi.Weak.IsInitialSolution` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/HamiltonJacobi/Weak/InitialValue.lean`, Apache-2.0. Here the solution is a
function of time and then space, as `TauCeti.hopfLax` is, it lives on a bounded time interval,
the time derivative is the partial derivative `deriv` and semiconcavity is strong concavity.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, §3.3.3(b), definition of weak solution (38).
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `u` is a *semiconcave weak solution* of the Hamilton–Jacobi equation `∂ₜu + H(∇ₓu) = 0` on
`[0, T]` with initial datum `g` (Evans, §3.3.3(b)): it is Lipschitz on `[0, T] × E`, equals `g` at
time `0`, solves the equation at almost every point of `(0, T) × E`, and for some `C` each
`u t`, `0 < t ≤ T`, is semiconcave with constant `C (1 + t⁻¹)`. -/
structure IsSemiconcaveWeakSolution (H g : E → ℝ) (T : ℝ) (u : ℝ → E → ℝ) : Prop where
  /-- The solution is Lipschitz in space and time on `[0, T] × E`. -/
  exists_lipschitzOnWith : ∃ K : ℝ≥0, LipschitzOnWith K (uncurry u) (Icc 0 T ×ˢ univ)
  /-- The solution takes the initial datum at time `0`. -/
  initial : u 0 = g
  /-- The equation holds almost everywhere on `(0, T) × E`. -/
  ae_deriv_add_eq_zero : ∀ᵐ q : ℝ × E, q.1 ∈ Ioo 0 T →
    deriv (fun s ↦ u s q.2) q.1 + H (gradient (u q.1) q.2) = 0
  /-- At positive times the solution is semiconcave in space with constant `C (1 + t⁻¹)`. -/
  exists_strongConcaveOn : ∃ C : ℝ, ∀ t ∈ Ioc 0 T, StrongConcaveOn univ (-(C * (1 + t⁻¹))) (u t)

namespace IsSemiconcaveWeakSolution

variable {H g : E → ℝ} {T T' : ℝ} {u : ℝ → E → ℝ}

/-- A semiconcave weak solution on `[0, T]` is one on every shorter interval `[0, T']`. -/
theorem mono (hu : IsSemiconcaveWeakSolution H g T u) (hT : T' ≤ T) :
    IsSemiconcaveWeakSolution H g T' u where
  exists_lipschitzOnWith := by
    obtain ⟨K, hK⟩ := hu.exists_lipschitzOnWith
    exact ⟨K, hK.mono (prod_mono (Icc_subset_Icc_right hT) subset_rfl)⟩
  initial := hu.initial
  ae_deriv_add_eq_zero := by
    filter_upwards [hu.ae_deriv_add_eq_zero] with q hq hqT
    exact hq (Ioo_subset_Ioo_right hT hqT)
  exists_strongConcaveOn := by
    obtain ⟨C, hC⟩ := hu.exists_strongConcaveOn
    exact ⟨C, fun t ht ↦ hC t (Ioc_subset_Ioc_right hT ht)⟩

/-- The semiconcavity constant of a semiconcave weak solution can be taken nonnegative. -/
theorem exists_nonneg_strongConcaveOn (hu : IsSemiconcaveWeakSolution H g T u) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioc 0 T, StrongConcaveOn univ (-(C * (1 + t⁻¹))) (u t) := by
  obtain ⟨C, hC⟩ := hu.exists_strongConcaveOn
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ (hC t ht).mono ?_⟩
  have ht₀ : 0 ≤ 1 + t⁻¹ := by have := inv_nonneg.2 ht.1.le; linarith
  exact neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left C 0) ht₀)

/-- A semiconcave weak solution is continuous on `[0, T] × E`. -/
theorem continuousOn (hu : IsSemiconcaveWeakSolution H g T u) :
    ContinuousOn (uncurry u) (Icc 0 T ×ˢ univ) := by
  obtain ⟨K, hK⟩ := hu.exists_lipschitzOnWith
  exact hK.continuousOn

end IsSemiconcaveWeakSolution

end TauCeti
