/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.Kernel.Matrix.Invariance
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.Probability.Kernel.Invariance

/-!
# Real transition matrices and the stationary matrix

`Kernel.transitionMatrix κ` is the real matrix `P x y = κ x {y}` of a kernel on a finite state
space, the real coercion of `Kernel.toMatrix`. It acts on real functions by
`(P *ᵥ g) x = Σ_y P x y · g y`, the expectation of `g` after one step from `x`, and is the form in
which linear algebra over `ℝ` (inverses, eigenvalues, the Poisson equation) applies to the chain.

`Measure.stationaryMatrix π` is the matrix `Π` all of whose rows are the mass vector of `π`,
`Π x y = π {y}`. It sends a function to the constant function `E_π g`, and for a Markov kernel
with stationary probability `π` it is absorbed by `P` on both sides:
`P Π = Π P = Π Π = Π`. Consequently `(P - Π) ^ t = P ^ t - Π` for `t ≥ 1`, the starting point of
the fundamental matrix of a finite chain.

## Main declarations

* `ProbabilityTheory.Kernel.transitionMatrix`: the real transition matrix, row-stochastic for a
  Markov kernel (`transitionMatrix_mem_rowStochastic`), with `transitionMatrix_pow` turning kernel
  powers into matrix powers.
* `ProbabilityTheory.Kernel.transitionMatrix_mulVec`: `P *ᵥ g` is the one-step expectation of
  `g`, the finite sum `∑ y, κ(x, y) g y` (`transitionMatrix_mulVec_apply`); for a Markov kernel
  it fixes the constants (`transitionMatrix_mulVec_const`) and stays between the bounds of `g`
  (`transitionMatrix_mulVec_apply_le_of_forall_le`,
  `le_transitionMatrix_mulVec_apply_of_forall_le`); for any kernel it is monotone
  (`transitionMatrix_mulVec_mono`). For a Markov kernel it also does not increase squares on
  average (`transitionMatrix_mulVec_apply_sq_le`), with equality at `x` exactly when `g` is
  constant on the states charged from `x` (`transitionMatrix_mulVec_apply_sq_eq_iff`).
* `ProbabilityTheory.Kernel.transitionMatrix_eq_permMatrix_iff`: `P` is the permutation matrix of
  `σ` exactly when the chain moves deterministically from each `x` to `σ x`.
* `ProbabilityTheory.Kernel.sum_range_sub_eq_of_poisson`: a solution `g` of the Poisson equation
  `g - P g = f - m` telescopes the centred sums of `f` along any sequence of states.
* `ProbabilityTheory.Kernel.nonpos_of_forall_le_sum_measureReal_mul`: the maximum principle. A
  function that is nonpositive on a set `A` reachable from every state and subharmonic off `A` is
  nonpositive.
* `ProbabilityTheory.Kernel.invariant_iff_vecMul_transitionMatrix`: stationarity of a finite
  measure as the real row-vector identity `π ᵥ* P = π`. The forward implication
  (`ProbabilityTheory.Kernel.Invariant.vecMul_transitionMatrix`) does not require a finite kernel;
  consequently one step of the chain preserves `π`-integrals
  (`ProbabilityTheory.Kernel.Invariant.integral_transitionMatrix_mulVec`).
* `ProbabilityTheory.Kernel.Invariant.integral_eq_zero_of_mulVec_eq_smul`: a complex eigenfunction
  of `P` for an eigenvalue other than `1` has mean zero under every finite stationary measure.
* `ProbabilityTheory.Kernel.isReversible_iff_measureReal_mul_transitionMatrix`: detailed balance
  as the real identities `π {x} · P x y = π {y} · P y x`, whose forward direction
  (`ProbabilityTheory.Kernel.IsReversible.measureReal_mul_transitionMatrix`) needs no finiteness.
* `MeasureTheory.Measure.stationaryMatrix`: the matrix with every row equal to `π`.
  It annihilates exactly the functions of zero integral (`stationaryMatrix_mulVec_eq_zero_iff`).
* `ProbabilityTheory.Kernel.transitionMatrix_sub_stationaryMatrix_pow`: `(P - Π) ^ t = P ^ t - Π`
  for `t ≠ 0`.
* `ProbabilityTheory.Kernel.one_sub_transitionMatrix_add_stationaryMatrix_mul_stationaryMatrix`:
  `(1 - P + Π) Π = Π²`.
* `ProbabilityTheory.Kernel.Invariant.one_sub_transitionMatrix_add_stationaryMatrix_mul_pow_sub`:
  `(1 - P + Π) (P ^ t - Π) = (P ^ t - Π) - (P ^ (t + 1) - Π)`, the telescoping behind the series
  `Σ_t (P ^ t - Π)`.
* `ProbabilityTheory.Kernel.transitionMatrix_pow_sub_stationaryMatrix_apply`,
  `ProbabilityTheory.Kernel.transitionMatrix_pow_sub_stationaryMatrix_mulVec_apply`: the entries
  of `P ^ t - Π` are `κ ^ t (x, {y}) - π {y}`, and `(P ^ t - Π) f` is a difference of means.

## References

* J. G. Kemeny and J. L. Snell, *Finite Markov Chains*, Van Nostrand, 1960, Chapter IV.
* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 2,
  Section 2.2.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-- The real transition matrix `P x y = κ x {y}` of a kernel, the real coercion of
`Kernel.toMatrix`. Infinite masses become zero, as for `Measure.real`. -/
def transitionMatrix (κ : Kernel S S) : Matrix S S ℝ :=
  κ.toMatrix.map (↑)

/-- The real transition matrix is the entrywise real coercion of `Kernel.toMatrix`. -/
theorem transitionMatrix_def (κ : Kernel S S) : κ.transitionMatrix = κ.toMatrix.map (↑) := (rfl)

/-- The entries of the real transition matrix are the real singleton masses of the kernel. -/
@[simp]
theorem transitionMatrix_apply (κ : Kernel S S) (x y : S) :
    κ.transitionMatrix x y = (κ x).real {y} := by
  simp [transitionMatrix, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

/-- The entries of a real transition matrix are nonnegative. -/
theorem transitionMatrix_nonneg (κ : Kernel S S) (x y : S) : 0 ≤ κ.transitionMatrix x y := by
  rw [transitionMatrix_apply]
  exact measureReal_nonneg

/-- The transition matrix of a Markov kernel is the permutation matrix of `σ` exactly when the
chain moves deterministically from each state `x` to `σ x`. -/
theorem transitionMatrix_eq_permMatrix_iff [MeasurableSingletonClass S] [DecidableEq S]
    {κ : Kernel S S} [IsMarkovKernel κ] (σ : Equiv.Perm S) :
    κ.transitionMatrix = σ.permMatrix ℝ ↔ ∀ x, κ x {σ x} = 1 := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx := congrFun (congrFun h x) (σ x)
    rw [transitionMatrix_apply] at hx
    simpa [measureReal_def, ENNReal.toReal_eq_one_iff] using hx
  · ext x y
    rw [transitionMatrix_apply]
    by_cases hy : σ x = y
    · subst hy
      simp [measureReal_def, h x]
    · have h0 : κ x {y} = 0 := measure_mono_null (Set.singleton_subset_iff.2 (Ne.symm hy))
        ((prob_compl_eq_zero_iff (measurableSet_singleton _)).2 (h x))
      simp [measureReal_def, h0, hy]

section Fintype

variable [Fintype S] [MeasurableSingletonClass S]

/-- The real transition matrix of a Markov kernel is row-stochastic. -/
theorem transitionMatrix_mem_rowStochastic [DecidableEq S] (κ : Kernel S S) [IsMarkovKernel κ] :
    κ.transitionMatrix ∈ Matrix.rowStochastic ℝ S := by
  have h := κ.toMatrix_mem_rowStochastic
  rw [Matrix.mem_rowStochastic_iff_sum] at h ⊢
  refine ⟨fun x y => κ.transitionMatrix_nonneg x y, fun x => ?_⟩
  simpa [transitionMatrix] using congrArg ((↑) : ℝ≥0 → ℝ) (h.2 x)

/-- The rows of the real transition matrix of a Markov kernel sum to `1`. -/
theorem sum_transitionMatrix_apply (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    ∑ y, κ.transitionMatrix x y = 1 := by
  classical
  exact Matrix.sum_row_of_mem_rowStochastic κ.transitionMatrix_mem_rowStochastic x

omit [MeasurableSingletonClass S] in
/-- One step of the real transition matrix as a finite sum:
`(P *ᵥ g) x = ∑ y, κ(x, y) g y`. -/
theorem transitionMatrix_mulVec_apply (κ : Kernel S S) (g : S → ℝ) (x : S) :
    (κ.transitionMatrix *ᵥ g) x = ∑ y, (κ x).real {y} * g y := by
  simp only [Matrix.mulVec, dotProduct, transitionMatrix_apply]

/-- The real transition matrix of a finite kernel sends a function to its expectation after one
step: `(P *ᵥ g) x = ∫ g ∂(κ x)`. -/
theorem transitionMatrix_mulVec (κ : Kernel S S) [IsFiniteKernel κ] (g : S → ℝ) :
    κ.transitionMatrix *ᵥ g = fun x => ∫ y, g y ∂κ x := by
  funext x
  simp [Matrix.mulVec, dotProduct, integral_fintype Integrable.of_finite]

/-- The real transition matrix of a Markov kernel fixes the constant functions: `P c = c`. -/
@[simp]
theorem transitionMatrix_mulVec_const (κ : Kernel S S) [IsMarkovKernel κ] (c : ℝ) :
    κ.transitionMatrix *ᵥ (fun _ => c) = fun _ => c := by
  funext x
  simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul]

omit [MeasurableSingletonClass S] in
/-- One step of any kernel is monotone: `g ≤ g'` implies `P g ≤ P g'`. -/
theorem transitionMatrix_mulVec_mono (κ : Kernel S S) : Monotone (κ.transitionMatrix *ᵥ ·) :=
  fun _ _ h => Matrix.mulVec_mono (transitionMatrix_nonneg κ) h

/-- One step of a Markov kernel does not raise a function above an upper bound. -/
theorem transitionMatrix_mulVec_apply_le_of_forall_le {κ : Kernel S S} [IsMarkovKernel κ]
    {v : S → ℝ} {m : ℝ} (hm : ∀ y, v y ≤ m) (x : S) : (κ.transitionMatrix *ᵥ v) x ≤ m := by
  calc (κ.transitionMatrix *ᵥ v) x = ∑ y, κ.transitionMatrix x y * v y := by
        simp only [Matrix.mulVec, dotProduct]
    _ ≤ ∑ y, κ.transitionMatrix x y * m :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hm y) (transitionMatrix_nonneg _ _ _)
    _ = m := by rw [← Finset.sum_mul, sum_transitionMatrix_apply, one_mul]

/-- One step of a Markov kernel does not lower a function below a lower bound. -/
theorem le_transitionMatrix_mulVec_apply_of_forall_le {κ : Kernel S S} [IsMarkovKernel κ]
    {v : S → ℝ} {m : ℝ} (hm : ∀ y, m ≤ v y) (x : S) : m ≤ (κ.transitionMatrix *ᵥ v) x := by
  have h := transitionMatrix_mulVec_apply_le_of_forall_le (κ := κ) (v := -v) (m := -m)
    (fun y => neg_le_neg (hm y)) x
  rwa [Matrix.mulVec_neg, Pi.neg_apply, neg_le_neg_iff] at h

/-- **Jensen's inequality** for one step of a Markov kernel: the square of the one-step
expectation of `g` is at most the one-step expectation of `g ^ 2`, `(P g x) ^ 2 ≤ P (g ^ 2) x`. -/
theorem transitionMatrix_mulVec_apply_sq_le (κ : Kernel S S) [IsMarkovKernel κ] (g : S → ℝ)
    (x : S) : (κ.transitionMatrix *ᵥ g) x ^ 2 ≤ (κ.transitionMatrix *ᵥ fun y => g y ^ 2) x := by
  simpa only [Matrix.mulVec, dotProduct, smul_eq_mul] using
    (Even.convexOn_pow even_two).map_sum_le (t := Finset.univ)
      (fun y _ => transitionMatrix_nonneg κ x y) (sum_transitionMatrix_apply κ x)
      (fun y _ => Set.mem_univ (g y))

/-- **The equality case of Jensen's inequality** for one step of a kernel whose row at `x` is a
probability measure: `(P g x) ^ 2 = P (g ^ 2) x` exactly when `g` takes the value `P g x` at every
state charged from `x`. -/
theorem transitionMatrix_mulVec_apply_sq_eq_iff (κ : Kernel S S) (g : S → ℝ) (x : S)
    [IsProbabilityMeasure (κ x)] :
    (κ.transitionMatrix *ᵥ g) x ^ 2 = (κ.transitionMatrix *ᵥ fun y => g y ^ 2) x ↔
      ∀ y, 0 < κ x {y} → g y = (κ.transitionMatrix *ᵥ g) x := by
  have h := (Even.strictConvexOn_pow even_two two_ne_zero).map_sum_eq_iff' (t := Finset.univ)
    (w := fun y => (κ x).real {y}) (p := g) (fun y _ => measureReal_nonneg) (by simp)
    (fun y _ => Set.mem_univ (g y))
  simpa [transitionMatrix_mulVec_apply, measureReal_ne_zero_iff, pos_iff_ne_zero] using h

/-- If one step of a Markov kernel leaves a function unchanged at a point where it is maximal,
then the function takes the same value at every state charged from that point. -/
theorem apply_eq_of_transitionMatrix_mulVec_apply_eq_of_forall_le {κ : Kernel S S}
    [IsMarkovKernel κ] {v : S → ℝ} {x y : S} (hx : (κ.transitionMatrix *ᵥ v) x = v x)
    (hmax : ∀ z, v z ≤ v x) (hy : 0 < κ x {y}) : v y = v x := by
  have hsum : ∑ z, κ.transitionMatrix x z * (v x - v z) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_transitionMatrix_apply,
      one_mul]
    rw [sub_eq_zero, ← hx]
    simp only [Matrix.mulVec, dotProduct]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
    mul_nonneg (transitionMatrix_nonneg _ _ _) (sub_nonneg.mpr (hmax z))).mp hsum y
    (Finset.mem_univ y)
  have hpos : 0 < κ.transitionMatrix x y := by
    rw [transitionMatrix_apply, measureReal_def]
    exact ENNReal.toReal_pos hy.ne' (measure_ne_top _ _)
  linarith [(mul_eq_zero.mp hzero).resolve_left hpos.ne']

omit [MeasurableSingletonClass S] in
/-- **Telescoping by the Poisson equation.** If `g - P g = f - m` for a constant `m`, then along
any sequence of states `x` the centred sum `∑_(j < n) (f (x j) - m)` is the sum of the increments
`g (x (j + 1)) - (P g) (x j)` plus the boundary term `g (x 0) - g (x n)`. -/
theorem sum_range_sub_eq_of_poisson (κ : Kernel S S) {f g : S → ℝ} {m : ℝ}
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m) (x : ℕ → S) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f (x j) - m) =
      ∑ j ∈ Finset.range n, (g (x (j + 1)) - (κ.transitionMatrix *ᵥ g) (x j)) +
        (g (x 0) - g (x n)) := by
  rw [← Finset.sum_range_sub' (fun j => g (x j)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hg]
  ring

omit [Fintype S] in
/-- The identity kernel has the identity transition matrix. -/
@[simp]
theorem transitionMatrix_id [DecidableEq S] : (Kernel.id : Kernel S S).transitionMatrix = 1 := by
  rw [transitionMatrix, toMatrix_id, Matrix.map_one _ NNReal.coe_zero NNReal.coe_one]

omit [Fintype S] [MeasurableSingletonClass S] in
/-- The zero kernel has the zero transition matrix. -/
@[simp]
theorem transitionMatrix_zero : (0 : Kernel S S).transitionMatrix = 0 := by
  ext x y
  simp

/-- Composition of finite kernels is multiplication of real transition matrices, in transition
order. -/
@[simp]
theorem transitionMatrix_comp (κ η : Kernel S S) [IsFiniteKernel κ] [IsFiniteKernel η] :
    (η ∘ₖ κ).transitionMatrix = κ.transitionMatrix * η.transitionMatrix := by
  simp only [transitionMatrix_def, toMatrix_comp]
  rw [← NNReal.coe_toRealHom, Matrix.map_mul]

/-- Kernel powers give the powers of the real transition matrix. -/
@[simp]
theorem transitionMatrix_pow [DecidableEq S] (κ : Kernel S S) [IsFiniteKernel κ] (n : ℕ) :
    (κ ^ n).transitionMatrix = κ.transitionMatrix ^ n := by
  simp only [transitionMatrix_def, toMatrix_pow]
  rw [← NNReal.coe_toRealHom, Matrix.map_pow]

/-- **The maximum principle off a reachable set.** On a finite state space, let `A` be reachable
from every state. A function `u : S → ℝ` that is nonpositive on `A` and subharmonic off `A`,
`u x ≤ ∑ y, κ(x, y) u y` for every state `x ∉ A`, is nonpositive everywhere. -/
theorem nonpos_of_forall_le_sum_measureReal_mul {κ : Kernel S S} [IsMarkovKernel κ] {A : Set S}
    (hA : ∀ x, ∃ n : ℕ, 0 < (κ ^ n) x A) {u : S → ℝ} (hA0 : ∀ a ∈ A, u a ≤ 0)
    (hu : ∀ x ∉ A, u x ≤ ∑ y, (κ x).real {y} * u y) (x : S) : u x ≤ 0 := by
  classical
  have : Nonempty S := ⟨x⟩
  -- The positive part `f` of `u` is subharmonic everywhere, hence for every power of the chain.
  set f : S → ℝ := fun y => max (u y) 0 with hf
  have hsub (y : S) : f y ≤ (κ.transitionMatrix *ᵥ f) y := by
    have hnn : 0 ≤ (κ.transitionMatrix *ᵥ f) y :=
      le_transitionMatrix_mulVec_apply_of_forall_le (fun z => le_max_right _ _) y
    by_cases hy : y ∈ A
    · exact (max_eq_right (hA0 y hy)).trans_le hnn
    · refine max_le ((hu y hy).trans ?_) hnn
      rw [← transitionMatrix_mulVec_apply]
      exact transitionMatrix_mulVec_mono κ (fun z => le_max_left _ _) y
  have hpow (n : ℕ) (y : S) : f y ≤ ((κ ^ n).transitionMatrix *ᵥ f) y := by
    rw [transitionMatrix_pow]
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact (hsub y).trans (transitionMatrix_mulVec_mono κ ih y)
  -- At a maximum `x₀` of `f`, the law after `n` steps charges `A`, where `f` vanishes.
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max f
  obtain ⟨n, hn⟩ := hA x₀
  have hAm : MeasurableSet A := A.toFinite.measurableSet
  have hle : f x₀ ≤ f x₀ - ((κ ^ n) x₀).real A * f x₀ :=
    calc f x₀ ≤ ((κ ^ n).transitionMatrix *ᵥ f) x₀ := hpow n x₀
      _ = ∫ y, f y ∂(κ ^ n) x₀ := by rw [transitionMatrix_mulVec]
      _ ≤ ∫ y, (f x₀ - A.indicator (fun _ => f x₀) y) ∂(κ ^ n) x₀ := by
          refine integral_mono Integrable.of_finite Integrable.of_finite fun y => ?_
          by_cases hy : y ∈ A
          · simp only [Set.indicator_of_mem hy, sub_self, hf, max_eq_right (hA0 y hy), le_rfl]
          · simpa only [Set.indicator_of_notMem hy, sub_zero] using hx₀ y
      _ = f x₀ - ((κ ^ n) x₀).real A * f x₀ := by
          rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const,
            integral_indicator_const _ hAm, probReal_univ, one_smul, smul_eq_mul]
  have hpos : 0 < ((κ ^ n) x₀).real A := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)
  have hmax : f x₀ ≤ 0 := by nlinarith
  exact (le_max_left _ _).trans ((hx₀ x).trans hmax)

/-- The real mass row vector of a finite invariant measure is fixed by the transition
matrix, even when the kernel is not finite. -/
theorem Invariant.vecMul_transitionMatrix {κ : Kernel S S} {π : Measure S}
    [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    (fun x => π.real {x}) ᵥ* κ.transitionMatrix = fun x => π.real {x} := by
  funext y
  simpa only [Matrix.vecMul, dotProduct, transitionMatrix_apply] using
    hπ.sum_measureReal_mul_measureReal y

/-- A finite measure is invariant for a finite kernel exactly when its real mass row vector is
fixed by the real transition matrix: `Σ_x π {x} · P x y = π {y}` for every `y`. -/
theorem invariant_iff_vecMul_transitionMatrix (κ : Kernel S S) [IsFiniteKernel κ]
    (π : Measure S) [IsFiniteMeasure π] :
    κ.Invariant π ↔ (fun x => π.real {x}) ᵥ* κ.transitionMatrix = fun x => π.real {x} := by
  refine ⟨Invariant.vecMul_transitionMatrix, ?_⟩
  rw [invariant_iff_vecMul, funext_iff, funext_iff]
  intro h y
  rw [← NNReal.coe_inj, ← NNReal.coe_toRealHom, RingHom.map_vecMul]
  simpa [transitionMatrix_def, Function.comp_def, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]
    using h y

/-- One step of a kernel preserves integrals against an invariant finite measure:
`E_π (P g) = E_π g`. The kernel need not be finite. -/
theorem Invariant.integral_transitionMatrix_mulVec {κ : Kernel S S}
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (g : S → ℝ) :
    ∫ x, (κ.transitionMatrix *ᵥ g) x ∂π = ∫ x, g x ∂π := by
  have hdot (v : S → ℝ) : ∫ x, v x ∂π = (fun x => π.real {x}) ⬝ᵥ v := by
    simp [integral_fintype Integrable.of_finite, dotProduct]
  rw [hdot, hdot, Matrix.dotProduct_mulVec, hπ.vecMul_transitionMatrix]

/-- An eigenfunction of the transition matrix for an eigenvalue other than `1` has mean zero under
every finite stationary measure. The kernel need not be finite. -/
theorem Invariant.integral_eq_zero_of_mulVec_eq_smul {κ : Kernel S S}
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) {v : S → ℂ} {z : ℂ}
    (hzv : κ.transitionMatrix.map (algebraMap ℝ ℂ) *ᵥ v = z • v) (hz1 : z ≠ 1) :
    ∫ x, v x ∂π = 0 := by
  set u : S → ℂ := fun x ↦ algebraMap ℝ ℂ (π.real {x})
  -- Stationarity is the row-vector identity `u ᵥ* P = u`.
  have hu : u ᵥ* κ.transitionMatrix.map (algebraMap ℝ ℂ) = u := by
    funext y
    have h := RingHom.map_vecMul (algebraMap ℝ ℂ) κ.transitionMatrix (fun x ↦ π.real {x}) y
    rw [hπ.vecMul_transitionMatrix] at h
    exact h.symm
  have hmean : ∫ x, v x ∂π = u ⬝ᵥ v := by
    simp [integral_fintype Integrable.of_finite, u, dotProduct, Complex.real_smul]
  have h : z * (u ⬝ᵥ v) = u ⬝ᵥ v := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← hzv, Matrix.dotProduct_mulVec, hu]
  rw [hmean]
  exact (mul_eq_zero.1 (by linear_combination h)).resolve_left (sub_ne_zero.2 hz1)

end Fintype

section Reversible

variable [MeasurableSingletonClass S]

/-- Detailed balance in real coordinates: if `κ` is reversible for `π`, then
`π {x} · P x y = π {y} · P y x` for all states. Neither the measure nor the kernel needs to be
finite, since an infinite mass becomes `0` on both sides. -/
theorem IsReversible.measureReal_mul_transitionMatrix {κ : Kernel S S} {π : Measure S}
    (h : κ.IsReversible π) (x y : S) :
    π.real {x} * κ.transitionMatrix x y = π.real {y} * κ.transitionMatrix y x := by
  have hxy := h (measurableSet_singleton x) (measurableSet_singleton y)
  simp only [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul] at hxy
  simp only [transitionMatrix_apply, measureReal_def, ← ENNReal.toReal_mul, hxy]

/-- A finite kernel on a countable space is reversible for a finite measure exactly when the real
detailed balance equations `π {x} · P x y = π {y} · P y x` hold for all states. -/
theorem isReversible_iff_measureReal_mul_transitionMatrix [Countable S] (κ : Kernel S S)
    [IsFiniteKernel κ] (π : Measure S) [IsFiniteMeasure π] :
    κ.IsReversible π ↔
      ∀ x y, π.real {x} * κ.transitionMatrix x y = π.real {y} * κ.transitionMatrix y x := by
  refine ⟨IsReversible.measureReal_mul_transitionMatrix, fun h => ?_⟩
  refine isReversible_iff_singleton.2 fun x y => ?_
  have hxy := h x y
  simp only [transitionMatrix_apply, measureReal_def, ← ENNReal.toReal_mul] at hxy
  exact (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top _ _)
    (measure_ne_top _ _)) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1 hxy

end Reversible

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

variable {S : Type*} [MeasurableSpace S]

/-- The stationary matrix `Π` of a measure `π`: every row is the mass vector of `π`, so
`Π x y = π {y}`. For a finite measure it sends a function to the constant function equal to its
`π`-integral (`stationaryMatrix_mulVec`). -/
def stationaryMatrix (π : Measure S) : Matrix S S ℝ :=
  Matrix.replicateRow S fun y => π.real {y}

/-- The stationary matrix is the matrix whose rows all equal the mass vector of `π`. -/
theorem stationaryMatrix_def (π : Measure S) :
    π.stationaryMatrix = Matrix.replicateRow S fun y => π.real {y} := (rfl)

/-- The entries of the stationary matrix are the singleton masses of the measure. -/
@[simp]
theorem stationaryMatrix_apply (π : Measure S) (x y : S) : π.stationaryMatrix x y = π.real {y} :=
  Matrix.replicateRow_apply _ _ _

variable [Fintype S] [MeasurableSingletonClass S]

/-- The stationary matrix of a finite measure sends a function to the constant function equal to
its `π`-integral. -/
@[simp]
theorem stationaryMatrix_mulVec (π : Measure S) [IsFiniteMeasure π] (v : S → ℝ) :
    π.stationaryMatrix *ᵥ v = fun _ => ∫ y, v y ∂π := by
  funext x
  simp [Matrix.mulVec, dotProduct, integral_fintype Integrable.of_finite]

/-- The stationary matrix of a finite measure annihilates exactly the functions of zero integral. -/
@[simp↓]
theorem stationaryMatrix_mulVec_eq_zero_iff (π : Measure S) [IsFiniteMeasure π] (v : S → ℝ) :
    π.stationaryMatrix *ᵥ v = 0 ↔ (∫ x, v x ∂π) = 0 := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact iff_of_true (Subsingleton.elim _ _) integral_of_isEmpty
  obtain ⟨x⟩ := hS
  rw [stationaryMatrix_mulVec, funext_iff]
  exact ⟨fun hz => hz x, fun hz _ => hz⟩

omit [MeasurableSingletonClass S] in
/-- A row vector times the stationary matrix is the mass vector of `π`, scaled by the sum of the
row vector. -/
@[simp]
theorem vecMul_stationaryMatrix (π : Measure S) (w : S → ℝ) :
    w ᵥ* π.stationaryMatrix = (∑ x, w x) • fun y => π.real {y} := by
  funext y
  simp [Matrix.vecMul, dotProduct, Finset.sum_mul]

/-- The product of two stationary matrices is the second one, scaled by the total mass of the
first measure. In particular `Π Π = Π` for a probability measure. -/
@[simp]
theorem stationaryMatrix_mul_stationaryMatrix (π ν : Measure S) [IsFiniteMeasure π] :
    π.stationaryMatrix * ν.stationaryMatrix = π.real Set.univ • ν.stationaryMatrix := by
  ext x y
  simp [Matrix.mul_apply, ← Finset.sum_mul]

/-- The stationary matrix of a probability measure is idempotent: `Π Π = Π`. -/
theorem stationaryMatrix_mul_self (π : Measure S) [IsProbabilityMeasure π] :
    π.stationaryMatrix * π.stationaryMatrix = π.stationaryMatrix := by
  rw [stationaryMatrix_mul_stationaryMatrix, probReal_univ, one_smul]

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- A Markov kernel fixes the stationary matrix from the left: `P Π = Π`, since the rows of `P`
sum to `1`. -/
@[simp]
theorem transitionMatrix_mul_stationaryMatrix (κ : Kernel S S) [IsMarkovKernel κ]
    (π : Measure S) : κ.transitionMatrix * π.stationaryMatrix = π.stationaryMatrix := by
  ext x y
  simp only [Matrix.mul_apply, Measure.stationaryMatrix_apply, ← Finset.sum_mul,
    sum_transitionMatrix_apply, one_mul]

/-- An invariant finite measure makes the stationary matrix absorb the transition matrix from the
right: `Π P = Π`. The kernel need not be finite. -/
theorem Invariant.stationaryMatrix_mul_transitionMatrix {κ : Kernel S S}
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    π.stationaryMatrix * κ.transitionMatrix = π.stationaryMatrix := by
  ext x y
  simpa only [Matrix.mul_apply, Measure.stationaryMatrix_apply, Matrix.vecMul, dotProduct] using
    congrFun hπ.vecMul_transitionMatrix y

/-- For a finite invariant measure, multiplying `1 - P + Π` by `Π` on the left gives `Π²`. -/
theorem Invariant.stationaryMatrix_mul_one_sub_transitionMatrix_add_stationaryMatrix [DecidableEq S]
    {κ : Kernel S S} {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    π.stationaryMatrix * (1 - κ.transitionMatrix + π.stationaryMatrix) =
      π.stationaryMatrix * π.stationaryMatrix := by
  rw [mul_add, mul_sub, mul_one, hπ.stationaryMatrix_mul_transitionMatrix]
  rw [sub_self, zero_add]

/-- For a Markov kernel and any measure, multiplying `1 - P + Π` by `Π` on the right gives `Π²`,
which is `Π` for a probability measure (`Measure.stationaryMatrix_mul_self`). -/
theorem one_sub_transitionMatrix_add_stationaryMatrix_mul_stationaryMatrix [DecidableEq S]
    (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) :
    (1 - κ.transitionMatrix + π.stationaryMatrix) * π.stationaryMatrix =
      π.stationaryMatrix * π.stationaryMatrix := by
  rw [add_mul, sub_mul, one_mul, transitionMatrix_mul_stationaryMatrix, sub_self, zero_add]

/-- For a Markov kernel with an invariant probability measure `π`, the powers of `P - Π` are the
centred powers of `P`: `(P - Π) ^ t = P ^ t - Π` for every `t ≠ 0`. -/
theorem transitionMatrix_sub_stationaryMatrix_pow [DecidableEq S] (κ : Kernel S S)
    [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) {t : ℕ}
    (ht : t ≠ 0) :
    (κ.transitionMatrix - π.stationaryMatrix) ^ t =
      κ.transitionMatrix ^ t - π.stationaryMatrix := by
  induction t with
  | zero => exact absurd rfl ht
  | succ t ih =>
    rcases eq_or_ne t 0 with rfl | ht'
    · simp
    have hpow : κ.transitionMatrix ^ t * π.stationaryMatrix = π.stationaryMatrix := by
      rw [← transitionMatrix_pow, transitionMatrix_mul_stationaryMatrix]
    rw [pow_succ, ih ht', pow_succ, sub_mul, mul_sub, mul_sub, hpow,
      hπ.stationaryMatrix_mul_transitionMatrix, Measure.stationaryMatrix_mul_self]
    abel

/-- `(1 - P + Π) (P ^ t - Π) = (P ^ t - Π) - (P ^ (t + 1) - Π)` for a stationary probability. -/
theorem Invariant.one_sub_transitionMatrix_add_stationaryMatrix_mul_pow_sub [DecidableEq S]
    {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (t : ℕ) :
    (1 - κ.transitionMatrix + π.stationaryMatrix) *
        (κ.transitionMatrix ^ t - π.stationaryMatrix) =
      (κ.transitionMatrix ^ t - π.stationaryMatrix) -
        (κ.transitionMatrix ^ (t + 1) - π.stationaryMatrix) := by
  have hPiP : π.stationaryMatrix * κ.transitionMatrix ^ t = π.stationaryMatrix := by
    rw [← transitionMatrix_pow,
      Invariant.stationaryMatrix_mul_transitionMatrix (κ := κ ^ t) (hπ.pow_comp t)]
  rw [mul_sub, add_mul, sub_mul, one_mul, add_mul, sub_mul, one_mul,
    transitionMatrix_mul_stationaryMatrix, Measure.stationaryMatrix_mul_self, hPiP, ← pow_succ']
  abel

/-- The `(x, y)` entry of `P ^ t - Π` is `κ ^ t (x, {y}) - π {y}`. -/
theorem transitionMatrix_pow_sub_stationaryMatrix_apply [DecidableEq S] (κ : Kernel S S)
    [IsFiniteKernel κ] (π : Measure S) (t : ℕ) (x y : S) :
    (κ.transitionMatrix ^ t - π.stationaryMatrix) x y = ((κ ^ t) x).real {y} - π.real {y} := by
  rw [Matrix.sub_apply, ← transitionMatrix_pow, transitionMatrix_apply,
    Measure.stationaryMatrix_apply]

/-- `(P ^ t - Π) f` at `x` is the difference of the means of `f` under `κ ^ t (x, ·)` and `π`. -/
theorem transitionMatrix_pow_sub_stationaryMatrix_mulVec_apply [DecidableEq S] (κ : Kernel S S)
    [IsFiniteKernel κ] (π : Measure S) [IsFiniteMeasure π] (t : ℕ) (f : S → ℝ) (x : S) :
    ((κ.transitionMatrix ^ t - π.stationaryMatrix) *ᵥ f) x =
      ∫ y, f y ∂(κ ^ t) x - ∫ y, f y ∂π := by
  rw [Matrix.sub_mulVec, ← transitionMatrix_pow, transitionMatrix_mulVec,
    Measure.stationaryMatrix_mulVec, Pi.sub_apply]

end ProbabilityTheory.Kernel
