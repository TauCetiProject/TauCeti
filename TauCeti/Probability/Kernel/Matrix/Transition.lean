/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.Kernel.Matrix.Invariance
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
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
  `g`; for a Markov kernel it fixes the constants (`transitionMatrix_mulVec_const`) and stays
  between the bounds of `g` (`transitionMatrix_mulVec_apply_le_of_forall_le`,
  `le_transitionMatrix_mulVec_apply_of_forall_le`).
* `ProbabilityTheory.Kernel.invariant_iff_vecMul_transitionMatrix`: stationarity of a finite
  measure as the real row-vector identity `π ᵥ* P = π`, read entrywise in
  `ProbabilityTheory.Kernel.Invariant.sum_measureReal_mul_transitionMatrix`.
* `MeasureTheory.Measure.stationaryMatrix`: the matrix with every row equal to `π`.
* `ProbabilityTheory.Kernel.transitionMatrix_sub_stationaryMatrix_pow`: `(P - Π) ^ t = P ^ t - Π`
  for `t ≠ 0`.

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

omit [Fintype S] in
/-- The identity kernel has the identity transition matrix. -/
@[simp]
theorem transitionMatrix_id [DecidableEq S] : (Kernel.id : Kernel S S).transitionMatrix = 1 := by
  rw [transitionMatrix, toMatrix_id, Matrix.map_one _ NNReal.coe_zero NNReal.coe_one]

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

/-- A finite measure is invariant for a finite kernel exactly when its real mass row vector is
fixed by the real transition matrix: `Σ_x π {x} · P x y = π {y}` for every `y`. -/
theorem invariant_iff_vecMul_transitionMatrix (κ : Kernel S S) [IsFiniteKernel κ]
    (π : Measure S) [IsFiniteMeasure π] :
    κ.Invariant π ↔ (fun x => π.real {x}) ᵥ* κ.transitionMatrix = fun x => π.real {x} := by
  rw [invariant_iff_vecMul, funext_iff, funext_iff]
  refine forall_congr' fun y => ?_
  rw [← NNReal.coe_inj, ← NNReal.coe_toRealHom, RingHom.map_vecMul]
  simp [transitionMatrix, Function.comp_def, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]

/-- For a finite measure `π` invariant under a kernel, every state receives its own mass:
`Σ_x π {x} · P x y = π {y}`. The kernel need not be finite. -/
theorem Invariant.sum_measureReal_mul_transitionMatrix {κ : Kernel S S} {π : Measure S}
    [IsFiniteMeasure π] (hπ : κ.Invariant π) (y : S) :
    ∑ x, π.real {x} * κ.transitionMatrix x y = π.real {y} := by
  have h := invariant_iff_singleton.1 hπ y
  rw [tsum_fintype] at h
  -- Each flux into `y` is at most `π {y} < ∞`.
  have hfin (x : S) : π {x} * κ x {y} ≠ ∞ :=
    ne_top_of_le_ne_top (h.symm ▸ measure_ne_top π {y})
      (Finset.single_le_sum (f := fun z => π {z} * κ z {y}) (fun z _ => zero_le)
        (Finset.mem_univ x))
  simp only [transitionMatrix_apply, measureReal_def, ← ENNReal.toReal_mul]
  rw [← ENNReal.toReal_sum fun x _ => hfin x, h]

end Fintype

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
right: `Π P = Π`. -/
theorem Invariant.stationaryMatrix_mul_transitionMatrix {κ : Kernel S S} [IsFiniteKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    π.stationaryMatrix * κ.transitionMatrix = π.stationaryMatrix := by
  ext x y
  have h := congrFun ((κ.invariant_iff_vecMul_transitionMatrix π).mp hπ) y
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using h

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

end ProbabilityTheory.Kernel
