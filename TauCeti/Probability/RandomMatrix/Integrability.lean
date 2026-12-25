/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Matrix.Exponential.Order
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Integrability of random matrix powers and exponentials

The trace of a product of `k` square matrices is a finite sum, over the closed walks of length
`k`, of the products of the `k` entries read along the walk (`Matrix.trace_list_ofFn_prod`). For
`k ≠ 0`, Hölder's inequality therefore puts the trace of a product of `k` random matrices, and in
particular of `A ^ k`, in `Lᵖ` for any measure when every entry lies in `L^(p * k)`. For `k = 0`
the trace is the constant `card ι`, and the theorems assume a finite measure in that case. Neither
independence nor centering is needed.

## Main results

* `TauCeti.memLp_trace_list_ofFn_prod` and `TauCeti.memLp_trace_pow`: with entries in
  `L^(p * k)`, the trace of a product of `k` random matrices, and `(A ^ k).trace`, lie in `Lᵖ`;
  the measure is assumed finite when `k = 0`.
* `MeasureTheory.AEStronglyMeasurable.integrable_exp_smul_of_spectrum_le`: integrability of
  `exp (θ X)` for a random Hermitian matrix with eigenvalues bounded above and `0 ≤ θ`,
  under a finite measure.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace TauCeti

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
  [NormedCommRing 𝕜]

/-- The trace of a product of `k` random square matrices lies in `Lᵖ` for every `p : ℝ≥0∞`
whenever all of their entries lie in `L^(p * k)`. The measure is assumed finite when `k = 0`,
where the product is the identity matrix and the trace is constant. Neither independence nor
centering is required. -/
theorem memLp_trace_list_ofFn_prod {k : ℕ} {A : Fin k → Ω → Matrix ι ι 𝕜} {p : ℝ≥0∞}
    (hP : k = 0 → IsFiniteMeasure P) (hA : ∀ t i j, MemLp (fun ω ↦ A t ω i j) (p * k) P) :
    MemLp (fun ω ↦ (List.ofFn fun t ↦ A t ω).prod.trace) p P := by
  rcases eq_or_ne k 0 with rfl | hk
  · have := hP rfl
    simp [memLp_const]
  · have : NeZero k := ⟨hk⟩
    simp_rw [trace_list_ofFn_prod]
    refine memLp_finsetSum Finset.univ fun w _ ↦
      memLp_fun_prod_of_memLp_mul_card ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
        fun t _ ↦ ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact hA _ _ _

/-- The trace of the `k`th power of a random square matrix lies in `Lᵖ` for every `p : ℝ≥0∞`
whenever all of its entries lie in `L^(p * k)`. The measure is assumed finite when `k = 0`, where
the trace is constant. Neither independence nor centering is required. -/
theorem memLp_trace_pow {A : Ω → Matrix ι ι 𝕜} {p : ℝ≥0∞} {k : ℕ}
    (hP : k = 0 → IsFiniteMeasure P) (hA : ∀ i j, MemLp (fun ω ↦ A ω i j) (p * k) P) :
    MemLp (fun ω ↦ (A ω ^ k).trace) p P := by
  simpa only [List.ofFn_const, List.prod_replicate] using
    memLp_trace_list_ofFn_prod (A := fun _ : Fin k ↦ A) hP fun _ ↦ hA

end TauCeti

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MeasureTheory.AEStronglyMeasurable

variable {Ω n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n] [DecidableEq n]
  {𝕜 : Type*} [RCLike 𝕜] {X : Ω → Matrix n n 𝕜}

/-- A random Hermitian matrix `X` with eigenvalues at most `b` almost surely has an integrable
exponential `exp (θ X)` for every `0 ≤ θ`, under a finite measure: `‖exp (θ X)‖ ≤ e^{θ b}`. -/
theorem integrable_exp_smul_of_spectrum_le [IsFiniteMeasure μ] (hXm : AEStronglyMeasurable X μ)
    (hX : ∀ᵐ ω ∂μ, (X ω).IsHermitian) {b θ : ℝ}
    (hXb : ∀ᵐ ω ∂μ, ∀ x ∈ spectrum ℝ (X ω), x ≤ b) (hθ : 0 ≤ θ) :
    Integrable (fun ω ↦ NormedSpace.exp (θ • X ω)) μ := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix n n 𝕜) := .restrictScalars ℚ ℝ _
  refine (integrable_const (Real.exp (θ * b))).mono'
    ((NormedSpace.exp_continuous.comp (continuous_const_smul θ)).comp_aestronglyMeasurable hXm) ?_
  filter_upwards [hX, hXb] with ω hω hωb
  have hsa : IsSelfAdjoint (θ • X ω) := (IsSelfAdjoint.all θ).smul hω.isSelfAdjoint
  refine (Matrix.isHermitian_iff_isSelfAdjoint.2 hsa).norm_exp_le
    ((le_algebraMap_iff_spectrum_le hsa).1 ?_)
  rw [Algebra.algebraMap_eq_smul_one, mul_smul, ← Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_left (le_algebraMap_of_spectrum_le hωb hω.isSelfAdjoint) hθ

end MeasureTheory.AEStronglyMeasurable
