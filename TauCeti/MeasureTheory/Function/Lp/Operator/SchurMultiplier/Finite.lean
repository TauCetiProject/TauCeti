/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.Finite
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Norm

/-!
# Schur multipliers on finite sets

Let `ι` and `κ` be finite types with counting measure. Hilbert–Schmidt operators `L²(κ) → L²(ι)`
are the `ι × κ` matrices (`TauCeti.SchattenClass.toMatrix`), and a symbol `M` is a matrix as well,
with class `TauCeti.matrixSymbol M` in `L^∞`. This file identifies the Schur multiplier `S_M` of
`TauCeti.schurMultiplierOperator` with the Hadamard product `A ↦ M ⊙ A`
(`TauCeti.SchattenClass.toMatrix_schurMultiplierOperator`), and its `S_p` norm
`TauCeti.schurMultiplierNorm` with the norm of `A ↦ M ⊙ A` for the Schatten norms
`TauCeti.UnitarilyInvariantSeminorm.schatten` of matrices, for every `1 ≤ p ≤ ∞`:

* `‖S_M‖_p` is finite (`TauCeti.schurMultiplierNorm_matrixSymbol_ne_top`);
* `‖M ⊙ A‖_p ≤ C ‖A‖_p` for every matrix `A` exactly when `‖S_M‖_p ≤ C`
  (`TauCeti.schurMultiplierNorm_matrixSymbol_le_iff`), so that `‖S_M‖_p` is the least such
  constant;
* `‖S_M‖_p = sup {‖M ⊙ A‖_p : ‖A‖_p ≤ 1}` (`TauCeti.schurMultiplierNorm_matrixSymbol_eq_iSup`).

## References

* V. Lafforgue and M. de la Salle, *Noncommutative Lp-spaces without the completely bounded
  approximation property*, Duke Math. J. **160** (2011), 71–116.
* G. Pisier, *Grothendieck's theorem, past and present*, Bull. Amer. Math. Soc. **49** (2012),
  237–323.
-/

public section

noncomputable section

open MeasureTheory Matrix TauCeti.UnitarilyInvariantSeminorm
open scoped ENNReal

namespace TauCeti

variable {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- The class in `L^∞(ι × κ)` of a matrix `M`, as the symbol `(i, j) ↦ M i j`. -/
def matrixSymbol (M : Matrix ι κ 𝕜) :
    Lp 𝕜 ∞ ((Measure.count : Measure ι).prod (Measure.count : Measure κ)) :=
  (memLp_top_of_bound (f := fun z : ι × κ ↦ M z.1 z.2)
    (measurable_of_countable _).aestronglyMeasurable (∑ i, ∑ j, ‖M i j‖) (.of_forall fun z ↦
      (Finset.single_le_sum (f := fun j ↦ ‖M z.1 j‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ z.2)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖M i j‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ z.1)))).toLp _

@[simp]
theorem matrixSymbol_apply (M : Matrix ι κ 𝕜) (z : ι × κ) : matrixSymbol M z = M z.1 z.2 :=
  ae_iff_of_countable.1 (MemLp.coeFn_toLp _) z (by simp)

/-- Every class in `L^∞(ι × κ)` is the symbol of the matrix of its values. -/
theorem matrixSymbol_of (M : Lp 𝕜 ∞ ((Measure.count : Measure ι).prod
    (Measure.count : Measure κ))) : matrixSymbol (.of fun i j ↦ M (i, j)) = M :=
  Lp.ext (.of_forall fun z ↦ by simp)

variable [DecidableEq κ]

/-- **Schur multipliers are Hadamard products**: `S_M(A) = M ⊙ A`. -/
@[simp]
theorem SchattenClass.toMatrix_schurMultiplierOperator (M : Matrix ι κ 𝕜)
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι))) :
    toMatrix ι κ 𝕜 (schurMultiplierOperator (matrixSymbol M) A) = M ⊙ toMatrix ι κ 𝕜 A := by
  ext i j
  rw [toMatrix_apply, inner_countHilbertBasis_schurMultiplierOperator, matrixSymbol_apply,
    hadamard_apply, toMatrix_apply]

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace κ]
  [MeasurableSingletonClass κ] in
/-- Multiplication `A ↦ M ⊙ A` by a fixed matrix is bounded for the Schatten norms. -/
private theorem schatten_hadamard_le [DecidableEq ι] (M A : Matrix ι κ 𝕜) :
    schatten 𝕜 _ _ p (toEuclideanLin (M ⊙ A)) ≤
      (∑ i, ∑ j, ‖M i j‖ * schatten 𝕜 _ _ p (toEuclideanLin (single i j (1 : 𝕜)))) *
        schatten 𝕜 _ _ p (toEuclideanLin A) := by
  have hsum : toEuclideanLin (M ⊙ A) =
      ∑ i, ∑ j, (M i j * A i j) • toEuclideanLin (single i j (1 : 𝕜)) := by
    conv_lhs => rw [matrix_eq_sum_single (M ⊙ A)]
    simp only [map_sum, ← map_smul, smul_single, smul_eq_mul, mul_one, hadamard_apply]
  rw [hsum, Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.le_sum_of_subadditive _ (map_zero _).le (map_add_le_add _) _ _).trans
    (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [map_smul_eq_mul, norm_mul, mul_right_comm]
  gcongr
  exact A.norm_apply_le_schatten p i j

/-- **The `S_p` norm of a Schur multiplier on finite sets** is the least constant `C` with
`‖M ⊙ A‖_p ≤ C ‖A‖_p` for every matrix `A`. -/
theorem schurMultiplierNorm_matrixSymbol_le_iff (M : Matrix ι κ 𝕜) {C : ℝ} (hC : 0 ≤ C) :
    schurMultiplierNorm p (matrixSymbol M) ≤ ENNReal.ofReal C ↔
      ∀ A : Matrix ι κ 𝕜, schatten 𝕜 _ _ p (toEuclideanLin (M ⊙ A)) ≤
        C * schatten 𝕜 _ _ p (toEuclideanLin A) := by
  refine ⟨fun h A ↦ ?_, fun h ↦ schurMultiplierNorm_le fun A hA ↦ ?_⟩
  · obtain ⟨A, rfl⟩ := (SchattenClass.toMatrix ι κ 𝕜).surjective A
    have hA := schattenGauge_schurMultiplierOperator_le (p := p) (matrixSymbol M) (A := A)
      (by rw [SchattenClass.schattenGauge_eq_ofReal_schatten_toMatrix]; exact ENNReal.ofReal_ne_top)
    rw [SchattenClass.schattenGauge_eq_ofReal_schatten_toMatrix,
      SchattenClass.schattenGauge_eq_ofReal_schatten_toMatrix,
      SchattenClass.toMatrix_schurMultiplierOperator] at hA
    have hA' := hA.trans (mul_le_mul_left h _)
    rwa [← ENNReal.ofReal_mul hC,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (apply_nonneg _ _))] at hA'
  · rw [SchattenClass.schattenGauge_eq_ofReal_schatten_toMatrix] at hA ⊢
    rw [SchattenClass.toMatrix_schurMultiplierOperator]
    calc _ ≤ ENNReal.ofReal
          (C * schatten 𝕜 _ _ p (toEuclideanLin (SchattenClass.toMatrix ι κ 𝕜 A))) :=
          ENNReal.ofReal_le_ofReal (h _)
      _ ≤ ENNReal.ofReal C * 1 := by rw [ENNReal.ofReal_mul hC]; gcongr
      _ = _ := mul_one _

omit [DecidableEq κ] in
/-- On finite sets every Schur multiplier is bounded on every Schatten class. -/
theorem schurMultiplierNorm_matrixSymbol_ne_top (M : Matrix ι κ 𝕜) :
    schurMultiplierNorm p (matrixSymbol M) ≠ ∞ := by
  classical
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((schurMultiplierNorm_matrixSymbol_le_iff p M (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg _ _))).2
        (schatten_hadamard_le p M))

/-- `‖S_M‖_p = sup {‖M ⊙ A‖_p : ‖A‖_p ≤ 1}`, the supremum over matrices `A` for the Schatten
norms. -/
theorem schurMultiplierNorm_matrixSymbol_eq_iSup (M : Matrix ι κ 𝕜) :
    schurMultiplierNorm p (matrixSymbol M) =
      ⨆ (A : Matrix ι κ 𝕜) (_ : schatten 𝕜 _ _ p (toEuclideanLin A) ≤ 1),
        ENNReal.ofReal (schatten 𝕜 _ _ p (toEuclideanLin (M ⊙ A))) := by
  rw [schurMultiplierNorm_def, schattenMapNorm_def]
  refine (SchattenClass.toMatrix ι κ 𝕜).surjective.iSup_congr _ fun A ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, SchattenClass.schattenGauge_eq_ofReal_schatten_toMatrix,
    SchattenClass.toMatrix_schurMultiplierOperator, ENNReal.ofReal_le_one]

end TauCeti
