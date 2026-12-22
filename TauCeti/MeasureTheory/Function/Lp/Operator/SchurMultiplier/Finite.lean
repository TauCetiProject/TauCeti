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
with class `Matrix.schurSymbol M` in `L^∞`, whose norm is the largest absolute value of an entry
(`Matrix.eNorm_schurSymbol`, `Matrix.norm_schurSymbol`). This file identifies the Schur
multiplier `S_M` of `TauCeti.schurMultiplierOperator` with the Hadamard product `A ↦ M ⊙ A`
(`TauCeti.SchattenClass.toMatrix_schurMultiplierOperator`), and its `S_p` norm
`TauCeti.schurMultiplierNorm` with the norm of `A ↦ M ⊙ A` for the Schatten norms
`TauCeti.UnitarilyInvariantSeminorm.schatten` of matrices, for every `1 ≤ p ≤ ∞`:

* `‖S_M‖_p` is finite (`TauCeti.schurMultiplierNorm_schurSymbol_ne_top`);
* `‖M ⊙ A‖_p ≤ C ‖A‖_p` for every matrix `A` exactly when `‖S_M‖_p ≤ C`
  (`TauCeti.schurMultiplierNorm_schurSymbol_le_iff`), so that `‖S_M‖_p` is the least such
  constant;
* `‖S_M‖_p = sup {‖M ⊙ A‖_p : ‖A‖_p ≤ 1}` (`TauCeti.schurMultiplierNorm_schurSymbol_eq_iSup`).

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

/-- The **symbol** of a matrix `M`: its class in `L^∞(ι × κ)`, the function `(i, j) ↦ M i j`. -/
def _root_.Matrix.schurSymbol (M : Matrix ι κ 𝕜) :
    Lp 𝕜 ∞ ((Measure.count : Measure ι).prod (Measure.count : Measure κ)) :=
  (MemLp.of_discrete (f := fun z : ι × κ ↦ M z.1 z.2)).toLp _

@[simp]
theorem _root_.Matrix.schurSymbol_apply (M : Matrix ι κ 𝕜) (z : ι × κ) :
    M.schurSymbol z = M z.1 z.2 :=
  ae_iff_of_countable.1 (MemLp.coeFn_toLp _) z (by simp)

theorem _root_.Matrix.schurSymbol_injective :
    Function.Injective (schurSymbol : Matrix ι κ 𝕜 → Lp 𝕜 ∞ _) := fun M N h ↦ by
  ext i j
  simpa using congr($h (i, j))

@[simp]
theorem _root_.Matrix.schurSymbol_inj {M N : Matrix ι κ 𝕜} :
    M.schurSymbol = N.schurSymbol ↔ M = N :=
  schurSymbol_injective.eq_iff

@[simp]
theorem _root_.Matrix.schurSymbol_zero :
    (0 : Matrix ι κ 𝕜).schurSymbol = 0 :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_zero 𝕜 ∞ _] with z hz
    rw [hz]
    simp

@[simp]
theorem _root_.Matrix.schurSymbol_add (M N : Matrix ι κ 𝕜) :
    (M + N).schurSymbol = M.schurSymbol + N.schurSymbol :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_add M.schurSymbol N.schurSymbol] with z hz
    rw [hz]
    simp

@[simp]
theorem _root_.Matrix.schurSymbol_smul (c : 𝕜) (M : Matrix ι κ 𝕜) :
    (c • M).schurSymbol = c • M.schurSymbol :=
  Lp.ext <| by
    filter_upwards [Lp.coeFn_smul c M.schurSymbol] with z hz
    rw [hz]
    simp

@[simp]
theorem _root_.Matrix.schurSymbol_neg (M : Matrix ι κ 𝕜) :
    (-M).schurSymbol = -M.schurSymbol := by
  rw [← neg_one_smul 𝕜 M, schurSymbol_smul, neg_one_smul]

@[simp]
theorem _root_.Matrix.schurSymbol_sub (M N : Matrix ι κ 𝕜) :
    (M - N).schurSymbol = M.schurSymbol - N.schurSymbol := by
  rw [sub_eq_add_neg, schurSymbol_add, schurSymbol_neg, sub_eq_add_neg]

/-- Every class in `L^∞(ι × κ)` is the symbol of the matrix of its values. -/
theorem _root_.Matrix.schurSymbol_of (M : Lp 𝕜 ∞ ((Measure.count : Measure ι).prod
    (Measure.count : Measure κ))) : schurSymbol (.of fun i j ↦ M (i, j)) = M :=
  Lp.ext (.of_forall fun z ↦ by simp)

/-- The `L^∞` norm of the symbol of a matrix is the largest absolute value of its entries. -/
theorem _root_.Matrix.eNorm_schurSymbol (M : Matrix ι κ 𝕜) :
    ‖M.schurSymbol‖ₑ = ⨆ i, ⨆ j, ‖M i j‖ₑ := by
  rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _),
    eLpNormEssSup_eq_iSup fun z ↦ ?_, iSup_prod]
  · simp only [schurSymbol_apply]
  · rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    simp

/-- The `L^∞` norm of the symbol of a matrix is the largest absolute value of its entries. -/
theorem _root_.Matrix.norm_schurSymbol (M : Matrix ι κ 𝕜) :
    ‖M.schurSymbol‖ = ⨆ i, ⨆ j, ‖M i j‖ := by
  rw [← toReal_eNorm, eNorm_schurSymbol, ENNReal.toReal_iSup (f := fun i ↦ ⨆ j, ‖M i j‖ₑ)
    fun i ↦ iSup_ne_top fun j ↦ eNorm_ne_top]
  refine iSup_congr fun i ↦ ?_
  rw [ENNReal.toReal_iSup fun j ↦ eNorm_ne_top]
  simp only [toReal_eNorm]

/-- **Schur multipliers are Hadamard products**: `S_M(A) = M ⊙ A`. -/
@[simp]
theorem SchattenClass.toMatrix_schurMultiplierOperator (M : Matrix ι κ 𝕜)
    (A : SchattenClass 𝕜 2 (Lp 𝕜 2 (Measure.count : Measure κ))
      (Lp 𝕜 2 (Measure.count : Measure ι))) :
    toMatrix ι κ 𝕜 (schurMultiplierOperator (schurSymbol M) A) = M ⊙ toMatrix ι κ 𝕜 A := by
  ext i j
  rw [toMatrix_apply, inner_countHilbertBasis_schurMultiplierOperator, schurSymbol_apply,
    hadamard_apply, toMatrix_apply]

variable [DecidableEq κ] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The `S_p` norm of a Schur multiplier on finite sets** is the least constant `C` with
`‖M ⊙ A‖_p ≤ C ‖A‖_p` for every matrix `A`. -/
theorem schurMultiplierNorm_schurSymbol_le_iff (M : Matrix ι κ 𝕜) {C : ℝ} (hC : 0 ≤ C) :
    schurMultiplierNorm p (schurSymbol M) ≤ ENNReal.ofReal C ↔
      ∀ A : Matrix ι κ 𝕜, schatten 𝕜 _ _ p (toEuclideanLin (M ⊙ A)) ≤
        C * schatten 𝕜 _ _ p (toEuclideanLin A) := by
  refine ⟨fun h A ↦ ?_, fun h ↦ schurMultiplierNorm_le fun A hA ↦ ?_⟩
  · obtain ⟨A, rfl⟩ := (SchattenClass.toMatrix ι κ 𝕜).surjective A
    have hA := schattenGauge_schurMultiplierOperator_le (p := p) (schurSymbol M) (A := A)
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
theorem schurMultiplierNorm_schurSymbol_ne_top (M : Matrix ι κ 𝕜) :
    schurMultiplierNorm p (schurSymbol M) ≠ ∞ := by
  classical
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((schurMultiplierNorm_schurSymbol_le_iff p M (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg _ _))).2
        (schatten_hadamard_le p M))

/-- `‖S_M‖_p = sup {‖M ⊙ A‖_p : ‖A‖_p ≤ 1}`, the supremum over matrices `A` for the Schatten
norms. -/
theorem schurMultiplierNorm_schurSymbol_eq_iSup (M : Matrix ι κ 𝕜) :
    schurMultiplierNorm p (schurSymbol M) =
      ⨆ (A : Matrix ι κ 𝕜) (_ : schatten 𝕜 _ _ p (toEuclideanLin A) ≤ 1),
        ENNReal.ofReal (schatten 𝕜 _ _ p (toEuclideanLin (M ⊙ A))) := by
  rw [schurMultiplierNorm_def, schattenMapNorm_def]
  refine (SchattenClass.toMatrix ι κ 𝕜).surjective.iSup_congr _ fun A ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, SchattenClass.schattenGauge_eq_ofReal_schatten_toMatrix,
    SchattenClass.toMatrix_schurMultiplierOperator, ENNReal.ofReal_le_one]

end TauCeti
