/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Examples.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Finite
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Kernel.ChangeOfMeasure
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Invariance
public import TauCeti.MeasureTheory.Function.Lp.Operator.SchurMultiplier.Symmetry
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Examples: Schur multipliers under changes of the measure

* **Weights on a finite set.** If every point of finite sets `ι` and `κ` has positive mass, a
  symbol on `ι × κ` has the norms of its Hadamard multiplier, which are those for counting measure
  (`TauCeti.Examples.SchurMultiplierInvariance.schurMultiplierNorm_eq_schurSymbol`). For
  `M = [[1, 2], [2, 1]]` and the masses `(1, 3)` both norms are `2` for every `p`
  (`TauCeti.Examples.SchurMultiplierInvariance.schurMultiplierNorm_weighted_circulant`). The unitary
  `g ↦ √w g` onto `L²` of counting measure carries a kernel `k` to the matrix
  `[[k₀₀, √3 k₀₁], [√3 k₁₀, 3 k₁₁]]`
  (`TauCeti.Examples.SchurMultiplierInvariance.kernel_compCompₗ_weighted`).
* **An absolutely continuous measure that is not equivalent.** For `δ₀` in place of counting measure
  on `{0, 1}` the norm of a symbol is `|M(0, 0)|`
  (`TauCeti.Examples.SchurMultiplierInvariance.schurMultiplierNorm_dirac`). For
  `M = [[1, 2], [2, 1]]` this is `1`, less than the value `2` for counting measure.
* **A density on the interval.** The measures `dx` and `2x dx` on `[0, 1]` give every symbol the
  same norms (`TauCeti.Examples.SchurMultiplierInvariance.schurMultiplierNorm_linearDensity`).
* **Transposes.** The lower triangular truncation of `2 × 2` matrices has the norm `2 / √3` of the
  upper triangular one at `p = ∞`
  (`TauCeti.Examples.SchurMultiplierInvariance.schurMultiplierNorm_top_transpose_triangle`).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp Matrix Set
open scoped ENNReal InnerProduct NNReal

namespace TauCeti.Examples.SchurMultiplierInvariance

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-! ### Weights on a finite set -/

section Weights

/-- Every measure is absolutely continuous for counting measure. -/
theorem absolutelyContinuous_count {ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (μ : Measure ι) : μ ≪ Measure.count :=
  absolutelyContinuous_of_forall_singleton_ne_zero (by simp)

variable {ι κ : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

variable {μ : Measure ι} {ν : Measure κ} [SigmaFinite μ] [SigmaFinite ν]
  {M : Matrix ι κ 𝕜} {N : Lp 𝕜 ∞ (μ.prod ν)}

/-- **Check: weights on finite sets.** For measures with positive point masses, the symbol `M` has
the `S_p` norm of the Hadamard multiplier of the matrix `M`. -/
theorem schurMultiplierNorm_eq_schurSymbol (hμ : ∀ i, μ {i} ≠ 0) (hν : ∀ j, ν {j} ≠ 0)
    (hN : N =ᵐ[μ.prod ν] fun z ↦ M z.1 z.2) :
    schurMultiplierNorm p N = schurMultiplierNorm p (schurSymbol M) :=
  schurMultiplierNorm_eq_of_absolutelyContinuous (absolutelyContinuous_count μ)
    (absolutelyContinuous_of_forall_singleton_ne_zero hμ) (absolutelyContinuous_count ν)
    (absolutelyContinuous_of_forall_singleton_ne_zero hν)
    (hN.trans (.of_forall fun z ↦ (schurSymbol_apply M z).symm))

/-- **Check: weights on finite sets**, for the completely bounded norm. -/
theorem schurMultiplierCbNorm_eq_schurSymbol (hμ : ∀ i, μ {i} ≠ 0) (hν : ∀ j, ν {j} ≠ 0)
    (hN : N =ᵐ[μ.prod ν] fun z ↦ M z.1 z.2) :
    schurMultiplierCbNorm p N = schurMultiplierCbNorm p (schurSymbol M) :=
  schurMultiplierCbNorm_eq_of_absolutelyContinuous (absolutelyContinuous_count μ)
    (absolutelyContinuous_of_forall_singleton_ne_zero hμ) (absolutelyContinuous_count ν)
    (absolutelyContinuous_of_forall_singleton_ne_zero hν)
    (hN.trans (.of_forall fun z ↦ (schurSymbol_apply M z).symm))

end Weights

/-! ### The symbol `[[1, 2], [2, 1]]` -/

variable (𝕜) in
/-- The symbol `[[1, 2], [2, 1]]`. -/
def circulant : Matrix (Fin 2) (Fin 2) 𝕜 := !![1, 2; 2, 1]

variable (𝕜) in
/-- The sign function `(1, -1)` on `{0, 1}`. -/
private def sign : Lp 𝕜 ∞ (Measure.count : Measure (Fin 2)) :=
  (MemLp.of_discrete (f := ![1, -1])).toLp _

private theorem eNorm_sign_le : ‖sign 𝕜‖ₑ ≤ 1 := by
  rw [sign, Lp.eNorm_toLp, eLpNorm_exponent_top .of_discrete]
  refine essSup_le_of_ae_le _ (.of_forall fun i ↦ ?_)
  fin_cases i <;> simp

/-- `[[1, 2], [2, 1]] = 3/2 - (1/2) (1, -1) ⊗ (1, -1)`. -/
private theorem schurSymbol_circulant_eq :
    schurSymbol (circulant 𝕜) =
      (3 / 2 : 𝕜) • (1 : Lp 𝕜 ∞ ((Measure.count : Measure (Fin 2)).prod Measure.count)) +
        (-1 / 2 : 𝕜) • prodMul (sign 𝕜) (sign 𝕜) := by
  refine Lp.ext ?_
  have hs : ∀ᵐ i ∂(Measure.count : Measure (Fin 2)), sign 𝕜 i = ![1, -1] i :=
    MemLp.coeFn_toLp _
  filter_upwards [Lp.coeFn_add ((3 / 2 : 𝕜) •
      (1 : Lp 𝕜 ∞ ((Measure.count : Measure (Fin 2)).prod Measure.count)))
      ((-1 / 2 : 𝕜) • prodMul (sign 𝕜) (sign 𝕜)),
    Lp.coeFn_smul (3 / 2 : 𝕜)
      (1 : Lp 𝕜 ∞ ((Measure.count : Measure (Fin 2)).prod Measure.count)),
    Lp.coeFn_smul (-1 / 2 : 𝕜) (prodMul (sign 𝕜) (sign 𝕜)), coeFn_one (E := 𝕜),
    coeFn_prodMul (sign 𝕜) (sign 𝕜), Measure.quasiMeasurePreserving_fst.ae hs,
    Measure.quasiMeasurePreserving_snd.ae hs] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄, h₅, h₆, h₇, schurSymbol_apply]
  obtain ⟨i, j⟩ := z
  fin_cases i <;> fin_cases j <;> simp [circulant] <;> norm_num

/-- `L²` of a point mass is not zero. -/
private theorem nontrivial_Lp_dirac (i : Fin 2) : Nontrivial (Lp 𝕜 2 (Measure.dirac i)) :=
  (nontrivial_Lp_iff ENNReal.ofNat_ne_top).2 ⟨inferInstance, univ, .univ, by simp, by simp⟩

/-- For the point masses `δ_i ⊗ δ_j` the symbol `M` is the constant `M(i, j)`. -/
private theorem schurSymbol_ae_eq_smul_one (M : Matrix (Fin 2) (Fin 2) 𝕜) (i j : Fin 2) :
    schurSymbol M =ᵐ[(Measure.dirac i).prod (Measure.dirac j)]
      (M i j • 1 : Lp 𝕜 ∞ ((Measure.dirac i).prod (Measure.dirac j))) := by
  have hi : ∀ᵐ x ∂Measure.dirac i, x = i := by simp [ae_dirac_eq]
  have hj : ∀ᵐ y ∂Measure.dirac j, y = j := by simp [ae_dirac_eq]
  filter_upwards [Lp.coeFn_smul (M i j) (1 : Lp 𝕜 ∞ ((Measure.dirac i).prod (Measure.dirac j))),
    coeFn_one (E := 𝕜), Measure.quasiMeasurePreserving_fst.ae hi,
    Measure.quasiMeasurePreserving_snd.ae hj] with z h₁ h₂ h₃ h₄
  rw [h₁, Pi.smul_apply, h₂, schurSymbol_apply, h₃, h₄, Pi.one_apply, smul_eq_mul, mul_one]

/-- **The norm at a point is a lower bound**: restricting to `{i} × {j}` gives
`|M(i, j)| ≤ ‖S_M‖_p`. -/
private theorem enorm_apply_le (M : Matrix (Fin 2) (Fin 2) 𝕜) (i j : Fin 2) :
    ‖M i j‖ₑ ≤ schurMultiplierNorm p (schurSymbol M) := by
  have := nontrivial_Lp_dirac (𝕜 := 𝕜) i
  have := nontrivial_Lp_dirac (𝕜 := 𝕜) j
  rw [← schurMultiplierNorm_smul_one (p := p) (μ := Measure.dirac i) (ν := Measure.dirac j) (M i j)]
  exact schurMultiplierNorm_le_of_absolutelyContinuous (absolutelyContinuous_count _)
    (absolutelyContinuous_count _) (schurSymbol_ae_eq_smul_one M i j).symm

/-- The completely bounded norm of `[[1, 2], [2, 1]]` is at most `3/2 + 1/2 = 2`. -/
private theorem schurMultiplierCbNorm_circulant_le :
    schurMultiplierCbNorm p (schurSymbol (circulant 𝕜)) ≤ 2 := by
  have : Nontrivial (Lp 𝕜 2 (Measure.count : Measure (Fin 2))) :=
    (nontrivial_Lp_iff ENNReal.ofNat_ne_top).2 ⟨inferInstance, univ, .univ, by simp, by simp⟩
  rw [schurSymbol_circulant_eq]
  refine (schurMultiplierCbNorm_add_le _ _).trans ?_
  rw [schurMultiplierCbNorm_smul_one, schurMultiplierCbNorm_smul]
  have h : schurMultiplierCbNorm p (prodMul (sign 𝕜) (sign 𝕜)) ≤ 1 :=
    (schurMultiplierCbNorm_prodMul_le _ _).trans (mul_le_one eNorm_sign_le eNorm_sign_le)
  calc ‖(3 / 2 : 𝕜)‖ₑ + ‖(-1 / 2 : 𝕜)‖ₑ * schurMultiplierCbNorm p (prodMul (sign 𝕜) (sign 𝕜))
      ≤ ‖(3 / 2 : 𝕜)‖ₑ + ‖(-1 / 2 : 𝕜)‖ₑ * 1 := by gcongr
    _ = 2 := by
      rw [mul_one, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      norm_num

/-- **Check: the Hadamard multiplier of `[[1, 2], [2, 1]]`** has `‖S_M‖_p = 2` for every `p`. -/
theorem schurMultiplierNorm_circulant :
    schurMultiplierNorm p (schurSymbol (circulant 𝕜)) = 2 := by
  refine le_antisymm ((schurMultiplierNorm_le_schurMultiplierCbNorm _).trans
    (schurMultiplierCbNorm_circulant_le p)) ?_
  simpa [circulant, ← ofReal_norm] using enorm_apply_le p (circulant 𝕜) 0 1

/-- **Check: the Hadamard multiplier of `[[1, 2], [2, 1]]`** has `‖S_M‖_{cb,p} = 2` for every
`p`. -/
theorem schurMultiplierCbNorm_circulant :
    schurMultiplierCbNorm p (schurSymbol (circulant 𝕜)) = 2 :=
  (schurMultiplierCbNorm_circulant_le p).antisymm <|
    (schurMultiplierNorm_circulant (𝕜 := 𝕜) p).symm.trans_le
      (schurMultiplierNorm_le_schurMultiplierCbNorm _)

/-- The measure on `{0, 1}` with masses `1` and `3`. -/
def weighted : Measure (Fin 2) := Measure.dirac 0 + (3 : ℝ≥0) • Measure.dirac 1

instance isFiniteMeasure_weighted : IsFiniteMeasure weighted := by
  unfold weighted
  infer_instance

theorem weighted_singleton_ne_zero (i : Fin 2) : weighted {i} ≠ 0 := by
  fin_cases i <;> simp [weighted]

/-- The density of the masses `(1, 3)` for counting measure. -/
theorem rnDeriv_weighted_count (i : Fin 2) : weighted.rnDeriv Measure.count i = ![1, 3] i := by
  have h := congrArg (fun μ : Measure (Fin 2) ↦ μ {i})
    (Measure.withDensity_rnDeriv_eq _ _ (absolutelyContinuous_count weighted))
  simp only [withDensity_apply _ (measurableSet_singleton i), lintegral_singleton,
    Measure.count_singleton, mul_one] at h
  rw [h]
  fin_cases i <;> simp [weighted]

/-- **Check: the matrix of a kernel for the masses `(1, 3)`.** The unitary `g ↦ √w g` onto `L²` of
counting measure carries an operator with kernel `k` to the matrix
`[[k₀₀, √3 k₀₁], [√3 k₁₀, 3 k₁₁]]`. -/
theorem kernel_compCompₗ_weighted (A : SchattenClass 𝕜 2 (Lp 𝕜 2 weighted) (Lp 𝕜 2 weighted))
    (i j : Fin 2) :
    SchattenClass.kernel (SchattenClass.compCompₗ
        (rnDerivL2Isometry 𝕜 (absolutelyContinuous_count weighted)).toContinuousLinearMap
        ((rnDerivL2Isometry 𝕜 (absolutelyContinuous_count weighted)).toContinuousLinearMap†)
        A) (i, j) =
      !![A.kernel (0, 0), ((√3 : ℝ) : 𝕜) * A.kernel (0, 1);
        ((√3 : ℝ) : 𝕜) * A.kernel (1, 0), 3 * A.kernel (1, 1)] i j := by
  have h3 (x : 𝕜) : ((√3 : ℝ) : 𝕜) * x * ((√3 : ℝ) : 𝕜) = 3 * x := by
    rw [mul_right_comm, ← RCLike.ofReal_mul, Real.mul_self_sqrt (by norm_num),
      RCLike.ofReal_ofNat]
  rw [ae_iff_of_countable.1 (SchattenClass.kernel_compCompₗ_rnDerivL2Isometry _ _ A) (i, j)
    (by simp)]
  simp only [rnDeriv_weighted_count]
  fin_cases i <;> fin_cases j
  · simp
  · simp [mul_comm]
  · simp
  · simp [h3]

/-- **Check: the masses `(1, 3)`.** The symbol `[[1, 2], [2, 1]]` has `‖S_M‖_p = 2` for the measure
with masses `1` and `3`, as for counting measure. -/
theorem schurMultiplierNorm_weighted_circulant {N : Lp 𝕜 ∞ (weighted.prod weighted)}
    (hN : N =ᵐ[weighted.prod weighted] fun z ↦ circulant 𝕜 z.1 z.2) :
    schurMultiplierNorm p N = 2 :=
  (schurMultiplierNorm_eq_schurSymbol p weighted_singleton_ne_zero weighted_singleton_ne_zero
    hN).trans (schurMultiplierNorm_circulant (𝕜 := 𝕜) p)

/-- **Check: the masses `(1, 3)`**, for the completely bounded norm. -/
theorem schurMultiplierCbNorm_weighted_circulant {N : Lp 𝕜 ∞ (weighted.prod weighted)}
    (hN : N =ᵐ[weighted.prod weighted] fun z ↦ circulant 𝕜 z.1 z.2) :
    schurMultiplierCbNorm p N = 2 :=
  (schurMultiplierCbNorm_eq_schurSymbol p weighted_singleton_ne_zero weighted_singleton_ne_zero
    hN).trans (schurMultiplierCbNorm_circulant (𝕜 := 𝕜) p)

/-! ### A point mass -/

/-- **Check: a point mass.** For `δ₀`, which is absolutely continuous for counting measure on
`{0, 1}` and not equivalent to it, `‖S_M‖_p = |M(0, 0)|`. -/
theorem schurMultiplierNorm_dirac (M : Matrix (Fin 2) (Fin 2) 𝕜)
    {N : Lp 𝕜 ∞ ((Measure.dirac (0 : Fin 2)).prod (Measure.dirac (0 : Fin 2)))}
    (hN : N =ᵐ[(Measure.dirac 0).prod (Measure.dirac 0)] schurSymbol M) :
    schurMultiplierNorm p N = ‖M 0 0‖ₑ := by
  have := nontrivial_Lp_dirac (𝕜 := 𝕜) 0
  rw [← schurMultiplierNorm_smul_one (p := p) (μ := Measure.dirac (0 : Fin 2))
    (ν := Measure.dirac (0 : Fin 2)) (M 0 0)]
  congr 1
  exact Lp.ext (hN.trans (schurSymbol_ae_eq_smul_one M 0 0))

/-- **Check: the norm for a point mass can be smaller.** For `M = [[1, 2], [2, 1]]` the norm for
`δ₀` is `1`, while for counting measure on `{0, 1}` it is `2`. -/
theorem schurMultiplierNorm_dirac_lt :
    schurMultiplierNorm p (linftyOfAbsolutelyContinuous 𝕜
        ((absolutelyContinuous_count (Measure.dirac (0 : Fin 2))).prod
          (absolutelyContinuous_count (Measure.dirac (0 : Fin 2)))) (schurSymbol (circulant 𝕜))) <
      schurMultiplierNorm p (schurSymbol (circulant 𝕜)) := by
  rw [schurMultiplierNorm_circulant, schurMultiplierNorm_dirac p (circulant 𝕜)
    (coeFn_linftyOfAbsolutelyContinuous _ _)]
  simp [circulant]

/-! ### The density `2x` on `[0, 1]` -/

/-- The measure `2x dx` on `[0, 1]`. -/
def linearDensity : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun x ↦ ENNReal.ofReal (2 * x)

instance sigmaFinite_linearDensity : SigmaFinite linearDensity :=
  SigmaFinite.withDensity_ofReal _

theorem linearDensity_absolutelyContinuous :
    linearDensity ≪ volume.restrict (Icc (0 : ℝ) 1) :=
  withDensity_absolutelyContinuous _ _

/-- The density `2x` vanishes only at `0`, so `dx` is absolutely continuous for `2x dx`. -/
theorem absolutelyContinuous_linearDensity :
    volume.restrict (Icc (0 : ℝ) 1) ≪ linearDensity := by
  refine withDensity_absolutelyContinuous' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with x hx hx0
  simpa using hx.1.lt_of_ne' hx0

variable {M : Lp 𝕜 ∞ ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))}
  {N : Lp 𝕜 ∞ (linearDensity.prod linearDensity)}

/-- **Check: `dx` and `2x dx` on `[0, 1]`** give every symbol the same `S_p` norm. -/
theorem schurMultiplierNorm_linearDensity (hN : N =ᵐ[linearDensity.prod linearDensity] M) :
    schurMultiplierNorm p N = schurMultiplierNorm p M :=
  schurMultiplierNorm_eq_of_absolutelyContinuous linearDensity_absolutelyContinuous
    absolutelyContinuous_linearDensity linearDensity_absolutelyContinuous
    absolutelyContinuous_linearDensity hN

/-- **Check: `dx` and `2x dx` on `[0, 1]`** give every symbol the same completely bounded norm. -/
theorem schurMultiplierCbNorm_linearDensity (hN : N =ᵐ[linearDensity.prod linearDensity] M) :
    schurMultiplierCbNorm p N = schurMultiplierCbNorm p M :=
  schurMultiplierCbNorm_eq_of_absolutelyContinuous linearDensity_absolutelyContinuous
    absolutelyContinuous_linearDensity linearDensity_absolutelyContinuous
    absolutelyContinuous_linearDensity hN

/-! ### The transposed triangular truncation -/

/-- **Check: the lower triangular truncation** `[[1, 0], [1, 1]]` has `‖S_{Mᵗ}‖_∞ = 2 / √3`, the
norm of the upper triangular one. -/
theorem schurMultiplierNorm_top_transpose_triangle :
    schurMultiplierNorm ∞ (schurSymbol (FiniteSchurMultiplier.triangle 𝕜)ᵀ) =
      ENNReal.ofReal (2 / √3) := by
  rw [← FiniteSchurMultiplier.schurMultiplierNorm_top_triangle (𝕜 := 𝕜),
    ← schurMultiplierNorm_swapKernel]
  congr 1
  refine Lp.ext ?_
  filter_upwards [coeFn_swapKernel (schurSymbol (FiniteSchurMultiplier.triangle 𝕜)ᵀ)] with z hz
  rw [hz, schurSymbol_apply, schurSymbol_apply, transpose_apply, Prod.fst_swap, Prod.snd_swap]

end TauCeti.Examples.SchurMultiplierInvariance
