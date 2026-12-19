/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Data.Fin.StrictAnti
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Topology.Constructions.Pi

/-!
# The finite beta gas

For a potential `V : ℝ → ℝ`, the weight is
`exp (-(β n / 2) ∑ V(xᵢ)) ∏_{i<j} |xᵢ - xⱼ|^β`. The Gaussian beta gas is the specialization
`V x = x² / 2`, giving the convention `exp (-(β n / 4) ∑ xᵢ²) ∏_{i<j} |xᵢ - xⱼ|^β`.

The partition function is the integral of the weight over `Fin n → ℝ`; the real density divides
the weight by this integral, and the measure is volume with this density. If the weight is not
integrable, the Bochner integral is zero, so both the density and measure are zero.
At collisions, Lean's real-power convention gives zero for every `β ≠ 0`, including negative `β`;
it does not represent an infinite singularity there.
For one particle the gas is the law on `ℝ` with density proportional to `exp (-(β / 2) V)`.
For `β = 0` and `n ≠ 0` the weight is the constant `1`, so the partition function and the measure
are zero.
The measure is invariant under permutations of the particles, which are almost everywhere
distinct, so it has `n!` times the mass of the strictly decreasing chamber and `n!` times its
restriction there gives every permutation-invariant statistic the same law
(`TauCeti.Probability.betaGasMeasure_univ_eq_factorial_mul_setOf_strictAnti`,
`TauCeti.Probability.map_smul_restrict_setOf_strictAnti_betaGasMeasure`).
The factor `β n / 2` corresponds to the `1 / √n` eigenvalue scaling for invariant ensembles
and to the `n²` speed of empirical-measure large deviations.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), (2.6.1)–(2.6.2). Their potential is `β V / 2` in this
  convention; the Gaussian case takes `V x = x² / 2`.
-/

public section
noncomputable section

open MeasureTheory Real

namespace TauCeti.Probability

/-- The unnormalized beta-gas weight for a potential `V`. -/
def betaGasWeight (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  exp (-(β * (n : ℝ) / 2) * ∑ i, V (x i)) *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β

/-- The defining formula for the beta-gas weight. -/
theorem betaGasWeight_def (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (x : Fin n → ℝ) :
    betaGasWeight n β V x =
      exp (-(β * (n : ℝ) / 2) * ∑ i, V (x i)) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := (rfl)

/-- At zero inverse temperature the weight is constant. -/
@[simp] theorem betaGasWeight_zero_beta (n : ℕ) (V : ℝ → ℝ) (x : Fin n → ℝ) :
    betaGasWeight n 0 V x = 1 := by
  simp [betaGasWeight_def]

/-- The empty configuration has unit weight. -/
@[simp] theorem betaGasWeight_zero_size (β : ℝ) (V : ℝ → ℝ) (x : Fin 0 → ℝ) :
    betaGasWeight 0 β V x = 1 := by
  simp [betaGasWeight_def]

/-- The interaction is the real power of the absolute Vandermonde determinant. -/
theorem betaGasWeight_eq (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (x : Fin n → ℝ) :
    betaGasWeight n β V x =
      exp (-(β * (n : ℝ) / 2) * ∑ i, V (x i)) *
        |(Matrix.vandermonde x).det| ^ β := by
  rw [betaGasWeight_def, Matrix.det_vandermonde, Finset.abs_prod,
    ← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.abs_prod, ← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [abs_sub_comm]

/-- The beta-gas weight is nonnegative. -/
theorem betaGasWeight_nonneg (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (x : Fin n → ℝ) : 0 ≤ betaGasWeight n β V x := by
  unfold betaGasWeight
  positivity

/-- The beta-gas weight is positive at configurations with distinct coordinates. -/
theorem betaGasWeight_pos (n : ℕ) (β : ℝ) (V : ℝ → ℝ) {x : Fin n → ℝ}
    (hx : Function.Injective x) : 0 < betaGasWeight n β V x := by
  rw [betaGasWeight_def]
  apply mul_pos (exp_pos _)
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  have hne : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (hx h)))) β

/-- Away from collisions, the logarithm of the beta-gas weight is the potential term plus `β`
times the sum of the pair logarithms. -/
theorem log_betaGasWeight_of_injective (n : ℕ) (β : ℝ) (V : ℝ → ℝ) {x : Fin n → ℝ}
    (hx : Function.Injective x) :
    Real.log (betaGasWeight n β V x) =
      -(β * (n : ℝ) / 2) * ∑ i, V (x i) +
        β * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.log |x i - x j| := by
  have hpos (i j : Fin n) (hj : j ∈ Finset.Ioi i) : 0 < |x i - x j| :=
    abs_pos.mpr (sub_ne_zero.mpr fun h ↦ (Finset.mem_Ioi.mp hj).ne (hx h))
  have hne (i : Fin n) : ∀ j ∈ Finset.Ioi i, |x i - x j| ^ β ≠ 0 :=
    fun j hj ↦ (rpow_pos_of_pos (hpos i j hj) β).ne'
  rw [betaGasWeight_def, Real.log_mul (exp_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr (hne i)),
    Real.log_exp, Real.log_prod fun i _ ↦ Finset.prod_ne_zero_iff.mpr (hne i)]
  refine congrArg (fun t ↦ -(β * (n : ℝ) / 2) * ∑ i, V (x i) + t) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_prod (hne i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj ↦ Real.log_rpow (hpos i j hj) β

/-- For nonzero inverse temperature, the weight vanishes exactly at collisions. -/
theorem betaGasWeight_eq_zero_iff (n : ℕ) {β : ℝ} (hβ : β ≠ 0) (V : ℝ → ℝ)
    {x : Fin n → ℝ} : betaGasWeight n β V x = 0 ↔ ¬Function.Injective x := by
  refine ⟨fun h hx ↦ (betaGasWeight_pos n β V hx).ne' h, fun hx ↦ ?_⟩
  have hdet : (Matrix.vandermonde x).det = 0 :=
    by_contra fun h ↦ hx (Matrix.det_vandermonde_ne_zero_iff.1 h)
  rw [betaGasWeight_eq, hdet, abs_zero, Real.zero_rpow hβ, mul_zero]

/-- The beta-gas weight is invariant under relabeling the particles. -/
@[simp] theorem betaGasWeight_comp_perm (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    betaGasWeight n β V (x ∘ σ) = betaGasWeight n β V x := by
  have hV : Matrix.vandermonde (x ∘ σ) = (Matrix.vandermonde x).submatrix σ id := by
    ext i j
    simp [Matrix.vandermonde_apply]
  rw [betaGasWeight_eq, betaGasWeight_eq, hV, Matrix.det_permute, abs_mul]
  simp only [Function.comp_apply, Equiv.sum_comp σ fun i ↦ V (x i)]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- A continuous potential gives a continuous weight when `β` is nonnegative. -/
@[fun_prop]
theorem continuous_betaGasWeight (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {V : ℝ → ℝ}
    (hV : Continuous V) : Continuous (betaGasWeight n β V) := by
  unfold betaGasWeight
  fun_prop

/-- A measurable potential gives a measurable weight for every inverse temperature. -/
@[fun_prop]
theorem measurable_betaGasWeight (n : ℕ) (β : ℝ) {V : ℝ → ℝ}
    (hV : Measurable V) : Measurable (betaGasWeight n β V) := by
  unfold betaGasWeight
  fun_prop

/-- The beta-gas partition function; the Bochner integral is zero when not integrable. -/
def betaGasPartitionFunction (n : ℕ) (β : ℝ) (V : ℝ → ℝ) : ℝ :=
  ∫ x : Fin n → ℝ, betaGasWeight n β V x
    ∂(volume : Measure (Fin n → ℝ))

/-- The defining integral for the beta-gas partition function. -/
theorem betaGasPartitionFunction_def (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    betaGasPartitionFunction n β V =
      ∫ x : Fin n → ℝ, betaGasWeight n β V x
        ∂(volume : Measure (Fin n → ℝ)) := (rfl)

/-- The beta-gas partition function is nonnegative. -/
theorem betaGasPartitionFunction_nonneg (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    0 ≤ betaGasPartitionFunction n β V := by
  rw [betaGasPartitionFunction_def]
  exact integral_nonneg (betaGasWeight_nonneg n β V)

/-- A nonintegrable weight has zero partition function by the Bochner integral convention. -/
@[simp] theorem betaGasPartitionFunction_eq_zero_of_not_integrable (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hint : ¬ Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ))) :
    betaGasPartitionFunction n β V = 0 := by
  rw [betaGasPartitionFunction_def, integral_undef hint]

/-- Every integrable beta-gas weight has positive partition function. -/
theorem betaGasPartitionFunction_pos_of_integrable (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hint : Integrable (betaGasWeight n β V)
      (volume : Measure (Fin n → ℝ))) :
    0 < betaGasPartitionFunction n β V := by
  let x₀ : Fin n → ℝ := fun i => (i.val : ℝ)
  have hx₀ : Function.Injective x₀ :=
    Nat.cast_injective.comp Fin.val_injective
  have hsupport : {x : Fin n → ℝ | Function.Injective x} ⊆
      Function.support (betaGasWeight n β V) := by
    intro x hx
    exact (betaGasWeight_pos n β V hx).ne'
  rw [betaGasPartitionFunction_def]
  apply (integral_pos_iff_support_of_nonneg (betaGasWeight_nonneg n β V) hint).mpr
  exact lt_of_lt_of_le
    ((volume : Measure (Fin n → ℝ)).measure_pos_of_mem_nhds
      (TauCeti.isOpen_setOf_injective.mem_nhds hx₀)) (measure_mono hsupport)

/-- For an integrable weight, the partition function is the lower integral of the weight. -/
theorem ofReal_betaGasPartitionFunction (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hint : Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ))) :
    ENNReal.ofReal (betaGasPartitionFunction n β V) =
      ∫⁻ x, ENNReal.ofReal (betaGasWeight n β V x) := by
  rw [betaGasPartitionFunction_def,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall (betaGasWeight_nonneg n β V))]

/-- The partition function is positive exactly when the weight is integrable. -/
theorem betaGasPartitionFunction_pos_iff (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    0 < betaGasPartitionFunction n β V ↔
      Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ)) := by
  refine ⟨?_, betaGasPartitionFunction_pos_of_integrable n β V⟩
  intro h
  by_contra hint
  rw [betaGasPartitionFunction_eq_zero_of_not_integrable n β V hint] at h
  exact (lt_irrefl 0) h

/-- The beta-gas weight divided by its partition function. It integrates to one when the weight
is integrable and the partition function is positive. -/
def betaGasPDFReal (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  betaGasWeight n β V x / betaGasPartitionFunction n β V

/-- The defining formula for the beta-gas density. -/
theorem betaGasPDFReal_def (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (x : Fin n → ℝ) :
    betaGasPDFReal n β V x = betaGasWeight n β V x / betaGasPartitionFunction n β V := (rfl)

/-- The beta-gas density is invariant under relabeling the particles. -/
@[simp] theorem betaGasPDFReal_comp_perm (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    betaGasPDFReal n β V (x ∘ σ) = betaGasPDFReal n β V x := by
  simp [betaGasPDFReal_def]

private theorem betaGasPDFReal_eq (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    betaGasPDFReal n β V =
      fun x => betaGasWeight n β V x / betaGasPartitionFunction n β V :=
  funext (betaGasPDFReal_def n β V)

/-- A measurable potential gives a measurable density. -/
@[fun_prop]
theorem measurable_betaGasPDFReal (n : ℕ) (β : ℝ) {V : ℝ → ℝ}
    (hV : Measurable V) : Measurable (betaGasPDFReal n β V) := by
  rw [betaGasPDFReal_eq]
  exact (measurable_betaGasWeight n β hV).div_const _

/-- A continuous potential gives a continuous density when `β` is nonnegative. -/
@[fun_prop]
theorem continuous_betaGasPDFReal (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) {V : ℝ → ℝ}
    (hV : Continuous V) : Continuous (betaGasPDFReal n β V) := by
  rw [betaGasPDFReal_eq]
  exact (continuous_betaGasWeight n hβ hV).div_const _

/-- The beta-gas density is nonnegative. -/
theorem betaGasPDFReal_nonneg (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (x : Fin n → ℝ) : 0 ≤ betaGasPDFReal n β V x := by
  rw [betaGasPDFReal_def]
  exact div_nonneg (betaGasWeight_nonneg n β V x) (betaGasPartitionFunction_nonneg n β V)

/-- A nonintegrable weight has zero density under the Bochner integral convention. -/
@[simp] theorem betaGasPDFReal_eq_zero_of_not_integrable (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hint : ¬ Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ))) :
    betaGasPDFReal n β V = 0 := by
  funext x
  simp [betaGasPDFReal_def, betaGasPartitionFunction_eq_zero_of_not_integrable n β V hint]

/-- The density is integrable, including when a nonintegrable
weight makes its partition function and density zero. -/
theorem integrable_betaGasPDFReal (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    Integrable (betaGasPDFReal n β V)
      (volume : Measure (Fin n → ℝ)) := by
  by_cases hint : Integrable (betaGasWeight n β V)
      (volume : Measure (Fin n → ℝ))
  · rw [betaGasPDFReal_eq]
    exact hint.div_const _
  · rw [betaGasPDFReal_eq_zero_of_not_integrable n β V hint]
    exact integrable_zero _ _ _

/-- A positive partition function normalizes the integral of the density. -/
theorem integral_betaGasPDFReal_eq_one (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hpos : 0 < betaGasPartitionFunction n β V) :
    (∫ x, betaGasPDFReal n β V x
      ∂(volume : Measure (Fin n → ℝ))) = 1 := by
  simp only [betaGasPDFReal, integral_div, ← betaGasPartitionFunction_def]
  exact div_self hpos.ne'

/-- The beta-gas measure with the nonnegative density. It is a probability measure when the weight
is integrable and the partition function is positive. -/
def betaGasMeasure (n : ℕ) (β : ℝ) (V : ℝ → ℝ) : Measure (Fin n → ℝ) :=
  (volume : Measure (Fin n → ℝ)).withDensity fun x =>
    ENNReal.ofReal (betaGasPDFReal n β V x)

/-- The beta-gas measure as a with-density measure. -/
theorem betaGasMeasure_def (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    betaGasMeasure n β V =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ENNReal.ofReal (betaGasPDFReal n β V x)) := (rfl)

/-- With a positive partition function, the beta-gas measure is the measure with the unnormalized
weight as density, scaled by the inverse of the partition function. -/
theorem betaGasMeasure_eq_inv_smul_withDensity (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hpos : 0 < betaGasPartitionFunction n β V) :
    betaGasMeasure n β V = (ENNReal.ofReal (betaGasPartitionFunction n β V))⁻¹ •
      (volume : Measure (Fin n → ℝ)).withDensity
        fun x => ENNReal.ofReal (betaGasWeight n β V x) := by
  rw [betaGasMeasure_def, ← withDensity_smul' _ _
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hpos).ne')]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, betaGasPDFReal_def, ENNReal.ofReal_div_of_pos hpos,
    div_eq_mul_inv, mul_comm]

/-- The mass of a set is the integral of the beta-gas density over it. -/
theorem betaGasMeasure_apply (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (s : Set (Fin n → ℝ)) :
    betaGasMeasure n β V s =
      ENNReal.ofReal (∫ x in s, betaGasPDFReal n β V x
        ∂(volume : Measure (Fin n → ℝ))) := by
  have hdens := integrable_betaGasPDFReal n β V
  rw [betaGasMeasure, withDensity_apply']
  exact (ofReal_integral_eq_lintegral_ofReal hdens.restrict
    (ae_of_all _ (betaGasPDFReal_nonneg n β V))).symm

/-- A nonintegrable weight gives the zero measure. -/
@[simp] theorem betaGasMeasure_eq_zero_of_not_integrable (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hint : ¬ Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ))) :
    betaGasMeasure n β V = 0 := by
  ext s
  rw [betaGasMeasure_apply]
  simp [betaGasPDFReal_eq_zero_of_not_integrable n β V hint]

/-- Relabeling particles preserves the beta-gas measure. -/
theorem measurePreserving_comp_perm_betaGasMeasure (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ) (betaGasMeasure n β V)
      (betaGasMeasure n β V) := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.arrowCongr' σ.symm (.refl ℝ)
  have he : ⇑e = fun x ↦ x ∘ σ := MeasurableEquiv.coe_arrowCongr'_symm_refl σ
  have hvol : MeasurePreserving e volume volume :=
    volume_preserving_arrowCongr' σ.symm (.refl ℝ) (.id volume)
  have hpdf : (fun x ↦ ENNReal.ofReal (betaGasPDFReal n β V x)) ∘ e =
      fun x ↦ ENNReal.ofReal (betaGasPDFReal n β V x) := by
    funext x
    simp [he]
  rw [← he]
  refine ⟨e.measurable, ?_⟩
  conv_lhs => rw [betaGasMeasure_def, ← hpdf]
  rw [e.measurableEmbedding.map_withDensity_comp, hvol.map_eq, betaGasMeasure_def]

/-- **The particles of the beta gas are exchangeable**: the particles `i` and `j` lie in a set
`A` with the same probability, since swapping them preserves the gas. -/
theorem betaGasMeasure_preimage_eval_eq (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (A : Set ℝ) (i j : Fin n) :
    betaGasMeasure n β V ((fun x ↦ x i) ⁻¹' A) = betaGasMeasure n β V ((fun x ↦ x j) ⁻¹' A) := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.arrowCongr' (Equiv.swap j i).symm (.refl ℝ)
  have he : ⇑e = fun x ↦ x ∘ Equiv.swap j i := MeasurableEquiv.coe_arrowCongr'_symm_refl _
  have hpre : (fun x : Fin n → ℝ ↦ x i) ⁻¹' A = e ⁻¹' ((fun x ↦ x j) ⁻¹' A) := by
    ext x
    simp [he]
  have hmp : MeasurePreserving e (betaGasMeasure n β V) (betaGasMeasure n β V) :=
    he ▸ measurePreserving_comp_perm_betaGasMeasure n β V (Equiv.swap j i)
  rw [hpre, hmp.measure_preimage_equiv]

/-- **The particles of the beta gas are identically distributed**, since relabeling the particles
preserves the gas. -/
theorem map_eval_betaGasMeasure_eq (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (i j : Fin n) :
    (betaGasMeasure n β V).map (fun x ↦ x i) = (betaGasMeasure n β V).map (fun x ↦ x j) := by
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply i) hA, Measure.map_apply (measurable_pi_apply j) hA,
    betaGasMeasure_preimage_eval_eq]

/-- **The union bound for the particles of the beta gas, on a symmetric event.** Let `S` be a set
of configurations that is invariant under relabeling the particles. Some particle lies in `A` while
the configuration lies in `S` with probability at most `n` times the probability that the
particle `i` lies in `A` while the configuration lies in `S`, since relabeling the particles
preserves the gas. -/
theorem betaGasMeasure_setOf_exists_mem_and_mem_le (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (A : Set ℝ)
    {S : Set (Fin n → ℝ)} (hS : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), x ∈ S → x ∘ σ ∈ S)
    (i : Fin n) :
    betaGasMeasure n β V {x | (∃ j, x j ∈ A) ∧ x ∈ S} ≤
      n * betaGasMeasure n β V {x | x i ∈ A ∧ x ∈ S} := by
  -- Relabeling by the transposition of `i` and `j` moves the particle `j` to `i`.
  let e (j : Fin n) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.arrowCongr' (Equiv.swap i j).symm (.refl ℝ)
  have he (j : Fin n) : ⇑(e j) = fun x ↦ x ∘ Equiv.swap i j :=
    MeasurableEquiv.coe_arrowCongr'_symm_refl _
  have hsub : {x : Fin n → ℝ | (∃ j, x j ∈ A) ∧ x ∈ S} ⊆
      ⋃ j, e j ⁻¹' {x | x i ∈ A ∧ x ∈ S} := by
    rintro x ⟨⟨j, hj⟩, hx⟩
    refine Set.mem_iUnion.2 ⟨j, ?_⟩
    simp only [Set.mem_preimage, he, Set.mem_ofPred_eq, Function.comp_apply, Equiv.swap_apply_left]
    exact ⟨hj, hS _ x hx⟩
  refine (measure_mono hsub).trans <| (measure_iUnion_fintype_le _ _).trans_eq ?_
  have hmp (j : Fin n) : MeasurePreserving (e j) (betaGasMeasure n β V) (betaGasMeasure n β V) :=
    he j ▸ measurePreserving_comp_perm_betaGasMeasure n β V (Equiv.swap i j)
  simp only [fun j ↦ (hmp j).measure_preimage_equiv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- **The union bound for the particles of the beta gas.** Some particle lies in `A` with
probability at most `n` times the probability that the particle `i` does, since the particles are
identically distributed. -/
theorem betaGasMeasure_setOf_exists_mem_le (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (A : Set ℝ) (i : Fin n) :
    betaGasMeasure n β V {x | ∃ j, x j ∈ A} ≤ n * betaGasMeasure n β V {x | x i ∈ A} := by
  simpa using betaGasMeasure_setOf_exists_mem_and_mem_le n β V A (S := Set.univ)
    (fun _ _ _ ↦ Set.mem_univ _) i

/-- Under the beta-gas measure the particles are almost everywhere at distinct positions, since
the measure has a density with respect to Lebesgue measure. -/
theorem ae_injective_betaGasMeasure (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    ∀ᵐ x ∂betaGasMeasure n β V, Function.Injective x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_injective_pi fun _ : Fin n ↦ volume)

/-- The beta-gas measure has `n!` times the mass of the strictly decreasing chamber: it is
invariant under the `n!` permutations of the coordinates, which permute the chambers, and the
particles are almost everywhere distinct. -/
theorem betaGasMeasure_univ_eq_factorial_mul_setOf_strictAnti (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    betaGasMeasure n β V Set.univ = n.factorial * betaGasMeasure n β V {x | StrictAnti x} := by
  have h := measure_eq_factorial_mul_measure_inter_setOf_strictMono_comp
    (measurePreserving_comp_perm_betaGasMeasure n β V) (ae_injective_betaGasMeasure n β V)
    (S := Set.univ) (fun _ _ ↦ Iff.rfl) Fin.revPerm
  rwa [Set.univ_inter, setOf_strictMono_comp_revPerm] at h

/-- A permutation-invariant statistic has the same law under the beta-gas measure as under
`n!` times its restriction to the strictly decreasing chamber. -/
theorem map_smul_restrict_setOf_strictAnti_betaGasMeasure (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    {X : Type*} [MeasurableSpace X] {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    ((n.factorial : ENNReal) • (betaGasMeasure n β V).restrict {x | StrictAnti x}).map F =
      (betaGasMeasure n β V).map F := by
  rw [Measure.map_smul _ hF.aemeasurable, map_eq_nsmul_map_restrict_setOf_strictMono_comp
    (measurePreserving_comp_perm_betaGasMeasure n β V) (ae_injective_betaGasMeasure n β V)
    hF hFσ Fin.revPerm, setOf_strictMono_comp_revPerm, Nat.cast_smul_eq_nsmul]

/-- Integrals against the beta-gas measure are weighted integrals against product volume. -/
theorem integral_betaGasMeasure_eq_integral_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (f : (Fin n → ℝ) → E) :
    ∫ x, f x ∂betaGasMeasure n β V =
      ∫ x, betaGasPDFReal n β V x • f x
        ∂(volume : Measure (Fin n → ℝ)) := by
  rw [betaGasMeasure]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (integrable_betaGasPDFReal n β V).1.aemeasurable
    (ae_of_all _ (betaGasPDFReal_nonneg n β V)) f

/-- The beta-gas measure is finite, including for nonintegrable weights. -/
instance (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    IsFiniteMeasure (betaGasMeasure n β V) := by
  constructor
  rw [betaGasMeasure_apply n β V Set.univ]
  exact ENNReal.ofReal_lt_top

/-- An integrable weight makes the beta-gas measure a probability. -/
theorem isProbabilityMeasure_betaGasMeasure (n : ℕ) (β : ℝ) (V : ℝ → ℝ)
    (hint : Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ))) :
    IsProbabilityMeasure (betaGasMeasure n β V) := by
  refine ⟨?_⟩
  rw [betaGasMeasure_apply n β V Set.univ, Measure.restrict_univ,
    integral_betaGasPDFReal_eq_one n β V
      (betaGasPartitionFunction_pos_of_integrable n β V hint), ENNReal.ofReal_one]

/-- The beta-gas measure is a probability exactly when its weight is integrable. -/
theorem isProbabilityMeasure_betaGasMeasure_iff (n : ℕ) (β : ℝ) (V : ℝ → ℝ) :
    IsProbabilityMeasure (betaGasMeasure n β V) ↔
      Integrable (betaGasWeight n β V) (volume : Measure (Fin n → ℝ)) := by
  refine ⟨?_, isProbabilityMeasure_betaGasMeasure n β V⟩
  intro h
  by_contra hint
  have hzero := betaGasMeasure_eq_zero_of_not_integrable n β V hint
  have hmass := h.measure_univ
  rw [hzero] at hmass
  simp at hmass

/-- Integrability against the beta-gas measure is integrability of the
density-weighted function against volume. -/
theorem integrable_betaGasMeasure_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (f : (Fin n → ℝ) → E) :
    Integrable f (betaGasMeasure n β V) ↔
      Integrable (fun x => betaGasPDFReal n β V x • f x)
        (volume : Measure (Fin n → ℝ)) := by
  rw [betaGasMeasure]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (integrable_betaGasPDFReal n β V).1.aemeasurable
    (ae_of_all _ (betaGasPDFReal_nonneg n β V))

/-- At zero inverse temperature a nonempty gas has zero partition function: the weight is the
constant `1`, which is not integrable over `Fin n → ℝ`. -/
theorem betaGasPartitionFunction_zero_beta {n : ℕ} (hn : n ≠ 0) (V : ℝ → ℝ) :
    betaGasPartitionFunction n 0 V = 0 := by
  simp [betaGasPartitionFunction_def, Measure.real, volume_pi, Measure.pi_univ, hn]

/-- At zero inverse temperature a nonempty gas is the zero measure. -/
theorem betaGasMeasure_zero_beta {n : ℕ} (hn : n ≠ 0) (V : ℝ → ℝ) :
    betaGasMeasure n 0 V = 0 := by
  have hp : (fun x ↦ ENNReal.ofReal (betaGasPDFReal n 0 V x)) = 0 := funext fun x ↦ by
    simp [betaGasPDFReal_def, betaGasPartitionFunction_zero_beta hn V]
  rw [betaGasMeasure_def, hp, withDensity_zero]

/-- The one-particle weight is `exp (-(β / 2) V x)`. -/
@[simp] theorem betaGasWeight_one_size (β : ℝ) (V : ℝ → ℝ) (x : Fin 1 → ℝ) :
    betaGasWeight 1 β V x = exp (-(β / 2) * V (x 0)) := by
  simp [betaGasWeight_def]

/-- The one-particle partition function is the integral of `exp (-(β / 2) V)` over `ℝ`. -/
theorem betaGasPartitionFunction_one_size (β : ℝ) (V : ℝ → ℝ) :
    betaGasPartitionFunction 1 β V = ∫ t, exp (-(β / 2) * V t) := by
  rw [betaGasPartitionFunction_def, funext (betaGasWeight_one_size β V)]
  exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (g := fun t ↦ exp (-(β / 2) * V t))

/-- The one-particle beta gas is the law on `ℝ` with density `exp (-(β / 2) V)` divided by its
integral. -/
theorem betaGasMeasure_one_size_map_eval_zero (β : ℝ) (V : ℝ → ℝ) :
    (betaGasMeasure 1 β V).map (fun x ↦ x 0) = volume.withDensity fun t ↦
      ENNReal.ofReal (exp (-(β / 2) * V t) / ∫ s, exp (-(β / 2) * V s)) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : ⇑e = fun x ↦ x 0 := by
    rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
  have hvol : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpdf : (fun x ↦ ENNReal.ofReal (betaGasPDFReal 1 β V x)) = (fun t ↦
      ENNReal.ofReal (exp (-(β / 2) * V t) / ∫ s, exp (-(β / 2) * V s))) ∘ e := by
    funext x
    simp [betaGasPDFReal_def, betaGasPartitionFunction_one_size, he]
  rw [← he, betaGasMeasure_def, hpdf, e.measurableEmbedding.map_withDensity_comp, hvol.map_eq]

/-- The quadratic-potential weight as an exponential times a product of pairwise distances. -/
theorem betaGasWeight_quadratic_eq_exp_mul_prod (n : ℕ) (β : ℝ) (x : Fin n → ℝ) :
    betaGasWeight n β (fun t => t ^ 2 / 2) x =
      exp (-(β * (n : ℝ) / 4) * ∑ i, x i ^ 2) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := by
  unfold betaGasWeight
  rw [← Finset.sum_div]
  congr 2
  ring

end TauCeti.Probability
