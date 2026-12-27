/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure
public import TauCeti.Probability.LatticeFieldTheory.SingleSite
import TauCeti.Examples.Probability.LatticeFieldTheory.IsingBlock
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.LatticeFieldTheory.Continuity
import TauCeti.Probability.LatticeFieldTheory.Derivative

/-!
# Continuity in the single-site measure: the Ising limit, and escaping mass

* The φ⁴ measures `ρ_{λ,2λ}` converge weakly to the Ising measure as `λ → ∞`, with bounded quadratic
  exponential moments. Hence the φ⁴ two-point function on two sites converges to that of the Ising
  model, `tanh J`.
* The moment hypothesis cannot be dropped. The admissible even probability measures
  `ρ_k = (1 - e^{-k}) δ₀ + ½ e^{-k} (δ_k + δ_{-k})` converge weakly to `δ₀`, but on two sites with
  coupling `1` the configuration `(k, k)` alone contributes `¼ e^{-2k} e^{k²}` to the partition
  function of `ρ_k`, which therefore tends to `∞`, while that of `δ₀` is `1`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TauCeti.LatticeFieldTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.LatticeFieldContinuity

/-- As `λ → ∞`, the two-point function on two sites with coupling `J` of the φ⁴ measures
`ρ_{λ,2λ}` converges to the Ising two-point function `tanh J`. -/
theorem tendsto_integral_mul_gibbsMeasure_phi4Measure (J : Sym2 (Fin 2) → ℝ) :
    Tendsto (fun lam ↦ ∫ φ, φ 0 * φ 1 ∂gibbsMeasure J (phi4Measure lam (2 * lam))) atTop
      (𝓝 (Real.tanh (J s(0, 1)))) := by
  rw [← IsingBlock.integral_mul_gibbsMeasure_fin_two, ← tendsto_comp_val_Ioi_atTop (a := 0)]
  refine tendsto_integral_gibbsMeasure tendsto_phi4Measure_two_mul (fun c ↦ ?_) J
    (F := fun φ ↦ φ 0 * φ 1) (C := 1) (c := 1) (by fun_prop)
    fun φ ↦ by simpa using abs_mul_le_exp_sum_sq φ 0 1
  obtain ⟨B, hB⟩ := bddAbove_integral_exp_mul_sq_phi4Measure_two_mul c
  refine ⟨B.toNNReal, (eventually_ge_atTop ⟨1, one_pos⟩).mono fun lam hlam ↦ ?_⟩
  exact lintegral_exp_mul_sq_le_of_integral_le
    (isAdmissible_phi4Measure_iff.2 (Or.inl lam.property.ne'))
    ((hB (mem_image_of_mem _ (show (lam : ℝ) ∈ Ici 1 from hlam))).trans (Real.le_coe_toNNReal B))

/-! ### Mass escaping to infinity -/

/-- The measure `(1 - e^{-k}) δ₀ + ½ e^{-k} (δ_k + δ_{-k})`. -/
def escapingMeasure (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - Real.exp (-k)) • Measure.dirac 0 +
    ENNReal.ofReal (Real.exp (-k) / 2) • (Measure.dirac (k : ℝ) + Measure.dirac (-k : ℝ))

private theorem exp_neg_le_one (k : ℕ) : Real.exp (-k) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 k.cast_nonneg)

/-- The escaping measures are probability measures. -/
instance isProbabilityMeasure_escapingMeasure (k : ℕ) :
    IsProbabilityMeasure (escapingMeasure k) := by
  constructor
  have h' := sub_nonneg.2 (exp_neg_le_one k)
  simp only [escapingMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one, mul_add]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add h' (by positivity)]
  simp

/-- The escaping measures are admissible. -/
theorem isAdmissible_escapingMeasure (k : ℕ) : IsAdmissible (escapingMeasure k) :=
  ((isAdmissible_dirac _).smul ENNReal.ofReal_ne_top).add
    (((isAdmissible_dirac _).add (isAdmissible_dirac _)).smul ENNReal.ofReal_ne_top)

/-- The escaping measures converge weakly to `δ₀`. -/
theorem tendsto_escapingMeasure :
    Tendsto (β := ProbabilityMeasure ℝ) (fun k : ℕ ↦ ⟨escapingMeasure k, inferInstance⟩) atTop
      (𝓝 ⟨Measure.dirac 0, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  have hint (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
  have hf (k : ℕ) : ∫ φ, f φ ∂escapingMeasure k =
      f 0 + Real.exp (-k) * ((f k + f (-k)) / 2 - f 0) := by
    rw [escapingMeasure, integral_add_measure ((hint _).smul_measure ENNReal.ofReal_ne_top)
      (((hint _).add_measure (hint _)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_add_measure (hint _) (hint _),
      ENNReal.toReal_ofReal (sub_nonneg.2 (exp_neg_le_one k)),
      ENNReal.toReal_ofReal (by positivity)]
    simp only [integral_dirac, smul_eq_mul]
    ring
  have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-k)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ ↦ Real.exp (-k) * ((f k + f (-k)) / 2 - f 0)) atTop (𝓝 0) := by
    refine hexp.zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨2 * ‖f‖, fun k ↦ ?_⟩)
    have h (a : ℝ) := abs_le.1 (f.norm_coe_le_norm a)
    refine abs_le.2 ⟨?_, ?_⟩ <;>
      linarith [(h k).1, (h k).2, (h (-k)).1, (h (-k)).2, (h 0).1, (h 0).2]
  change Tendsto (fun k : ℕ ↦ ∫ φ, f φ ∂escapingMeasure k) atTop (𝓝 (∫ φ, f φ ∂Measure.dirac 0))
  simp_rw [hf, integral_dirac]
  simpa using hlim.const_add (f 0)

/-- The partition function of two sites with coupling `1` for the single-site measure `δ₀` is
`1`. -/
theorem partitionFunction_dirac_zero :
    partitionFunction (fun _ : Sym2 (Fin 2) ↦ 1) (Measure.dirac 0) = 1 := by
  rw [partitionFunction_def, Measure.pi_dirac, lintegral_dirac]
  simp [IsingBlock.hamiltonian_fin_two]

/-- The configuration `(k, k)` contributes `¼ e^{-2k} e^{k²}` to the partition function of two sites
with coupling `1` for the escaping measure. -/
theorem le_partitionFunction_escapingMeasure (k : ℕ) :
    ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 - 2 * k) / 4) ≤
      partitionFunction (fun _ : Sym2 (Fin 2) ↦ 1) (escapingMeasure k) := by
  have hatom : ENNReal.ofReal (Real.exp (-k) / 2) ≤ escapingMeasure k {(k : ℝ)} := by
    simp only [escapingMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    refine le_trans ?_ le_add_self
    refine le_mul_of_one_le_right' ?_
    simp
  calc ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 - 2 * k) / 4)
      = ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2)) * ∏ _i : Fin 2, ENNReal.ofReal
          (Real.exp (-k) / 2) := by
        rw [Fin.prod_univ_two, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), sub_eq_add_neg, Real.exp_add,
          show -(2 * (k : ℝ)) = -k + -k by ring, Real.exp_add]
        ring_nf
    _ ≤ ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2)) * ∏ _i : Fin 2, escapingMeasure k {(k : ℝ)} := by
        gcongr
    _ = ∫⁻ φ in {fun _ ↦ (k : ℝ)}, ENNReal.ofReal (Real.exp
          (-hamiltonian (fun _ : Sym2 (Fin 2) ↦ 1) φ)) ∂Measure.pi fun _ ↦ escapingMeasure k := by
        rw [lintegral_singleton, Measure.pi_singleton]
        simp [IsingBlock.hamiltonian_fin_two, sq]
    _ ≤ _ := by
        rw [partitionFunction_def]
        exact setLIntegral_le_lintegral _ _

/-- **Weak convergence alone is not enough.** Along the escaping measures, which converge weakly to
`δ₀` (`tendsto_escapingMeasure`), the partition functions of two sites with coupling `1` tend to
`∞`, not to the value `1` for `δ₀` (`partitionFunction_dirac_zero`). -/
theorem tendsto_partitionFunction_escapingMeasure :
    Tendsto (fun k ↦ partitionFunction (fun _ : Sym2 (Fin 2) ↦ 1) (escapingMeasure k)) atTop
      (𝓝 ∞) := by
  refine tendsto_nhds_top_mono ?_ (Eventually.of_forall le_partitionFunction_escapingMeasure)
  refine ENNReal.tendsto_ofReal_atTop.comp ?_
  refine (tendsto_atTop_mono' atTop ((eventually_ge_atTop 3).mono fun k hk ↦ ?_)
    (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_div_const four_pos
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have := Real.add_one_le_exp ((k : ℝ) ^ 2 - 2 * k)
  nlinarith

end TauCeti.Examples.LatticeFieldContinuity
