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
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.Probability.LatticeFieldTheory.Continuity

/-!
# Continuity in the single-site measure: the Ising limit, and escaping mass

* The φ⁴ measures `ρ_{λ,2λ}` converge weakly to the Ising measure as `λ → ∞`, with bounded quadratic
  exponential moments. Hence the φ⁴ two-point function on two sites converges to that of the Ising
  model, `tanh J₀₁`, where `J₀₁` is the coupling between the two sites.
* The moment hypothesis cannot be dropped. The admissible even probability measures
  `ρ_k = (1 - e^{-k}) δ₀ + ½ e^{-k} (δ_k + δ_{-k})` converge weakly to `δ₀`, but on two sites with
  coupling `1` the configuration `(k, k)` alone contributes at least `¼ e^{-2k} e^{k²}` to the
  partition function of `ρ_k`, which therefore tends to `∞`, while that of `δ₀` is `1`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TauCeti.LatticeFieldTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.LatticeFieldContinuity

/-- As `λ → ∞`, the two-point function on two sites with couplings `J` of the φ⁴ measures
`ρ_{λ,2λ}` converges to the Ising two-point function `tanh J₀₁`, where `J₀₁ = J s(0, 1)` is the
coupling between the two sites. -/
theorem tendsto_integral_mul_gibbsMeasure_phi4Measure (J : Sym2 (Fin 2) → ℝ) :
    Tendsto (fun lam ↦ ∫ φ, φ 0 * φ 1 ∂gibbsMeasure J (phi4Measure lam (2 * lam))) atTop
      (𝓝 (Real.tanh (J s(0, 1)))) := by
  rw [← IsingBlock.integral_mul_gibbsMeasure_fin_two, ← tendsto_comp_val_Ioi_atTop (a := 0)]
  refine tendsto_integral_gibbsMeasure tendsto_phi4Measure_two_mul (fun c ↦ ?_) J
    (F := fun φ ↦ φ 0 * φ 1) (C := 1) (c := 1) (by fun_prop)
    fun φ ↦ by
      rw [Fin.sum_univ_two, abs_mul, one_mul, one_mul]
      nlinarith [sq_nonneg (|φ 0| - |φ 1|), sq_abs (φ 0), sq_abs (φ 1), sq_nonneg (φ 0),
        sq_nonneg (φ 1), Real.add_one_le_exp (φ 0 ^ 2 + φ 1 ^ 2)]
  obtain ⟨B, hB⟩ := bddAbove_integral_exp_mul_sq_phi4Measure_two_mul c
  refine ⟨B.toNNReal, (eventually_ge_atTop ⟨1, one_pos⟩).mono fun lam hlam ↦ ?_⟩
  exact (isAdmissible_phi4Measure_iff.2
    (Or.inl lam.property.ne')).lintegral_exp_mul_sq_le_of_integral_le
    ((hB (mem_image_of_mem _ (mem_Ici.2 (Subtype.coe_le_coe.2 hlam)))).trans
      (Real.le_coe_toNNReal B))

/-! ### Mass escaping to infinity -/

/-- The measure `(1 - e^{-k}) δ₀ + ½ e^{-k} (δ_k + δ_{-k})`. -/
def escapingMeasure (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - Real.exp (-k)) • Measure.dirac 0 +
    ENNReal.ofReal (Real.exp (-k) / 2) • (Measure.dirac (k : ℝ) + Measure.dirac (-k : ℝ))

/-- The escaping measure as a combination of the Dirac measures at `0`, `k` and `-k`. -/
theorem escapingMeasure_def (k : ℕ) :
    escapingMeasure k = ENNReal.ofReal (1 - Real.exp (-k)) • Measure.dirac 0 +
      ENNReal.ofReal (Real.exp (-k) / 2) • (Measure.dirac (k : ℝ) + Measure.dirac (-k : ℝ)) := by
  rw [escapingMeasure]

/-- The escaping measures are probability measures. -/
instance isProbabilityMeasure_escapingMeasure (k : ℕ) :
    IsProbabilityMeasure (escapingMeasure k) := by
  constructor
  have h' : 0 ≤ 1 - Real.exp (-k) :=
    sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 k.cast_nonneg))
  simp only [escapingMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one, mul_add]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add h' (by positivity)]
  simp

/-- The escaping measures are admissible. -/
theorem isAdmissible_escapingMeasure (k : ℕ) : IsAdmissible (escapingMeasure k) := by
  rw [escapingMeasure_def]
  exact ((isAdmissible_dirac _).smul ENNReal.ofReal_ne_top).add
    (((isAdmissible_dirac _).add (isAdmissible_dirac _)).smul ENNReal.ofReal_ne_top)

/-- The escaping measures converge weakly to `δ₀`. -/
theorem tendsto_escapingMeasure :
    Tendsto (β := ProbabilityMeasure ℝ) (fun k : ℕ ↦ ⟨escapingMeasure k, inferInstance⟩) atTop
      (𝓝 ⟨Measure.dirac 0, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_diracProba_of_forall_isOpen fun U _ hU ↦ ?_
  have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 - Real.exp (-k))) atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_sub 1)
  -- The atom at `0` alone has mass `1 - e^{-k}`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun k ↦ ?_)
    fun k ↦ prob_le_one (μ := escapingMeasure k)
  simp [escapingMeasure_def, Measure.dirac_apply_of_mem hU]

/-- The partition function of two sites with coupling `1` for the single-site measure `δ₀` is
`1`. -/
theorem partitionFunction_dirac_zero :
    partitionFunction (fun _ : Sym2 (Fin 2) ↦ 1) (Measure.dirac 0) = 1 := by
  rw [partitionFunction_def, Measure.pi_dirac, lintegral_dirac]
  simp [IsingBlock.hamiltonian_fin_two]

/-- The partition function of two sites with coupling `1` for the escaping measure is at least
`¼ e^{-2k} e^{k²}`, a lower bound for the contribution of the configuration `(k, k)`. For `k = 0`
that contribution is `1`, since the atoms at `k` and `-k` coincide with the one at `0`. -/
theorem le_partitionFunction_escapingMeasure (k : ℕ) :
    ENNReal.ofReal (Real.exp ((k : ℝ) ^ 2 - 2 * k) / 4) ≤
      partitionFunction (fun _ : Sym2 (Fin 2) ↦ 1) (escapingMeasure k) := by
  have hatom : ENNReal.ofReal (Real.exp (-k) / 2) ≤ escapingMeasure k {(k : ℝ)} := by
    simp only [escapingMeasure_def, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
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
