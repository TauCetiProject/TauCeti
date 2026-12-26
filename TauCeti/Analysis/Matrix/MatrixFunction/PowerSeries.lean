/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Basic
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.LinearAlgebra.Matrix.Block.Polynomial
import TauCeti.LinearAlgebra.Matrix.JordanBlock.JordanForm
import TauCeti.LinearAlgebra.Matrix.PrimaryFunction.Block
import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Power series of complex matrices

For a series with coefficients `a` and centre `α`, the normalized terms of its differentiated
series at `μ` are `seriesJetTerm a α μ j k`. A matrix series is summable exactly when these scalar
series are summable at each eigenvalue for each derivative order below its Jordan index. Its
sum is the primary function of the jet of the scalar sums. Strictly inside the scalar radius
all the differentiated series are summable. On the boundary only the highest required derivative
at each eigenvalue needs to be tested.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008, Thm. 4.7.
-/

public section

open scoped ENNReal Topology
open Filter Matrix Polynomial SummationFilter

namespace TauCeti

/-- The `k`-th term of the `j`-th termwise derivative of the power series with coefficients
`a` and centre `α`, evaluated at `μ` and divided by `j!`. -/
def seriesJetTerm (a : ℕ → ℂ) (α μ : ℂ) (j k : ℕ) : ℂ :=
  a k * (k.choose j : ℂ) * (μ - α) ^ (k - j)

/-- The binomial coefficient in a differentiated term includes the normalization by `j!`. -/
theorem seriesJetTerm_def (a : ℕ → ℂ) (α μ : ℂ) (j k : ℕ) :
    seriesJetTerm a α μ j k = a k * (k.choose j : ℂ) * (μ - α) ^ (k - j) :=
  (rfl)

/-- The jet obtained by summing the termwise differentiated series with respect to `L`.
The corresponding component is zero if that differentiated series fails to sum. -/
noncomputable def seriesJet (a : ℕ → ℂ) (α : ℂ)
    (L : SummationFilter ℕ := SummationFilter.unconditional ℕ) (μ : ℂ) (j : ℕ) : ℂ :=
  (j.factorial : ℂ) * ∑'[L] k, seriesJetTerm a α μ j k

/-- Each component is the scalar sum multiplied by the factorial of the derivative order. -/
theorem seriesJet_def (a : ℕ → ℂ) (α : ℂ) (L : SummationFilter ℕ) (μ : ℂ) (j : ℕ) :
    seriesJet a α L μ j = (j.factorial : ℂ) * ∑'[L] k, seriesJetTerm a α μ j k :=
  (rfl)

/-- The order-zero term is the original power series term. -/
@[simp]
theorem seriesJetTerm_zero_order (a : ℕ → ℂ) (α μ : ℂ) (k : ℕ) :
    seriesJetTerm a α μ 0 k = a k * (μ - α) ^ k := by
  simp [seriesJetTerm_def]

private theorem aeval_seriesMonomial_jordanBlock_apply (a : ℕ → ℂ) (α μ : ℂ) (k : ℕ)
    {m : ℕ} (i j : Fin m) :
    aeval (jordanBlock m μ) (C (a k) * (X - C α) ^ k) i j =
      if i ≤ j then seriesJetTerm a α μ ((j : ℕ) - i) k else 0 := by
  rw [aeval_jordanBlock_apply_hasseDeriv, ← taylor_coeff]
  simp only [taylor_mul, taylor_C, taylor_pow, LinearMap.map_sub, taylor_X, add_sub_assoc,
    ← C_sub, ← taylor_X_pow, coeff_C_mul, taylor_coeff, ← monomial_one_right_eq_X_pow,
    hasseDeriv_monomial, eval_monomial, mul_one, seriesJetTerm_def, mul_assoc]

private theorem summable_aeval_seriesMonomial_jordanBlock_iff (a : ℕ → ℂ) (α μ : ℂ) (m : ℕ)
    (L : SummationFilter ℕ) :
    Summable (fun k ↦ aeval (jordanBlock m μ) (C (a k) * (X - C α) ^ k)) L ↔
      ∀ j < m, Summable (seriesJetTerm a α μ j) L := by
  rw [Matrix.summable_iff]
  simp only [aeval_seriesMonomial_jordanBlock_apply]
  refine ⟨fun h j hj ↦ ?_, fun h i j ↦ ?_⟩
  · have hm : 0 < m := by omega
    simpa using h ⟨0, hm⟩ ⟨j, hj⟩
  · split_ifs with hij
    · exact h _ (by omega)
    · exact summable_zero

private theorem hasSum_aeval_seriesMonomial_jordanBlock (a : ℕ → ℂ) (α μ : ℂ) (m : ℕ)
    {L : SummationFilter ℕ} (h : ∀ j < m, Summable (seriesJetTerm a α μ j) L) :
    HasSum (fun k ↦ aeval (jordanBlock m μ) (C (a k) * (X - C α) ^ k))
      (jetToeplitz m (seriesJet a α L μ)) L := by
  rw [Matrix.hasSum_iff]
  intro i j
  simp only [aeval_seriesMonomial_jordanBlock_apply, jetToeplitz_apply, seriesJet_def]
  split_ifs
  · rw [mul_div_cancel_left₀ _ (by exact_mod_cast ((j : ℕ) - i).factorial_ne_zero)]
    exact (h _ (by omega)).hasSum
  · exact hasSum_zero

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exists_jordanForm_series (a : ℕ → ℂ) (α : ℂ) (A : Matrix n n ℂ) :
    ∃ (p : ℕ) (m : Fin p → ℕ) (μ : Fin p → ℂ)
      (e : Matrix (Σ i, Fin (m i)) (Σ i, Fin (m i)) ℂ ≃ₐ[ℂ] Matrix n n ℂ),
      (∀ i, 0 < m i) ∧ A = e (blockDiagonal' fun i ↦ jordanBlock (m i) (μ i)) ∧
        (∀ ν, jordanIndex A ν = (Finset.univ.filter fun i ↦ μ i = ν).sup m) ∧
        ∀ k, a k • (A - α • 1) ^ k =
          e (blockDiagonal' fun i ↦ aeval (jordanBlock (m i) (μ i)) (C (a k) * (X - C α) ^ k)) := by
  obtain ⟨p, m, μ, reindexing, Z, ⟨u, rfl⟩, hm, hA, hi⟩ := Matrix.exists_jordanForm A
  let c := MulSemiringAction.toAlgEquiv ℂ (Matrix n n ℂ) (ConjAct.toConjAct u)
  let e := (reindexAlgEquiv ℂ ℂ reindexing).trans c
  have hform : A = e (blockDiagonal' fun i ↦ jordanBlock (m i) (μ i)) := by
    simpa only [e, AlgEquiv.trans_apply, coe_reindexAlgEquiv, c, MulSemiringAction.toAlgEquiv_apply,
      ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, coe_units_inv] using hA
  refine ⟨p, m, μ, e, hm, hform, hi, fun k ↦ ?_⟩
  rw [← aeval_blockDiagonal', ← aeval_algHom_apply, ← hform]
  simp only [map_mul, map_pow, map_sub, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Algebra.smul_mul_assoc, one_mul]

/-- The matrix series is summable with respect to `L` exactly when the corresponding scalar
derivative series are summable at each eigenvalue for every order below its Jordan index. -/
theorem summable_smul_sub_pow_iff_forall_lt_jordanIndex (a : ℕ → ℂ) (α : ℂ)
    (A : Matrix n n ℂ) (L : SummationFilter ℕ) :
    Summable (fun k ↦ a k • (A - α • 1) ^ k) L ↔
      ∀ μ ∈ spectrum ℂ A, ∀ j < jordanIndex A μ, Summable (seriesJetTerm a α μ j) L := by
  obtain ⟨p, m, μ, e, hm, _, hindex, hterm⟩ := exists_jordanForm_series a α A
  let E := e.toLinearEquiv.toContinuousLinearEquiv
  have he (B) : e B = E B := rfl
  simp only [hterm, he, E.summable, summable_matrix_blockDiagonal', Pi.summable,
    summable_aeval_seriesMonomial_jordanBlock_iff]
  have hle (i : Fin p) : m i ≤ jordanIndex A (μ i) := by
    rw [hindex]
    exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  refine ⟨fun h ν _ j hj ↦ ?_, fun h i j hj ↦ ?_⟩
  · obtain ⟨i, hi, hji⟩ := Finset.lt_sup_iff.mp (by simpa only [hindex] using hj)
    rw [← (Finset.mem_filter.mp hi).2]
    exact h i j hji
  · have hi := (hm i).trans_le (hle i)
    exact h _ ((jordanIndex_pos_iff A (μ i)).mp hi) j (hj.trans_le (hle i))

/-- If the matrix series is `L`-summable, its sum is the primary function of the corresponding
scalar jet. This applies both to unconditional summation and to ordinary partial sums. -/
theorem hasSum_smul_sub_pow (a : ℕ → ℂ) (α : ℂ) (A : Matrix n n ℂ)
    {L : SummationFilter ℕ} (h : Summable (fun k ↦ a k • (A - α • 1) ^ k) L) :
    HasSum (fun k ↦ a k • (A - α • 1) ^ k) (primaryFunction A (seriesJet a α L)) L := by
  obtain ⟨p, m, μ, e, _, hA, _, hterm⟩ := exists_jordanForm_series a α A
  simp only [hterm] at h ⊢
  let E := e.toLinearEquiv.toContinuousLinearEquiv
  have he (B) : e B = E B := rfl
  rw [hA, primaryFunction_algEquiv, primaryFunction_blockDiagonal']
  simp only [he, E.summable, summable_matrix_blockDiagonal', Pi.summable] at h
  simp only [he, E.hasSum', primaryFunction_jordanBlock]
  apply HasSum.matrix_blockDiagonal'
  refine Pi.hasSum.mpr fun i ↦ hasSum_aeval_seriesMonomial_jordanBlock a α (μ i) (m i) ?_
  exact (summable_aeval_seriesMonomial_jordanBlock_iff a α (μ i) (m i) L).mp (h i)

/-- Every termwise differentiated series is absolutely summable strictly inside the scalar
radius of convergence. -/
theorem summable_seriesJetTerm_of_lt_radius (a : ℕ → ℂ) {α μ : ℂ}
    (h : ‖μ - α‖ₑ < (FormalMultilinearSeries.ofScalars ℂ a).radius) (j : ℕ) :
    Summable (seriesJetTerm a α μ j) := by
  obtain ⟨r, hr, hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hr' : ‖μ - α‖ < (r : ℝ) := by
    exact_mod_cast hr
  let f := PowerSeries.mk a
  have hf : f.IsRestricted (r : ℝ) := PowerSeries.isRestricted_of_lt_radius (by
    rw [PowerSeries.radius_eq_radius_ofScalars ℂ]
    simpa [f] using hR)
  have hs := (hf.onOpenDisc.hasseDeriv j).summable_coeff_mul_pow hr'
  apply (summable_nat_add_iff j).mp
  simpa [f, seriesJetTerm_def, mul_comm (a _)] using hs

private theorem seriesJetTerm_succ_relation (a : ℕ → ℂ) (α μ : ℂ) (j k : ℕ) :
    seriesJetTerm a α μ j (k + (j + 1)) =
      ((k : ℝ) + 1)⁻¹ • ((μ - α) * (j + 1 : ℂ) * seriesJetTerm a α μ (j + 1) (k + (j + 1))) := by
  have hk : k + (j + 1) - j = k + 1 := by omega
  have hc : ((k + (j + 1)).choose (j + 1) : ℂ) * (j + 1 : ℂ) =
      ((k + (j + 1)).choose j : ℂ) * (k + 1 : ℂ) := by
    have hc := Nat.choose_succ_right_eq (k + (j + 1)) j
    rw [hk] at hc
    exact_mod_cast hc
  simp only [seriesJetTerm_def, hk, Nat.add_sub_cancel, pow_succ, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    inv_mul_eq_div]
  rw [eq_div_iff (by exact_mod_cast k.succ_ne_zero : (k + 1 : ℂ) ≠ 0)]
  linear_combination - (a (k + (j + 1)) * (μ - α) ^ k * (μ - α)) * hc

private theorem summable_seriesJetTerm_of_succ {a : ℕ → ℂ} {α μ : ℂ} {j : ℕ}
    (h : Summable (seriesJetTerm a α μ (j + 1))) :
    Summable (seriesJetTerm a α μ j) := by
  apply (summable_nat_add_iff (j + 1)).mp
  simp_rw [seriesJetTerm_succ_relation]
  have hs := (((summable_nat_add_iff (j + 1)).mpr h).mul_left ((μ - α) * (j + 1 : ℂ))).norm
  refine (hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hk : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hk)

private theorem le_radius_of_seriesJetTerm_zero_tendsto {a : ℕ → ℂ} {α μ : ℂ}
    (h : Tendsto (seriesJetTerm a α μ 0) atTop (𝓝 0)) :
    ‖μ - α‖ₑ ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  apply (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_tendsto (l := 0)
  simpa only [seriesJetTerm_zero_order, FormalMultilinearSeries.ofScalars_norm, coe_nnNorm,
    Complex.norm_mul, Complex.norm_pow, norm_zero] using h.norm

private theorem summable_smul_sub_pow_iff_radius (a : ℕ → ℂ) (α : ℂ) (A : Matrix n n ℂ)
    {L : SummationFilter ℕ} [L.LeAtTop]
    (hzero : ∀ μ, Summable (seriesJetTerm a α μ 0) L →
      Tendsto (seriesJetTerm a α μ 0) atTop (𝓝 0))
    (hdown : ∀ μ j, Summable (seriesJetTerm a α μ (j + 1)) L →
      Summable (seriesJetTerm a α μ j) L) :
    Summable (fun k ↦ a k • (A - α • 1) ^ k) L ↔
      ∀ μ ∈ spectrum ℂ A,
        ‖μ - α‖ₑ < (FormalMultilinearSeries.ofScalars ℂ a).radius ∨
          (‖μ - α‖ₑ = (FormalMultilinearSeries.ofScalars ℂ a).radius ∧
            Summable (seriesJetTerm a α μ (jordanIndex A μ - 1)) L) := by
  rw [summable_smul_sub_pow_iff_forall_lt_jordanIndex]
  refine forall_congr' fun μ ↦ imp_congr_right fun hμ ↦ ?_
  have hpos := (jordanIndex_pos_iff A μ).mpr hμ
  refine ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · have hle := le_radius_of_seriesJetTerm_zero_tendsto (hzero μ (h 0 hpos))
    exact hle.lt_or_eq.imp_right fun heq ↦ ⟨heq, h _ (by omega)⟩
  · rcases h with hr | ⟨_, hs⟩
    · exact (summable_seriesJetTerm_of_lt_radius a hr j).mono_filter L.le_atTop
    · exact Nat.decreasingInduction' (motive := fun k ↦ Summable (seriesJetTerm a α μ k) L)
        (fun k _ _ ↦ hdown μ k) (by omega) hs

/-- The matrix power series is summable exactly when every eigenvalue is either strictly inside
the scalar radius or on its boundary with a summable derivative series of order one less than
the eigenvalue's Jordan index. The derivative terms are normalized by a constant factorial,
which does not affect summability. -/
theorem summable_smul_sub_pow_iff (a : ℕ → ℂ) (α : ℂ) (A : Matrix n n ℂ) :
    Summable (fun k ↦ a k • (A - α • 1) ^ k) ↔
      ∀ μ ∈ spectrum ℂ A,
        ‖μ - α‖ₑ < (FormalMultilinearSeries.ofScalars ℂ a).radius ∨
          (‖μ - α‖ₑ = (FormalMultilinearSeries.ofScalars ℂ a).radius ∧
            Summable (seriesJetTerm a α μ (jordanIndex A μ - 1))) :=
  summable_smul_sub_pow_iff_radius a α A
    (fun _ h ↦ h.tendsto_atTop_zero) (fun _ _ ↦ summable_seriesJetTerm_of_succ)

private theorem conditionallySummable_seriesJetTerm_of_succ {a : ℕ → ℂ} {α μ : ℂ} {j : ℕ}
    (h : Summable (seriesJetTerm a α μ (j + 1)) (conditional ℕ)) :
    Summable (seriesJetTerm a α μ j) (conditional ℕ) := by
  let f := seriesJetTerm a α μ (j + 1)
  let c := (μ - α) * (j + 1 : ℂ)
  obtain ⟨v, hv⟩ := h
  simp only [HasSum, conditional_filter_eq_map_range, tendsto_map'_iff, Function.comp_def] at hv
  have hsum (n : ℕ) : (∑ k ∈ Finset.range n, f (k + (j + 1))) =
      (∑ k ∈ Finset.range (n + (j + 1)), f k) - ∑ k ∈ Finset.range (j + 1), f k := by
    simpa only [Nat.add_comm (j + 1)] using (Finset.sum_range_add_sub_sum_range f (j + 1) n).symm
  have ht : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c * f (k + (j + 1))) atTop
      (𝓝 (c * (v - ∑ k ∈ Finset.range (j + 1), f k))) := by
    simpa only [← Finset.mul_sum, hsum, Function.comp_apply, f] using
      ((hv.comp (tendsto_add_atTop_nat (j + 1))).sub_const
        (∑ k ∈ Finset.range (j + 1), f k)).const_mul c
  obtain ⟨b, hb⟩ := ht.cauchySeq.isBounded_range.exists_norm_le
  have hanti : Antitone (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) :=
    fun i k hik ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hik 1)
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htail := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hlim
    (fun n ↦ hb _ (Set.mem_range_self n))
  have hentry (k : ℕ) : seriesJetTerm a α μ j ((j + 1) + k) =
      ((k : ℝ) + 1)⁻¹ • (c * f (k + (j + 1))) := by
    rw [Nat.add_comm (j + 1) k, seriesJetTerm_succ_relation]
  have hfull : CauchySeq (fun n ↦ ∑ k ∈ Finset.range n, seriesJetTerm a α μ j k) := by
    rw [← cauchySeq_shift (j + 1)]
    have hpartial (n : ℕ) : (∑ k ∈ Finset.range (n + (j + 1)), seriesJetTerm a α μ j k) =
        (∑ k ∈ Finset.range (j + 1), seriesJetTerm a α μ j k) +
          ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ • (c * f (k + (j + 1))) := by
      rw [Nat.add_comm n (j + 1), Finset.sum_range_add]
      simp only [hentry]
    simpa only [hpartial] using
      htail.const_add (x := ∑ k ∈ Finset.range (j + 1), seriesJetTerm a α μ j k)
  simpa only [Summable, HasSum, conditional_filter_eq_map_range, tendsto_map'_iff,
    Function.comp_def] using cauchySeq_tendsto_of_complete hfull

/-- Ordinary partial sums converge exactly when each eigenvalue is either strictly inside the
scalar radius or on its boundary with convergent scalar partial sums for the derivative of
order one less than its Jordan index. In the boundary condition the scalar partial sums are
expressed using `SummationFilter.conditional`. -/
theorem tendsto_sum_smul_sub_pow_iff (a : ℕ → ℂ) (α : ℂ) (A : Matrix n n ℂ) :
    (∃ S, Tendsto (fun N ↦ ∑ k ∈ Finset.range N, a k • (A - α • 1) ^ k) atTop (𝓝 S)) ↔
      ∀ μ ∈ spectrum ℂ A,
        ‖μ - α‖ₑ < (FormalMultilinearSeries.ofScalars ℂ a).radius ∨
          (‖μ - α‖ₑ = (FormalMultilinearSeries.ofScalars ℂ a).radius ∧
            Summable (seriesJetTerm a α μ (jordanIndex A μ - 1)) (conditional ℕ)) := by
  have hzero (μ) (h : Summable (seriesJetTerm a α μ 0) (conditional ℕ)) :
      Tendsto (seriesJetTerm a α μ 0) atTop (𝓝 0) := by
    obtain ⟨S, hS⟩ := h
    simp only [HasSum, conditional_filter_eq_map_range, tendsto_map'_iff, Function.comp_def] at hS
    simpa only [sub_self, Function.comp_apply, Finset.sum_range_succ_sub_sum] using
      (hS.comp (tendsto_add_atTop_nat 1)).sub hS
  refine Iff.trans ?_ (summable_smul_sub_pow_iff_radius a α A hzero
    fun _ _ ↦ conditionallySummable_seriesJetTerm_of_succ)
  simp only [Summable, HasSum, conditional_filter_eq_map_range, tendsto_map'_iff,
    Function.comp_def]

end TauCeti
