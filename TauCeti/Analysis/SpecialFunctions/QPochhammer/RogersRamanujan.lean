/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.QCalculus.FormalProgression
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.RingTheory.QCalculus.RogersRamanujan

/-!
# The Rogers–Ramanujan identities for `|q| < 1`

For complex `q` with `‖q‖ < 1`,
`∑_{n ≥ 0} q^{n²} / (q; q)_n = 1 / ((q; q⁵)_∞ (q⁴; q⁵)_∞)` and
`∑_{n ≥ 0} q^{n² + n} / (q; q)_n = 1 / ((q²; q⁵)_∞ (q³; q⁵)_∞)`.
Both series converge absolutely, and locally uniformly on the open unit disc.

The identities are deduced from the formal ones over `ℂ`
(`TauCeti.rogersRamanujanSeries_eq_invOfUnit_formalQPochhammerResidueProduct`). Both sides are
holomorphic on the unit disc, as locally uniform limits of their finite sums and products, and
their Taylor series at `0` are the formal series, since Taylor coefficients pass to locally uniform
limits. The product of the series with the residue product therefore has Taylor series `1`, and
the identity theorem extends this from a neighbourhood of `0` to the whole disc.

## Main results

* `TauCeti.taylorSeries_qPochhammer`: the Taylor series of `(a; q)_n` for analytic `a` and `q`.
* `TauCeti.taylorSeries_prod_tprod_one_sub_pow_mul_pow`: the Taylor series at `0` of
  `∏_{r ∈ s} (z^r; z^d)_∞` is the formal residue product.
* `TauCeti.hasSumLocallyUniformlyOn_rogersRamanujan`, `TauCeti.hasSum_rogersRamanujan`,
  `TauCeti.summable_norm_rogersRamanujan`: the first identity.
* `TauCeti.hasSumLocallyUniformlyOn_rogersRamanujanTwo`, `TauCeti.hasSum_rogersRamanujanTwo`,
  `TauCeti.summable_norm_rogersRamanujanTwo`: the second identity.

## References

* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., §2.7.
* G. E. Andrews, *The Theory of Partitions*, Chapter 7.
-/

public section

open Filter Finset Metric PowerSeries Topology

namespace TauCeti

section Taylor

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing B] [NormedAlgebra 𝕜 B]
  {a q : 𝕜 → B} {z₀ : 𝕜}

/-- A finite q-Pochhammer product of analytic functions is analytic. -/
theorem _root_.AnalyticAt.qPochhammer (ha : AnalyticAt 𝕜 a z₀) (hq : AnalyticAt 𝕜 q z₀) (n : ℕ) :
    AnalyticAt 𝕜 (fun z ↦ TauCeti.qPochhammer (a z) (q z) n) z₀ := by
  induction n with
  | zero => simpa using analyticAt_const
  | succ n ih =>
    simp only [qPochhammer_succ]
    exact ih.mul (analyticAt_const.sub (ha.mul (hq.pow n)))

/-- The Taylor series of the finite q-Pochhammer product `(a; q)_n` of analytic functions is the
finite q-Pochhammer product of their Taylor series. -/
theorem taylorSeries_qPochhammer (ha : AnalyticAt 𝕜 a z₀) (hq : AnalyticAt 𝕜 q z₀) (n : ℕ) :
    taylorSeries (fun z ↦ qPochhammer (a z) (q z) n) z₀ =
      qPochhammer (taylorSeries a z₀) (taylorSeries q z₀) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hP := ha.qPochhammer hq n
    have hf := ha.mul (hq.pow n)
    have h₁ : AnalyticAt 𝕜 (fun _ : 𝕜 ↦ (1 : B)) z₀ := analyticAt_const
    have h := taylorSeries_mul hP (h₁.sub hf)
    have h₂ := taylorSeries_sub h₁ hf
    have h₃ := taylorSeries_mul ha (hq.pow n)
    have h₄ := taylorSeries_pow hq n
    simp only [Pi.mul_def, Pi.sub_def, Pi.pow_def] at h h₂ h₃ h₄
    simp only [qPochhammer_succ]
    rw [h, h₂, h₃, h₄, ih, taylorSeries_const, map_one]

end Taylor

section Disc

/-- On the open unit disc every positive power has norm less than one. -/
private theorem norm_pow_lt_one_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {d : ℕ}
    (hd : d ≠ 0) : ‖z ^ d‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) hd

private theorem taylorSeries_pow_id (r : ℕ) :
    taylorSeries (fun z : ℂ ↦ z ^ r) 0 = X ^ r := by
  have h := taylorSeries_pow (analyticAt_id (𝕜 := ℂ) (z := 0)) r
  rw [Function.id_def, taylorSeries_id] at h
  simpa [Pi.pow_def] using h

/-- The finite products `(z^r; z^d)_N` converge to `(z^r; z^d)_∞` locally uniformly on the unit
disc. -/
private theorem tendstoLocallyUniformlyOn_qPochhammer_pow (r : ℕ) (d : ℕ+) :
    TendstoLocallyUniformlyOn (fun N (z : ℂ) ↦ qPochhammer (z ^ r) (z ^ (d : ℕ)) N)
      (fun z ↦ ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n)) atTop (ball 0 1) :=
  tendstoLocallyUniformlyOn_qPochhammer isOpen_ball (by fun_prop) (by fun_prop)
    fun _ hz ↦ norm_pow_lt_one_of_mem_ball hz d.ne_zero

private theorem differentiable_qPochhammer_pow (r d N : ℕ) :
    Differentiable ℂ fun z : ℂ ↦ qPochhammer (z ^ r) (z ^ d) N := fun _ ↦
  (analyticAt_id.pow r |>.qPochhammer (analyticAt_id.pow d) N).differentiableAt

/-- The single-progression product `(z^r; z^d)_∞` is holomorphic on the unit disc. -/
private theorem differentiableOn_tprod_one_sub_pow_mul_pow (r : ℕ) (d : ℕ+) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n)) (ball 0 1) :=
  (tendstoLocallyUniformlyOn_qPochhammer_pow r d).differentiableOn
    (.of_forall fun N ↦ (differentiable_qPochhammer_pow r d N).differentiableOn) isOpen_ball

private theorem taylorSeries_tprod_one_sub_pow_mul_pow (r : ℕ) (d : ℕ+) :
    taylorSeries (fun z : ℂ ↦ ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n)) 0 =
      formalQPochhammerResidueProduct ℂ {r} d := by
  refine (tendstoLocallyUniformlyOn_qPochhammer_pow r d).taylorSeries_eq_of_eventually_coeff_eq
    (.of_forall fun N ↦ (differentiable_qPochhammer_pow r d N).differentiableOn) isOpen_ball
    (mem_ball_self one_pos) fun k ↦ ?_
  filter_upwards [eventually_gt_atTop k] with N hN
  rw [taylorSeries_qPochhammer (analyticAt_id.pow r) (analyticAt_id.pow _), taylorSeries_pow_id,
    taylorSeries_pow_id, coeff_formalQPochhammerResidueProduct_eq_prod_qPochhammer {r} d
      (hN.trans_le (Nat.le_mul_of_pos_left N d.pos)), prod_singleton]

/-- The product `∏_{r ∈ s} (z^r; z^d)_∞` is holomorphic on the unit disc. -/
private theorem differentiableOn_prod_tprod_one_sub_pow_mul_pow (s : Finset ℕ) (d : ℕ+) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∏ r ∈ s, ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n))
      (ball 0 1) :=
  DifferentiableOn.fun_finsetProd fun r _ ↦ differentiableOn_tprod_one_sub_pow_mul_pow r d

/-- **Taylor series of a residue product.** The Taylor series at `0` of the holomorphic function
`∏_{r ∈ s} (z^r; z^d)_∞ = ∏_{r ∈ s} ∏_{n ≥ 0} (1 - z^(r + d n))` on the unit disc is the formal
residue product `∏_{r ∈ s} ∏_{n ≥ 0} (1 - X^(r + d n))`. -/
theorem taylorSeries_prod_tprod_one_sub_pow_mul_pow (s : Finset ℕ) (d : ℕ+) :
    taylorSeries (fun z : ℂ ↦ ∏ r ∈ s, ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n)) 0 =
      formalQPochhammerResidueProduct ℂ s d := by
  have h := taylorSeries_prod s (f := fun r (z : ℂ) ↦ ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n))
    (a := 0) fun r _ ↦ (differentiableOn_tprod_one_sub_pow_mul_pow r d).analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  simp only [Finset.prod_fn] at h
  rw [h, ← prod_formalQPochhammerResidueProduct_singleton]
  exact prod_congr rfl fun r _ ↦ taylorSeries_tprod_one_sub_pow_mul_pow r d

/-- The `n`-th Rogers–Ramanujan term `z^(n² + l n) / (z; z)_n`. -/
private noncomputable abbrev rrTerm (l n : ℕ) (z : ℂ) : ℂ :=
  z ^ (n ^ 2 + l * n) / qPochhammer z z n

/-- On `‖z‖ ≤ ρ < 1` the `n`-th term is at most `ρ^(n²) / (1 - ρ)^n`. -/
private theorem norm_rrTerm_le {z : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hρ : ρ < 1) (l n : ℕ) :
    ‖rrTerm l n z‖ ≤ ρ ^ (n ^ 2) / (1 - ρ) ^ n := by
  have hz₁ : ‖z‖ ≤ 1 := hz.trans hρ.le
  have hden : (1 - ρ) ^ n ≤ ‖qPochhammer z z n‖ := by
    rw [qPochhammer_def, norm_prod, pow_eq_prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun i _ ↦ ?_
    have hzi : ‖z * z ^ i‖ ≤ ρ := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg z) hz₁)).trans hz
    have := norm_sub_norm_le (1 : ℂ) (z * z ^ i)
    rw [norm_one] at this
    linarith
  rw [norm_div, norm_pow]
  refine div_le_div₀ (pow_nonneg ((norm_nonneg z).trans hz) _) ?_
    (pow_pos (by linarith) n) hden
  exact (pow_le_pow_of_le_one (norm_nonneg z) hz₁ (Nat.le_add_right _ _)).trans
    (pow_le_pow_left₀ (norm_nonneg z) hz _)

/-- The majorants `ρ^(n²) / (1 - ρ)^n` are summable for `0 ≤ ρ < 1`. -/
private theorem summable_pow_sq_div_one_sub_pow {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) :
    Summable fun n : ℕ ↦ ρ ^ (n ^ 2) / (1 - ρ) ^ n := by
  have hlim : Tendsto (fun n : ℕ ↦ ρ ^ n / (1 - ρ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ).div_const (1 - ρ)
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ?_
  filter_upwards [(tendsto_order.1 hlim).2 (1 / 2) (by norm_num)] with n hn
  have h₁ : 0 < 1 - ρ := by linarith
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hρ₀ _) (pow_nonneg h₁.le _)), sq,
    pow_mul, ← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (pow_nonneg hρ₀ _) h₁.le) hn.le n

private theorem summable_norm_rrTerm (l : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n ↦ ‖rrTerm l n q‖ :=
  (summable_pow_sq_div_one_sub_pow (norm_nonneg q) hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun n ↦ norm_rrTerm_le le_rfl hq l n

private theorem hasSumLocallyUniformlyOn_rrTerm (l : ℕ) :
    HasSumLocallyUniformlyOn (rrTerm l) (fun z ↦ ∑' n, rrTerm l n z) (ball 0 1) := by
  refine hasSumLocallyUniformlyOn_of_forall_compact isOpen_ball fun S hSU hS ↦ ?_
  obtain ⟨ρ, hρ₀, hρ₁, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ z ∈ S, ‖z‖ ≤ ρ := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    obtain ⟨z₀, hz₀, hmax⟩ := hS.exists_isMaxOn hne continuous_norm.continuousOn
    exact ⟨_, norm_nonneg _, mem_ball_zero_iff.mp (hSU hz₀), hmax⟩
  exact HasSumUniformlyOn.of_norm_le_summable (summable_pow_sq_div_one_sub_pow hρ₀ hρ₁)
    fun n z hz ↦ norm_rrTerm_le (hρ z hz) hρ₁ l n

private theorem differentiableOn_rrTerm (l n : ℕ) : DifferentiableOn ℂ (rrTerm l n) (ball 0 1) := by
  intro z hz
  have hz₁ : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hP : DifferentiableAt ℂ (fun w : ℂ ↦ qPochhammer w w n) z :=
    (analyticAt_id.qPochhammer analyticAt_id n).differentiableAt
  exact ((differentiableAt_pow _).div hP
    (qPochhammer_ne_zero_of_norm_lt_one hz₁ hz₁.le n)).differentiableWithinAt

private theorem taylorSeries_rrTerm (l n : ℕ) :
    taylorSeries (rrTerm l n) 0 = X ^ (n ^ 2 + l * n) * invOfUnit (qPochhammer X X n) 1 := by
  have hP : AnalyticAt ℂ (fun z : ℂ ↦ qPochhammer z z n) 0 :=
    analyticAt_id.qPochhammer analyticAt_id n
  have hP₀ : qPochhammer (0 : ℂ) 0 n ≠ 0 := by simp [qPochhammer_def]
  have hTP : taylorSeries (fun z : ℂ ↦ qPochhammer z z n) 0 = qPochhammer X X n := by
    rw [taylorSeries_qPochhammer (a := fun z ↦ z) (q := fun z ↦ z) analyticAt_id analyticAt_id,
      taylorSeries_id]
  have hm : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (n ^ 2 + l * n)) 0 := analyticAt_id.pow _
  have hfun : rrTerm l n = (fun z : ℂ ↦ z ^ (n ^ 2 + l * n)) * (fun z : ℂ ↦ qPochhammer z z n)⁻¹ :=
    funext fun _ ↦ div_eq_mul_inv _ _
  rw [hfun, taylorSeries_mul hm (hP.inv hP₀), taylorSeries_inv hP hP₀, hTP, taylorSeries_pow_id,
    invOfUnit_eq' _ 1 (by simp)]

/-- The Taylor series at `0` of `∑_n z^(n² + l n) / (z; z)_n` is the formal series whose `k`-th
coefficient is the sum of the `k`-th coefficients of its first `k + 1` terms. -/
private theorem taylorSeries_tsum_rrTerm (l : ℕ) {P : ℂ⟦X⟧}
    (hP : ∀ k, coeff k P = ∑ j ∈ range (k + 1),
      coeff k (X ^ (j ^ 2 + l * j) * invOfUnit (qPochhammer X X j) 1 : ℂ⟦X⟧)) :
    taylorSeries (fun z ↦ ∑' n, rrTerm l n z) 0 = P := by
  have h₀ : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  refine (hasSumLocallyUniformlyOn_rrTerm l).tendstoLocallyUniformlyOn_finsetRange
    |>.taylorSeries_eq_of_eventually_coeff_eq (.of_forall fun N ↦
      DifferentiableOn.fun_sum fun n _ ↦ differentiableOn_rrTerm l n) isOpen_ball h₀ fun k ↦ ?_
  filter_upwards [eventually_gt_atTop k] with N hN
  have h := taylorSeries_sum (range N) (f := rrTerm l) (a := 0) fun n _ ↦
    (differentiableOn_rrTerm l n).analyticAt (isOpen_ball.mem_nhds h₀)
  simp only [Finset.sum_fn] at h
  rw [h, map_sum, hP]
  simp only [taylorSeries_rrTerm]
  refine (sum_subset (range_mono (Nat.succ_le_of_lt hN)) fun j _ hj ↦ ?_).symm
  have hkj : k < j ^ 2 + l * j := by
    rw [mem_range, not_lt] at hj
    nlinarith
  rw [coeff_X_pow_mul', ite_eq_right (not_le.2 hkj)]

/-- If the formal series `P` is the Taylor series of `∑_n z^(n² + l n) / (z; z)_n` and inverts the
residue product over `s`, then the series sums to the inverse of `∏_{r ∈ s} (z^r; z^d)_∞`,
locally uniformly on the unit disc. -/
private theorem hasSumLocallyUniformlyOn_rrTerm_inv (l : ℕ) (s : Finset ℕ) (d : ℕ+)
    {P : ℂ⟦X⟧} (hT : taylorSeries (fun z ↦ ∑' n, rrTerm l n z) 0 = P)
    (hP : P * formalQPochhammerResidueProduct ℂ s d = 1) :
    HasSumLocallyUniformlyOn (rrTerm l)
      (fun z ↦ (∏ r ∈ s, ∏' n : ℕ, (1 - z ^ r * (z ^ (d : ℕ)) ^ n))⁻¹) (ball 0 1) := by
  have h₀ : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have hsum := hasSumLocallyUniformlyOn_rrTerm l
  have hG : DifferentiableOn ℂ (fun z ↦ ∑' n, rrTerm l n z) (ball 0 1) :=
    hsum.tendstoLocallyUniformlyOn_finsetRange.differentiableOn (.of_forall fun N ↦
      DifferentiableOn.fun_sum fun n _ ↦ differentiableOn_rrTerm l n) isOpen_ball
  have hGH := (hG.mul (differentiableOn_prod_tprod_one_sub_pow_mul_pow s d)).analyticOnNhd
    isOpen_ball
  have h₁ : AnalyticOnNhd ℂ (fun _ : ℂ ↦ (1 : ℂ)) (ball 0 1) := analyticOnNhd_const
  have hloc := (taylorSeries_inj (hGH 0 h₀) (h₁ 0 h₀)).mp (by
    rw [taylorSeries_mul (hG.analyticAt (isOpen_ball.mem_nhds h₀))
      ((differentiableOn_prod_tprod_one_sub_pow_mul_pow s d).analyticAt
        (isOpen_ball.mem_nhds h₀)), hT, taylorSeries_prod_tprod_one_sub_pow_mul_pow, hP,
      taylorSeries_const, map_one])
  have hEq := hGH.eqOn_of_preconnected_of_eventuallyEq h₁ (convex_ball 0 1).isPreconnected h₀ hloc
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hsum ⊢
  exact hsum.congr_right fun z hz ↦ eq_inv_of_mul_eq_one_left (hEq hz)

/-- The value of the residue product over two starts `a, b` with stride five on the unit disc. -/
private theorem prod_pair_tprod_one_sub_pow_mul_pow {a b : ℕ} (hab : a ≠ b) {q : ℂ}
    (hq : q ∈ ball (0 : ℂ) 1) :
    ∏ r ∈ {a, b}, ∏' n : ℕ, (1 - q ^ r * (q ^ ((5 : ℕ+) : ℕ)) ^ n) =
      ∏' j : ℕ, (1 - q ^ (5 * j + a)) * (1 - q ^ (5 * j + b)) := by
  have hq₅ : ‖q ^ 5‖ < 1 := norm_pow_lt_one_of_mem_ball hq (by norm_num)
  rw [prod_pair hab, PNat.val_ofNat, ← (multipliable_one_sub_mul_pow hq₅ _).tprod_mul
    (multipliable_one_sub_mul_pow hq₅ _)]
  exact tprod_congr fun j ↦ by ring

/-- The first formal Rogers–Ramanujan series inverts the residue product over `1, 4`. -/
private theorem rogersRamanujanSeries_mul_formalQPochhammerResidueProduct :
    rogersRamanujanSeries ℂ * formalQPochhammerResidueProduct ℂ {1, 4} 5 = 1 := by
  rw [rogersRamanujanSeries_eq_invOfUnit_formalQPochhammerResidueProduct, mul_comm]
  exact mul_invOfUnit _ _ (by simp)

/-- The second formal Rogers–Ramanujan series inverts the residue product over `2, 3`. -/
private theorem rogersRamanujanSeriesTwo_mul_formalQPochhammerResidueProduct :
    rogersRamanujanSeriesTwo ℂ * formalQPochhammerResidueProduct ℂ {2, 3} 5 = 1 := by
  rw [rogersRamanujanSeriesTwo_eq_invOfUnit_formalQPochhammerResidueProduct, mul_comm]
  exact mul_invOfUnit _ _ (by simp)

/-- **The first Rogers–Ramanujan identity**, locally uniformly on the unit disc:
`∑_{n ≥ 0} q^{n²} / (q; q)_n = 1 / ∏_{j ≥ 0} (1 - q^{5j+1}) (1 - q^{5j+4})`. -/
theorem hasSumLocallyUniformlyOn_rogersRamanujan :
    HasSumLocallyUniformlyOn (fun (n : ℕ) (q : ℂ) ↦ q ^ (n ^ 2) / qPochhammer q q n)
      (fun q ↦ (∏' j : ℕ, (1 - q ^ (5 * j + 1)) * (1 - q ^ (5 * j + 4)))⁻¹) (ball 0 1) := by
  have h := hasSumLocallyUniformlyOn_rrTerm_inv 0 {1, 4} 5
    (taylorSeries_tsum_rrTerm 0 fun k ↦ by simp [coeff_rogersRamanujanSeries])
    rogersRamanujanSeries_mul_formalQPochhammerResidueProduct
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h ⊢
  simpa [rrTerm] using h.congr_right fun q hq ↦ by
    rw [prod_pair_tprod_one_sub_pow_mul_pow (by norm_num) hq]

/-- **The first Rogers–Ramanujan identity**: for `‖q‖ < 1`,
`∑_{n ≥ 0} q^{n²} / (q; q)_n = 1 / ∏_{j ≥ 0} (1 - q^{5j+1}) (1 - q^{5j+4})`. -/
theorem hasSum_rogersRamanujan {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n ^ 2) / qPochhammer q q n)
      (∏' j : ℕ, (1 - q ^ (5 * j + 1)) * (1 - q ^ (5 * j + 4)))⁻¹ :=
  hasSumLocallyUniformlyOn_rogersRamanujan.hasSum (mem_ball_zero_iff.mpr hq)

/-- The first Rogers–Ramanujan series converges absolutely for `‖q‖ < 1`. -/
theorem summable_norm_rogersRamanujan {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ (n ^ 2) / qPochhammer q q n‖ := by
  simpa [rrTerm] using summable_norm_rrTerm 0 hq

/-- **The second Rogers–Ramanujan identity**, locally uniformly on the unit disc:
`∑_{n ≥ 0} q^{n² + n} / (q; q)_n = 1 / ∏_{j ≥ 0} (1 - q^{5j+2}) (1 - q^{5j+3})`. -/
theorem hasSumLocallyUniformlyOn_rogersRamanujanTwo :
    HasSumLocallyUniformlyOn (fun (n : ℕ) (q : ℂ) ↦ q ^ (n ^ 2 + n) / qPochhammer q q n)
      (fun q ↦ (∏' j : ℕ, (1 - q ^ (5 * j + 2)) * (1 - q ^ (5 * j + 3)))⁻¹) (ball 0 1) := by
  have h := hasSumLocallyUniformlyOn_rrTerm_inv 1 {2, 3} 5
    (taylorSeries_tsum_rrTerm 1 fun k ↦ by simp [coeff_rogersRamanujanSeriesTwo])
    rogersRamanujanSeriesTwo_mul_formalQPochhammerResidueProduct
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h ⊢
  simpa [rrTerm] using h.congr_right fun q hq ↦ by
    rw [prod_pair_tprod_one_sub_pow_mul_pow (by norm_num) hq]

/-- **The second Rogers–Ramanujan identity**: for `‖q‖ < 1`,
`∑_{n ≥ 0} q^{n² + n} / (q; q)_n = 1 / ∏_{j ≥ 0} (1 - q^{5j+2}) (1 - q^{5j+3})`. -/
theorem hasSum_rogersRamanujanTwo {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ q ^ (n ^ 2 + n) / qPochhammer q q n)
      (∏' j : ℕ, (1 - q ^ (5 * j + 2)) * (1 - q ^ (5 * j + 3)))⁻¹ :=
  hasSumLocallyUniformlyOn_rogersRamanujanTwo.hasSum (mem_ball_zero_iff.mpr hq)

/-- The second Rogers–Ramanujan series converges absolutely for `‖q‖ < 1`. -/
theorem summable_norm_rogersRamanujanTwo {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖q ^ (n ^ 2 + n) / qPochhammer q q n‖ := by
  simpa [rrTerm] using summable_norm_rrTerm 1 hq

end Disc

end TauCeti
