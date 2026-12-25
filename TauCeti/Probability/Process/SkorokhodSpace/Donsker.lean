/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.BrownianMotion.Basic
import TauCeti.Probability.CentralLimitTheorem.Multivariate
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Martingale.Difference.Independent
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.Probability.Process.Predictable.StrictPast
import TauCeti.Probability.Process.SkorokhodSpace.Aldous
import TauCeti.Probability.Process.SkorokhodSpace.FiniteDimensional
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Probability.Process.SkorokhodSpace.Separable

/-!
# Donsker's theorem in the Skorokhod space

Let `ξ 0, ξ 1, …` be independent identically distributed square-integrable real variables with mean
`m` and variance `σ²`, and let `S j = ξ 0 + ⋯ + ξ (j - 1)`. **Donsker's theorem** says that the
random step paths

`t ↦ (S ⌊n t⌋ - m ⌊n t⌋) / √n`

converge in distribution to `σ B`, where `B` is a Brownian motion, in the space of càdlàg paths on
the half-line with the J1 topology. The value at a single time gives back the central limit theorem;
the convergence of the whole path also gives the limit laws of functionals such as the running
maximum or the largest jump. The variance may be `0`: the steps are then almost surely constant and
the limit is the zero path. The mean must be subtracted: if `m ≠ 0`, then already the laws of
`S n / √n` are not tight.

The proof has two parts, for centred steps.

* *Finite-dimensional laws.* The values at finitely many times are sums over `i` of `ξ i` times the
  deterministic vector `(1_{i < ⌊n t⌋} / √n)_t`. The Gram matrices of these weights converge to
  `(min s t)`, so the weighted central limit theorem applies.
* *Tightness*, by Aldous's criterion. If `τ` is a bounded stopping time for the filtration generated
  by the steps, run at speed `n`, then whether `ξ j` contributes to the increment of the path over
  `[τ, τ + δ]` is known before `ξ j` is drawn. By orthogonality the increment has second moment at
  most `(δ + 1 / n) σ²`, which tends to `0` as `n → ∞` and `δ → 0`.

## Main results

* `ProbabilityTheory.iIndepFun.tendstoInDistribution_stepPath_brownian`: Donsker's theorem.
* `MeasureTheory.MemLp.tendstoInDistribution_stepPath_infinitePi`,
  `MeasureTheory.MemLp.tendstoInDistribution_stepPath_infinitePi_of_integral_eq_zero`: Donsker's
  theorem on canonical spaces, for the coordinates of the infinite product of a law on `ℝ` and the
  coordinate process of a law on `C(ℝ≥0, ℝ)`, in general and for centred laws.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, Theorem 14.1,
  p. 146, on `[0, 1]`, for centred steps and `σ > 0`; Theorem 16.10 for Aldous's criterion.
* D. Aldous, *Stopping times and tightness*, Annals of Probability 6 (1978), 335–340.
-/

public section

open Filter MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} {ξ : ℕ → Ω → ℝ} {B : ℝ≥0 → Ω' → ℝ}

/-! ### Finite-dimensional laws -/

/-- The deterministic weights `(1_{i < ⌊n t⌋} / √n)_{t ∈ J}`, `i < K n`, have Gram matrices
converging to the covariance matrix `(min s t)` of Brownian motion, if `K n` is large enough for all
the indices `i < ⌊n t⌋` to occur. -/
private theorem tendsto_sum_vecMulVec_floor (J : Finset ℝ≥0) {K : ℕ → ℕ}
    (hK : ∀ (n : ℕ) (t : J), ⌊(n : ℝ≥0) * t⌋₊ ≤ K n) :
    Tendsto (fun n : ℕ ↦ ∑ i : Fin (K n), Matrix.vecMulVec
      (fun t : J ↦ if (i : ℕ) < ⌊(n : ℝ≥0) * t⌋₊ then (√n)⁻¹ else 0)
      (fun t : J ↦ if (i : ℕ) < ⌊(n : ℝ≥0) * t⌋₊ then (√n)⁻¹ else 0))
      atTop (𝓝 (BrownianReal.covMatrix J)) := by
  refine tendsto_pi_nhds.2 fun s ↦ tendsto_pi_nhds.2 fun t ↦ ?_
  let r : ℝ≥0 := min s t
  have hlim : Tendsto (fun n : ℕ ↦ (⌊(n : ℝ≥0) * r⌋₊ : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 r) := by
    refine ((tendsto_nat_floor_mul_div_atTop r.coe_nonneg).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    have hfloor : ⌊(((n : ℝ≥0) * r : ℝ≥0) : ℝ)⌋₊ = ⌊(n : ℝ≥0) * r⌋₊ := Nonneg.nat_floor_coe _
    rw [← hfloor, NNReal.coe_mul, NNReal.coe_natCast, Function.comp_apply, div_eq_mul_inv,
      mul_comm (r : ℝ)]
  refine (hlim.congr fun n ↦ ?_).trans_eq (by simp [r])
  have hmin : ⌊(n : ℝ≥0) * r⌋₊ = min ⌊(n : ℝ≥0) * s⌋₊ ⌊(n : ℝ≥0) * t⌋₊ :=
    (Nat.floor_mono.comp mul_right_mono).map_min
  have hle : ⌊(n : ℝ≥0) * r⌋₊ ≤ K n := hmin.trans_le ((min_le_left _ _).trans (hK n s))
  have hsum : ∑ i : Fin (K n), (if (i : ℕ) < ⌊(n : ℝ≥0) * r⌋₊ then (n : ℝ)⁻¹ else 0) =
      ⌊(n : ℝ≥0) * r⌋₊ * (n : ℝ)⁻¹ := by
    simpa using Finset.sum_fin_ite_sub_eq_sum_range (L := 0) ((zero_add _).trans_le hle)
      fun _ ↦ (n : ℝ)⁻¹
  rw [Matrix.sum_apply, ← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, hmin, lt_min_iff]
  split_ifs <;> simp_all [← mul_inv]

/-- The finite-dimensional laws of the rescaled step paths of centred steps converge to those of
`σ B`. -/
private theorem tendstoInDistribution_sum_range_floor [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (hξ : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hL2 : MemLp (ξ 0) 2 P) (h0 : P[ξ 0] = 0) (hB : IsPreBrownianReal B P') (J : Finset ℝ≥0) :
    TendstoInDistribution
      (fun (n : ℕ) ω (t : J) ↦ (√n)⁻¹ * ∑ i ∈ Finset.range ⌊(n : ℝ≥0) * t⌋₊, ξ i ω) atTop
      (fun ω (t : J) ↦ √(Var[ξ 0; P]) * B t ω) (fun _ ↦ P) P' := by
  let K (n : ℕ) : ℕ := ⌊(n : ℝ≥0) * J.sup id⌋₊
  have hK (n : ℕ) (t : J) : ⌊(n : ℝ≥0) * t⌋₊ ≤ K n :=
    Nat.floor_mono (mul_right_mono (Finset.le_sup (f := id) t.property))
  let w (n : ℕ) (i : Fin (K n)) : EuclideanSpace ℝ J :=
    WithLp.toLp 2 fun t ↦ if (i : ℕ) < ⌊(n : ℝ≥0) * t⌋₊ then (√n)⁻¹ else 0
  have hlaw (n : ℕ) (i : Fin (K n)) : HasLaw (ξ i) (P.map (ξ 0)) P :=
    ⟨(hident i).aemeasurable_fst, (hident i).map_eq⟩
  have hvar : Var[id; P.map (ξ 0)] = Var[ξ 0; P] := (hasLaw_map hL2.aemeasurable).variance_eq.symm
  have key := tendstoInDistribution_sum_smul_of_tendsto_vecMulVec (μ := fun _ ↦ P) (w := w)
    (ξ := fun n (i : Fin (K n)) ↦ ξ i) (ν := P.map (ξ 0)) (Q := BrownianReal.covMatrix J)
    (Z := fun ω ↦ WithLp.toLp 2 fun t : J ↦ √(Var[ξ 0; P]) * B t ω) (μ' := P')
    (fun n ↦ hξ.precomp Fin.val_injective) hlaw
    ((memLp_map_measure_iff (by fun_prop) hL2.aemeasurable).2 hL2)
    (by rwa [integral_map hL2.aemeasurable (by fun_prop)])
    (tendsto_sum_vecMulVec_floor J hK) ?_
    (by simpa [hvar, Real.sq_sqrt (variance_nonneg (ξ 0) P)] using
      hB.hasLaw_toLp_const_mul (√(Var[ξ 0; P])) J)
  · refine (key.continuous_comp (PiLp.continuous_ofLp 2 _)).congr (fun n ↦ .of_forall fun ω ↦ ?_)
      .rfl
    ext t
    have hsum : ∑ i : Fin (K n), (if (i : ℕ) < ⌊(n : ℝ≥0) * t⌋₊ then ξ i ω * (√n)⁻¹ else 0) =
        ∑ i ∈ Finset.range ⌊(n : ℝ≥0) * t⌋₊, ξ i ω * (√n)⁻¹ := by
      simpa using Finset.sum_fin_ite_sub_eq_sum_range (L := 0) ((zero_add _).trans_le (hK n t))
        fun i ↦ ξ i ω * (√n)⁻¹
    simp only [Function.comp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, w, smul_eq_mul, mul_ite, mul_zero, hsum]
    rw [← Finset.sum_mul, mul_comm]
  · intro δ hδ
    have hlim : Tendsto (fun n : ℕ ↦ √(Fintype.card J * (n : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Fintype.card J : ℝ) |>.sqrt
    filter_upwards [hlim.eventually_le_const hδ] with n hn i
    refine (EuclideanSpace.norm_eq _).trans_le ((Real.sqrt_le_sqrt ?_).trans hn)
    rw [← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun t _ ↦ ?_
    simp only [w]
    split_ifs <;> simp

/-! ### Increments after stopping times -/

/-- The number of steps taken up to time `t` at speed `c` is nondecreasing in `t`. -/
private theorem monotone_floor_mul (c : ℝ≥0) : Monotone fun t : ℝ≥0 ↦ ⌊c * t⌋₊ :=
  Nat.floor_mono.comp mul_right_mono

/-- Let `τ` be a stopping time for a discrete filtration run at speed `c`. Whether the `j`-th step
is taken during the time interval `(τ, τ + δ]` is known at the discrete time `j`. -/
private theorem measurableSet_mem_Ico_floor {𝒢 : Filtration ℕ mΩ} {c δ : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime (𝒢.comp (monotone_floor_mul c)) fun ω ↦ (τ ω : WithTop ℝ≥0)) (j : ℕ) :
    MeasurableSet[𝒢 j] {ω | j ∈ Finset.Ico ⌊c * τ ω⌋₊ ⌊c * (τ ω + δ)⌋₊} := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp
  -- The discrete filtration stays below `𝒢 j` strictly before the time `(j + 1) / c`.
  have hlt {a : ℝ≥0} (ha : c * a ≤ j + 1) : MeasurableSet[𝒢 j] {ω | τ ω < a} := by
    have hle : (𝒢.comp (monotone_floor_mul c)).leftMeasurableSpace (fun _ ↦ (a : WithTop ℝ≥0)) ≤
        𝒢 j := by
      simp only [Filtration.leftMeasurableSpace_le_iff, Filtration.comp_apply,
        Filtration.measurableSet_comp_iff, WithTop.coe_lt_coe]
      refine ⟨𝒢.mono (by simp), fun t A hA ↦ ?_⟩
      rcases lt_or_ge t a with ht | ht
      · have hfloor : ⌊c * t⌋₊ ≤ j := Nat.lt_succ_iff.1 <| (Nat.floor_lt' j.succ_ne_zero).2 <| by
          simpa using ((mul_lt_mul_iff_right₀ hc).2 ht).trans_le ha
        simpa [ht] using 𝒢.mono hfloor _ hA
      · simp [ht.not_gt]
    simpa only [WithTop.coe_lt_coe] using
      hle _ (hτ.measurableSet_leftMeasurableSpace_lt fun _ ↦ (a : WithTop ℝ≥0))
  have hset : {ω | j ∈ Finset.Ico ⌊c * τ ω⌋₊ ⌊c * (τ ω + δ)⌋₊} =
      {ω | τ ω < (j + 1) / c} \ {ω | τ ω < (j + 1) / c - δ} := by
    ext ω
    have h1 : ⌊c * τ ω⌋₊ ≤ j ↔ τ ω < (j + 1) / c := by
      rw [← Nat.lt_succ_iff, Nat.floor_lt' j.succ_ne_zero, lt_div_iff₀' hc, Nat.cast_succ]
    have h2 : j < ⌊c * (τ ω + δ)⌋₊ ↔ ¬ τ ω < (j + 1) / c - δ := by
      rw [← Nat.succ_le_iff, Nat.le_floor_iff' j.succ_ne_zero, not_lt, tsub_le_iff_right,
        div_le_iff₀' hc, Nat.cast_succ]
    simp only [mem_ofPred_eq, Finset.mem_Ico, Set.mem_sdiff, h1, h2]
  rw [hset]
  have hle : c * ((j + 1) / c) ≤ j + 1 := (mul_div_cancel₀ _ hc.ne').le
  exact (hlt hle).diff (hlt ((mul_right_mono tsub_le_self).trans hle))

/-- Let `τ ≤ N` be a stopping time for the filtration generated by centred steps of variance `v`,
run at speed `c`. The sum of the steps taken during `(τ, τ + δ]` has second moment at most
`(c δ + 1) v`: there are at most `c δ + 1` of them. -/
private theorem memLp_and_integral_sq_sum_Ico_floor_le
    (hξ : iIndepFun ξ P) (hm : ∀ i, Measurable (ξ i)) (hL : ∀ i, MemLp (ξ i) 2 P)
    (hzero : ∀ i, P[ξ i] = 0) {v : ℝ} (hv : ∀ i, ∫ ω, ξ i ω ^ 2 ∂P = v)
    {c δ N : ℝ≥0} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime ((drawFiltration ξ hm).comp (monotone_floor_mul c))
      fun ω ↦ (τ ω : WithTop ℝ≥0)) (hN : ∀ ω, τ ω ≤ N) :
    MemLp (fun ω ↦ ∑ j ∈ Finset.Ico ⌊c * τ ω⌋₊ ⌊c * (τ ω + δ)⌋₊, ξ j ω) 2 P ∧
      ∫ ω, (∑ j ∈ Finset.Ico ⌊c * τ ω⌋₊ ⌊c * (τ ω + δ)⌋₊, ξ j ω) ^ 2 ∂P ≤ (c * δ + 1) * v := by
  have := hξ.isProbabilityMeasure
  let K : ℕ := ⌊c * (N + δ)⌋₊
  -- `a j` is the indicator of the event that the `j`-th step is taken.
  let a (j : ℕ) : Ω → ℝ := {ω | j ∈ Finset.Ico ⌊c * τ ω⌋₊ ⌊c * (τ ω + δ)⌋₊}.indicator 1
  have ha (j : ℕ) : StronglyMeasurable[drawFiltration ξ hm j] (a j) :=
    stronglyMeasurable_one.indicator (measurableSet_mem_Ico_floor hτ j)
  have haL (j : ℕ) : MemLp (a j) 2 P := (memLp_const 1).indicator
    ((drawFiltration ξ hm).le j _ (measurableSet_mem_Ico_floor hτ j)).nullMeasurableSet
  have hsum (f : ℕ → ℝ) (ω : Ω) : ∑ j ∈ Finset.Ico ⌊c * τ ω⌋₊ ⌊c * (τ ω + δ)⌋₊, f j =
      ∑ j ∈ Finset.range K, a j ω * f j := by
    have hsub : Finset.Ico ⌊c * τ ω⌋₊ ⌊c * (τ ω + δ)⌋₊ ⊆ Finset.range K := fun j hj ↦
      Finset.mem_range.2 ((Finset.mem_Ico.1 hj).2.trans_le
        (monotone_floor_mul c (add_le_add_left (hN ω) δ)))
    classical
    simp only [a, indicator_apply, Pi.one_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      mem_ofPred_eq, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub]
  have hcard (ω : Ω) : ∑ j ∈ Finset.range K, a j ω ^ 2 ≤ c * δ + 1 := by
    have hsq (j : ℕ) : a j ω ^ 2 = a j ω * 1 := by
      simp [a, indicator]
    have h1 := Nat.lt_floor_add_one (c * τ ω)
    have h2 := Nat.floor_le (zero_le (a := c * (τ ω + δ)))
    simp only [hsq]
    rw [← hsum fun _ ↦ 1, Finset.sum_const, Nat.card_Ico, nsmul_one,
      Nat.cast_sub (monotone_floor_mul c le_self_add)]
    rify at h1 h2
    linarith
  simp only [hsum fun j ↦ ξ j _]
  have hindep (j : ℕ) := hξ.indep_comap_drawFiltration hm (le_refl j)
  have hindepFun (j : ℕ) : IndepFun (a j) (ξ j) P := (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_left (hindep j).symm (ha j).measurable.comap_le)
  refine ⟨memLp_finsetSum _ fun j _ ↦ (hindepFun j).memLp_two_mul (haL j) (hL j), ?_⟩
  rw [integral_sq_sum_range_mul_of_indep ha haL
    (fun j ↦ (measurable_drawFiltration hm j.lt_succ_self).stronglyMeasurable) hL hzero hindep]
  simp only [hv, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hv 0 ▸ integral_nonneg fun _ ↦ sq_nonneg _)
  rw [← integral_finsetSum _ fun j _ ↦ (haL j).integrable_sq]
  exact (integral_mono (integrable_finsetSum _ fun j _ ↦ (haL j).integrable_sq)
    (integrable_const _) hcard).trans_eq (by simp)

/-- **Increments of the rescaled walk after stopping times.** For bounded stopping times `τ n` of
the filtration generated by the steps, run at speed `n`, and constants `δ n → 0`, the increments
over `[τ n, τ n + δ n]` of the rescaled step paths tend to `0` in probability. -/
private theorem tendstoInProbability_dist_stepPath
    (hξ : iIndepFun ξ P) (hm : ∀ i, Measurable (ξ i)) (hL : ∀ i, MemLp (ξ i) 2 P)
    (hzero : ∀ i, P[ξ i] = 0) {v : ℝ} (hv : ∀ i, ∫ ω, ξ i ω ^ 2 ∂P = v)
    {N : ℝ≥0} {τ : ℕ → Ω → ℝ≥0}
    (hτ : ∀ n : ℕ, IsStoppingTime ((drawFiltration ξ hm).comp (monotone_floor_mul n))
      fun ω ↦ (τ n ω : WithTop ℝ≥0))
    (hN : ∀ n ω, τ n ω ≤ N) {δ : ℕ → ℝ≥0} (hδ : Tendsto δ atTop (𝓝 0)) :
    let X (n : ℕ) (ω : Ω) := Cadlag.stepPath n fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ξ i ω
    TendstoInProbability (fun _ ↦ P)
      (fun n ω ↦ dist (X n ω (τ n ω + δ n)) (X n ω (τ n ω))) atTop 0 := by
  intro X
  let I (n : ℕ) (ω : Ω) : ℝ :=
    ∑ j ∈ Finset.Ico ⌊(n : ℝ≥0) * τ n ω⌋₊ ⌊(n : ℝ≥0) * (τ n ω + δ n)⌋₊, ξ j ω
  have hI (n : ℕ) := memLp_and_integral_sq_sum_Ico_floor_le (δ := δ n) hξ hm hL hzero hv
    (hτ n) (hN n)
  have hstep (n : ℕ) (ω : Ω) : X n ω (τ n ω + δ n) - X n ω (τ n ω) = (√n)⁻¹ * I n ω := by
    simp only [X, I, Cadlag.stepPath_apply, mul_sub,
      Finset.sum_Ico_eq_sub _ (monotone_floor_mul n (le_self_add (a := τ n ω) (b := δ n)))]
  have hsq (n : ℕ) (ω : Ω) : ‖dist (X n ω (τ n ω + δ n)) (X n ω (τ n ω)) - 0‖ ^ 2 =
      (n : ℝ)⁻¹ * I n ω ^ 2 := by
    rw [sub_zero, Real.norm_of_nonneg dist_nonneg, Real.dist_eq, hstep, sq_abs, mul_pow, inv_pow,
      Real.sq_sqrt n.cast_nonneg]
  refine tendstoInProbability_iff_tendstoInMeasure.2
    (tendstoInMeasure_of_tendsto_integral_norm_sq ?_ ?_)
  · simp only [hsq]
    exact .of_forall fun n ↦ (hI n).1.integrable_sq.const_mul _
  · simp only [hsq, integral_const_mul]
    have hlim : Tendsto (fun n : ℕ ↦ ((δ n : ℝ) + (n : ℝ)⁻¹) * v) atTop (𝓝 0) := by
      simpa using ((NNReal.tendsto_coe.2 hδ).add
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const v
    refine squeeze_zero' (.of_forall fun n ↦ by positivity) ?_ hlim
    filter_upwards [eventually_ne_atTop 0] with n hn
    refine (mul_le_mul_of_nonneg_left (hI n).2 (by positivity)).trans_eq ?_
    rw [NNReal.coe_natCast]
    field_simp

/-! ### Donsker's theorem -/

/-- Donsker's theorem for measurable centred steps. -/
private theorem tendstoInDistribution_stepPath_of_measurable [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {Z : Ω' → Cadlag ℝ} (hξ : iIndepFun ξ P)
    (hm : ∀ i, Measurable (ξ i)) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hL2 : MemLp (ξ 0) 2 P) (h0 : P[ξ 0] = 0) (hB : IsPreBrownianReal B P')
    (hZ : ∀ t, ∀ᵐ ω ∂P', Z ω t = √(Var[ξ 0; P]) * B t ω) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ Cadlag.stepPath n fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ξ i ω) atTop
      Z (fun _ ↦ P) P' := by
  let X (n : ℕ) (ω : Ω) : Cadlag ℝ :=
    Cadlag.stepPath n fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ξ i ω
  have hfdd (J : Finset ℝ≥0) : TendstoInDistribution (fun n ω (t : J) ↦ X n ω t) atTop
      (fun ω (t : J) ↦ Z ω t) (fun _ ↦ P) P' := by
    refine (tendstoInDistribution_sum_range_floor hξ hident hL2 h0 hB J).congr
      (fun n ↦ .of_forall fun ω ↦ by simp [X]) ?_
    filter_upwards [ae_all_iff.2 fun t : J ↦ hZ t] with ω hω using funext fun t ↦ (hω t).symm
  let F (n : ℕ) : Filtration ℝ≥0 mΩ := (drawFiltration ξ hm).comp (monotone_floor_mul n)
  have hX (n : ℕ) : Adapted (F n) fun t ω ↦ X n ω t := fun t ↦ by
    simp only [X, Cadlag.stepPath_apply, F, Filtration.measurable_comp_iff]
    exact (Finset.measurable_sum _ fun i hi ↦
      measurable_drawFiltration hm (Finset.mem_range.1 hi)).const_mul _
  have hXm (n : ℕ) : Measurable (X n) :=
    Cadlag.measurable_iff_eval.2 fun t ↦ (hX n).measurable (i := t)
  have hZm : NullMeasurable Z P' :=
    (Cadlag.measurable_iff_eval (Ω := NullMeasurableSpace Ω' P')).2 fun t ↦
      ((hB.aemeasurable t).const_mul _).congr (ae_eq_symm (hZ t)) |>.nullMeasurable.measurable'
  refine Cadlag.tendstoInDistribution_of_isTight (fun n ↦ (hXm n).aemeasurable) hZm.aemeasurable
    ?_ dense_univ fun J _ ↦ hfdd J
  refine Cadlag.isTightMeasureSet_of_aldous hX dense_univ (fun t _ ↦ ?_) fun N τ δ hτ hN hδ ↦ ?_
  · have h := (hfdd {t}).continuous_comp (continuous_apply ⟨t, Finset.mem_singleton_self t⟩)
    simpa only [Measure.coe_toProbabilityMeasure, Function.comp_def] using
      isTightMeasureSet_range_of_tendsto h.tendsto
  · refine tendstoInProbability_dist_stepPath hξ hm (fun i ↦ (hident i).memLp_iff.2 hL2)
      (fun i ↦ (hident i).integral_eq.trans h0) (v := Var[ξ 0; P]) (fun i ↦ ?_) hτ hN hδ
    rw [variance_of_integral_eq_zero hL2.aemeasurable h0]
    exact ((hident i).comp (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)).integral_eq

/-- **Donsker's theorem** in the space of càdlàg paths on the half-line, for the J1 topology. Let
`ξ` be independent identically distributed square-integrable real variables. Then the step paths
`t ↦ (∑ i < ⌊n t⌋, ξ i - ⌊n t⌋ 𝔼[ξ 0]) / √n` converge in distribution to `σ B`, where `σ²` is the
variance of `ξ 0` and `B` is a pre-Brownian motion on any probability space.

The limit is given as a random càdlàg path `Z` with `Z t = σ B t` almost surely for each time `t`;
no regularity of the paths of `B` and no measurability of `Z` is needed. If `σ = 0`, then `Z` is
almost surely the zero path. -/
theorem tendstoInDistribution_stepPath_brownian [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Z : Ω' → Cadlag ℝ} (hξ : iIndepFun ξ P) (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hL2 : MemLp (ξ 0) 2 P) (hB : IsPreBrownianReal B P')
    (hZ : ∀ t, ∀ᵐ ω ∂P', Z ω t = √(Var[ξ 0; P]) * B t ω) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ Cadlag.stepPath n fun j ↦
      (√n)⁻¹ * (∑ i ∈ Finset.range j, ξ i ω - j * P[ξ 0])) atTop Z (fun _ ↦ P) P' := by
  -- Replace the steps by measurable versions and subtract their mean.
  have hae (i : ℕ) : AEMeasurable (ξ i) P := (hident i).aemeasurable_fst
  let u (x : ℝ) : ℝ := x - P[ξ 0]
  have hu : Measurable u := by fun_prop
  let η (i : ℕ) (ω : Ω) : ℝ := u ((hae i).mk (ξ i) ω)
  have hη (i : ℕ) : u ∘ ξ i =ᵐ[P] η i := (hae i).ae_eq_mk.fun_comp u
  have hη0 : P[η 0] = 0 := by
    rw [← integral_congr_ae (hη 0)]
    simp [u, integral_sub (hL2.integrable one_le_two) (integrable_const _)]
  have hvar : Var[η 0; P] = Var[ξ 0; P] := by
    rw [← variance_congr (hη 0)]
    exact variance_sub_const hL2.aestronglyMeasurable _
  refine (tendstoInDistribution_stepPath_of_measurable (ξ := η)
    ((hξ.comp (fun _ ↦ u) fun _ ↦ hu).congr hη)
    (fun i ↦ hu.comp (hae i).measurable_mk)
    (fun i ↦ (((IdentDistrib.of_ae_eq (hu.comp_aemeasurable (hae i)) (hη i)).symm).trans
      ((hident i).comp hu)).trans (.of_ae_eq (hu.comp_aemeasurable (hae 0)) (hη 0)))
    ((memLp_congr_ae (hη 0)).1 (hL2.sub (memLp_const _))) hη0 hB
    (by simpa only [hvar] using hZ)).congr (fun n ↦ ?_) .rfl
  filter_upwards [ae_all_iff.2 hη] with ω hω
  congr! 3 with j
  simp [← hω, u, Finset.sum_sub_distrib]

end ProbabilityTheory.iIndepFun

/-! ### Canonical spaces -/

namespace MeasureTheory.MemLp

open ProbabilityTheory

/-- **Donsker's theorem on canonical spaces.** Let `ρ` be a square-integrable law on `ℝ` with
variance `σ²`, and let the paths `ω ∈ C(ℝ≥0, ℝ)` be Brownian under `W`. Then the centred and
rescaled step paths of the walk whose steps are the coordinates of the infinite product of `ρ`
converge in distribution to `σ ω`. -/
theorem tendstoInDistribution_stepPath_infinitePi {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {W : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure W] (h2 : MemLp id 2 ρ)
    (hW : IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) W) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℝ) ↦ Cadlag.stepPath n fun j ↦
        (√n)⁻¹ * (∑ i ∈ Finset.range j, ω i - j * ∫ x, x ∂ρ)) atTop
      (fun ω : C(ℝ≥0, ℝ) ↦ Cadlag.ofContinuous (√(Var[id; ρ]) • ω))
      (fun _ ↦ Measure.infinitePi fun _ ↦ ρ) W := by
  have hmp (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) i
  have hident (i : ℕ) : IdentDistrib (fun ω : ℕ → ℝ ↦ ω i) id
      (Measure.infinitePi fun _ ↦ ρ) ρ :=
    ⟨(hmp i).aemeasurable, aemeasurable_id, by rw [(hmp i).map_eq, Measure.map_id]⟩
  have h := iIndepFun.tendstoInDistribution_stepPath_brownian
    (P := Measure.infinitePi fun _ : ℕ ↦ ρ) (ξ := fun i ω ↦ ω i)
    (Z := fun ω : C(ℝ≥0, ℝ) ↦ Cadlag.ofContinuous (√(Var[id; ρ]) • ω))
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)
    (fun i ↦ (hident i).trans (hident 0).symm) ((hident 0).memLp_iff.2 h2) hW.toIsPreBrownianReal
    (fun t ↦ .of_forall fun ω ↦ by simp [(hident 0).variance_eq])
  simpa only [(hident 0).integral_eq, id_eq] using h

/-- **Donsker's theorem on canonical spaces, for centred steps.** If the square-integrable law `ρ`
has mean `0` and variance `σ²`, and the paths `ω ∈ C(ℝ≥0, ℝ)` are Brownian under `W`, then the
rescaled step paths of the walk with independent steps of law `ρ` converge in distribution to
`σ ω`. -/
theorem tendstoInDistribution_stepPath_infinitePi_of_integral_eq_zero {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] {W : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure W] (h2 : MemLp id 2 ρ)
    (h0 : ∫ x, x ∂ρ = 0) (hW : IsBrownianReal (fun t (ω : C(ℝ≥0, ℝ)) ↦ ω t) W) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦ Cadlag.stepPath n fun j ↦ (√n)⁻¹ * ∑ i ∈ Finset.range j, ω i) atTop
      (fun ω : C(ℝ≥0, ℝ) ↦ Cadlag.ofContinuous (√(Var[id; ρ]) • ω))
      (fun _ ↦ Measure.infinitePi fun _ ↦ ρ) W := by
  simpa only [h0, mul_zero, sub_zero] using h2.tendstoInDistribution_stepPath_infinitePi hW

end MeasureTheory.MemLp
