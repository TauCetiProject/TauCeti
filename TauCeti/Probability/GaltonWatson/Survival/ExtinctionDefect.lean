/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Defect
public import TauCeti.Probability.GaltonWatson.OffspringSum.Stable
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Laplace
public import TauCeti.Topology.Order.Monotone.JointContinuity
public import TauCeti.Analysis.Asymptotics.RegularVariation.Norming
public import TauCeti.Analysis.SpecialFunctions.Log.Limits
/-!
# The generating-function defect and its Laplace limit

For the spectrally positive `α`-stable limit (`1 < α < 2`) along a positive norming `B`, this
module proves `n D (y / B n) → y ^ α` for `D u = f (1 - u) - (1 - u)`, forcing criticality.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- Under `n D (y / B n) → y ^ α`, `nidx k * D (u k) → c ^ α` when `B (nidx k) * u k → c`. -/
private theorem tendsto_natCast_mul_pgfDefect_of_scale {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {α : ℝ} {B : ℕ → ℝ} (hmean : ν.offspringMean ≤ 1)
    (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α)))
    (hBtop : Tendsto B atTop atTop) {u : ℕ → ℝ} {nidx : ℕ → ℕ}
    (hn : Tendsto nidx atTop atTop) {c : ℝ} (hc : 0 < c)
    (hy : Tendsto (fun k => B (nidx k) * u k) atTop (𝓝 c)) :
    Tendsto (fun k => (nidx k : ℝ) * ν.pgfDefect (u k)) atTop (𝓝 (c ^ α)) := by
  let f : ℝ → ℕ → ℝ := fun y n => (n : ℝ) * ν.pgfDefect (y / B n)
  let g : ℝ → ℝ := fun y => y ^ α
  have hmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (fun y : ℝ => f y n) (Set.Ioo (c / 2) (2 * c)) := by
    filter_upwards [hBtop.eventually_gt_atTop (2 * c)] with n hnB
    intro y hy z hz hyz
    have hBn : 0 < B n := by linarith
    have hy_mem : y / B n ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hy.1]) hBn.le, ?_⟩
      rw [div_le_one hBn]
      linarith [hy.2]
    have hz_mem : z / B n ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [hz.1]) hBn.le, ?_⟩
      rw [div_le_one hBn]
      linarith [hz.2]
    have h := ν.monotoneOn_pgfDefect hmean hy_mem hz_mem
      (div_le_div_of_nonneg_right hyz hBn.le)
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  have hg : ContinuousAt g c := by
    dsimp only [g]
    exact Real.continuousAt_rpow_const c α (Or.inl hc.ne')
  have hI : Set.Ioo (c / 2) (2 * c) ∈ 𝓝 c := Ioo_mem_nhds (by linarith) (by linarith)
  have hpoint : ∀ᶠ s : ℝ in 𝓝 c, Tendsto (f s) atTop (𝓝 (g s)) := by
    filter_upwards [eventually_gt_nhds hc] with s hs
    exact hDlim s hs
  have hcomp := TauCeti.tendsto_comp_nhds_of_monotoneOn
    (I := Set.Ioo (c / 2) (2 * c)) (F := f) (g := g)
    (x := fun k => B (nidx k) * u k) (nidx := nidx) hI hmono hg hpoint hy hn
  refine hcomp.congr' ?_
  filter_upwards [(hBtop.comp hn).eventually_gt_atTop 0] with k hBk
  have hBk' : 0 < B (nidx k) := by simpa only [Function.comp_apply] using hBk
  simp only [f]
  have harg : B (nidx k) * u k / B (nidx k) = u k := by field_simp [hBk'.ne']
  rw [harg]
/-- From `n D (y / B n) → y ^ α`, `D (c u) / D u → c ^ α` at `0⁺` for every `c > 0`. -/
theorem tendsto_pgfDefect_mul_div_nhdsGT_zero {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    {B : ℕ → ℝ} (hmean : ν.offspringMean ≤ 1)
    (hBtop : Tendsto B atTop atTop)
    (hBratio : Tendsto (fun n : ℕ => B (n + 1) / B n) atTop (𝓝 1))
    (hDlim : ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop
      (𝓝 (y ^ α)))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ => ν.pgfDefect (c * u) / ν.pgfDefect u) (𝓝[>] (0 : ℝ)) (𝓝 (c ^ α)) := by
  refine tendsto_iff_seq_tendsto.2 fun t ht => ?_
  obtain ⟨nidx, hnidx_tendsto, hy_norm⟩ :=
    TauCeti.exists_tendsto_atTop_tendsto_mul_nhds_one hBtop hBratio ht
  have hDu_norm : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (t j)) atTop
      (𝓝 (1 ^ α)) :=
    tendsto_natCast_mul_pgfDefect_of_scale hmean hDlim hBtop hnidx_tendsto one_pos hy_norm
  have hDu : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (t j)) atTop (𝓝 1) := by
    simpa using hDu_norm
  have hratio : Tendsto (fun j : ℕ => (c * t j) / t j) atTop (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
    field_simp [hj.ne']
  have hy_v : Tendsto (fun j : ℕ => B (nidx j) * (c * t j)) atTop (𝓝 c) := by
    have h := hy_norm.mul hratio
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [ht.eventually self_mem_nhdsWithin] with j hj
    have hj_ne := hj.ne'
    field_simp [hj_ne]
  have hDv : Tendsto (fun j : ℕ => (nidx j : ℝ) * ν.pgfDefect (c * t j)) atTop
      (𝓝 (c ^ α)) :=
    tendsto_natCast_mul_pgfDefect_of_scale hmean hDlim hBtop hnidx_tendsto hc hy_v
  have hratio_aux : Tendsto (fun j : ℕ => ((nidx j : ℝ) * ν.pgfDefect (c * t j)) /
      ((nidx j : ℝ) * ν.pgfDefect (t j))) atTop (𝓝 (c ^ α)) := by
    have h := hDv.div hDu one_ne_zero
    rw [div_one] at h
    exact h.congr fun j => by simp only [Pi.div_apply]
  refine hratio_aux.congr' ?_
  filter_upwards [hnidx_tendsto.eventually_gt_atTop 0] with j hnj
  have hnz : (nidx j : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hnj)
  exact mul_div_mul_left _ _ hnz
/-- Express the defect at `u` through the centered exponential remainder at scale `B`. -/
private theorem pgfDefect_eq_mul_integral_infinitePi {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) {B u : ℝ} (hB : 0 < B) (hu0 : 0 < u) (hu1 : u < 1) :
    ν.pgfDefect u = (1 - u) * ∫ ω : ℕ → ℕ,
      expNegRemainder (-B * Real.log (1 - u)) (((ω 0 : ℝ) - 1) / B)
        ∂(Measure.infinitePi fun _ : ℕ => ν) := by
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  have hIIDeval : HasLaw (fun ω : ℕ → ℕ => ω 0) ν P :=
    (Measure.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ) ν).hasLaw 0
  have hD := ν.pgfDefect_eq_mul_integral hcrit hu0 hu1
  have hp : (∫ ω : ℕ → ℕ, expNegRemainder (-Real.log (1 - u)) (X 0 ω) ∂P) =
      ∫ k : ℕ, expNegRemainder (-Real.log (1 - u)) ((k : ℝ) - 1) ∂ν := by
    have h := hIIDeval.integral_comp
      (f := fun k : ℕ => expNegRemainder (-Real.log (1 - u)) ((k : ℝ) - 1))
      (Measurable.of_discrete.aestronglyMeasurable)
    simpa [Function.comp_def, P, X] using h
  have hscale : (∫ ω : ℕ → ℕ, expNegRemainder (-B * Real.log (1 - u)) (X 0 ω / B) ∂P) =
      ∫ k : ℕ, expNegRemainder (-Real.log (1 - u)) ((k : ℝ) - 1) ∂ν := by
    rw [← hp]
    apply integral_congr_ae
    filter_upwards with ω
    simp only [expNegRemainder_def]
    have h1 : -(-B * Real.log (1 - u)) * (X 0 ω / B) =
        -(-Real.log (1 - u)) * X 0 ω := by field_simp [hB.ne']
    have h2 : (-B * Real.log (1 - u)) * (X 0 ω / B) =
        (-Real.log (1 - u)) * X 0 ω := by field_simp [hB.ne']
    rw [h1, h2]
  rw [hD, hscale]
/-- **Fixed-scale defect limit:** `n D (y / B n) → y ^ α` for `1 < α < 2`, forcing criticality. -/
theorem tendsto_natCast_mul_pgfDefect_div {ν : Measure ℕ} [IsProbabilityMeasure ν] {α : ℝ}
    {B : ℕ → ℝ} (hα : α ∈ Ioo 1 2)
    (hB : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hconv : ∀ F : ℝ →ᵇ ℝ, Tendsto (fun n : ℕ ↦
      ∫ x, F ((∑ i ∈ Finset.range n, ((x i : ℝ) - 1)) / B n) ∂(Measure.infinitePi
        fun _ : ℕ ↦ ν)) atTop (𝓝 (∫ y, F y
          ∂(stableMeasure α 1 (stableScale α) (stableLocation α))))) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n : ℕ => (n : ℝ) * ν.pgfDefect (y / B n)) atTop (𝓝 (y ^ α)) := by
  -- Stage 1: stable-limit consequences and integrability of the centered offspring law.
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => ν
  let X : ℕ → (ℕ → ℕ) → ℝ := fun i ω => (ω i : ℝ) - 1
  let Q := stableMeasure α 1 (stableScale α) (stableLocation α)
  have hQstable : IsStableLawWithIndex α Q := by
    simpa only [Q] using isStableLawWithIndex_stableMeasure_stableScale ⟨hα.1, hα.2.le⟩
  let : IsProbabilityMeasure Q := hQstable.isProbabilityMeasure
  have hwalk := iIndepFun_centered_infinitePi_and_tendstoInDistribution (ν := ν) (Q := Q) (B := B)
    (by simpa only [Q] using hconv)
  have hconvQ : TendstoInDistribution (fun n (ω : ℕ → ℕ) =>
      (∑ i ∈ Finset.range n, ((ω i : ℝ) - 1)) / B n) atTop id
      (fun _ : ℕ => Measure.infinitePi fun _ : ℕ => ν) Q := hwalk.2.2
  have hindep : iIndepFun X P := by simpa only [P, X] using hwalk.1
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => by
    simpa only [P, X] using hwalk.2.1 i
  obtain ⟨hBtop, hX0int, _⟩ :=
    tendsto_norming_atTop_and_integrable_centered_and_integral_eq_zero_of_tendstoInDistribution
      (ν := ν) (Q := Q) (B := B) hQstable hα.1 hB (by simpa only [Q] using hconv)
  have hcrit : ν.offspringMean = 1 :=
    offspringMean_eq_one_of_tendstoInDistribution hQstable hα.1 hB hconv
  have hlower : ∀ᵐ ω ∂P, -1 ≤ X 0 ω :=
    ae_of_all _ fun ω => by
      simp only [X]
      have : (0 : ℝ) ≤ (ω 0 : ℝ) := Nat.cast_nonneg _
      linarith
  -- Stage 2: truncated Laplace integral and its monotonicity in the scale variable.
  let T : ℕ → ℝ → ℝ := fun n z =>
    (n : ℝ) * ∫ ω, expNegRemainder z (X 0 ω / B n) ∂P
  have hphi : ∀ z : ℝ, 0 < z → Tendsto (fun n : ℕ => T n z) atTop (𝓝 (z ^ α)) := by
    intro z hz
    have h := ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_expNegRemainder hindep
      hident hlower hα hB (by simpa only [Q] using hconvQ) hz
    simpa only [T, Q] using h
  have hTmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (T n) (Set.Ioi (0 : ℝ)) := by
    filter_upwards [hB] with n hBn
    intro z hz w hw hzw
    have hz0 : 0 < z := hz
    have hw0 : 0 < w := hw
    have hzint : Integrable (fun ω => expNegRemainder z (X 0 ω / B n)) P :=
      (hX0int.div_const (B n)).expNegRemainder_comp (b := (-1) / B n)
        (hlower.mono fun ω h => div_le_div_of_nonneg_right h hBn.le) hz0.le
    have hwint : Integrable (fun ω => expNegRemainder w (X 0 ω / B n)) P :=
      (hX0int.div_const (B n)).expNegRemainder_comp (b := (-1) / B n)
        (hlower.mono fun ω h => div_le_div_of_nonneg_right h hBn.le) hw0.le
    have hle : (∫ ω, expNegRemainder z (X 0 ω / B n) ∂P) ≤
        (∫ ω, expNegRemainder w (X 0 ω / B n) ∂P) :=
      integral_mono_ae hzint hwint (Eventually.of_forall fun ω =>
        monotoneOn_expNegRemainder (X 0 ω / B n) hz0.le hw0.le hzw)
    dsimp only [T]
    exact mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
  -- Stage 3: change variable to z n = -B n log (1 - y / B n) and use the moving-point limit.
  have hu_event : ∀ᶠ n : ℕ in atTop, 0 < y / B n ∧ y / B n < 1 := by
    filter_upwards [hBtop.eventually_gt_atTop y] with n hn
    have hBn : 0 < B n := lt_trans hy hn
    exact ⟨div_pos hy hBn, (div_lt_one hBn).2 hn⟩
  have hu0 : Tendsto (fun n : ℕ => y / B n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hBtop
  let z : ℕ → ℝ := fun n => -B n * Real.log (1 - y / B n)
  have hzlim : Tendsto z atTop (𝓝 y) :=
    TauCeti.tendsto_neg_mul_log_one_sub_div hBtop
  have hTz : Tendsto (fun n : ℕ => T n (z n)) atTop (𝓝 (y ^ α)) := by
    let F : ℝ → ℕ → ℝ := fun z n => T n z
    have hI : Set.Ioo (y / 2) (2 * y) ∈ 𝓝 y := Ioo_mem_nhds (by linarith) (by linarith)
    have hmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (F · n) (Set.Ioo (y / 2) (2 * y)) :=
      hTmono.mono fun n hn => hn.mono fun z hz => lt_trans (by linarith : 0 < y / 2) hz.1
    have hpoint : ∀ᶠ z : ℝ in 𝓝 y, Tendsto (fun n : ℕ => F z n) atTop (𝓝 (z ^ α)) := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact hphi z hz
    have hcomp := TauCeti.tendsto_comp_nhds_of_monotoneOn
      (I := Set.Ioo (y / 2) (2 * y)) (t := y) (F := F) (g := fun z : ℝ => z ^ α)
      (x := z) (nidx := id) hI hmono
      (Real.continuousAt_rpow_const y α (Or.inl hy.ne')) hpoint hzlim tendsto_id
    simpa only [F, id_eq] using hcomp
  -- Stage 4: identify the defect with the truncated Laplace integral and pass to the limit.
  have hDeq : ∀ᶠ n : ℕ in atTop, (n : ℝ) * ν.pgfDefect (y / B n) = (1 - y / B n) * T n (z n) := by
    filter_upwards [hu_event, hB] with n hn hBpos
    have h := pgfDefect_eq_mul_integral_infinitePi hcrit hBpos (div_pos hy hBpos) hn.2
    have h' : ν.pgfDefect (y / B n) = (1 - y / B n) *
        ∫ ω, expNegRemainder (z n) (X 0 ω / B n) ∂P := by
      have hz_eq : z n = -B n * Real.log (1 - y / B n) := by dsimp only [z]
      rw [hz_eq]
      simpa only [P, X] using h
    rw [h']
    dsimp only [T]
    ring
  have hlim_mul : Tendsto (fun n : ℕ => (1 - y / B n) * T n (z n)) atTop (𝓝 (y ^ α)) := by
    have h1 : Tendsto (fun n : ℕ => 1 - y / B n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu0
    simpa using h1.mul hTz
  refine hlim_mul.congr' ?_
  filter_upwards [hDeq] with n hn
  exact hn.symm
end TauCeti.Probability
