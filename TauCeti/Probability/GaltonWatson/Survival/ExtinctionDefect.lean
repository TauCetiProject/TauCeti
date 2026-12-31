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
/-!
# The generating-function defect and its Laplace limit

This module proves the fixed-scale limit `n D (y / B n) → y ^ α` for the generating-function
defect `D u = f (1 - u) - (1 - u)` when the Łukasiewicz walk of an offspring law has the
spectrally positive `α`-stable limit `S₀(α, 1, s_α, m_α)` with Laplace exponent `λ ^ α`, for
`1 < α < 2`, along a positive norming. The stable limit forces criticality of the offspring law and
excludes the point mass at one, which ensures strict positivity of the defect.

## References

* I. Kortchemski, *random-trees-lean* v1.0.1,
  github.com/igor-kortchemski/random-trees-lean, `BGW.StableTrees`, in particular
  `Survival.tendsto_realGF_expansion`; the proof of the expansion here is independent.
* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching processes*,
  Astérisque 281, Société Mathématique de France, 2002, Theorem 2.3.2 and condition (2.28), p. 53.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- The scalar logarithm limit `-B n * log (1 - y / B n) → y` for `B n → ∞` and `y > 0`. -/
private theorem tendsto_neg_mul_log_one_sub_div {B : ℕ → ℝ} {y : ℝ}
    (hBtop : Tendsto B atTop atTop) :
    Tendsto (fun n : ℕ => -B n * Real.log (1 - y / B n)) atTop (𝓝 y) := by
  have h := ((Real.tendsto_mul_log_one_add_div_atTop (-y)).comp hBtop).neg
  rw [neg_neg] at h
  refine h.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply]
  have harg : (1 : ℝ) + (-y) / B n = 1 - y / B n := by ring
  rw [harg]
  ring
/-- The change of variables expressing the defect at `u` through the exponential remainder of the
centered offspring walk at scale `B`. -/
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
/-- **Fixed-scale defect limit.** For an offspring law `ν` whose Łukasiewicz walk has the
spectrally positive `α`-stable limit `S₀(α, 1, s_α, m_α)`, with Laplace exponent `λ ^ α` and
`1 < α < 2`, along the positive norming `B`, `n D (y / B n) → y ^ α` for every fixed `y > 0`. The
convergence hypothesis forces criticality of `ν`. -/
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
    simpa only [Q] using isStableLawWithIndex_stableMeasure_stableScale hα
  have hQprob : IsProbabilityMeasure Q := hQstable.isProbabilityMeasure
  let : IsProbabilityMeasure Q := hQprob
  have hconvQ := tendstoInDistribution_sum_centered_infinitePi (ν := ν) (Q := Q)
    (by simpa only [Q] using hconv)
  have hhiid := isIndependentIdenticallyDistributed_centered_infinitePi (ν := ν)
  have hindep : iIndepFun X P := by simpa only [P, X] using hhiid.iIndepFun
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i => by
    simpa only [P, X] using hhiid.identDistrib i 0
  obtain ⟨hBtop, hX0int, _⟩ :=
    tendsto_norming_atTop_and_integrable_centered_and_integral_eq_zero_of_tendsto_stableMeasure
      hα hB hconv
  have hcrit : ν.offspringMean = 1 :=
    offspringMean_eq_one_of_tendstoInDistribution hQstable hα.1 hB hconv
  have hlower : ∀ᵐ ω ∂P, -1 ≤ X 0 ω :=
    ae_of_all _ fun ω => by
      simp only [X]; have : (0 : ℝ) ≤ (ω 0 : ℝ) := Nat.cast_nonneg _; linarith
  -- Stage 2: truncated Laplace integral and its monotonicity in the scale variable.
  let T : ℕ → ℝ → ℝ := fun n z =>
    (n : ℝ) * ∫ ω, expNegRemainder z (X 0 ω / B n) ∂P
  have hphi : ∀ z : ℝ, 0 < z → Tendsto (fun n : ℕ => T n z) atTop (𝓝 (z ^ α)) := by
    intro z hz
    have h := ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_expNegRemainder hindep
      hident hlower hα hB hconvQ hz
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
    tendsto_neg_mul_log_one_sub_div hBtop
  have hTz : Tendsto (fun n : ℕ => T n (z n)) atTop (𝓝 (y ^ α)) := by
    let F : ℝ → ℕ → ℝ := fun z n => T n z
    have hI : Set.Ioo (y / 2) (2 * y) ∈ 𝓝 y := Ioo_mem_nhds (by linarith) (by linarith)
    have hmono : ∀ᶠ n : ℕ in atTop, MonotoneOn (F · n) (Set.Ioo (y / 2) (2 * y)) :=
      hTmono.mono fun n hn => hn.mono fun z hz => lt_trans (by linarith : 0 < y / 2) hz.1
    have hpoint : ∀ᶠ z : ℝ in 𝓝 y, Tendsto (fun n : ℕ => F z n) atTop (𝓝 (z ^ α)) := by
      filter_upwards [eventually_gt_nhds hy] with z hz
      exact hphi z hz
    have hlt : ∃ᶠ z in 𝓝[<] y, Tendsto (fun n : ℕ => F z n) atTop (𝓝 (z ^ α)) :=
      (hpoint.filter_mono nhdsWithin_le_nhds).frequently
    have hgt : ∃ᶠ z in 𝓝[>] y, Tendsto (fun n : ℕ => F z n) atTop (𝓝 (z ^ α)) :=
      (hpoint.filter_mono nhdsWithin_le_nhds).frequently
    have hcomp := TauCeti.tendsto_comp_nhds_of_monotoneOn
      (I := Set.Ioo (y / 2) (2 * y)) (t := y) (F := F) (g := fun z : ℝ => z ^ α)
      (x := z) (nidx := id) hI hmono
      (Real.continuousAt_rpow_const y α (Or.inl hy.ne')) hlt hgt hzlim tendsto_id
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
  filter_upwards [hDeq] with n hn; exact hn.symm
end TauCeti.Probability
