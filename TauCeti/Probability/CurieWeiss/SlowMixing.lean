/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CurieWeiss.Law
public import TauCeti.Probability.Kernel.Glauber
public import TauCeti.Probability.MarkovChain.Bottleneck
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.Set.Pi
import TauCeti.Probability.CurieWeiss.MeanFieldEquation

/-!
# Slow mixing of the Glauber dynamics of the Curie–Weiss model

Below the critical temperature, the zero-field Curie–Weiss law `curieWeiss N β 0` puts almost all
of its mass near the two magnetisations `±m*(β)`, and the configurations of magnetisation near `0`
are exponentially rare. The Glauber dynamics `MeasureTheory.Measure.glauber` changes one spin per
step, so it moves the total spin `M = ∑ᵢ σᵢ` by at most `2`, and to pass from negative to
nonnegative magnetisation it must cross the rare configurations with `M ∈ {-2, -1}`. This file
turns that bottleneck into an exponential lower bound on the mixing time.

The set `S = {m < 0}` has mass at most `1/2` by the spin-flip symmetry of the zero-field law. The
mass that the stationary chain carries out of `S` in one step is at most the mass of the
configurations with `-2 ≤ M < 0`, at most `2^N e^{2β} / Z_N` for `β ≥ 0`, while `S` contains the
level `m_k = (N - 2 k)/N` and so has mass at least `exp (-N f_β(m_k)) / ((N + 1) Z_N)` by the
binomial–entropy bound `TauCeti.CurieWeiss.exp_div_le_choose_mul_exp`. Their ratio bounds the
bottleneck ratio `Φ(S)`, and the bottleneck bound
`ProbabilityTheory.Kernel.ceil_sub_div_le_mixingTime_of_bottleneckRatioOf_le` turns it into a
lower bound on the mixing time. For `β > 1` the free energy `f_β` is lower at `±m*(β)` than at `0`
(`TauCeti.CurieWeiss.freeEnergy_spontaneousMagnetization_lt`), so the level nearest to `-m*(β)`
makes `Φ(S)` exponentially small in `N`.

## Main results

* `TauCeti.CurieWeiss.bottleneckRatioOf_glauber_curieWeiss_le`: for `β ≥ 0` and a level
  `m_k = (N - 2 k)/N < 0`, the bottleneck ratio of `{m < 0}` for the Glauber dynamics of the
  zero-field law is at most `(N + 1) e^{2β} exp (N (f_β(m_k) - f_β(0)))`.
* `TauCeti.CurieWeiss.exists_ceil_mul_exp_le_mixingTime_glauber_curieWeiss`: **slow mixing at low
  temperature**. There is `C > 0` such that for every `β > 1` there is `r > 0` with
  `⌈C e^{r N}⌉₊ ≤ t_mix(1/4)` for the Glauber dynamics of `curieWeiss N β 0` and every `N ≥ 1`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Theorem 15.4(ii) (the Glauber dynamics of
  the Ising model on the complete graph at inverse temperature `α / n` with `α > 1`, which is
  `curieWeiss n α 0`), whose proof estimates the binomial coefficients with Stirling's formula;
  here the binomial–entropy bounds replace it.
* S. Friedli and Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Theorem 2.2, for the two peaks of the law of
  the magnetisation.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real Topology

namespace TauCeti.CurieWeiss

variable {N : ℕ} {β : ℝ}

/-! ### The bottleneck at zero magnetisation -/

/-- One step of the Glauber dynamics changes the total spin by at most `2`. So the mass that the
stationary chain carries in one step from negative to nonnegative total spin is at most the mass
of the configurations with total spin in `[-2, 0)`. -/
private theorem measureReal_compProd_glauber_le (hN : 0 < N) (β h : ℝ) :
    (curieWeiss N β h ⊗ₘ (curieWeiss N β h).glauber).real
        ({x | ∑ i, spin x i < 0} ×ˢ {x | ∑ i, spin x i < 0}ᶜ) ≤
      (curieWeiss N β h).real ({x | -2 ≤ ∑ i, spin x i} ∩ {x | ∑ i, spin x i < 0}) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set μ := curieWeiss N β h
  set S : Set (Fin N → Bool) := {x | ∑ i, spin x i < 0} with hS
  set T : Set (Fin N → Bool) := {x | -2 ≤ ∑ i, spin x i} with hT
  -- A row puts mass outside `S` only from a configuration of `T`.
  have hrow (x : Fin N → Bool) : μ.glauber x Sᶜ ≤ T.indicator 1 x := by
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact prob_le_one
    rw [Set.indicator_of_notMem hx]
    refine (Measure.glauber_apply_eq_zero μ fun y hy v hyv ↦ (Set.mem_compl_iff _ _).1 hy ?_).le
    rw [hT, Set.mem_ofPred_eq, not_le, ← add_sum_erase _ _ (mem_univ v)] at hx
    rw [Set.pi_compl_singleton_eq_range_update] at hyv
    obtain ⟨b, rfl⟩ := hyv
    have h₁ := abs_le.mp (abs_spin (fun _ ↦ b) v).le
    have h₂ := abs_le.mp (abs_spin x v).le
    rw [hS, Set.mem_ofPred_eq, sum_spin_update]
    linarith
  rw [measureReal_def, measureReal_def,
    Measure.compProd_apply_prod MeasurableSet.of_discrete MeasurableSet.of_discrete]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  calc ∫⁻ x in S, μ.glauber x Sᶜ ∂μ ≤ ∫⁻ x in S, T.indicator 1 x ∂μ := lintegral_mono hrow
    _ = μ (T ∩ S) := by
      rw [lintegral_indicator_one MeasurableSet.of_discrete,
        Measure.restrict_apply MeasurableSet.of_discrete]

/-- At zero field and `β ≥ 0`, each configuration with total spin in `[-2, 0)` has weight at most
`e^{2β}`, so together they have mass at most `2^N e^{2β} / Z_N`. -/
private theorem measureReal_le_two_pow_mul_exp_div (hβ : 0 ≤ β) (hN : 0 < N) :
    (curieWeiss N β 0).real ({x | -2 ≤ ∑ i, spin x i} ∩ {x | ∑ i, spin x i < 0}) ≤
      2 ^ N * exp (2 * β) / partitionFunction N β 0 := by
  classical
  set s : Set (Fin N → Bool) := {x | -2 ≤ ∑ i, spin x i} ∩ {x | ∑ i, spin x i < 0}
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hw (x : Fin N → Bool) (hx : x ∈ s) :
      (curieWeiss N β 0).real {x} ≤ exp (2 * β) / partitionFunction N β 0 := by
    obtain ⟨h₁, h₂⟩ := hx
    simp only [Set.mem_ofPred_eq] at h₁ h₂
    rw [curieWeiss_real_singleton]
    refine div_le_div_of_nonneg_right (exp_le_exp.2 ?_) (partitionFunction_pos N β 0).le
    have hM : (∑ i, spin x i) ^ 2 ≤ 4 := by nlinarith
    have hle : β / (2 * N) * (∑ i, spin x i) ^ 2 ≤ 2 * β := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    rw [energy_apply]
    linarith
  rw [← Set.coe_toFinset s, ← sum_measureReal_singleton]
  calc ∑ x ∈ s.toFinset, (curieWeiss N β 0).real {x}
      ≤ ∑ _x ∈ s.toFinset, exp (2 * β) / partitionFunction N β 0 :=
        sum_le_sum fun x hx ↦ hw x (Set.mem_toFinset.mp hx)
    _ = #s.toFinset * (exp (2 * β) / partitionFunction N β 0) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ N * (exp (2 * β) / partitionFunction N β 0) := by
        have hcard : #s.toFinset ≤ 2 ^ N := (card_le_univ _).trans_eq (by simp)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (div_nonneg (exp_pos _).le (partitionFunction_pos N β 0).le)
    _ = 2 ^ N * exp (2 * β) / partitionFunction N β 0 := by ring

/-- At zero field, the set `{m < 0}` contains the level `m_k = (N - 2 k)/N` whenever `N < 2 k`, so
its mass is at least `exp (-N f_β(m_k)) / ((N + 1) Z_N)`. -/
private theorem exp_div_le_measureReal_magnetization_neg (β : ℝ) {k : ℕ} (hk : k ≤ N)
    (hkN : N < 2 * k) :
    exp (N * -freeEnergy β (((N : ℝ) - 2 * k) / N)) / (N + 1) / partitionFunction N β 0 ≤
      (curieWeiss N β 0).real {x | magnetization x < 0} := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm : ((N : ℝ) - 2 * k) / N < 0 :=
    div_neg_of_neg_of_pos (by rw [sub_neg]; exact_mod_cast hkN) hN
  have h₁ := exp_div_le_choose_mul_exp β 0 hk
  have h₂ := measureReal_magnetization_eq β 0 hk
  simp only [zero_mul, zero_sub, add_zero] at h₁ h₂
  calc _ ≤ N.choose k * exp (N * (β * (((N : ℝ) - 2 * k) / N) ^ 2 / 2)) /
        partitionFunction N β 0 :=
        div_le_div_of_nonneg_right h₁ (partitionFunction_pos N β 0).le
    _ = (curieWeiss N β 0).real {x | magnetization x = ((N : ℝ) - 2 * k) / N} := h₂.symm
    _ ≤ (curieWeiss N β 0).real {x | magnetization x < 0} :=
        measureReal_mono fun x (hx : magnetization x = _) ↦ (hx ▸ hm : magnetization x < 0)

/-- At zero field, the set `{m < 0}` has mass at most `1/2`: the spin-flip symmetry gives it the
mass of the disjoint set `{m > 0}`. -/
private theorem measureReal_magnetization_neg_le (N : ℕ) (β : ℝ) :
    (curieWeiss N β 0).real {x | magnetization x < 0} ≤ 1 / 2 := by
  set μ := curieWeiss N β 0
  have hsymm : μ.real {x | 0 < magnetization x} = μ.real {x | magnetization x < 0} := by
    have h := curieWeiss_zero_neg_magnetization_mem N β (Set.Iio 0)
    simp only [Set.mem_Iio, neg_lt_zero] at h
    rw [measureReal_def, measureReal_def, h]
  have hdisj : Disjoint {x : Fin N → Bool | magnetization x < 0} {x | 0 < magnetization x} :=
    Set.disjoint_left.2 fun x (h₁ : magnetization x < 0) (h₂ : 0 < magnetization x) ↦ lt_asymm h₁ h₂
  have hunion := measureReal_union (μ := μ) hdisj MeasurableSet.of_discrete
  have hle : μ.real ({x | magnetization x < 0} ∪ {x | 0 < magnetization x}) ≤ 1 :=
    measureReal_le_one
  linarith

/-- **The bottleneck at zero magnetisation.** For `β ≥ 0` and a level `m_k = (N - 2 k)/N < 0`, the
bottleneck ratio of the set `{m < 0}` for the Glauber dynamics of the zero-field Curie–Weiss law
is at most `(N + 1) e^{2β} exp (N (f_β(m_k) - f_β(0)))`, where `f_β` is the mean-field free
energy. -/
theorem bottleneckRatioOf_glauber_curieWeiss_le (hβ : 0 ≤ β) {k : ℕ} (hk : k ≤ N)
    (hkN : N < 2 * k) :
    (curieWeiss N β 0).glauber.bottleneckRatioOf (curieWeiss N β 0)
        {x | magnetization x < 0} ≤
      (N + 1) * exp (2 * β) *
        exp (N * (freeEnergy β (((N : ℝ) - 2 * k) / N) - freeEnergy β 0)) := by
  have hN : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : {x : Fin N → Bool | magnetization x < 0} = {x | ∑ i, spin x i < 0} := by
    ext x
    simp [magnetization_def, div_neg_iff, hN', hN'.not_gt]
  have hnum := (measureReal_compProd_glauber_le hN β 0).trans
    (measureReal_le_two_pow_mul_exp_div hβ hN)
  have hden := exp_div_le_measureReal_magnetization_neg β hk hkN
  have hZ := partitionFunction_pos N β 0
  set f := freeEnergy β (((N : ℝ) - 2 * k) / N)
  rw [Kernel.bottleneckRatioOf_def]
  rw [hS] at hden ⊢
  calc _ ≤ 2 ^ N * exp (2 * β) / partitionFunction N β 0 /
        (exp (N * -f) / (N + 1) / partitionFunction N β 0) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (N + 1) * exp (2 * β) * exp (N * (f - freeEnergy β 0)) := by
        have h₁ : exp (N * (f - freeEnergy β 0)) = 2 ^ N * exp (N * f) := by
          rw [freeEnergy_zero_right, show (N : ℝ) * (f - -log 2) = N * log 2 + N * f by ring,
            exp_add, exp_natCast_mul, exp_log two_pos]
        have h₂ : exp (N * -f) = (exp (N * f))⁻¹ := by rw [mul_neg, exp_neg]
        rw [h₁, h₂]
        field_simp

/-- At zero field, an upper bound `b` on the bottleneck ratio of `{m < 0}` gives the lower bound
`⌈1/(4 b)⌉₊` on the mixing time of the Glauber dynamics. -/
private theorem ceil_one_div_four_mul_le_mixingTime (hN : 0 < N) (β : ℝ) {b : ℝ}
    (hb : (curieWeiss N β 0).glauber.bottleneckRatioOf (curieWeiss N β 0)
      {x | magnetization x < 0} ≤ b) :
    (⌈1 / (4 * b)⌉₊ : ℕ∞) ≤ (curieWeiss N β 0).glauber.mixingTime (curieWeiss N β 0) (1 / 4) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- The configuration with every spin `-1` lies in `{m < 0}`.
  have hpos : 0 < (curieWeiss N β 0).real {x | magnetization x < 0} := by
    refine (curieWeiss_real_singleton_pos N β 0 fun _ ↦ true).trans_le
      (measureReal_mono (Set.singleton_subset_iff.2 ?_))
    simp [magnetization_def, spin_def, hN'.ne']
  have h := Kernel.ceil_sub_div_le_mixingTime_of_bottleneckRatioOf_le
    (Measure.invariant_glauber _) hpos (measureReal_magnetization_neg_le N β) hb (1 / 4)
  have he : (1 / 2 - 1 / 4 : ℝ) / b = 1 / (4 * b) := by ring
  rwa [he] at h

/-! ### Exponentially slow mixing below the critical temperature -/

/-- For `β > 1` there is `δ > 0` such that, for all large `N`, some level `m_k < 0` has free
energy at least `δ` below that of `0`: the levels `m_k` nearest to `-m*(β)` tend to `-m*(β)`,
where the free energy is lower than at `0`. -/
private theorem exists_eventually_freeEnergy_sub_le (hβ : 1 < β) :
    ∃ δ > 0, ∀ᶠ N : ℕ in atTop, ∃ k ≤ N, N < 2 * k ∧
      freeEnergy β (((N : ℝ) - 2 * k) / N) - freeEnergy β 0 ≤ -δ := by
  set m := spontaneousMagnetization β
  have hm₀ : 0 < m := spontaneousMagnetization_pos hβ
  have hm₁ : m < 1 := spontaneousMagnetization_lt_one β
  have hlt : freeEnergy β m < freeEnergy β 0 :=
    freeEnergy_spontaneousMagnetization_lt (by norm_num) (by simpa using hm₀.ne)
  set δ := (freeEnergy β 0 - freeEnergy β m) / 2
  -- The level of `k_N = ⌈N (1 + m) / 2⌉₊` lies in `(-m - 2/N, -m]`.
  set kf : ℕ → ℕ := fun N ↦ ⌈(N : ℝ) * (1 + m) / 2⌉₊
  have hkf (N : ℕ) : (N : ℝ) * (1 + m) / 2 ≤ kf N ∧ (kf N : ℝ) < N * (1 + m) / 2 + 1 :=
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  set lev : ℕ → ℝ := fun N ↦ ((N : ℝ) - 2 * kf N) / N
  have hlev (N : ℕ) (hN : 0 < N) : -m - 2 / N ≤ lev N ∧ lev N ≤ -m := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hmul : (-m - 2 / N) * N = -m * N - 2 := by field_simp
    obtain ⟨h₁, h₂⟩ := hkf N
    refine ⟨(le_div_iff₀ hN').2 ?_, (div_le_iff₀ hN').2 ?_⟩ <;> nlinarith
  have htend : Tendsto lev atTop (𝓝 (-m)) := by
    have hlow : Tendsto (fun N : ℕ ↦ -m - 2 / (N : ℝ)) atTop (𝓝 (-m)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN using (hlev N hN).1
    · filter_upwards [eventually_gt_atTop 0] with N hN using (hlev N hN).2
  have hf : Tendsto (fun N ↦ freeEnergy β (lev N)) atTop (𝓝 (freeEnergy β m)) := by
    rw [← freeEnergy_neg]
    exact ((continuous_freeEnergy β).tendsto (-m)).comp htend
  refine ⟨δ, by simp only [δ]; linarith, ?_⟩
  filter_upwards [hf.eventually (eventually_lt_nhds (show freeEnergy β m < freeEnergy β m + δ by
    simp only [δ]; linarith)), eventually_gt_atTop 0] with N hfN hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h₁, -⟩ := hkf N
  refine ⟨kf N, Nat.ceil_le.2 ?_, ?_, ?_⟩
  · rw [div_le_iff₀ two_pos]
    nlinarith
  · have : (N : ℝ) < 2 * kf N := by nlinarith
    exact_mod_cast this
  · simp only [δ] at hfN ⊢
    linarith

/-- For `b > 0`, eventually `(N + 1) e^{2β} ≤ e^{b N} / 2`. -/
private theorem eventually_add_one_mul_exp_le (β : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ((N : ℝ) + 1) * exp (2 * β) ≤ exp (b * N) / 2 := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 1 hb).bound
    (show (0 : ℝ) < 1 / (4 * exp (2 * β)) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with N hN h₁
  simp only [pow_one, norm_eq_abs, abs_exp, Nat.abs_cast] at hN
  have h₁' : (1 : ℝ) ≤ N := by exact_mod_cast h₁
  calc ((N : ℝ) + 1) * exp (2 * β) ≤ 2 * N * exp (2 * β) := by gcongr; linarith
    _ ≤ 2 * (1 / (4 * exp (2 * β)) * exp (b * N)) * exp (2 * β) := by gcongr
    _ = exp (b * N) / 2 := by field_simp; ring

/-- If some level `m_k < 0` has free energy at least `δ` below that of `0` and
`(N + 1) e^{2β} ≤ e^{δ N / 2} / 2`, then `Φ({m < 0}) ≤ e^{-δ N / 2} / 2`, so the mixing time of
the Glauber dynamics is at least `⌈e^{δ N / 2} / 2⌉₊`. -/
private theorem ceil_half_mul_exp_le_mixingTime (hβ : 0 ≤ β) {δ : ℝ} {k : ℕ} (hk : k ≤ N)
    (hkN : N < 2 * k) (hf : freeEnergy β (((N : ℝ) - 2 * k) / N) - freeEnergy β 0 ≤ -δ)
    (hexp : ((N : ℝ) + 1) * exp (2 * β) ≤ exp (δ / 2 * N) / 2) :
    (⌈1 / 2 * exp (δ / 2 * N)⌉₊ : ℕ∞) ≤
      (curieWeiss N β 0).glauber.mixingTime (curieWeiss N β 0) (1 / 4) := by
  have hNf : (N : ℝ) * (freeEnergy β (((N : ℝ) - 2 * k) / N) - freeEnergy β 0) ≤ -(δ * N) := by
    calc _ ≤ (N : ℝ) * -δ := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg N)
      _ = -(δ * N) := by ring
  have hb : (N + 1) * exp (2 * β) *
      exp (N * (freeEnergy β (((N : ℝ) - 2 * k) / N) - freeEnergy β 0)) ≤
        exp (-(δ / 2 * N)) / 2 := by
    have he : exp (δ / 2 * N) / 2 * exp (-(δ * N)) = exp (-(δ / 2 * N)) / 2 := by
      rw [div_mul_eq_mul_div, ← exp_add]
      ring_nf
    calc _ ≤ exp (δ / 2 * N) / 2 * exp (-(δ * N)) :=
          mul_le_mul hexp (exp_le_exp.2 hNf) (exp_pos _).le (by positivity)
      _ = exp (-(δ / 2 * N)) / 2 := he
  have hinv : 1 / (4 * (exp (-(δ / 2 * N)) / 2)) = 1 / 2 * exp (δ / 2 * N) := by
    rw [exp_neg]
    field_simp
    norm_num
  rw [← hinv]
  exact ceil_one_div_four_mul_le_mixingTime (by omega) β
    ((bottleneckRatioOf_glauber_curieWeiss_le hβ hk hkN).trans hb)

/-- **Slow mixing of the Curie–Weiss model at low temperature.** There is `C > 0` such that for
every `β > 1` there is `r > 0` for which the Glauber dynamics of the zero-field Curie–Weiss law on
`N ≥ 1` spins has mixing time `t_mix(1/4) ≥ ⌈C e^{r N}⌉₊`. -/
theorem exists_ceil_mul_exp_le_mixingTime_glauber_curieWeiss :
    ∃ C > 0, ∀ β > 1, ∃ r > 0, ∀ N : ℕ, 1 ≤ N →
      (⌈C * exp (r * N)⌉₊ : ℕ∞) ≤
        (curieWeiss N β 0).glauber.mixingTime (curieWeiss N β 0) (1 / 4) := by
  refine ⟨1 / 2, by norm_num, fun β hβ ↦ ?_⟩
  obtain ⟨δ, hδ, hlev⟩ := exists_eventually_freeEnergy_sub_le hβ
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.1 (hlev.and (eventually_add_one_mul_exp_le β (half_pos hδ)))
  have hlog : 0 < log 2 := log_pos one_lt_two
  set r := min (δ / 2) (log 2 / (N₁ + 1))
  refine ⟨r, lt_min (half_pos hδ) (div_pos hlog (by positivity)), fun N hN ↦ ?_⟩
  rcases le_or_gt N₁ N with h | h
  · -- For large `N`, the level nearest to `-m*(β)` gives `t_mix(1/4) ≥ ⌈e^{δ N / 2} / 2⌉₊`.
    obtain ⟨⟨k, hk, hkN, hf⟩, hexp⟩ := hN₁ N h
    refine le_trans ?_ (ceil_half_mul_exp_le_mixingTime (by linarith) hk hkN hf hexp)
    exact_mod_cast Nat.ceil_mono (by gcongr; exact min_le_left _ _)
  · -- For small `N`, `⌈e^{r N} / 2⌉₊ ≤ 1 ≤ t_mix(1/4)`.
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hone := ceil_one_div_four_mul_le_mixingTime (N := N) (by omega) β
      Kernel.bottleneckRatioOf_le_one
    have hceil : ⌈(1 : ℝ) / (4 * 1)⌉₊ = 1 :=
      le_antisymm (Nat.ceil_le.2 (by norm_num)) (Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by norm_num))))
    rw [hceil] at hone
    refine le_trans ?_ hone
    have hr : r * N ≤ log 2 := by
      calc r * N ≤ log 2 / (N₁ + 1) * N := by gcongr; exact min_le_right _ _
        _ ≤ log 2 / (N₁ + 1) * (N₁ + 1) := by
            gcongr
            exact_mod_cast h.le.trans (Nat.le_succ N₁)
        _ = log 2 := div_mul_cancel₀ _ (by positivity)
    have : 1 / 2 * exp (r * N) ≤ 1 := by
      have := exp_le_exp.2 hr
      rw [exp_log two_pos] at this
      linarith
    exact_mod_cast Nat.ceil_le.2 (by exact_mod_cast this)

end TauCeti.CurieWeiss
