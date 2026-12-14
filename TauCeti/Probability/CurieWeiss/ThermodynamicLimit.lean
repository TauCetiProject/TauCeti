/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.CurieWeiss.Law

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Limits

/-!
# The thermodynamic limit of the Curie–Weiss model

As the number `N` of spins tends to infinity, the Curie–Weiss partition function and the law of
the magnetisation are governed on the exponential scale by the mean-field functions of
`TauCeti.Probability.CurieWeiss.FreeEnergy`: the pressure `ψ(β, h)` and the rate function
`I_{β,h}(m) = f_β(m) - h m + ψ(β, h)`.

## Main results

* `TauCeti.CurieWeiss.tendsto_log_partitionFunction_div`: for all real `β` and `h`,
  `(1 / N) log Z_N(β, h) → ψ(β, h)`.
  In finite volume it lies between `h m_k - f_β(m_k) - log (N + 1) / N` for every level `m_k`
  (`TauCeti.CurieWeiss.sub_log_div_le_log_partitionFunction_div`) and
  `ψ(β, h) + log (N + 1) / N` (`TauCeti.CurieWeiss.log_partitionFunction_div_le`).
* `TauCeti.CurieWeiss.tendsto_log_measureReal_magnetization_mem_div`: for `J ⊆ [-1, 1]`
  contained in the closure of its interior, the probability that the magnetisation lies in `J`
  satisfies `(1 / N) log P(m_N ∈ J) → -inf_J I_{β,h}`. The variant
  `TauCeti.CurieWeiss.tendsto_log_measureReal_magnetization_mem_div_of_ordConnected` covers every
  interval in `[-1, 1]` with nonempty interior.
* `TauCeti.CurieWeiss.eventually_measureReal_magnetization_mem_le_exp`: if the rate function
  `I_{β,h}` is at least `s` on `J ∩ [-1, 1]` and `r < s`, then `P(m_N ∈ J) ≤ exp (-r N)` for all
  large `N`, for every set `J`.

The first two results rest on `TauCeti.CurieWeiss.tendsto_log_sum_exp_neg_energy_div`: the
configurations with magnetisation in a nonempty such set `J` have total Boltzmann weight
`exp (N (sup_J g + o(1)))`,
where `g(m) = h m - f_β(m)`. The upper bound counts the `N + 1` levels `m_k = (N - 2 k) / N` of the
magnetisation, each of weight at most `exp (N g(m_k))`. For the lower bound, a point `m` of the
interior of `J` is approached by the levels with `⌊(1 - m) / 2 · N⌋₊` spins `-1`, each of weight at
least `exp (N g(m_k)) / (N + 1)`. Both bounds come from the elementary binomial–entropy estimate
for `C(N, k)`, in place of Stirling's formula.

The condition `J ⊆ closure (interior J)` cannot be dropped: for `J = {0} ∪ [1/2, 1]` at
`β = h = 0`, the level `0` alone gives `(1 / N) log P(m_N ∈ J) → 0` along even `N`, while along
odd `N` the limit is the negative rate of `[1/2, 1]`.

## References

* S. Friedli and Y. Velenik, *Statistical mechanics of lattice systems: a concrete mathematical
  introduction*, Cambridge University Press, 2017, Chapter 2: Proposition 2.5 for the zero-field
  limits of the pressure and of the law of the magnetisation, Theorem 2.8 for the pressure in a
  field, and Exercise 2.5 for the rate function in a field. Their Hamiltonian is ours with the
  dimension parameter `d = 1 / 2`.
-/

noncomputable section

public section

open Filter Finset Real Set Topology

namespace TauCeti.CurieWeiss

/-- The level with `⌊(1 - m) / 2 · N⌋₊` spins `-1` is a level of `N` spins when `m ≥ -1`. -/
private theorem floor_le_of_neg_one_le {m : ℝ} (hm : -1 ≤ m) (N : ℕ) :
    ⌊(1 - m) / 2 * N⌋₊ ≤ N :=
  Nat.floor_le_of_le <| by
    have := mul_nonneg (neg_le_iff_add_nonneg'.1 hm) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    linarith

/-- The levels `m_k = (N - 2 k) / N` with `k = ⌊(1 - m) / 2 · N⌋₊` tend to `m` for `m ≤ 1`. -/
private theorem tendsto_level {m : ℝ} (hm : m ≤ 1) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) - 2 * ⌊(1 - m) / 2 * N⌋₊) / N) atTop (𝓝 m) := by
  have h := (((tendsto_nat_floor_mul_div_atTop (by linarith : 0 ≤ (1 - m) / 2)).comp
    tendsto_natCast_atTop_atTop).const_mul 2).const_sub 1
  rw [show 1 - 2 * ((1 - m) / 2) = m by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [Function.comp_apply]
  field_simp

/-- A level `m_k ∈ J` of `N ≥ 1` spins makes the weight of the configurations with magnetisation
in `J` positive, and bounds its normalised logarithm below by `h m_k - f_β(m_k) - log (N + 1) / N`.
-/
private theorem le_log_sum_exp_neg_energy_div (β h : ℝ) {J : Set ℝ} [DecidablePred (· ∈ J)]
    {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) (hkJ : ((N : ℝ) - 2 * k) / N ∈ J) :
    0 < ∑ x : Fin N → Bool with magnetization x ∈ J, exp (-energy N β h x) ∧
      h * (((N : ℝ) - 2 * k) / N) - freeEnergy β (((N : ℝ) - 2 * k) / N) - log (N + 1) / N ≤
        log (∑ x : Fin N → Bool with magnetization x ∈ J, exp (-energy N β h x)) / N := by
  have hle := exp_div_le_sum_exp_neg_energy_magnetization_mem β h hk hkJ
  set m := ((N : ℝ) - 2 * k) / N
  have hpos : 0 < exp (N * (h * m - freeEnergy β m)) / (N + 1) := by positivity
  refine ⟨hpos.trans_le hle, ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog := log_le_log hpos hle
  rw [log_div (exp_pos _).ne' (by positivity), log_exp] at hlog
  rw [le_div_iff₀ hN', sub_mul, div_mul_cancel₀ _ hN'.ne']
  linarith

/-- For `m` in the interior of `J ⊆ [-1, 1]`, eventually the level `m_k` with
`k = ⌊(1 - m) / 2 · N⌋₊` lies in `J`, so the bound of `le_log_sum_exp_neg_energy_div` holds
there. -/
private theorem eventually_le_log_sum_exp_neg_energy_div (β h : ℝ) {J : Set ℝ}
    [DecidablePred (· ∈ J)] (hJ : J ⊆ Icc (-1) 1) {m : ℝ} (hm : m ∈ interior J) :
    ∀ᶠ N : ℕ in atTop,
      0 < ∑ x : Fin N → Bool with magnetization x ∈ J, exp (-energy N β h x) ∧
        h * (((N : ℝ) - 2 * ⌊(1 - m) / 2 * N⌋₊) / N) -
            freeEnergy β (((N : ℝ) - 2 * ⌊(1 - m) / 2 * N⌋₊) / N) - log (N + 1) / N ≤
          log (∑ x : Fin N → Bool with magnetization x ∈ J, exp (-energy N β h x)) / N := by
  have hmI := hJ (interior_subset hm)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_level hmI.2).eventually_mem (mem_interior_iff_mem_nhds.1 hm)] with N hN hNJ
  exact le_log_sum_exp_neg_energy_div β h hN (floor_le_of_neg_one_le hmI.1 N) hNJ

/-- **The weight of a set of magnetisations on the exponential scale**: for `J ⊆ [-1, 1]`
contained in the closure of its interior, the total Boltzmann weight of the configurations with
magnetisation in `J` satisfies
`(1 / N) log ∑_{m(x) ∈ J} exp (-energy N β h x) → sup_J (h m - f_β(m))`. -/
theorem tendsto_log_sum_exp_neg_energy_div (β h : ℝ) {J : Set ℝ} [DecidablePred (· ∈ J)]
    (hJ : J ⊆ Icc (-1) 1) (hJi : J ⊆ closure (interior J)) :
    Tendsto (fun N : ℕ ↦
        log (∑ x : Fin N → Bool with magnetization x ∈ J, exp (-energy N β h x)) / N)
      atTop (𝓝 (sSup ((fun m ↦ h * m - freeEnergy β m) '' J))) := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp [filter_false_of_mem]
  have hint : (interior J).Nonempty := closure_nonempty_iff.1 (hne.mono hJi)
  have hg : Continuous fun m ↦ h * m - freeEnergy β m := by fun_prop
  have hbdd : BddAbove ((fun m ↦ h * m - freeEnergy β m) '' J) :=
    (isCompact_Icc.bddAbove_image hg.continuousOn).mono (image_mono hJ)
  have hlog : Tendsto (fun N : ℕ ↦ log (N + 1) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_log_add_one_div_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · -- below the supremum: approach a point of the interior of `J` where `g > a` by levels
    obtain ⟨_, ⟨m, hmJ, rfl⟩, ham⟩ :=
      exists_lt_of_lt_csSup ((hint.mono interior_subset).image _) ha
    obtain ⟨m', ham', hm'⟩ := mem_closure_iff.1 (hJi hmJ) _ (isOpen_lt continuous_const hg) ham
    have hm'I := hJ (interior_subset hm')
    have hφ := ((hg.tendsto m').comp (tendsto_level hm'I.2)).sub hlog
    rw [sub_zero] at hφ
    filter_upwards [eventually_le_log_sum_exp_neg_energy_div β h hJ hm',
      hφ.eventually (lt_mem_nhds ham')] with N hN hlt
    exact hlt.trans_le hN.2
  · -- above the supremum: each of the `N + 1` levels in `J` has weight at most `exp (N sup_J g)`
    obtain ⟨m₀, hm₀⟩ := hint
    have hup := hlog.const_add (sSup ((fun m ↦ h * m - freeEnergy β m) '' J))
    rw [add_zero] at hup
    filter_upwards [eventually_le_log_sum_exp_neg_energy_div β h hJ hm₀,
      hup.eventually (gt_mem_nhds ha), eventually_gt_atTop 0] with N hN hlt hN0
    refine lt_of_le_of_lt ?_ hlt
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
    have hW := log_le_log hN.1 (sum_exp_neg_energy_magnetization_mem_le (N := N) β h
      (c := sSup ((fun m ↦ h * m - freeEnergy β m) '' J)) fun m hm ↦ le_csSup hbdd ⟨m, hm.1, rfl⟩)
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hW
    rw [div_le_iff₀ hN', add_mul, div_mul_cancel₀ _ hN'.ne']
    linarith

/-- The finite-volume pressure is at most the variational pressure plus the entropy of
choosing one of the `N + 1` magnetisation levels, divided by `N`. -/
theorem log_partitionFunction_div_le {N : ℕ} (hN : 0 < N) (β h : ℝ) :
    log (partitionFunction N β h) / N ≤ pressure β h + log (N + 1) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog := log_le_log (partitionFunction_pos N β h) (partitionFunction_le N β h)
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hlog
  rw [div_le_iff₀ hN']
  calc log (partitionFunction N β h) ≤ log (N + 1) + N * pressure β h := hlog
    _ = (pressure β h + log (N + 1) / N) * N := by field_simp; ring

/-- Every magnetisation level gives a lower bound for the finite-volume pressure, with
error `log (N + 1) / N`. -/
theorem sub_log_div_le_log_partitionFunction_div {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (β h : ℝ) :
    h * (((N : ℝ) - 2 * k) / N) - freeEnergy β (((N : ℝ) - 2 * k) / N) -
        log (N + 1) / N ≤ log (partitionFunction N β h) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog := log_le_log (by positivity) (exp_div_le_partitionFunction β h hk)
  rw [log_div (exp_pos _).ne' (by positivity), log_exp] at hlog
  rw [le_div_iff₀ hN']
  calc _ = N * (h * (((N : ℝ) - 2 * k) / N) -
        freeEnergy β (((N : ℝ) - 2 * k) / N)) - log (N + 1) := by field_simp
    _ ≤ log (partitionFunction N β h) := hlog

/-- **The thermodynamic limit of the pressure**: for all real `β` and `h`,
`(1 / N) log Z_N(β, h) → ψ(β, h)`, the variational pressure `TauCeti.CurieWeiss.pressure β h`. -/
theorem tendsto_log_partitionFunction_div (β h : ℝ) :
    Tendsto (fun N : ℕ ↦ log (partitionFunction N β h) / N) atTop (𝓝 (pressure β h)) := by
  classical
  have hlim := tendsto_log_sum_exp_neg_energy_div β h (J := Icc (-1) 1) subset_rfl
    (by rw [interior_Icc, closure_Ioo (by norm_num)])
  rw [← pressure_def] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [partitionFunction_def,
    filter_true_of_mem fun x _ ↦ Set.mem_Icc.2 (abs_le.1 (abs_magnetization_le_one x))]

/-- **Large deviations of the magnetisation**: for `J ⊆ [-1, 1]` contained in the closure of its
interior, `(1 / N) log P(m_N ∈ J) → -inf_J I_{β,h}`, where `I_{β,h}` is the rate function
`TauCeti.CurieWeiss.rateFunction β h`. -/
theorem tendsto_log_measureReal_magnetization_mem_div (β h : ℝ) {J : Set ℝ}
    (hJ : J ⊆ Icc (-1) 1) (hJi : J ⊆ closure (interior J)) :
    Tendsto (fun N : ℕ ↦ log ((curieWeiss N β h).real {x | magnetization x ∈ J}) / N) atTop
      (𝓝 (-sInf (rateFunction β h '' J))) := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp
  have hint : (interior J).Nonempty := closure_nonempty_iff.1 (hne.mono hJi)
  rw [sInf_rateFunction_image β h hJ hne, neg_sub]
  refine ((tendsto_log_sum_exp_neg_energy_div β h hJ hJi).sub
    (tendsto_log_partitionFunction_div β h)).congr' ?_
  obtain ⟨m, hm⟩ := hint
  filter_upwards [eventually_le_log_sum_exp_neg_energy_div β h hJ hm] with N hN
  rw [measureReal_magnetization_mem, ← sum_exp_neg_energy_magnetization_mem (N := N) β h J,
    log_div hN.1.ne' (partitionFunction_pos N β h).ne', sub_div]

/-- **Large deviations of the magnetisation on intervals**: for an interval `J ⊆ [-1, 1]` with
nonempty interior (closed, open or half-open), `(1 / N) log P(m_N ∈ J) → -inf_J I_{β,h}`. -/
theorem tendsto_log_measureReal_magnetization_mem_div_of_ordConnected (β h : ℝ) {J : Set ℝ}
    (hJ : J ⊆ Icc (-1) 1) (hJc : J.OrdConnected) (hint : (interior J).Nonempty) :
    Tendsto (fun N : ℕ ↦ log ((curieWeiss N β h).real {x | magnetization x ∈ J}) / N) atTop
      (𝓝 (-sInf (rateFunction β h '' J))) := by
  refine tendsto_log_measureReal_magnetization_mem_div β h hJ ?_
  rw [(hJc.convex (𝕜 := ℝ)).closure_interior_eq_closure_of_nonempty_interior hint]
  exact subset_closure

/-- **Exponential upper bound for the law of the magnetisation**: if the rate function
`I_{β,h}` is at least `s` on `J ∩ [-1, 1]` and `r < s`, then for all large `N` the magnetisation
lies in `J` with probability at most `exp (-r N)`. The set `J` is arbitrary. -/
theorem eventually_measureReal_magnetization_mem_le_exp {β h r s : ℝ} {J : Set ℝ} (hrs : r < s)
    (hJ : ∀ m ∈ J ∩ Icc (-1) 1, s ≤ rateFunction β h m) :
    ∀ᶠ N : ℕ in atTop, (curieWeiss N β h).real {x | magnetization x ∈ J} ≤ exp (-(r * N)) := by
  set t := (r + s) / 2 with ht
  set O := {m | t < rateFunction β h m}
  -- since `|m_N| ≤ 1`, the event for `J` lies in the event for `O ∩ [-1, 1]`
  have hmono : ∀ N, (curieWeiss N β h).real {x | magnetization x ∈ J} ≤
      (curieWeiss N β h).real {x | magnetization x ∈ O ∩ Icc (-1) 1} := fun N ↦ by
    refine MeasureTheory.measureReal_mono fun x hx ↦ ?_
    have hx' : magnetization x ∈ Set.Icc (-1) 1 := abs_le.1 (abs_magnetization_le_one x)
    exact ⟨(show t < s by linarith).trans_le (hJ _ ⟨hx, hx'⟩), hx'⟩
  rcases (O ∩ Icc (-1) 1).eq_empty_or_nonempty with hK | hK
  · refine .of_forall fun N ↦ (hmono N).trans ?_
    rw [hK]
    simp [(exp_pos _).le]
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_rateFunction β h)
  have hKi : O ∩ Icc (-1) 1 ⊆ closure (interior (O ∩ Icc (-1) 1)) := by
    have hcl := hO.inter_closure (t := Ioo (-1 : ℝ) 1)
    rw [closure_Ioo (by norm_num)] at hcl
    exact hcl.trans (closure_mono ((hO.inter isOpen_Ioo).subset_interior_iff.2
      (inter_subset_inter_right _ Ioo_subset_Icc_self)))
  have hinf : t ≤ sInf (rateFunction β h '' (O ∩ Icc (-1) 1)) :=
    le_csInf (hK.image _) (forall_mem_image.2 fun m hm ↦ hm.1.le)
  filter_upwards [(tendsto_log_measureReal_magnetization_mem_div β h inter_subset_right
      hKi).eventually (gt_mem_nhds (show _ < -r by linarith)), eventually_gt_atTop 0]
    with N hN hN₀
  have := (div_lt_iff₀ (Nat.cast_pos.2 hN₀)).1 hN
  exact (hmono N).trans ((le_exp_log _).trans (exp_le_exp.2 (by linarith)))

end TauCeti.CurieWeiss
