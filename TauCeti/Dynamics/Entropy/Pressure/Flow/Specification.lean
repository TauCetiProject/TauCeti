/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.BirkhoffSum.BowenProperty
public import TauCeti.Dynamics.Entropy.Pressure.Flow.Bowen
public import TauCeti.Dynamics.Expansive.Flow.Basic
public import TauCeti.Dynamics.Flow.BowenProperty
public import TauCeti.Dynamics.Specification.Basic
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Expansive.Flow.Entropy
import TauCeti.Dynamics.Expansive.Pressure.EntropyExpansive

/-!
# Uniform bounds for flow pressure sums under specification

Let `g` be a continuous real flow on a compact pseudometric space, `F` a continuous potential with
the flow Bowen property, and `P` its flow topological pressure. Up to constant factors independent
of the time horizon `t ≥ 0`, the growth of `Flow.flowPressureNetSum g F {d ≤ ε} t` is exactly
`exp (t * P)`:

* if `g` has weak specification, then `flowPressureNetSum g F {d ≤ ε} t ≤ C * exp (t * P)` for
  every `ε > 0` and `t ≥ 0` (`Flow.HasWeakSpecification.exists_flowPressureNetSum_le`);
* if `g` is Bowen–Walters expansive (and the space is nonempty), then
  `exp (t * P) ≤ C * flowPressureNetSum g F {d ≤ ε} t` for every sufficiently small `ε > 0` and
  all `t ≥ 0` (`TauCeti.IsExpansiveFlow.exists_le_flowPressureNetSum`).

The lower bound transfers to the time-one map equipped with `Flow.dynamicalPseudoMetricSpace g 1`,
which is entropy-expansive (`TauCeti.IsExpansiveFlow.exists_isEntropyExpansive`), and applies
`TauCeti.IsEntropyExpansive.exists_le_pressureNetSum`. The upper bound follows the gluing argument
of `TauCeti.HasWeakSpecification.exists_pressureNetSum_le`, discretizing the real starting times of
glued orbit segments onto a fine grid whose mesh introduces an error absorbed into the Bowen ball
radius.

## Main results

* `Flow.flowBowenEntourage_natCast_eq_dynEntourage_le`,
  `Flow.flowBowenEntourage_natCast_eq_dynEntourage_lt`: comparison of continuous-orbit and
  time-one dynamical entourages at positive integer horizons.
* `Flow.pressureNetSum_timeOne_dynamicalDistance_eq`: equality of flow and time-one pressure sums
  at positive integer horizons.
* `TauCeti.HasFlowBowenProperty.hasBowenProperty_timeOne`: the time-one averaged potential inherits
  the discrete Bowen property for the dynamical distance.
* `TauCeti.IsExpansiveFlow.exists_le_flowPressureNetSum`: exponential lower bound on flow pressure
  sums for expansive flows.
* `Flow.HasWeakSpecification.exists_flowPressureNetSum_le`: exponential upper bound on flow
  pressure sums under weak specification.
* `TauCeti.IsExpansiveFlow.exists_forall_flowPressureNetSum_mem_Icc`: two-sided bound combining
  both.

## References

* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, Section 4.
-/

public section

open Dynamics ExpGrowth Filter Set TauCeti
open scoped ENNReal

namespace Flow

variable {X : Type*} [PseudoMetricSpace X] (g : Flow ℝ X)

/-- At a positive integer horizon `n`, the closed continuous-orbit Bowen entourage of radius
`ε ≥ 0` equals the `n`-step dynamical entourage of the time-one map for the closed ball of radius
`ε` in `g.dynamicalDistance 1`. -/
theorem flowBowenEntourage_natCast_eq_dynEntourage_le {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : 0 < n) :
    flowBowenEntourage g {p | dist p.1 p.2 ≤ ε} n =
      dynEntourage (g 1) {p | g.dynamicalDistance 1 p.1 p.2 ≤ ε} n := by
  ext ⟨x, y⟩
  simp only [mem_flowBowenEntourage_iff, mem_dynEntourage, mem_ofPred_eq,
    g.dynamicalDistance_le_iff hε, ← g.map_nsmul, nsmul_eq_mul, mul_one, ← g.map_add]
  refine ⟨fun h k hk s hs ↦ h (s + k) ⟨by linarith [hs.1], ?_⟩, fun h t ht ↦ ?_⟩
  · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    linarith [hs.2]
  · rcases ht.2.eq_or_lt with rfl | hlt
    · have := h (n - 1) (Nat.sub_lt hn one_pos) 1 ⟨zero_le_one, le_rfl⟩
      have heq : (1 : ℝ) + ↑(n - 1) = ↑n := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]; ring
      rwa [heq] at this
    · have hk : ⌊t⌋₊ < n := (Nat.floor_lt ht.1).2 hlt
      have hs : t - ⌊t⌋₊ ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.2 (Nat.floor_le ht.1), (sub_le_iff_le_add).2 (by
          rw [add_comm]; exact (Nat.lt_floor_add_one t).le)⟩
      simpa only [sub_add_cancel] using h ⌊t⌋₊ hk (t - ⌊t⌋₊) hs

/-- At a positive integer horizon `n`, the open continuous-orbit Bowen entourage of radius
`ε > 0` equals the `n`-step dynamical entourage of the time-one map for the open ball of radius
`ε` in `g.dynamicalDistance 1`. -/
theorem flowBowenEntourage_natCast_eq_dynEntourage_lt {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    flowBowenEntourage g {p | dist p.1 p.2 < ε} n =
      dynEntourage (g 1) {p | g.dynamicalDistance 1 p.1 p.2 < ε} n := by
  ext ⟨x, y⟩
  simp only [mem_flowBowenEntourage_iff, mem_dynEntourage, mem_ofPred_eq,
    g.dynamicalDistance_lt_iff hε, ← g.map_nsmul, nsmul_eq_mul, mul_one, ← g.map_add]
  refine ⟨fun h k hk s hs ↦ h (s + k) ⟨by linarith [hs.1], ?_⟩, fun h t ht ↦ ?_⟩
  · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    linarith [hs.2]
  · rcases ht.2.eq_or_lt with rfl | hlt
    · have := h (n - 1) (Nat.sub_lt hn one_pos) 1 ⟨zero_le_one, le_rfl⟩
      have heq : (1 : ℝ) + ↑(n - 1) = ↑n := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hn), Nat.cast_one]; ring
      rwa [heq] at this
    · have hk : ⌊t⌋₊ < n := (Nat.floor_lt ht.1).2 hlt
      have hs : t - ⌊t⌋₊ ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.2 (Nat.floor_le ht.1), (sub_le_iff_le_add).2 (by
          rw [add_comm]; exact (Nat.lt_floor_add_one t).le)⟩
      simpa only [sub_add_cancel] using h ⌊t⌋₊ hk (t - ⌊t⌋₊) hs

/-- At a positive integer horizon `n`, the flow pressure sum at the closed scale `ε ≥ 0` agrees
with the pressure sum of the time-one map for `flowTimeOnePotential` at the same scale in the
dynamical distance `g.dynamicalDistance 1`. -/
theorem pressureNetSum_timeOne_dynamicalDistance_eq (F : C(X, ℝ)) {ε : ℝ} (hε : 0 ≤ ε)
    {n : ℕ} (hn : 0 < n) :
    TauCeti.pressureNetSum (g 1) (flowTimeOnePotential g F)
        {p | g.dynamicalDistance 1 p.1 p.2 ≤ ε} n =
      flowPressureNetSum g F {p | dist p.1 p.2 ≤ ε} n := by
  simp only [TauCeti.pressureNetSum_def, flowPressureNetSum_def, IsDynNetIn, subset_univ, true_and,
    birkhoffSum_flowTimeOnePotential, g.flowBowenEntourage_natCast_eq_dynEntourage_le hε hn]

/-- On a compact space, for every `δ > 0` there is `η ∈ (0, 1]` such that shifting by any time in
`[-η, η]` moves every point by less than `δ`. -/
theorem exists_pos_le_one_forall_dist_apply_lt [CompactSpace X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ u ∈ Icc (-η) η, ∀ x : X, dist (g u x) x < δ := by
  have hcont : UniformContinuousOn (Function.uncurry g.toFun) (Icc (-1 : ℝ) 1 ×ˢ univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous g.cont'.continuousOn
  obtain ⟨r, hr, hr'⟩ := Metric.uniformContinuousOn_iff.1 hcont δ hδ
  refine ⟨min 1 (r / 2), ⟨by positivity, min_le_left _ _⟩, fun u hu x ↦ ?_⟩
  have hu1 : u ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hu.1, min_le_left (1 : ℝ) (r / 2)],
     by linarith [hu.2, min_le_left (1 : ℝ) (r / 2)]⟩
  have := hr' (u, x) ⟨hu1, mem_univ x⟩ (0, x) ⟨⟨by norm_num, by norm_num⟩, mem_univ x⟩
  simp only [Function.uncurry_apply_pair, g.map_zero_apply] at this
  refine this ?_
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
  exact (abs_le.2 hu).trans_lt (by linarith [min_le_right (1 : ℝ) (r / 2)])

end Flow

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- A potential with the flow Bowen property yields a time-one potential with the discrete Bowen
property for `Flow.dynamicalPseudoMetricSpace g 1`. -/
theorem HasFlowBowenProperty.hasBowenProperty_timeOne [CompactSpace X] {g : Flow ℝ X}
    {F : C(X, ℝ)} (hF : HasFlowBowenProperty g F) :
    @HasBowenProperty X (g.dynamicalPseudoMetricSpace 1) (g 1) (flowTimeOnePotential g F) := by
  obtain ⟨ε, hε, K, hK, h⟩ := hasFlowBowenProperty_iff.1 hF
  refine (@hasBowenProperty_iff X (g.dynamicalPseudoMetricSpace 1) (g 1) _).2
    ⟨ε, hε, K, hK, fun n x y hxy ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hK
  simp only [birkhoffSum_flowTimeOnePotential]
  refine h n.cast_nonneg fun t ht ↦ ?_
  have hmem : (x, y) ∈ dynEntourage (g 1) {p | g.dynamicalDistance 1 p.1 p.2 ≤ ε} n := by
    refine mem_dynEntourage.2 fun k hk ↦ ?_
    simpa only [mem_ofPred_eq, g.dist_dynamicalPseudoMetricSpace, abs_one] using hxy k hk
  rw [← g.flowBowenEntourage_natCast_eq_dynEntourage_le hε.le hn] at hmem
  exact g.mem_flowBowenEntourage_iff.1 hmem t ht

/-- **Exponential lower bound for flow pressure sums of expansive flows.** On a nonempty compact
space, for a Bowen–Walters expansive flow and a continuous potential with the flow Bowen property,
there are `ε₀ > 0` and `C > 0` such that `exp (t * P) ≤ C * Z_t(ε)` for every `0 < ε ≤ ε₀` and
every `t ≥ 0`. -/
theorem IsExpansiveFlow.exists_le_flowPressureNetSum [CompactSpace X] [Nonempty X] {g : Flow ℝ X}
    (h : IsExpansiveFlow g) (F : C(X, ℝ)) (hF : HasFlowBowenProperty g F) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (Real.exp (t * (flowTopologicalPressure g F).toReal)) ≤
        ENNReal.ofReal C * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t := by
  obtain ⟨εe, hεe, hexp⟩ := h.exists_isEntropyExpansive
  let G : C(X, ℝ) := ⟨flowTimeOnePotential g F, continuous_flowTimeOnePotential g F⟩
  obtain ⟨ε₀, hε₀, C₀, hC₀, hC₀'⟩ :=
    @IsEntropyExpansive.exists_le_pressureNetSum X (g.dynamicalPseudoMetricSpace 1) _
      (g 1) _ _ (hexp 1) hεe (g.continuous_toFun 1) G hF.hasBowenProperty_timeOne
  set P := (flowTopologicalPressure g F).toReal
  have hPeq : (@topologicalPressure X (g.dynamicalPseudoMetricSpace 1).toUniformSpace (g 1) G) =
      flowTopologicalPressure g F := by
    rw [flowTopologicalPressure_def]; rfl
  refine ⟨ε₀, hε₀, max 1 C₀ * Real.exp (|P| + ‖F‖), by positivity, fun ε hε hle t ht ↦ ?_⟩
  rcases lt_or_ge t 1 with ht1 | ht1
  · let x₀ : X := Classical.arbitrary X
    have hsum : ENNReal.ofReal (Real.exp (-‖F‖)) ≤
        g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t := by
      refine le_trans ?_ (g.sum_le_flowPressureNetSum F (s := {x₀}) (by simp))
      simp only [Finset.sum_singleton]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := t) (f := fun s ↦ F (g s x₀)) fun s _ ↦ F.norm_coe_le_norm _
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at hnorm
      nlinarith [norm_nonneg F, (abs_le.1 hnorm).1]
    calc ENNReal.ofReal (Real.exp (t * P))
        ≤ ENNReal.ofReal (Real.exp |P|) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 <| by
          nlinarith [le_abs_self P, abs_nonneg P])
      _ = ENNReal.ofReal (Real.exp (|P| + ‖F‖)) * ENNReal.ofReal (Real.exp (-‖F‖)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
      _ ≤ _ := (mul_le_mul_right hsum _).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left 1 C₀))) _)
  · set n := ⌊t⌋₊
    have hn : 0 < n := Nat.floor_pos.2 ht1
    have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
    have htn : t - n ≤ 1 := by linarith [Nat.lt_floor_add_one t]
    have hstep := hC₀' ε hε hle n
    rw [hPeq] at hstep
    have hdist_eq : {p : X × X | (letI := g.dynamicalPseudoMetricSpace 1; dist p.1 p.2 ≤ ε)} =
        {p : X × X | g.dynamicalDistance 1 p.1 p.2 ≤ ε} := by
      ext p; simp [g.dist_dynamicalPseudoMetricSpace]
    rw [hdist_eq, show (G : X → ℝ) = flowTimeOnePotential g F from rfl,
      g.pressureNetSum_timeOne_dynamicalDistance_eq F hε.le hn] at hstep
    have hmono := g.flowPressureNetSum_le_mul_of_le F {p | dist p.1 p.2 ≤ ε} hnt
    calc ENNReal.ofReal (Real.exp (t * P))
        ≤ ENNReal.ofReal (Real.exp |P|) * ENNReal.ofReal (Real.exp (n * P)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 <| by
            have : (t - n) * P ≤ |P| :=
              (mul_le_mul_of_nonneg_left (le_abs_self P) (sub_nonneg.2 hnt)).trans
                (by nlinarith [abs_nonneg P])
            linarith)
      _ ≤ ENNReal.ofReal (Real.exp |P|) * (ENNReal.ofReal C₀ *
            (ENNReal.ofReal (Real.exp ‖F‖) * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t)) := by
          gcongr
          refine hstep.trans (mul_le_mul_right (hmono.trans (mul_le_mul_left ?_ _)) _)
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [norm_nonneg F]))
      _ = ENNReal.ofReal (C₀ * Real.exp (|P| + ‖F‖)) *
            g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t := by
          rw [Real.exp_add, ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_mul (Real.exp_nonneg _)]; ring
      _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal <|
          mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (Real.exp_pos _).le) _

end TauCeti

namespace Flow

variable {X : Type*} [PseudoMetricSpace X]

/-- Monotonicity of a sequence indexed by `Fin k` whose adjacent steps are nonnegative. -/
private theorem le_of_forall_step_le {k : ℕ} {f : Fin k → ℝ}
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → f i ≤ f j)
    {i j : Fin k} (hij : i ≤ j) : f i ≤ f j := by
  obtain ⟨a, ha⟩ := i
  obtain ⟨b, hb⟩ := j
  have hgo : ∀ d : ℕ, ∀ (hd : a + d < k), f ⟨a, ha⟩ ≤ f ⟨a + d, hd⟩ := fun d ↦ by
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (hstep ⟨a + d, by omega⟩ ⟨a + d + 1, hd⟩ rfl)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ b from hij)
  exact hgo d hb

/-- The sum of integrals of a nonnegative continuous function over `k` disjoint intervals of length
`t ≥ 0` contained in `[0, T]` is at most its integral over `[0, T]`. -/
private theorem sum_intervalIntegral_nonneg_le_of_start {k : ℕ} {f : ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ u, 0 ≤ f u) {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T)
    {start : Fin k → ℝ} (h0 : ∀ i : Fin k, i.val = 0 → 0 ≤ start i)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → start i + t ≤ start j)
    (hend : ∀ i : Fin k, start i + t ≤ T) :
    ∑ i : Fin k, ∫ u in start i..(start i + t), f u ≤ ∫ u in (0 : ℝ)..T, f u := by
  induction k generalizing T with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg hT fun u _ ↦ hnn u
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    set last := start (Fin.last k)
    have hle : ∀ {i j : Fin (k + 1)}, i ≤ j → start i ≤ start j := fun hij ↦
      le_of_forall_step_le (f := start) (fun i j hij ↦ by linarith [hstep i j hij]) hij
    have hlast0 : 0 ≤ last :=
      (h0 ⟨0, Nat.succ_pos k⟩ rfl).trans
        (hle (i := ⟨0, Nat.succ_pos k⟩) (j := Fin.last k) (Fin.mk_le_mk.2 (Nat.zero_le _)))
    have hprev := ih hlast0 (start := fun i ↦ start i.castSucc)
      (fun i hi ↦ h0 i.castSucc hi)
      (fun i j hij ↦ hstep i.castSucc j.castSucc hij)
      (fun i ↦ by
        have hsucc : i.val + 1 < k + 1 := Nat.succ_lt_succ i.isLt
        exact (hstep i.castSucc ⟨i.val + 1, hsucc⟩ rfl).trans
          (hle (Fin.le_last ⟨i.val + 1, hsucc⟩)))
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf.intervalIntegrable (0 : ℝ) (last + t)) (hf.intervalIntegrable (last + t) T)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf.intervalIntegrable (0 : ℝ) last) (hf.intervalIntegrable last (last + t))).symm
    have htail : 0 ≤ ∫ u in (last + t)..T, f u :=
      intervalIntegral.integral_nonneg (hend (Fin.last k)) fun u _ ↦ hnn u
    linarith

/-- The sum of orbit integrals of `F` over `k` disjoint segments of length `t ≥ 0` contained in
`[0, T]` is at most the orbit integral over `[0, T]` plus `(T - k * t) * ‖F‖`. -/
private theorem sum_intervalIntegral_le_of_start [CompactSpace X] (g : Flow ℝ X) (F : C(X, ℝ))
    {k : ℕ} {t T : ℝ} (ht : 0 ≤ t) (hT : 0 ≤ T) {start : Fin k → ℝ}
    (h0 : ∀ i : Fin k, i.val = 0 → 0 ≤ start i)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → start i + t ≤ start j)
    (hend : ∀ i : Fin k, start i + t ≤ T) (y : X) :
    ∑ i : Fin k, (∫ u in (0 : ℝ)..t, F (g (start i + u) y)) ≤
      (∫ u in (0 : ℝ)..T, F (g u y)) + (T - k * t) * ‖F‖ := by
  have h := sum_intervalIntegral_nonneg_le_of_start (f := fun u ↦ F (g u y) + ‖F‖)
    (by fun_prop) (fun u ↦ neg_le_iff_add_nonneg.1 (F.neg_norm_le_apply _)) ht hT h0 hstep hend
  have hshift (i : Fin k) : (∫ u in start i..(start i + t), (F (g u y) + ‖F‖)) =
      (∫ u in (0 : ℝ)..t, F (g (start i + u) y)) + t * ‖F‖ := by
    have := intervalIntegral.integral_comp_add_left (fun u ↦ F (g u y) + ‖F‖) (start i)
      (a := 0) (b := t)
    rw [add_zero] at this
    rw [← this, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const]
    simp
  have htot : (∫ u in (0 : ℝ)..T, (F (g u y) + ‖F‖)) =
      (∫ u in (0 : ℝ)..T, F (g u y)) + T * ‖F‖ := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const]
    simp
  simp only [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, htot] at h
  linarith

/-- Reconstructing grid indices `q : Fin k → ℕ` from their initial differences. -/
private theorem eq_of_grid_code_eq {k b₀ : ℕ} {q q' : Fin k → ℕ}
    (hq0 : ∀ i : Fin k, i.val = 0 → q i = 0)
    (hq0' : ∀ i : Fin k, i.val = 0 → q' i = 0)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 → q i + b₀ ≤ q j)
    (hstep' : ∀ i j : Fin k, j.val = i.val + 1 → q' i + b₀ ≤ q' j)
    (hcode : ∀ i : Fin k,
      (if h : i.val = 0 then 0 else q i - (q ⟨i.val - 1, by omega⟩ + b₀)) =
      (if h : i.val = 0 then 0 else q' i - (q' ⟨i.val - 1, by omega⟩ + b₀))) : q = q' := by
  funext i
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => exact (hq0 ⟨0, hm⟩ rfl).trans (hq0' ⟨0, hm⟩ rfl).symm
  | succ m ih =>
    have hprev := ih (by omega)
    have hci := hcode ⟨m + 1, hm⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel] at hci
    have h1 := hstep ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
    have h2 := hstep' ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl
    rw [hprev] at h1 hci
    omega

/-- Upper bound on the difference of adjacent floor indices along glued orbit segments. -/
private theorem floor_grid_step_and_bound {k : ℕ} {t τ₀ η : ℝ} {M : ℕ}
    (hη : 0 < η) (ht : 0 ≤ t) (hM : τ₀ / η + 2 ≤ M) {start : Fin k → ℝ}
    (h0 : ∀ i : Fin k, i.val = 0 → start i = 0)
    (hstep : ∀ i j : Fin k, j.val = i.val + 1 →
      start i + t ≤ start j ∧ start j ≤ start i + t + τ₀) :
    let q (i : Fin k) : ℕ := ⌊start i / η⌋₊
    let b₀ : ℕ := ⌊t / η⌋₊
    (∀ i, 0 ≤ start i) ∧
    (∀ i, i.val = 0 → q i = 0) ∧
    (∀ i j, j.val = i.val + 1 → q i + b₀ ≤ q j) ∧
    ∀ i, (if h : i.val = 0 then 0 else q i - (q ⟨i.val - 1, by omega⟩ + b₀)) < M + 1 := by
  intro q b₀
  have hnn (i : Fin k) : 0 ≤ start i :=
    (by rw [h0 ⟨0, Nat.zero_lt_of_lt i.isLt⟩ rfl] : (0 : ℝ) ≤ start ⟨0, _⟩).trans
      (le_of_forall_step_le (fun a b hab ↦ by linarith [(hstep a b hab).1])
        (i := ⟨0, Nat.zero_lt_of_lt i.isLt⟩) (j := i) (Fin.mk_le_mk.2 (Nat.zero_le _)))
  have hqstep (i j : Fin k) (hij : j.val = i.val + 1) : q i + b₀ ≤ q j := by
    have h1 := (le_div_iff₀ hη).1 (Nat.floor_le (div_nonneg (hnn i) hη.le))
    have h2 := (le_div_iff₀ hη).1 (Nat.floor_le (div_nonneg ht hη.le))
    exact Nat.le_floor ((le_div_iff₀ hη).2 (by
      push_cast; linarith [(hstep i j hij).1]))
  refine ⟨hnn, fun i hi ↦ by simp [q, h0 i hi], hqstep, fun i ↦ ?_⟩
  split_ifs with hi
  · exact Nat.succ_pos M
  · set prev : Fin k := ⟨i.val - 1, by omega⟩
    have hs1 := (hstep prev i (by dsimp [prev]; omega)).2
    have hfl1 := Nat.lt_floor_add_one (start prev / η)
    have hfl2 := Nat.lt_floor_add_one (t / η)
    have hfl3 := Nat.floor_le (div_nonneg (hnn i) hη.le)
    have hdiv : start i / η ≤ start prev / η + t / η + τ₀ / η := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hs1 hη.le
    have hle : ((q i - (q prev + b₀) : ℕ) : ℝ) ≤ M := by
      rw [Nat.cast_sub (hqstep prev i (by dsimp [prev]; omega)), Nat.cast_add]
      linarith
    exact Nat.lt_succ_of_le (by exact_mod_cast hle)

private theorem eq_of_mem_inv_ball_grid {g : Flow ℝ X} {ε δ η τ₀ t : ℝ} {k : ℕ}
    (hδ : 2 * δ ≤ ε / 2) (hη : 0 < η)
    (hη_move : ∀ u ∈ Icc (-η) η, ∀ z : X, dist (g u z) z < δ)
    {s : Finset X}
    (hs : (s : Set X).PairwiseDisjoint
      fun x ↦ (g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} t).inv.ball x)
    {w₁ w₂ : Fin k → X} (hw₁ : ∀ i, w₁ i ∈ s) (hw₂ : ∀ i, w₂ i ∈ s)
    {y₁ y₂ z : X} {st₁ st₂ : Fin k → ℝ}
    (hnn₁ : ∀ i, 0 ≤ st₁ i) (hnn₂ : ∀ i, 0 ≤ st₂ i)
    (hend₁ : ∀ i, st₁ i + t ≤ k * (t + (τ₀ + 1)))
    (hend₂ : ∀ i, st₂ i + t ≤ k * (t + (τ₀ + 1)))
    (hsh₁ : ∀ i u, u ∈ Icc 0 t → dist (g (st₁ i + u) y₁) (g u (w₁ i)) < δ)
    (hsh₂ : ∀ i u, u ∈ Icc 0 t → dist (g (st₂ i + u) y₂) (g u (w₂ i)) < δ)
    (hq : ∀ i, ⌊st₁ i / η⌋₊ = ⌊st₂ i / η⌋₊)
    (hz₁ : z ∈ (g.flowBowenEntourage {r | dist r.1 r.2 ≤ ε / 2} (k * (t + (τ₀ + 1)))).inv.ball y₁)
    (hz₂ : z ∈ (g.flowBowenEntourage {r | dist r.1 r.2 ≤ ε / 2} (k * (t + (τ₀ + 1)))).inv.ball y₂) :
    w₁ = w₂ := by
  funext i; by_contra hne
  have hmem {w : Fin k → X} {y : X} {st : Fin k → ℝ} (hnn : 0 ≤ st i)
      (hend : st i + t ≤ k * (t + (τ₀ + 1)))
      (hsh : ∀ u, u ∈ Icc 0 t → dist (g (st i + u) y) (g u (w i)) < δ)
      (hzw : z ∈ (g.flowBowenEntourage {r | dist r.1 r.2 ≤ ε / 2}
        (k * (t + (τ₀ + 1)))).inv.ball y) :
      g (⌊st i / η⌋₊ * η) z ∈ (g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} t).inv.ball (w i) := by
    simp only [SetRel.mem_ball, SetRel.mem_inv, mem_flowBowenEntourage_iff, mem_ofPred_eq] at hzw ⊢
    intro u hu
    have h1 := (le_div_iff₀ hη).1 (Nat.floor_le (div_nonneg hnn hη.le))
    have h2 := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one (st i / η))
    set d := ⌊st i / η⌋₊ * η - st i
    have hdist := hzw (⌊st i / η⌋₊ * η + u)
      ⟨add_nonneg (mul_nonneg (Nat.cast_nonneg _) hη.le) hu.1, by linarith [hend, hu.2]⟩
    have hclose : dist (g (⌊st i / η⌋₊ * η + u) y) (g u (w i)) < ε / 2 := by
      rw [show ⌊st i / η⌋₊ * η + u = d + (st i + u) by dsimp [d]; ring, g.map_add]
      exact (dist_triangle _ (g (st i + u) y) _).trans_lt
        ((add_lt_add (hη_move d ⟨by linarith, by linarith⟩ _) (hsh u hu)).trans_le (by linarith))
    rw [← g.map_add, add_comm u]
    exact (dist_triangle_left (g u (w i)) _ (g (⌊st i / η⌋₊ * η + u) y)).trans (by linarith)
  exact Set.disjoint_left.1 (hs (hw₁ i) (hw₂ i) hne)
    (hmem (hnn₁ i) (hend₁ i) (hsh₁ i) hz₁) (hq i ▸ hmem (hnn₂ i) (hend₂ i) (hsh₂ i) hz₂)

/-- For a tuple of segments shadowed on a grid of mesh `η`, the shadowing points with a given
grid code are injective and form a `(k * (t + τ₀ + 1), ε / 2)`-net. -/
private theorem injOn_and_pairwiseDisjoint_of_grid_code [DecidableEq X] {g : Flow ℝ X}
    {ε δ η τ₀ t : ℝ} {k : ℕ}
    (hε : 0 < ε) (hδ : 2 * δ ≤ ε / 2) (hη : 0 < η) (ht : 0 ≤ t)
    (hη_move : ∀ u ∈ Icc (-η) η, ∀ z : X, dist (g u z) z < δ)
    {s : Finset X}
    (hs : (s : Set X).PairwiseDisjoint
      fun x ↦ (g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} t).inv.ball x)
    {y : (Fin k → X) → X} {start : (Fin k → X) → Fin k → ℝ}
    (h0 : ∀ x i, i.val = 0 → start x i = 0)
    (hstep : ∀ x i j, j.val = i.val + 1 →
      start x i + t ≤ start x j ∧ start x j ≤ start x i + t + τ₀)
    (hend : ∀ x i, start x i + t ≤ k * (t + (τ₀ + 1)))
    (hsh : ∀ x i u, u ∈ Icc 0 t → dist (g (start x i + u) (y x)) (g u (x i)) < δ)
    (h : Fin k → ℕ) :
    let q (x : Fin k → X) (i : Fin k) : ℕ := ⌊start x i / η⌋₊
    let b₀ : ℕ := ⌊t / η⌋₊
    let code (x : Fin k → X) (i : Fin k) : ℕ :=
      if i.val = 0 then 0 else q x i - (q x ⟨i.val - 1, by omega⟩ + b₀)
    let Q := (Fintype.piFinset fun _ : Fin k ↦ s).filter fun x ↦ code x = h
    (Q : Set (Fin k → X)).InjOn y ∧
    ((Q.image y : Finset X) : Set X).PairwiseDisjoint
      fun p ↦ (g.flowBowenEntourage {r | dist r.1 r.2 ≤ ε / 2}
        (k * (t + (τ₀ + 1)))).inv.ball p := by
  classical
  intro q b₀ code Q
  have hnn (x : Fin k → X) (i : Fin k) : 0 ≤ start x i :=
    (by rw [h0 x ⟨0, Nat.zero_lt_of_lt i.isLt⟩ rfl] : (0 : ℝ) ≤ start x ⟨0, _⟩).trans
      (le_of_forall_step_le (fun a b hab ↦ by linarith [(hstep x a b hab).1])
        (i := ⟨0, Nat.zero_lt_of_lt i.isLt⟩) (j := i) (Fin.mk_le_mk.2 (Nat.zero_le _)))
  have hqeq {x w : Fin k → X} (hx : x ∈ Q) (hw : w ∈ Q) : q x = q w := by
    have hqstep (v : Fin k → X) (i j : Fin k) (hij : j.val = i.val + 1) : q v i + b₀ ≤ q v j := by
      have h1 := (le_div_iff₀ hη).1 (Nat.floor_le (div_nonneg (hnn v i) hη.le))
      have h2 := (le_div_iff₀ hη).1 (Nat.floor_le (div_nonneg ht hη.le))
      exact Nat.le_floor ((le_div_iff₀ hη).2 (by push_cast; linarith [(hstep v i j hij).1]))
    exact eq_of_grid_code_eq (fun i hi ↦ by simp [q, h0 x i hi])
      (fun i hi ↦ by simp [q, h0 w i hi]) (hqstep x) (hqstep w)
      fun i ↦ congrFun ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hw).2.symm) i
  have hpair {x x' : Fin k → X} (hx : x ∈ Q) (hx' : x' ∈ Q) {z : X}
      (hz : z ∈ (g.flowBowenEntourage {r | dist r.1 r.2 ≤ ε / 2}
        (k * (t + (τ₀ + 1)))).inv.ball (y x))
      (hz' : z ∈ (g.flowBowenEntourage {r | dist r.1 r.2 ≤ ε / 2}
        (k * (t + (τ₀ + 1)))).inv.ball (y x')) : x = x' :=
    eq_of_mem_inv_ball_grid hδ hη hη_move hs
      (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hx).1)
      (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hx').1)
      (hnn x) (hnn x') (hend x) (hend x') (hsh x) (hsh x') (congrFun (hqeq hx hx')) hz hz'
  refine ⟨fun x hx x' hx' he ↦ ?_, ?_⟩
  · have hrefl (p : X) : p ∈ (g.flowBowenEntourage {r | dist r.1 r.2 ≤ ε / 2}
        (k * (t + (τ₀ + 1)))).inv.ball p := by
      simp only [SetRel.mem_ball, SetRel.mem_inv, mem_flowBowenEntourage_iff, mem_ofPred_eq,
        dist_self]
      exact fun _ _ ↦ by linarith
    exact hpair hx hx' (hrefl _) (he ▸ hrefl _)
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
    exact Set.disjoint_left.2 fun z hz hz' ↦ hne (congrArg y (hpair hx hx' hz hz'))

/-- **Gluing flow Bowen nets.** For a finite set `s` with pairwise disjoint closed `(t, ε)`-balls,
weak specification glues every `k`-tuple of points of `s` onto a single orbit of length
`k * (t + τ₀ + 1)`. -/
private theorem sum_pow_le_mul_flowPressureNetSum [CompactSpace X] {g : Flow ℝ X} (F : C(X, ℝ))
    {ε δ η τ₀ K t : ℝ} {M k : ℕ} (hε : 0 < ε) (hδ : 2 * δ ≤ ε / 2)
    (hη : 0 < η) (hτ₀ : 0 ≤ τ₀) (ht : 0 ≤ t)
    (hη_move : ∀ u ∈ Icc (-η) η, ∀ z : X, dist (g u z) z < δ)
    (hM : τ₀ / η + 2 ≤ M)
    (hB : ∀ (T : ℝ), 0 ≤ T → ∀ (x y : X),
      (∀ u ∈ Icc 0 T, dist (g u x) (g u y) ≤ δ) →
        |(∫ u in (0 : ℝ)..T, F (g u x)) - ∫ u in (0 : ℝ)..T, F (g u y)| ≤ K)
    (hglue : ∀ (x : Fin k → X), ∃ (y : X) (start : Fin k → ℝ),
      (∀ i, i.val = 0 → start i = 0) ∧
      (∀ i j, j.val = i.val + 1 →
        start i + t ≤ start j ∧ start j ≤ start i + t + τ₀) ∧
      ∀ i u, u ∈ Icc 0 t → dist (g (start i + u) y) (g u (x i)) < δ)
    {s : Finset X}
    (hs : (s : Set X).PairwiseDisjoint
      fun x ↦ (g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} t).inv.ball x) :
    (∑ x ∈ s, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..t, F (g u x)))) ^ k ≤
      (((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (K + (τ₀ + 1) * ‖F‖))) ^ k *
        g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 2} (k * (t + (τ₀ + 1))) := by
  classical
  set τ := τ₀ + 1
  choose y start h0 hstep hsh using hglue
  have hgrid (x : Fin k → X) := floor_grid_step_and_bound hη ht hM (h0 x) (hstep x)
  have : 0 ≤ τ := by linarith
  have hend (x : Fin k → X) (i : Fin k) : start x i + t ≤ k * (t + τ) := by
    have hle : ∀ m (hm : m < k), start x ⟨m, hm⟩ ≤ m * (t + τ₀) := fun m ↦ by
      induction m with
      | zero => intro hm; simp [h0 x ⟨0, hm⟩ rfl]
      | succ m ih =>
        intro hm
        have := (hstep x ⟨m, by omega⟩ ⟨m + 1, hm⟩ rfl).2
        push_cast; linarith [ih (by omega)]
    have hm : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    nlinarith [hle i.val i.isLt, hτ₀]
  let w (T : ℝ) (p : X) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..T, F (g u p)))
  have hw (x : Fin k → X) : ∏ i, w t (x i) ≤
      ENNReal.ofReal (Real.exp (K + τ * ‖F‖)) ^ k * w (k * (t + τ)) (y x) := by
    have hsum1 : ∑ i : Fin k, (∫ u in (0 : ℝ)..t, F (g u (x i))) ≤
        ∑ i : Fin k, ((∫ u in (0 : ℝ)..t, F (g (start x i + u) (y x))) + K) :=
      Finset.sum_le_sum fun i _ ↦ by
        have hcomp := hB t ht (x i) (g (start x i) (y x)) fun u hu ↦ by
          rw [← g.map_add, add_comm u, dist_comm]; exact (hsh x i u hu).le
        have heq : (∫ u in (0 : ℝ)..t, F (g u (g (start x i) (y x)))) =
            ∫ u in (0 : ℝ)..t, F (g (start x i + u) (y x)) :=
          intervalIntegral.integral_congr fun u _ ↦ by rw [← g.map_add, add_comm]
        rw [heq] at hcomp; linarith [le_of_abs_le hcomp]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum1
    have hsum2 := g.sum_intervalIntegral_le_of_start F ht (by positivity)
      (fun i hi ↦ by rw [h0 x i hi]) (fun i j hij ↦ (hstep x i j hij).1) (hend x) (y x)
    calc ∏ i, w t (x i)
        = ENNReal.ofReal (Real.exp (∑ i, ∫ u in (0 : ℝ)..t, F (g u (x i)))) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, Real.exp_sum]
      _ ≤ ENNReal.ofReal (Real.exp (k * (K + τ * ‖F‖) +
            ∫ u in (0 : ℝ)..(k * (t + τ)), F (g u (y x)))) := by gcongr; linarith
      _ = _ := by
          rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_natCast_mul,
            ENNReal.ofReal_pow (Real.exp_pos _).le]
  let code (x : Fin k → X) (i : Fin k) : ℕ :=
    if i.val = 0 then 0
    else ⌊start x i / η⌋₊ - (⌊start x ⟨i.val - 1, by omega⟩ / η⌋₊ + ⌊t / η⌋₊)
  let P : Finset (Fin k → X) := Fintype.piFinset fun _ ↦ s
  let codes : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.range (M + 1)
  have hmaps : ∀ x ∈ P, code x ∈ codes := fun x _ ↦
    Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 ((hgrid x).2.2.2 i)
  calc (∑ x ∈ s, w t x) ^ k = ∑ x ∈ P, ∏ i, w t (x i) := Finset.sum_pow' s _ k
    _ ≤ ∑ x ∈ P, ENNReal.ofReal (Real.exp (K + τ * ‖F‖)) ^ k * w (k * (t + τ)) (y x) :=
        Finset.sum_le_sum fun x _ ↦ hw x
    _ = ENNReal.ofReal (Real.exp (K + τ * ‖F‖)) ^ k *
          ∑ h ∈ codes, ∑ x ∈ P with code x = h, w (k * (t + τ)) (y x) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ENNReal.ofReal (Real.exp (K + τ * ‖F‖)) ^ k *
          ∑ _h ∈ codes, g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 2} (k * (t + τ)) := by
        gcongr with h _
        obtain ⟨hinj, hnet⟩ :=
          injOn_and_pairwiseDisjoint_of_grid_code hε hδ hη ht hη_move hs h0 hstep hend hsh h
        exact (Finset.sum_image (f := w (k * (t + τ))) hinj).symm.trans_le
          (g.sum_le_flowPressureNetSum F hnet)
    _ = _ := by
        rw [Finset.sum_const, Fintype.card_piFinset_const, Finset.card_range, nsmul_eq_mul,
          mul_pow, ← mul_assoc]
        push_cast; ring

/-- **Exponential upper bound for flow pressure sums under weak specification.** For a continuous
real flow with weak specification on a compact space, and a continuous potential `F` with the flow
Bowen property and finite pressure `P`, at every scale `ε > 0` there is `C > 0` such that
`flowPressureNetSum g F {d ≤ ε} t ≤ C * exp (t * P)` for all `t ≥ 0`. -/
theorem HasWeakSpecification.exists_flowPressureNetSum_le [CompactSpace X] {g : Flow ℝ X}
    (h : g.HasWeakSpecification) (F : C(X, ℝ)) (hF : HasFlowBowenProperty g F)
    (hP : flowTopologicalPressure g F ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t ≤
        ENNReal.ofReal (C * Real.exp (t * (flowTopologicalPressure g F).toReal)) := by
  have : Nonempty X := h.nonempty
  obtain ⟨ε₀, hε₀, K, -, hB⟩ := hasFlowBowenProperty_iff.1 hF
  set δ := min (ε / 4) (ε₀ / 2)
  have hδ : 0 < δ := by positivity
  obtain ⟨τ₀, hτ₀, hglue⟩ := hasWeakSpecification_def.1 h δ hδ
  obtain ⟨η, ⟨hη, -⟩, hη_move⟩ := g.exists_pos_le_one_forall_dist_apply_lt hδ
  set τ := τ₀ + 1
  set M := ⌈τ₀ / η⌉₊ + 2
  set P := (flowTopologicalPressure g F).toReal
  set c : ℝ := ((M + 1 : ℕ) : ℝ) * Real.exp (K + (τ + 1) * ‖F‖)
  have hc : 0 < c := by positivity
  refine ⟨c * Real.exp ((τ + 1) * |P|), by positivity, fun t ht ↦ ?_⟩
  set m : ℕ := ⌈t + τ⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.2 (by linarith)
  have hm_ge : t + τ ≤ m := Nat.le_ceil (t + τ)
  have hm_le : (m : ℝ) ≤ t + τ + 1 := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ t + τ)]
  refine (g.flowPressureNetSum_le_iff F).2 fun s hs ↦ ?_
  have hc_eq : ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (K + (τ + 1) * ‖F‖)) =
      ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hMle : τ₀ / η + 2 ≤ (M : ℝ) := by
    have hceil := Nat.le_ceil (τ₀ / η)
    push_cast [M]
    linarith
  have hpow (k : ℕ) :
      (∑ x ∈ s, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..t, F (g u x)))) ^ k ≤
        ENNReal.ofReal c ^ k *
          g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 2} (m * k : ℕ) := by
    have h1 := sum_pow_le_mul_flowPressureNetSum (g := g) F (k := k) (M := M) hε
      (by linarith [min_le_left (ε / 4) (ε₀ / 2)]) hη hτ₀ ht hη_move hMle
      (fun T hT x y hxy ↦ hB hT fun u hu ↦ (hxy u hu).trans
        (by linarith [min_le_right (ε / 4) (ε₀ / 2)]))
      (fun x ↦ hglue k x (fun _ ↦ t) (fun _ ↦ ht)) hs
    have h2 := g.flowPressureNetSum_le_mul_of_le F {p | dist p.1 p.2 ≤ ε / 2}
      (a := k * (t + τ)) (b := (m * k : ℕ)) (by push_cast; nlinarith)
    have h3 : ‖F‖ * ((m * k : ℕ) - k * (t + τ)) ≤ k * ‖F‖ := by
      have : ((m * k : ℕ) : ℝ) - (k : ℝ) * (t + τ) ≤ (k : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [norm_nonneg F]
    calc _ ≤ (((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (K + τ * ‖F‖))) ^ k *
            (ENNReal.ofReal (Real.exp (k * ‖F‖)) *
              g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 2} (m * k : ℕ)) :=
          h1.trans (mul_le_mul_right (h2.trans (mul_le_mul_left
            (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h3)) _)) _)
      _ = ENNReal.ofReal c ^ k *
            g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 2} (m * k : ℕ) := by
          rw [← hc_eq, mul_pow, mul_pow, mul_assoc ((M + 1 : ℕ) ^ k : ℝ≥0∞),
            mul_assoc ((M + 1 : ℕ) ^ k : ℝ≥0∞)]
          congr 1
          rw [← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul,
            ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
  have hgrowth : expGrowthSup (fun n : ℕ ↦ g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 2} n) ≤
      (P : EReal) := by
    refine le_trans ?_ (EReal.le_coe_toReal hP)
    rw [g.flowTopologicalPressure_eq_iSup_expGrowthSup_flowPressureNetSum F]
    exact le_iSup₂ (f := fun U (_ : U ∈ uniformity X) ↦
        expGrowthSup fun n : ℕ ↦ g.flowPressureNetSum F U n)
      {p | dist p.1 p.2 ≤ ε / 2} (Metric.uniformity_basis_dist_le.mem_of_mem (half_pos hε))
  refine (le_mul_exp_expGrowthSup
    (u := fun n : ℕ ↦ g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 2} n)
    (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top hm_pos.ne' hpow).trans ?_
  calc ENNReal.ofReal c * EReal.exp ((m : ℕ) *
        expGrowthSup fun n : ℕ ↦ g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 2} n)
      ≤ ENNReal.ofReal c * EReal.exp ((m : ℕ) * (P : EReal)) := by gcongr
    _ = ENNReal.ofReal (c * Real.exp ((m : ℝ) * P)) := by
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_mul hc.le]
    _ ≤ ENNReal.ofReal (c * Real.exp ((τ + 1) * |P|) * Real.exp (t * P)) := by
        rw [mul_assoc c, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc.le)
        nlinarith [le_abs_self P, abs_nonneg P]

end Flow

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- **Two-sided uniform bounds for flow pressure sums.** For an expansive flow with weak
specification on a compact space and a continuous potential with the flow Bowen property, at every
sufficiently small scale `ε > 0` the flow pressure sums lie between `C⁻¹ * exp (t * P)` and
`C * exp (t * P)` for all `t ≥ 0`. -/
theorem IsExpansiveFlow.exists_forall_flowPressureNetSum_mem_Icc {g : Flow ℝ X}
    (h : IsExpansiveFlow g) (hspec : g.HasWeakSpecification) (F : C(X, ℝ))
    (hF : HasFlowBowenProperty g F) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C ≥ 1, ∀ t : ℝ, 0 ≤ t →
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t ∈
        Icc (ENNReal.ofReal (C⁻¹ * Real.exp (t * (flowTopologicalPressure g F).toReal)))
          (ENNReal.ofReal (C * Real.exp (t * (flowTopologicalPressure g F).toReal))) := by
  have : Nonempty X := hspec.nonempty
  have hP : flowTopologicalPressure g F ≠ ⊤ := fun htop ↦ by
    rw [flowTopologicalPressure_def] at htop
    exact (h.coverEntropy_lt_top 1).ne
      ((topologicalPressure_continuousMap_eq_top_iff (g 1)
        ⟨flowTimeOnePotential g F, continuous_flowTimeOnePotential g F⟩).1 htop)
  obtain ⟨ε₀, hε₀, C₁, -, hlow⟩ := h.exists_le_flowPressureNetSum F hF
  refine ⟨ε₀, hε₀, fun ε hε hle ↦ ?_⟩
  obtain ⟨C₂, -, hup⟩ := hspec.exists_flowPressureNetSum_le F hF hP hε
  set C := max 1 (max C₁ C₂)
  have hC₀ : 0 < C := one_pos.trans_le (le_max_left _ _)
  refine ⟨C, le_max_left _ _, fun t ht ↦ ⟨?_, (hup t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  · rw [ENNReal.ofReal_mul (inv_pos.2 hC₀).le, ENNReal.ofReal_inv_of_pos hC₀,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hC₀).ne' ENNReal.ofReal_ne_top]
    exact (hlow ε hε hle t ht).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _))) _)
  · gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

end TauCeti
