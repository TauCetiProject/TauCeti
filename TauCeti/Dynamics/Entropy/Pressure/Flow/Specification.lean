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
the flow Bowen property, and `P = flowTopologicalPressure g F`. Let `Z_t(ε)` be the continuous-orbit
pressure sum `Flow.flowPressureNetSum g F {p | dist p.1 p.2 ≤ ε} t`. Up to a constant factor the
growth of `Z_t(ε)` is exactly exponential:

* if `g` has weak specification and `P < ∞`, then `Z_t(ε) ≤ C * exp (t * P)` for all `t ≥ 0` and
  every `ε > 0` (`Flow.HasWeakSpecification.exists_flowPressureNetSum_le`);
* if `g` is Bowen–Walters expansive, then `C⁻¹ * exp (t * P) ≤ Z_t(ε)` for all `t ≥ 0` and every
  sufficiently small `ε > 0`, without specification
  (`TauCeti.IsExpansiveFlow.exists_le_flowPressureNetSum`).

Combining the two yields two-sided uniform bounds
(`TauCeti.IsExpansiveFlow.exists_forall_flowPressureNetSum_mem_Icc`). This is the flow counterpart
of `TauCeti.Dynamics.Entropy.Pressure.Specification` and a counting estimate in the proof of Bowen's
uniqueness criterion for equilibrium states of flows.

For the lower bound, the time-one map is entropy-expansive for the dynamical distance
`Flow.dynamicalDistance g 1`, its pressure sums agree with the flow pressure sums at positive
integer horizons (`Flow.pressureNetSum_timeOne_dynamicalDistance_eq`), and `flowTimeOnePotential g`
applied to `F` has the discrete Bowen property for that distance
(`TauCeti.HasFlowBowenProperty.hasBowenProperty_flowTimeOnePotential`). For the upper bound,
weak specification glues `k` orbit segments of length `n` into an orbit of length `(n + τ) * k`;
discretizing the cumulative start times at a mesh `σ` where the flow moves points by at most `ε / 3`
codes the gluing offsets with a branching factor independent of `n` and `k`.

## References

* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, §§4.1–4.2.
-/

public section

open Dynamics ExpGrowth Filter Set
open scoped ENNReal

section TimeOne

variable {X : Type*} [PseudoMetricSpace X]

/-- At positive integer horizons, the pressure sums of the time-one map for the time-one potential
and the closed entourage of `Flow.dynamicalDistance g 1` equal the continuous-orbit flow pressure
sums at the same radius. -/
theorem Flow.pressureNetSum_timeOne_dynamicalDistance_eq (g : Flow ℝ X) (F : C(X, ℝ))
    {n : ℕ} (hn : 0 < n) (ε : ℝ) :
    TauCeti.pressureNetSum (g 1) (TauCeti.flowTimeOnePotential g F)
        {p | g.dynamicalDistance 1 p.1 p.2 ≤ ε} n =
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} n := by
  have hent := g.dynEntourage_dynamicalDistance_eq_flowBowenEntourage zero_le_one hn ε
  rw [mul_one] at hent
  simp only [TauCeti.pressureNetSum_def, Flow.flowPressureNetSum_def,
    TauCeti.birkhoffSum_flowTimeOnePotential, IsDynNetIn, subset_univ, true_and, hent]

/-- If a continuous potential has the flow Bowen property, its time-one integral has the discrete
Bowen property for the time-one map with the dynamical distance `Flow.dynamicalPseudoMetricSpace 1`.
-/
theorem TauCeti.HasFlowBowenProperty.hasBowenProperty_flowTimeOnePotential [CompactSpace X]
    {g : Flow ℝ X} {F : C(X, ℝ)} (hF : TauCeti.HasFlowBowenProperty g F) :
    @TauCeti.HasBowenProperty X (g.dynamicalPseudoMetricSpace 1) (g 1)
      (TauCeti.flowTimeOnePotential g F) := by
  obtain ⟨ε, hε, K, hK, h⟩ := TauCeti.hasFlowBowenProperty_iff.1 hF
  refine @TauCeti.hasBowenProperty_iff X (g.dynamicalPseudoMetricSpace 1) (g 1) _ |>.2
    ⟨ε, hε, K, hK, fun n x y hxy ↦ ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hK
  have hent := g.dynEntourage_dynamicalDistance_eq_flowBowenEntourage zero_le_one hn ε
  rw [mul_one] at hent
  have hmem : (x, y) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} n := by
    rw [← hent, mem_dynEntourage]
    intro k hk
    have := hxy k hk
    rw [g.dist_dynamicalPseudoMetricSpace 1, abs_one] at this
    exact this
  rw [TauCeti.birkhoffSum_flowTimeOnePotential, TauCeti.birkhoffSum_flowTimeOnePotential]
  exact h (Nat.cast_nonneg n) (g.mem_flowBowenEntourage_iff.1 hmem)

end TimeOne

section Lower

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- For `0 ≤ t ≤ 1`, the singleton `{x₀}` bounds `exp (t * P)` by `exp (|P| + ‖F‖)` times the flow
pressure sum at time `t`. -/
private theorem ofReal_exp_mul_le_of_le_one {g : Flow ℝ X} (F : C(X, ℝ)) {P ε t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (x₀ : X) :
    ENNReal.ofReal (Real.exp (t * P)) ≤
      ENNReal.ofReal (Real.exp (|P| + ‖F‖)) * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t := by
  have hsing : ENNReal.ofReal (Real.exp (∫ s in (0 : ℝ)..t, F (g s x₀))) ≤
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t := by
    simpa using g.sum_le_flowPressureNetSum F (U := {p | dist p.1 p.2 ≤ ε}) (t := t) (s := {x₀})
      (by simp)
  have hint : |∫ s in (0 : ℝ)..t, F (g s x₀)| ≤ ‖F‖ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      fun s _ ↦ F.norm_coe_le_norm (g s x₀)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at this
    exact this.trans (mul_le_of_le_one_right (norm_nonneg F) ht1)
  have hP : t * P ≤ |P| := (mul_le_mul_of_nonneg_left (le_abs_self P) ht).trans
    (mul_le_of_le_one_left (abs_nonneg P) ht1)
  refine le_trans ?_ (mul_le_mul_right hsing _)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [neg_le_of_abs_le hint]))

/-- **Lower bound for flow pressure sums of expansive flows.** Let `g` be a Bowen–Walters expansive
continuous flow on a nonempty compact pseudometric space, and `F` a continuous potential with the
flow Bowen property and pressure `P`. At every small scale `ε`, the continuous-orbit pressure sums
satisfy `exp (t * P) ≤ C * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t` for all `t ≥ 0`, with
`C` independent of `t` and `ε`. -/
theorem TauCeti.IsExpansiveFlow.exists_le_flowPressureNetSum [Nonempty X] {g : Flow ℝ X}
    (h : IsExpansiveFlow g) (F : C(X, ℝ)) (hF : HasFlowBowenProperty g F) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (Real.exp (t * (flowTopologicalPressure g F).toReal)) ≤
        ENNReal.ofReal C * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t := by
  obtain ⟨ε₁, hε₁, hexp⟩ := h.exists_isEntropyExpansive
  let F₁ : C(X, ℝ) := ⟨flowTimeOnePotential g F, continuous_flowTimeOnePotential g F⟩
  obtain ⟨ε₀, hε₀, C, hC, hlow⟩ :
      ∃ ε₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ ε₀ → ∀ n : ℕ,
        ENNReal.ofReal (Real.exp (n * (topologicalPressure (g 1) F₁).toReal)) ≤
          ENNReal.ofReal C *
            TauCeti.pressureNetSum (g 1) F₁ {p | g.dynamicalDistance 1 p.1 p.2 ≤ δ} n := by
    have hlow' := @IsEntropyExpansive.exists_le_pressureNetSum X (g.dynamicalPseudoMetricSpace 1)
      _ (g 1) _ ε₁ (hexp 1) hε₁ (g.continuous_toFun 1) F₁ hF.hasBowenProperty_flowTimeOnePotential
    simpa only [g.dist_dynamicalPseudoMetricSpace 1, abs_one] using hlow'
  set P := (flowTopologicalPressure g F).toReal
  have hPeq : (topologicalPressure (g 1) F₁).toReal = P := by
    simp only [P, flowTopologicalPressure_def]; rfl
  refine ⟨ε₀, hε₀, max C 1 * Real.exp (|P| + ‖F‖), by positivity, fun ε hε hle t ht ↦ ?_⟩
  rcases eq_or_ne ⌊t⌋₊ 0 with hfl | hfl
  · refine (ofReal_exp_mul_le_of_le_one (g := g) (ε := ε) F ht (Nat.floor_eq_zero.1 hfl).le
      (Classical.arbitrary X)).trans ?_
    exact mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right C 1))) _
  · have hn : 0 < ⌊t⌋₊ := Nat.pos_of_ne_zero hfl
    have hstep := hlow ε hε hle ⌊t⌋₊
    rw [hPeq, show (⇑F₁ : X → ℝ) = flowTimeOnePotential g F from rfl,
      g.pressureNetSum_timeOne_dynamicalDistance_eq F hn ε] at hstep
    have hlift := g.flowPressureNetSum_le_mul_of_le F {p | dist p.1 p.2 ≤ ε} (Nat.floor_le ht)
    have hsub : t - ⌊t⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one t]
    calc ENNReal.ofReal (Real.exp (t * P))
        = ENNReal.ofReal (Real.exp ((t - ⌊t⌋₊) * P)) * ENNReal.ofReal (Real.exp (⌊t⌋₊ * P)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      _ ≤ ENNReal.ofReal (Real.exp |P|) *
            (ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (‖F‖ * (t - ⌊t⌋₊))) *
              g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t)) := by
          refine mul_le_mul (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
            (hstep.trans (by gcongr)) zero_le zero_le
          exact (mul_le_mul_of_nonneg_left (le_abs_self P) (sub_nonneg.2 (Nat.floor_le ht))).trans
            (mul_le_of_le_one_left (abs_nonneg P) hsub)
      _ ≤ ENNReal.ofReal (max C 1 * Real.exp (|P| + ‖F‖)) *
            g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← ENNReal.ofReal_mul (by positivity)]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
          have hFC := Real.exp_le_exp.2 (mul_le_of_le_one_right (norm_nonneg F) hsub)
          calc Real.exp |P| * C * Real.exp (‖F‖ * (t - ⌊t⌋₊))
              ≤ Real.exp |P| * max C 1 * Real.exp ‖F‖ := by
                have := le_max_left C 1; gcongr
            _ = max C 1 * Real.exp (|P| + ‖F‖) := by rw [Real.exp_add]; ring

end Lower

section Upper

variable {X : Type*} [PseudoMetricSpace X]

/-- If `a i ≤ b i` and `b i ≤ a (i + 1)` for consecutive indices, then `b i ≤ a j` for `i < j`. -/
private theorem le_of_lt_of_step {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i ≤ b i)
    (hstep : ∀ i j, j.val = i.val + 1 → b i ≤ a j) {i j : Fin k} (hij : i < j) : b i ≤ a j := by
  induction d : j.val - i.val generalizing j with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · exact hstep i j (by omega)
    · let j' : Fin k := ⟨j.val - 1, by omega⟩
      exact ((ih (j := j') (by exact Fin.mk_lt_mk.2 (by omega)) (by dsimp [j']; omega)).trans
        (hab j')).trans (hstep j' j (by dsimp [j']; omega))

/-- The sum of the integrals of a nonnegative continuous function over pairwise nonoverlapping
subintervals of `[0, T]` is at most the integral over `[0, T]`. -/
private theorem sum_intervalIntegral_le_of_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ u, 0 ≤ f u) {k : ℕ} {a b : Fin k → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha0 : ∀ i, i.val = 0 → 0 ≤ a i) (hab : ∀ i, a i ≤ b i)
    (hstep : ∀ i j, j.val = i.val + 1 → b i ≤ a j) (hbT : ∀ i, b i ≤ T) :
    ∑ i : Fin k, ∫ u in a i..b i, f u ≤ ∫ u in 0..T, f u := by
  induction k generalizing T with
  | zero =>
    simpa using intervalIntegral.integral_nonneg hT fun u _ ↦ hf0 u
  | succ k ih =>
    have hsplit : (∑ i : Fin (k + 1), ∫ u in a i..b i, f u) =
        (∑ i : Fin k, ∫ u in a i.castSucc..b i.castSucc, f u) +
          ∫ u in a (Fin.last k)..b (Fin.last k), f u := Fin.sum_univ_castSucc _
    have ha_last : 0 ≤ a (Fin.last k) := by
      rcases k with _ | k
      · exact ha0 0 rfl
      · exact (ha0 0 rfl).trans
          ((hab 0).trans (le_of_lt_of_step hab hstep (Fin.mk_lt_mk.2 (Nat.succ_pos k))))
    have hprev : ∑ i : Fin k, ∫ u in a i.castSucc..b i.castSucc, f u ≤
        ∫ u in 0..a (Fin.last k), f u :=
      ih ha_last (fun i hi ↦ ha0 i.castSucc hi) (fun i ↦ hab i.castSucc)
        (fun i j hij ↦ hstep i.castSucc j.castSucc hij)
        fun i ↦ le_of_lt_of_step hab hstep (Fin.castSucc_lt_last i)
    rw [hsplit]
    calc _ ≤ (∫ u in 0..a (Fin.last k), f u) + ∫ u in a (Fin.last k)..b (Fin.last k), f u := by
          gcongr
      _ = ∫ u in 0..b (Fin.last k), f u :=
          intervalIntegral.integral_add_adjacent_intervals
            (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
      _ ≤ (∫ u in 0..b (Fin.last k), f u) + ∫ u in b (Fin.last k)..T, f u :=
          le_add_of_nonneg_right (intervalIntegral.integral_nonneg (hbT _) fun u _ ↦ hf0 u)
      _ = ∫ u in 0..T, f u :=
          intervalIntegral.integral_add_adjacent_intervals
            (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-- Bounds on the start times of `k` segments of length `n` with consecutive gaps in `[0, τ]`. -/
private theorem start_nonneg_and_add_le {k : ℕ} {n τ : ℝ} (hn : 0 ≤ n) (hτ : 0 ≤ τ)
    {start : Fin k → ℝ} (hzero : ∀ i, i.val = 0 → start i = 0)
    (hstep : ∀ i j, j.val = i.val + 1 →
      start i + n ≤ start j ∧ start j ≤ start i + n + τ) :
    ∀ i : Fin k, 0 ≤ start i ∧ start i + n ≤ k * (n + τ) := by
  have haux : ∀ i : Fin k, 0 ≤ start i ∧ start i ≤ i.val * (n + τ) := by
    intro i
    induction hm : i.val generalizing i with
    | zero =>
      rw [hzero i hm]
      simp
    | succ m ih =>
      let j : Fin k := ⟨m, by omega⟩
      obtain ⟨hj0, hjle⟩ := ih j rfl
      obtain ⟨hlo, hhi⟩ := hstep j i (by dsimp [j]; omega)
      refine ⟨by linarith, ?_⟩
      push_cast
      linarith
  intro i
  obtain ⟨hi0, hile⟩ := haux i
  refine ⟨hi0, ?_⟩
  have h1 : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  nlinarith

/-- The orbit integrals of `F` over `k` segments of length `n` with gaps in `[0, τ]` add up to at
most the orbit integral over `[0, (n + τ) * k]` plus `k * (τ * ‖F‖)`. -/
private theorem sum_intervalIntegral_start_le [CompactSpace X] (g : Flow ℝ X) (F : C(X, ℝ))
    {k n τ : ℕ} {start : Fin k → ℝ} (hzero : ∀ i, i.val = 0 → start i = 0)
    (hstep : ∀ i j, j.val = i.val + 1 →
      start i + n ≤ start j ∧ start j ≤ start i + n + τ) (y : X) :
    ∑ i : Fin k, ∫ u in (0 : ℝ)..n, F (g (start i + u) y) ≤
      (∫ u in (0 : ℝ)..(((n + τ) * k : ℕ) : ℝ), F (g u y)) + k * (τ * ‖F‖) := by
  have hbnd := start_nonneg_and_add_le (n := (n : ℝ)) (τ := (τ : ℝ))
    (Nat.cast_nonneg n) (Nat.cast_nonneg τ) hzero hstep
  have hf : Continuous fun u : ℝ ↦ F (g u y) + ‖F‖ :=
    (F.continuous.comp (g.continuous_eval_const y)).add continuous_const
  have hsum := sum_intervalIntegral_le_of_nonneg hf
    (fun u ↦ neg_le_iff_add_nonneg.1 (F.neg_norm_le_apply (g u y)))
    (a := start) (b := fun i ↦ start i + n) (T := ((n + τ) * k : ℕ))
    (Nat.cast_nonneg _)
    (fun i _ ↦ (hbnd i).1)
    (fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun i j hij ↦ (hstep i j hij).1)
    (fun i ↦ by simpa [mul_comm] using (hbnd i).2)
  have hshift (i : Fin k) : (∫ u in start i..(start i + n), (F (g u y) + ‖F‖)) =
      (∫ u in (0 : ℝ)..n, F (g (start i + u) y)) + n * ‖F‖ := by
    rw [intervalIntegral.integral_add (f := fun u ↦ F (g u y)) (g := fun _ ↦ ‖F‖)
      ((F.continuous.comp (g.continuous_eval_const y)).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
    congr 1
    simpa [add_comm] using (intervalIntegral.integral_comp_add_right
      (fun u ↦ F (g u y)) (start i) (a := (0 : ℝ)) (b := n)).symm
  simp only [hshift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [intervalIntegral.integral_add (f := fun u ↦ F (g u y)) (g := fun _ ↦ ‖F‖)
    ((F.continuous.comp (g.continuous_eval_const y)).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsum
  push_cast at hsum ⊢
  linarith

/-- Discretized gap code of a sequence of floored start times `q i = ⌊start i / σ⌋₊`. -/
private def startCode {k : ℕ} (a : ℕ) (q : Fin k → ℕ) : Fin k → ℕ :=
  fun i ↦ if h : 0 < i.val then q i - q ⟨i.val - 1, by omega⟩ - a else 0

/-- Each entry of `startCode` for start times with gaps in `[0, τ]` lies below `⌊τ / σ⌋₊ + 3`. -/
private theorem startCode_lt {k n τ : ℕ} {σ : ℝ} (hσ : 0 < σ) {start : Fin k → ℝ}
    (hstep : ∀ i j, j.val = i.val + 1 →
      start i + n ≤ start j ∧ start j ≤ start i + n + τ) (i : Fin k) :
    startCode ⌊(n : ℝ) / σ⌋₊ (fun j ↦ ⌊start j / σ⌋₊) i < ⌊(τ : ℝ) / σ⌋₊ + 3 := by
  unfold startCode
  split_ifs with h
  · let j : Fin k := ⟨i.val - 1, by omega⟩
    have hij := (hstep j i (by dsimp [j]; omega)).2
    have hsi : start i / σ ≤ start j / σ + n / σ + τ / σ := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hij hσ.le
    have hqi : ⌊start i / σ⌋₊ < ⌊start j / σ⌋₊ + ⌊(n : ℝ) / σ⌋₊ + ⌊(τ : ℝ) / σ⌋₊ + 3 := by
      by_cases hneg : start i / σ < 0
      · rw [Nat.floor_of_nonpos hneg.le]; omega
      · rw [Nat.floor_lt (not_lt.1 hneg)]
        have h1 := Nat.lt_floor_add_one (start j / σ)
        have h2 := Nat.lt_floor_add_one ((n : ℝ) / σ)
        have h3 := Nat.lt_floor_add_one ((τ : ℝ) / σ)
        push_cast
        linarith
    dsimp only [j] at hqi
    dsimp only
    omega
  · omega

/-- Two valid sequences of start times with the same `startCode` agree up to `σ` at every segment.
-/
private theorem abs_sub_le_of_startCode_eq {k n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {start start' : Fin k → ℝ}
    (hzero : ∀ i, i.val = 0 → start i = 0)
    (hstep : ∀ i j, j.val = i.val + 1 → start i + n ≤ start j)
    (hzero' : ∀ i, i.val = 0 → start' i = 0)
    (hstep' : ∀ i j, j.val = i.val + 1 → start' i + n ≤ start' j)
    (heq : startCode ⌊(n : ℝ) / σ⌋₊ (fun j ↦ ⌊start j / σ⌋₊) =
      startCode ⌊(n : ℝ) / σ⌋₊ (fun j ↦ ⌊start' j / σ⌋₊)) :
    ∀ i : Fin k, |start i - start' i| ≤ σ := by
  have hnonneg {s : Fin k → ℝ} (hz : ∀ i, i.val = 0 → s i = 0)
      (hs : ∀ i j, j.val = i.val + 1 → s i + n ≤ s j) (i : Fin k) : 0 ≤ s i := by
    induction hm : i.val generalizing i with
    | zero => rw [hz i hm]
    | succ m ih =>
      linarith [ih ⟨m, by omega⟩ rfl, hs ⟨m, by omega⟩ i (by dsimp; omega),
        Nat.cast_nonneg (α := ℝ) n]
  have hqeq (i : Fin k) : ⌊start i / σ⌋₊ = ⌊start' i / σ⌋₊ := by
    induction hm : i.val generalizing i with
    | zero => rw [hzero i hm, hzero' i hm]
    | succ m ih =>
      let j : Fin k := ⟨m, by omega⟩
      have hj := ih j rfl
      have hcode := congrFun heq i
      have hpos : 0 < i.val := by omega
      simp only [startCode, hpos, ↓reduceDIte,
        show (⟨i.val - 1, _⟩ : Fin k) = j by ext; dsimp [j]; omega] at hcode
      have hle_step {s : Fin k → ℝ} (h0 : 0 ≤ s j) (hs : s j + n ≤ s i) :
          ⌊s j / σ⌋₊ + ⌊(n : ℝ) / σ⌋₊ ≤ ⌊s i / σ⌋₊ := by
        refine Nat.le_floor ?_
        push_cast
        have h1 := Nat.floor_le (div_nonneg h0 hσ.le)
        have h2 := Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hσ.le)
        have h3 : (s j + n) / σ ≤ s i / σ := div_le_div_of_nonneg_right hs hσ.le
        rw [add_div] at h3
        linarith
      have h1 := hle_step (hnonneg hzero hstep j) (hstep j i (by dsimp [j]; omega))
      have h2 := hle_step (hnonneg hzero' hstep' j) (hstep' j i (by dsimp [j]; omega))
      omega
  intro i
  have h1 := Nat.floor_le (div_nonneg (hnonneg hzero hstep i) hσ.le)
  have h2 := Nat.lt_floor_add_one (start i / σ)
  have h3 := Nat.floor_le (div_nonneg (hnonneg hzero' hstep' i) hσ.le)
  have h4 := Nat.lt_floor_add_one (start' i / σ)
  have hq : (⌊start i / σ⌋₊ : ℝ) = ⌊start' i / σ⌋₊ := by exact_mod_cast hqeq i
  have hlow : -σ ≤ start i - start' i := by
    have : -1 ≤ start i / σ - start' i / σ := by linarith
    rw [← sub_div, le_div_iff₀ hσ] at this
    linarith
  have hhi : start i - start' i ≤ σ := by
    have : start i / σ - start' i / σ ≤ 1 := by linarith
    rw [← sub_div, div_le_iff₀ hσ] at this
    linarith
  exact abs_le.2 ⟨hlow, hhi⟩

/-- Two tuples of points of a flow `(n, ε)`-net must coincide if orbits `y`, `y'` `δ`-shadow them
with start times agreeing up to `σ` (where the flow moves points by at most `α`) and a common
point `z` lies in the `γ`-Bowen balls of both `y` and `y'` over `[0, (n + τ) * k]`, with
`α + γ + δ ≤ ε`. -/
private theorem eq_of_flow_shadow_of_mem_ball (g : Flow ℝ X) {α γ δ ε σ : ℝ}
    (hαγε : α + γ + δ ≤ ε) (hσ : ∀ u : ℝ, |u| ≤ σ → ∀ w : X, dist (g u w) w ≤ α)
    {n k τ : ℕ} {s : Set X}
    (hs : s.PairwiseDisjoint fun x ↦
      (g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} n).inv.ball x)
    {x x' : Fin k → X} (hx : ∀ i, x i ∈ s) (hx' : ∀ i, x' i ∈ s)
    {start start' : Fin k → ℝ}
    (hzero : ∀ i, i.val = 0 → start i = 0)
    (hstep : ∀ i j, j.val = i.val + 1 →
      start i + n ≤ start j ∧ start j ≤ start i + n + τ)
    (hzero' : ∀ i, i.val = 0 → start' i = 0)
    (hstep' : ∀ i j, j.val = i.val + 1 →
      start' i + n ≤ start' j ∧ start' j ≤ start' i + n + τ)
    (hdiff : ∀ i, |start i - start' i| ≤ σ) {y y' z : X}
    (hy : ∀ i, ∀ u ∈ Icc (0 : ℝ) n, dist (g (start i + u) y) (g u (x i)) < δ)
    (hy' : ∀ i, ∀ u ∈ Icc (0 : ℝ) n, dist (g (start' i + u) y') (g u (x' i)) < δ)
    (hz : z ∈ (g.flowBowenEntourage {p | dist p.1 p.2 ≤ γ} (((n + τ) * k : ℕ) : ℝ)).inv.ball y)
    (hz' : z ∈ (g.flowBowenEntourage {p | dist p.1 p.2 ≤ γ} (((n + τ) * k : ℕ) : ℝ)).inv.ball y') :
    x = x' := by
  have hbnd := start_nonneg_and_add_le (n := (n : ℝ)) (τ := (τ : ℝ))
    (Nat.cast_nonneg n) (Nat.cast_nonneg τ) hzero hstep
  have hbnd' := start_nonneg_and_add_le (n := (n : ℝ)) (τ := (τ : ℝ))
    (Nat.cast_nonneg n) (Nat.cast_nonneg τ) hzero' hstep'
  simp only [SetRel.mem_ball, SetRel.mem_inv, Flow.mem_flowBowenEntourage_iff, mem_ofPred_eq]
    at hz hz'
  funext i
  have hmem₁ : g (start i) z ∈ (g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} n).inv.ball (x i) := by
    simp only [SetRel.mem_ball, SetRel.mem_inv, Flow.mem_flowBowenEntourage_iff, mem_ofPred_eq]
    intro u hu
    rw [← g.map_add, add_comm u]
    have hα : 0 ≤ α := by
      simpa using hσ 0 (by simpa using (abs_nonneg (start i - start' i)).trans (hdiff i)) z
    have h1 := hz (start i + u) ⟨by linarith [(hbnd i).1, hu.1],
      by have := (hbnd i).2; push_cast; linarith [hu.2]⟩
    rw [dist_comm]
    linarith [dist_triangle (g (start i + u) z) (g (start i + u) y) (g u (x i)),
      dist_comm (g (start i + u) z) (g (start i + u) y), hy i u hu]
  have hmem₂ : g (start i) z ∈ (g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} n).inv.ball (x' i) := by
    simp only [SetRel.mem_ball, SetRel.mem_inv, Flow.mem_flowBowenEntourage_iff, mem_ofPred_eq]
    intro u hu
    have h1 := hz' (start' i + u) ⟨by linarith [(hbnd' i).1, hu.1],
      by have := (hbnd' i).2; push_cast; linarith [hu.2]⟩
    have h2 : g u (g (start i) z) = g (start i - start' i) (g (start' i + u) z) := by
      rw [← g.map_add, ← g.map_add]; congr 1; ring
    rw [h2, dist_comm]
    have h3 := hσ (start i - start' i) (hdiff i) (g (start' i + u) z)
    linarith [dist_triangle (g (start i - start' i) (g (start' i + u) z))
        (g (start' i + u) z) (g u (x' i)),
      dist_triangle (g (start' i + u) z) (g (start' i + u) y') (g u (x' i)),
      dist_comm (g (start' i + u) z) (g (start' i + u) y'), hy' i u hu]
  by_contra hne
  exact Set.disjoint_left.1 (hs (hx i) (hx' i) hne) hmem₁ hmem₂

/-- For shadowing orbits with start times agreeing up to `σ`, the weights over a fiber of tuples
add up to at most the flow pressure sum at time `(n + τ) * k` and radius `γ`. -/
private theorem sum_ofReal_exp_le_of_flow_shadow (g : Flow ℝ X) (F : C(X, ℝ))
    {α γ δ ε σ : ℝ} (hγ : 0 ≤ γ) (hαγε : α + γ + δ ≤ ε)
    (hσ : ∀ u : ℝ, |u| ≤ σ → ∀ w : X, dist (g u w) w ≤ α)
    {n k τ : ℕ} {s : Set X}
    (hs : s.PairwiseDisjoint fun x ↦
      (g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} n).inv.ball x)
    {Q : Finset (Fin k → X)} (hQ : ∀ x ∈ Q, ∀ i, x i ∈ s)
    {y : (Fin k → X) → X} {start : (Fin k → X) → Fin k → ℝ}
    (hzero : ∀ x ∈ Q, ∀ i, i.val = 0 → start x i = 0)
    (hstep : ∀ x ∈ Q, ∀ i j, j.val = i.val + 1 →
      start x i + n ≤ start x j ∧ start x j ≤ start x i + n + τ)
    (hdiff : ∀ x ∈ Q, ∀ x' ∈ Q, ∀ i, |start x i - start x' i| ≤ σ)
    (hsh : ∀ x ∈ Q, ∀ i, ∀ u ∈ Icc (0 : ℝ) n, dist (g (start x i + u) (y x)) (g u (x i)) < δ) :
    ∑ x ∈ Q, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..(((n + τ) * k : ℕ) : ℝ), F (g u (y x)))) ≤
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ γ} (((n + τ) * k : ℕ) : ℝ) := by
  classical
  have hsep {x x' : Fin k → X} (hx : x ∈ Q) (hx' : x' ∈ Q) {z : X} :=
    eq_of_flow_shadow_of_mem_ball (z := z) g hαγε hσ hs (hQ x hx) (hQ x' hx')
      (hzero x hx) (hstep x hx) (hzero x' hx') (hstep x' hx') (hdiff x hx x' hx')
      (hsh x hx) (hsh x' hx')
  have hinj : (Q : Set (Fin k → X)).InjOn y := by
    intro x hx x' hx' he
    have hmem (p : X) : p ∈ (g.flowBowenEntourage {p | dist p.1 p.2 ≤ γ}
        (((n + τ) * k : ℕ) : ℝ)).inv.ball p := by
      simp [SetRel.mem_ball, SetRel.mem_inv, Flow.mem_flowBowenEntourage_iff, hγ]
    exact hsep hx hx' (hmem _) (he ▸ hmem _)
  rw [← Finset.sum_image (f := fun p ↦ ENNReal.ofReal
    (Real.exp (∫ u in (0 : ℝ)..(((n + τ) * k : ℕ) : ℝ), F (g u p)))) hinj]
  refine g.sum_le_flowPressureNetSum F ?_
  rw [Finset.coe_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ hne
  exact Set.disjoint_left.2 fun z hz hz' ↦ hne (congrArg y (hsep hx hx' hz hz'))

/-- The product of the weights of `k` shadowed segments of length `n` is bounded by a constant
times the weight of the shadowing orbit over `[0, (n + τ) * k]`. -/
private theorem prod_ofReal_exp_le_of_flow_shadow [CompactSpace X] (g : Flow ℝ X) (F : C(X, ℝ))
    {δ K : ℝ} {n k τ : ℕ}
    (hK : ∀ x y : X, (∀ u ∈ Icc (0 : ℝ) n, dist (g u x) (g u y) ≤ δ) →
      (∫ u in (0 : ℝ)..n, F (g u x)) ≤ (∫ u in (0 : ℝ)..n, F (g u y)) + K)
    {start : Fin k → ℝ} (hzero : ∀ i, i.val = 0 → start i = 0)
    (hstep : ∀ i j, j.val = i.val + 1 → start i + n ≤ start j ∧ start j ≤ start i + n + τ)
    {x : Fin k → X} {y : X}
    (hsh : ∀ i, ∀ u ∈ Icc (0 : ℝ) n, dist (g (start i + u) y) (g u (x i)) < δ) :
    ∏ i, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..n, F (g u (x i)))) ≤
      ENNReal.ofReal (Real.exp (K + τ * ‖F‖)) ^ k *
        ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..(((n + τ) * k : ℕ) : ℝ), F (g u y))) := by
  have hle := sum_intervalIntegral_start_le g F hzero hstep y
  have hdist : ∑ i, ∫ u in (0 : ℝ)..n, F (g u (x i)) ≤
      ∑ i, ((∫ u in (0 : ℝ)..n, F (g (start i + u) y)) + K) :=
    Finset.sum_le_sum fun i _ ↦ by
      have h := hK (x i) (g (start i) y) fun u hu ↦ by
        rw [← g.map_add, add_comm u, dist_comm]; exact (hsh i u hu).le
      simpa only [← g.map_add, add_comm (start i)] using h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hdist
  calc ∏ i, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..n, F (g u (x i))))
      = ENNReal.ofReal (Real.exp (∑ i, ∫ u in (0 : ℝ)..n, F (g u (x i)))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, Real.exp_sum]
    _ ≤ ENNReal.ofReal (Real.exp (k * (K + τ * ‖F‖) +
          ∫ u in (0 : ℝ)..(((n + τ) * k : ℕ) : ℝ), F (g u y))) := by gcongr; linarith
    _ = _ := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_natCast_mul,
          ENNReal.ofReal_pow (Real.exp_pos _).le]

/-- Gluing `k` segments of length `n` from a flow `(n, ε)`-net bounds the `k`-th power of its
weighted sum by `((⌊τ / σ⌋₊ + 3) * exp (K + τ * ‖F‖)) ^ k` times the flow pressure sum at time
`(n + τ) * k` and radius `γ`. -/
private theorem sum_pow_le_mul_flowPressureNetSum [CompactSpace X] (g : Flow ℝ X) (F : C(X, ℝ))
    {α γ δ ε σ K : ℝ} (hγ : 0 ≤ γ) (hσpos : 0 < σ) (hαγε : α + γ + δ ≤ ε)
    (hσ : ∀ u : ℝ, |u| ≤ σ → ∀ w : X, dist (g u w) w ≤ α)
    {n k τ : ℕ}
    (hspec : ∀ x : Fin k → X, ∃ (y : X) (start : Fin k → ℝ),
      (∀ i, i.val = 0 → start i = 0) ∧
      (∀ i j, j.val = i.val + 1 → start i + n ≤ start j ∧ start j ≤ start i + n + τ) ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) n, dist (g (start i + u) y) (g u (x i)) < δ)
    (hK : ∀ x y : X, (∀ u ∈ Icc (0 : ℝ) n, dist (g u x) (g u y) ≤ δ) →
      (∫ u in (0 : ℝ)..n, F (g u x)) ≤ (∫ u in (0 : ℝ)..n, F (g u y)) + K)
    {s : Finset X}
    (hs : (s : Set X).PairwiseDisjoint fun x ↦
      (g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} n).inv.ball x) :
    (∑ x ∈ s, ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..n, F (g u x)))) ^ k ≤
      (((⌊(τ : ℝ) / σ⌋₊ + 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (K + τ * ‖F‖))) ^ k *
        g.flowPressureNetSum F {p | dist p.1 p.2 ≤ γ} (((n + τ) * k : ℕ) : ℝ) := by
  classical
  choose y start hzero hstep hsh using hspec
  let M : ℕ := ⌊(τ : ℝ) / σ⌋₊ + 3
  let code (x : Fin k → X) : Fin k → ℕ := startCode ⌊(n : ℝ) / σ⌋₊ (fun j ↦ ⌊start x j / σ⌋₊)
  let P : Finset (Fin k → X) := Fintype.piFinset fun _ ↦ s
  let w (t : ℝ) (x : X) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..t, F (g u x)))
  have hmaps : ∀ x ∈ P, code x ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.range M :=
    fun x _ ↦ Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (startCode_lt hσpos (hstep x) i)
  have hfiber (h : Fin k → ℕ) :
      ∑ x ∈ P with code x = h, w (((n + τ) * k : ℕ) : ℝ) (y x) ≤
        g.flowPressureNetSum F {p | dist p.1 p.2 ≤ γ} (((n + τ) * k : ℕ) : ℝ) :=
    sum_ofReal_exp_le_of_flow_shadow g F hγ hαγε hσ hs
      (fun _ hx ↦ Fintype.mem_piFinset.1 (Finset.mem_filter.1 hx).1)
      (fun x _ ↦ hzero x) (fun x _ ↦ hstep x)
      (fun x hx x' hx' ↦ abs_sub_le_of_startCode_eq hσpos
        (hzero x) (fun i j hij ↦ (hstep x i j hij).1)
        (hzero x') (fun i j hij ↦ (hstep x' i j hij).1)
        ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm))
      (fun x _ ↦ hsh x)
  calc (∑ x ∈ s, w n x) ^ k = ∑ x ∈ P, ∏ i, w n (x i) := Finset.sum_pow' s _ k
    _ ≤ ∑ x ∈ P, ENNReal.ofReal (Real.exp (K + τ * ‖F‖)) ^ k * w (((n + τ) * k : ℕ) : ℝ) (y x) :=
        Finset.sum_le_sum fun x _ ↦
          prod_ofReal_exp_le_of_flow_shadow g F hK (hzero x) (hstep x) (hsh x)
    _ = ENNReal.ofReal (Real.exp (K + τ * ‖F‖)) ^ k *
          ∑ h ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.range M,
            ∑ x ∈ P with code x = h, w (((n + τ) * k : ℕ) : ℝ) (y x) := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]
    _ ≤ ENNReal.ofReal (Real.exp (K + τ * ‖F‖)) ^ k *
          ∑ _h ∈ Fintype.piFinset fun _ : Fin k ↦ Finset.range M,
            g.flowPressureNetSum F {p | dist p.1 p.2 ≤ γ} (((n + τ) * k : ℕ) : ℝ) := by
        gcongr with h _; exact hfiber h
    _ = _ := by
        rw [Finset.sum_const, Fintype.card_piFinset_const, Finset.card_range, nsmul_eq_mul,
          mul_pow, ← mul_assoc]
        dsimp only [M]; push_cast; ring

/-- Upper bound for flow pressure sums under weak specification at natural horizons. -/
private theorem exists_flowPressureNetSum_le_nat [CompactSpace X] {g : Flow ℝ X}
    (h : g.HasWeakSpecification) {F : C(X, ℝ)} (hF : TauCeti.HasFlowBowenProperty g F)
    (hP : TauCeti.flowTopologicalPressure g F ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} n ≤
      ENNReal.ofReal (C * Real.exp (n * (TauCeti.flowTopologicalPressure g F).toReal)) := by
  obtain ⟨ε₀, hε₀, K, -, hK⟩ := TauCeti.hasFlowBowenProperty_iff.1 hF
  set δ := min (ε / 3) ε₀
  have hδ : 0 < δ := lt_min (by linarith) hε₀
  obtain ⟨σ, hσpos, hσ⟩ := g.exists_pos_forall_abs_le_dist_apply_le (η := ε / 3) (by linarith)
  obtain ⟨τ₀, -, hglue⟩ := Flow.hasWeakSpecification_def.1 h δ hδ
  set τ : ℕ := ⌈τ₀⌉₊ + 1
  have hτ₀τ : τ₀ ≤ (τ : ℝ) := by
    push_cast [τ]; linarith [Nat.le_ceil τ₀]
  set P := (TauCeti.flowTopologicalPressure g F).toReal
  set c : ℝ := ((⌊(τ : ℝ) / σ⌋₊ + 3 : ℕ) : ℝ) * Real.exp (K + τ * ‖F‖)
  have hc : 0 < c := by positivity
  refine ⟨c * Real.exp (τ * P), by positivity, fun n ↦
    (g.flowPressureNetSum_le_iff F).2 fun s hs ↦ ?_⟩
  have hc' : ((⌊(τ : ℝ) / σ⌋₊ + 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (K + τ * ‖F‖)) =
      ENNReal.ofReal c := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hpow (k : ℕ) := sum_pow_le_mul_flowPressureNetSum g F (α := ε / 3) (γ := ε / 3)
    (δ := δ) (ε := ε) (σ := σ) (K := K) (k := k) (τ := τ) (n := n)
    (by linarith) hσpos (by linarith [min_le_left (ε / 3) ε₀]) hσ
    (fun x ↦ by
      obtain ⟨y, start, hz, hst, hsh⟩ := hglue k x (fun _ ↦ n) (fun _ ↦ Nat.cast_nonneg n)
      exact ⟨y, start, hz, fun i j hij ↦ ⟨(hst i j hij).1, (hst i j hij).2.trans (by linarith)⟩,
        hsh⟩)
    (fun x y hxy ↦ by
      have := hK (Nat.cast_nonneg n) fun u hu ↦ (hxy u hu).trans (min_le_right _ _)
      linarith [le_of_abs_le this]) hs
  simp only [hc'] at hpow
  refine (le_mul_exp_expGrowthSup (u := fun m : ℕ ↦
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 3} m)
    (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top
    (by positivity : n + τ ≠ 0) hpow).trans ?_
  have hgrowth : expGrowthSup (fun m : ℕ ↦
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 3} m) ≤ (P : EReal) := by
    have hmem : {p : X × X | dist p.1 p.2 ≤ ε / 3} ∈ uniformity X :=
      Metric.uniformity_basis_dist_le.mem_of_mem (by linarith)
    refine le_trans ?_ (EReal.le_coe_toReal hP)
    rw [g.flowTopologicalPressure_eq_iSup_expGrowthSup_flowPressureNetSum F]
    exact le_iSup₂_of_le _ hmem le_rfl
  calc ENNReal.ofReal c * EReal.exp ((n + τ : ℕ) *
        expGrowthSup (fun m : ℕ ↦ g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 3} m))
      ≤ ENNReal.ofReal c * EReal.exp ((n + τ : ℕ) * (P : EReal)) := by gcongr
    _ = ENNReal.ofReal (c * Real.exp (τ * P) * Real.exp (n * P)) := by
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe, ← ENNReal.ofReal_mul hc.le,
          mul_assoc c, ← Real.exp_add]
        congr 3; push_cast; ring

/-- **Upper bound for flow pressure sums under weak specification.** Let `g` be a continuous flow
with weak specification on a compact pseudometric space, and `F` a continuous potential with the
flow Bowen property and pressure `P < ∞`. At every scale `ε > 0`, the continuous-orbit pressure
sums satisfy `g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t ≤ C * exp (t * P)` for all `t ≥ 0`,
with `C` independent of `t`. -/
theorem Flow.HasWeakSpecification.exists_flowPressureNetSum_le [CompactSpace X] {g : Flow ℝ X}
    (h : g.HasWeakSpecification) {F : C(X, ℝ)} (hF : TauCeti.HasFlowBowenProperty g F)
    (hP : TauCeti.flowTopologicalPressure g F ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t ≤
        ENNReal.ofReal (C * Real.exp (t * (TauCeti.flowTopologicalPressure g F).toReal)) := by
  obtain ⟨C, hC, hnat⟩ := exists_flowPressureNetSum_le_nat h hF hP hε
  set P := (TauCeti.flowTopologicalPressure g F).toReal
  refine ⟨C * Real.exp (‖F‖ + |P|), by positivity, fun t ht ↦ ?_⟩
  have hsub : (⌈t⌉₊ : ℝ) - t ≤ 1 := by linarith [Nat.ceil_lt_add_one ht]
  calc g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t
      ≤ ENNReal.ofReal (Real.exp (‖F‖ * ((⌈t⌉₊ : ℝ) - t))) *
          g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} ⌈t⌉₊ :=
        g.flowPressureNetSum_le_mul_of_le F _ (Nat.le_ceil t)
    _ ≤ ENNReal.ofReal (Real.exp (‖F‖ * ((⌈t⌉₊ : ℝ) - t))) *
          ENNReal.ofReal (C * Real.exp ((⌈t⌉₊ : ℝ) * P)) := by
        gcongr; exact hnat ⌈t⌉₊
    _ ≤ ENNReal.ofReal (C * Real.exp (‖F‖ + |P|) * Real.exp (t * P)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ‖F‖ * ((⌈t⌉₊ : ℝ) - t) ≤ ‖F‖ :=
          mul_le_of_le_one_right (norm_nonneg F) hsub
        have h2 : ((⌈t⌉₊ : ℝ) - t) * P ≤ |P| :=
          (mul_le_mul_of_nonneg_left (le_abs_self P) (sub_nonneg.2 (Nat.le_ceil t))).trans
            (mul_le_of_le_one_left (abs_nonneg P) hsub)
        rw [mul_left_comm _ C, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hC.le

end Upper

section TwoSided

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- **Uniform bounds for flow pressure sums of expansive flows.** Let `g` be a Bowen–Walters
expansive continuous flow with weak specification on a compact pseudometric space, and `F` a
continuous potential with the flow Bowen property and pressure `P`. At every small scale `ε`, the
continuous-orbit pressure sums `g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t` lie between
`C⁻¹ * exp (t * P)` and `C * exp (t * P)` for all `t ≥ 0`, with `C` independent of `t`. -/
theorem TauCeti.IsExpansiveFlow.exists_forall_flowPressureNetSum_mem_Icc {g : Flow ℝ X}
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
  obtain ⟨C₂, -, hup⟩ := hspec.exists_flowPressureNetSum_le hF hP hε
  let C := max 1 (max C₁ C₂)
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 < C := one_pos.trans_le hC
  refine ⟨C, hC, fun t ht ↦ ⟨?_, (hup t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩⟩
  · rw [ENNReal.ofReal_mul (inv_pos.2 hC₀).le, ENNReal.ofReal_inv_of_pos hC₀,
      ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hC₀).ne' ENNReal.ofReal_ne_top]
    refine (hlow ε hε hle t ht).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    exact (le_max_left _ _).trans (le_max_right _ _)
  · gcongr
    exact (le_max_right _ _).trans (le_max_right _ _)

end TwoSided
