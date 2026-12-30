/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Bowen.Basic
public import TauCeti.Dynamics.Expansive.Flow.Entropy
public import TauCeti.Dynamics.Flow.BowenProperty
public import TauCeti.Dynamics.Specification.Basic
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.BigOperators.Finset.PairwiseDisjoint
import TauCeti.Algebra.Order.Floor.Semiring
import TauCeti.Analysis.Asymptotics.ExpGrowth
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Basic
import TauCeti.Data.ENNReal.Mul
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Expansive.Flow.Pressure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Partition
import TauCeti.Order.Fin.Adjacent

/-!
# Uniform bounds for flow pressure sums under specification

Let `g` be a continuous real flow on a compact pseudometric space, `F` a continuous potential with
the flow Bowen property, and `P = flowTopologicalPressure g F`. Let `Z_t(ε)` be the continuous-orbit
pressure sum `Flow.flowPressureNetSum g F {p | dist p.1 p.2 ≤ ε} t`. Up to a constant factor the
growth of `Z_t(ε)` is exponential:

* if `g` has weak specification and `P < ∞`, then for every `ε > 0` there exists `C > 0`
  (depending on `ε`, independent of `t`) such that `Z_t(ε) ≤ C * exp (t * P)` for all `t ≥ 0`
  (`Flow.HasWeakSpecification.exists_flowPressureNetSum_le`);
* on a nonempty space, if the time-one map is entropy-expansive at a positive scale for the
  dynamical pseudometric `Flow.dynamicalPseudoMetricSpace g 1` (in particular, if `g` is
  Bowen–Walters expansive), then there exist `ε₀ > 0` and `C > 0` (independent of `t` and `ε`) such
  that `C⁻¹ * exp (t * P) ≤ Z_t(ε)` for all `t ≥ 0` and `0 < ε ≤ ε₀`
  (`Flow.exists_le_flowPressureNetSum_of_isEntropyExpansive` and
  `TauCeti.IsExpansiveFlow.exists_le_flowPressureNetSum`, in
  `TauCeti.Dynamics.Expansive.Flow.Pressure`).

Combining the two yields two-sided bounds: there exists `ε₀ > 0` such that for every `0 < ε ≤ ε₀`
there exists `C ≥ 1` (depending on `ε`, independent of `t`) with
`C⁻¹ * exp (t * P) ≤ Z_t(ε) ≤ C * exp (t * P)` for all `t ≥ 0`
(`Flow.exists_forall_flowPressureNetSum_mem_Icc_of_isEntropyExpansive` and
`TauCeti.IsExpansiveFlow.exists_forall_flowPressureNetSum_mem_Icc`). This is the flow counterpart
of `TauCeti.Dynamics.Entropy.Pressure.Specification` and a counting estimate in the proof of Bowen's
uniqueness criterion for equilibrium states of flows.

For the upper bound, weak specification glues `k` orbit segments of length `n` into an orbit of
length `(n + τ) * k`; discretizing the cumulative start times at a mesh `σ` where the flow moves
points by at most `ε / 3` codes the gluing offsets with a branching factor independent of `n` and
`k`.

## References

* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, §§4.1–4.2.
-/

public section

open Dynamics ExpGrowth Filter Set TauCeti
open scoped ENNReal

section Upper

variable {X : Type*} [PseudoMetricSpace X]

/-- Start times starting at `0` with consecutive step at least `n ≥ 0` are nonnegative. -/
private theorem start_nonneg {k : ℕ} {n : ℝ} (hn : 0 ≤ n) {start : Fin k → ℝ}
    (hzero : ∀ i, i.val = 0 → start i = 0)
    (hstep : ∀ i j, j.val = i.val + 1 → start i + n ≤ start j) (i : Fin k) :
    0 ≤ start i := by
  have h0 : start ⟨0, Nat.zero_lt_of_lt i.isLt⟩ = 0 := hzero _ rfl
  have hlo := Fin.zero_add_nsmul_le_apply_of_add_le (g := start) (c := n)
    (fun j hj ↦ hstep j ⟨j.val + 1, hj⟩ rfl) i
  rw [h0, zero_add, nsmul_eq_mul] at hlo
  exact (mul_nonneg (Nat.cast_nonneg _) hn).trans hlo

/-- Bounds on the start times of `k` segments of length `n` with consecutive gaps in `[0, τ]`. -/
private theorem start_nonneg_and_add_le {k : ℕ} {n τ : ℝ} (hn : 0 ≤ n) (hτ : 0 ≤ τ)
    {start : Fin k → ℝ} (hzero : ∀ i, i.val = 0 → start i = 0)
    (hstep : ∀ i j, j.val = i.val + 1 →
      start i + n ≤ start j ∧ start j ≤ start i + n + τ) :
    ∀ i : Fin k, 0 ≤ start i ∧ start i + n ≤ k * (n + τ) := by
  intro i
  have h0 : start ⟨0, Nat.zero_lt_of_lt i.isLt⟩ = 0 := hzero _ rfl
  have hhi : start i ≤ (i : ℕ) • (n + τ) := by
    have := Fin.apply_le_zero_add_nsmul_of_le_add (g := start) (c := n + τ)
      (fun j hj ↦ by have h2 := (hstep j ⟨j.val + 1, hj⟩ rfl).2; linarith) i
    rwa [h0, zero_add] at this
  rw [nsmul_eq_mul] at hhi
  refine ⟨start_nonneg hn hzero (fun a b hab ↦ (hstep a b hab).1) i, ?_⟩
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
  have hsum := TauCeti.intervalIntegral.sum_integral_le_of_nonneg (μ := MeasureTheory.volume)
    (f := fun u : ℝ ↦ F (g u y) + ‖F‖) (c := 0) (T := ((n + τ) * k : ℕ))
    (Nat.cast_nonneg _)
    (Filter.Eventually.of_forall fun u ↦ neg_le_iff_add_nonneg.1 (F.neg_norm_le_apply (g u y)))
    (hf.intervalIntegrable _ _)
    (a := start) (b := fun i ↦ start i + n)
    (fun i _ ↦ (hbnd i).1)
    (fun _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun i hi ↦ (hstep i ⟨i.val + 1, hi⟩ rfl).1)
    (fun i _ ↦ by simpa [mul_comm] using (hbnd i).2)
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

/-- Each entry of `startCode` for start times with upper gap bound `τ` lies below
`⌊τ / σ⌋₊ + 3`. -/
private theorem startCode_lt {k n τ : ℕ} {σ : ℝ} (hσ : 0 < σ) {start : Fin k → ℝ}
    (hstep : ∀ i j, j.val = i.val + 1 → start j ≤ start i + n + τ) (i : Fin k) :
    startCode ⌊(n : ℝ) / σ⌋₊ (fun j ↦ ⌊start j / σ⌋₊) i < ⌊(τ : ℝ) / σ⌋₊ + 3 := by
  unfold startCode
  split_ifs with h
  · let j : Fin k := ⟨i.val - 1, by omega⟩
    have hsi : start i / σ ≤ start j / σ + (n : ℝ) / σ + (τ : ℝ) / σ := by
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (hstep j i (by dsimp [j]; omega)) hσ.le
    have hqi : ⌊start i / σ⌋₊ ≤ ⌊start j / σ⌋₊ + ⌊(n : ℝ) / σ⌋₊ + ⌊(τ : ℝ) / σ⌋₊ + 2 := by
      calc ⌊start i / σ⌋₊
          ≤ ⌊start j / σ + (n : ℝ) / σ + (τ : ℝ) / σ⌋₊ := Nat.floor_mono hsi
        _ ≤ ⌊start j / σ + (n : ℝ) / σ⌋₊ + ⌊(τ : ℝ) / σ⌋₊ + 1 :=
            Nat.floor_add_le_floor_add_floor_add_one _ _
        _ ≤ ⌊start j / σ⌋₊ + ⌊(n : ℝ) / σ⌋₊ + 1 + ⌊(τ : ℝ) / σ⌋₊ + 1 := by
            gcongr; exact Nat.floor_add_le_floor_add_floor_add_one _ _
        _ = ⌊start j / σ⌋₊ + ⌊(n : ℝ) / σ⌋₊ + ⌊(τ : ℝ) / σ⌋₊ + 2 := by omega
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
  have hnonneg : ∀ i, 0 ≤ start i := start_nonneg (Nat.cast_nonneg n) hzero hstep
  have hnonneg' : ∀ i, 0 ≤ start' i := start_nonneg (Nat.cast_nonneg n) hzero' hstep'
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
        refine (Nat.le_floor_add (div_nonneg h0 hσ.le)
          (div_nonneg (Nat.cast_nonneg n) hσ.le)).trans ?_
        rw [← add_div]
        exact Nat.floor_mono (div_le_div_of_nonneg_right hs hσ.le)
      have h1 := hle_step (hnonneg j) (hstep j i (by dsimp [j]; omega))
      have h2 := hle_step (hnonneg' j) (hstep' j i (by dsimp [j]; omega))
      omega
  intro i
  have hfl : ⌊start i / σ⌋ = ⌊start' i / σ⌋ := by
    rw [← Int.natCast_floor_eq_floor (div_nonneg (hnonneg i) hσ.le),
      ← Int.natCast_floor_eq_floor (div_nonneg (hnonneg' i) hσ.le), hqeq i]
  have hlt : |start i / σ - start' i / σ| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
  rw [← sub_div, abs_div, abs_of_pos hσ, div_lt_one hσ] at hlt
  exact hlt.le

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
  have key {t₀ t : ℝ} {p w : X} (ht : 0 ≤ t ∧ t + n ≤ k * (n + τ)) (hdt : |t₀ - t| ≤ σ)
      (hp : ∀ u ∈ Icc (0 : ℝ) n, dist (g (t + u) w) (g u p) < δ)
      (hw : ∀ s ∈ Icc (0 : ℝ) (((n + τ) * k : ℕ) : ℝ), dist (g s w) (g s z) ≤ γ) :
      g t₀ z ∈ (g.flowBowenEntourage {p | dist p.1 p.2 ≤ ε} n).inv.ball p := by
    simp only [SetRel.mem_ball, SetRel.mem_inv, Flow.mem_flowBowenEntourage_iff, mem_ofPred_eq]
    intro u hu
    have h1 := hw (t + u) ⟨by linarith [ht.1, hu.1], by push_cast; linarith [ht.2, hu.2]⟩
    have h2 : g u (g t₀ z) = g (t₀ - t) (g (t + u) z) := by
      rw [← g.map_add, ← g.map_add]; congr 1; ring
    rw [h2, dist_comm]
    have h3 := hσ (t₀ - t) hdt (g (t + u) z)
    linarith [dist_triangle (g (t₀ - t) (g (t + u) z)) (g (t + u) z) (g u p),
      dist_triangle (g (t + u) z) (g (t + u) w) (g u p),
      dist_comm (g (t + u) z) (g (t + u) w), hp u hu]
  funext i
  have hσ0 : 0 ≤ σ := (abs_nonneg (start i - start' i)).trans (hdiff i)
  have hmem₁ := key (t₀ := start i) (hbnd i) (by simpa using hσ0) (hy i) hz
  have hmem₂ := key (t₀ := start i) (hbnd' i) (hdiff i) (hy' i) hz'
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
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ γ} (((n + τ) * k : ℕ) : ℝ) :=
  sum_le_of_pairwiseDisjoint_of_nonempty
    (fun x _ ↦ ⟨y x, by
      simp [SetRel.mem_ball, SetRel.mem_inv, Flow.mem_flowBowenEntourage_iff, hγ]⟩)
    (fun x hx x' hx' _ hz hz' ↦
      eq_of_flow_shadow_of_mem_ball g hαγε hσ hs (hQ x hx) (hQ x' hx')
        (hzero x hx) (hstep x hx) (hzero x' hx') (hstep x' hx') (hdiff x hx x' hx')
        (hsh x hx) (hsh x' hx') hz hz')
    (fun p ↦ ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..(((n + τ) * k : ℕ) : ℝ), F (g u p))))
    fun _ hs' ↦ g.sum_le_flowPressureNetSum F hs'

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
  simpa only [Finset.card_univ, Fintype.card_fin] using ENNReal.prod_ofReal_exp_le_pow_mul_of_sum_le
    (s := Finset.univ) (a := fun i ↦ ∫ u in (0 : ℝ)..n, F (g u (x i)))
    (c := K + τ * ‖F‖) (b := ∫ u in (0 : ℝ)..(((n + τ) * k : ℕ) : ℝ), F (g u y))
    (by
      simp only [Finset.card_univ, Fintype.card_fin]
      linarith)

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
  simpa only [Finset.card_range] using sum_pow_le_mul_of_fiber_bound
    (t := Finset.range (⌊(τ : ℝ) / σ⌋₊ + 3))
    (fun x ↦ ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..n, F (g u x))))
    (fun x ↦ ENNReal.ofReal (Real.exp (∫ u in (0 : ℝ)..(((n + τ) * k : ℕ) : ℝ), F (g u (y x)))))
    (fun x ↦ startCode ⌊(n : ℝ) / σ⌋₊ (fun j ↦ ⌊start x j / σ⌋₊))
    zero_le
    (fun x _ ↦ prod_ofReal_exp_le_of_flow_shadow g F hK (hzero x) (hstep x) (hsh x))
    (fun x _ i ↦ Finset.mem_range.2 (startCode_lt hσpos (fun i j hij ↦ (hstep x i j hij).2) i))
    fun _ _ ↦ sum_ofReal_exp_le_of_flow_shadow g F hγ hαγε hσ hs
      (fun _ hx ↦ Fintype.mem_piFinset.1 (Finset.mem_filter.1 hx).1)
      (fun x _ ↦ hzero x) (fun x _ ↦ hstep x)
      (fun x hx x' hx' ↦ abs_sub_le_of_startCode_eq hσpos
        (hzero x) (fun i j hij ↦ (hstep x i j hij).1)
        (hzero x') (fun i j hij ↦ (hstep x' i j hij).1)
        ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hx').2.symm))
      (fun x _ ↦ hsh x)

/-- Upper bound for flow pressure sums under weak specification at natural horizons. -/
private theorem exists_flowPressureNetSum_le_nat [CompactSpace X] {g : Flow ℝ X}
    (h : g.HasWeakSpecification) {F : C(X, ℝ)} (hF : HasFlowBowenProperty g F)
    (hP : flowTopologicalPressure g F ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ n : ℕ, g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} n ≤
      ENNReal.ofReal (C * Real.exp (n * (flowTopologicalPressure g F).toReal)) := by
  obtain ⟨ε₀, hε₀, K, -, hK⟩ := hasFlowBowenProperty_iff.1 hF
  set δ := min (ε / 3) ε₀
  have hδ : 0 < δ := lt_min (by linarith) hε₀
  obtain ⟨σ, hσpos, hσ⟩ := g.exists_pos_forall_abs_le_dist_apply_le (η := ε / 3) (by linarith)
  obtain ⟨τ₀, -, hglue⟩ := Flow.hasWeakSpecification_def.1 h δ hδ
  set τ : ℕ := ⌈τ₀⌉₊ + 1
  have hτ₀τ : τ₀ ≤ (τ : ℝ) := by
    push_cast [τ]; linarith [Nat.le_ceil τ₀]
  set P := (flowTopologicalPressure g F).toReal
  set c : ℝ := ((⌊(τ : ℝ) / σ⌋₊ + 3 : ℕ) : ℝ) * Real.exp (K + τ * ‖F‖)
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
  refine (le_ofReal_mul_exp_of_pow_le
    (u := fun m : ℕ ↦ g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε / 3} m)
    (P := P) (m := n + τ) (by positivity) hpow ?_).trans_eq ?_
  · have hmem : {p : X × X | dist p.1 p.2 ≤ ε / 3} ∈ uniformity X :=
      Metric.uniformity_basis_dist_le.mem_of_mem (by linarith)
    refine le_trans ?_ (EReal.le_coe_toReal hP)
    rw [g.flowTopologicalPressure_eq_iSup_expGrowthSup_flowPressureNetSum F]
    exact le_iSup₂_of_le _ hmem le_rfl
  · congr 1
    rw [mul_assoc c, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- **Upper bound for flow pressure sums under weak specification.** Let `g` be a continuous flow
with weak specification on a compact pseudometric space, and `F` a continuous potential with the
flow Bowen property and pressure `P < ∞`. For every `ε > 0` there exists `C > 0` (independent of
`t`) such that `g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t ≤ C * exp (t * P)` for all `t ≥ 0`.
-/
theorem Flow.HasWeakSpecification.exists_flowPressureNetSum_le [CompactSpace X] {g : Flow ℝ X}
    (h : g.HasWeakSpecification) {F : C(X, ℝ)} (hF : HasFlowBowenProperty g F)
    (hP : flowTopologicalPressure g F ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t ≤
        ENNReal.ofReal (C * Real.exp (t * (flowTopologicalPressure g F).toReal)) := by
  obtain ⟨C, hC, hnat⟩ := exists_flowPressureNetSum_le_nat h hF hP hε
  set P := (flowTopologicalPressure g F).toReal
  refine ⟨C * Real.exp (‖F‖ + |P|), by positivity, fun t ht ↦ ?_⟩
  have hround := ExpGrowth.le_exp_abs_mul_natCeil
    (f := fun s : ℝ ↦ g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} s) (K := ‖F‖)
    (fun _ _ _ hab ↦ g.flowPressureNetSum_le_mul_of_le F _ hab) ht
  rw [abs_norm] at hround
  have hexp : Real.exp (P * (⌈t⌉₊ : ℝ)) ≤ Real.exp |P| * Real.exp (P * t) := by
    simpa only [mul_one] using
      TauCeti.exp_mul_le_exp_abs_mul_mul_exp_of_abs_sub_le (c := P) (Nat.abs_ceil_sub_le ht)
  calc g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t
      ≤ ENNReal.ofReal (Real.exp ‖F‖) * g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} ⌈t⌉₊ :=
        hround
    _ ≤ ENNReal.ofReal (Real.exp ‖F‖) * ENNReal.ofReal (C * Real.exp ((⌈t⌉₊ : ℝ) * P)) := by
        gcongr; exact hnat ⌈t⌉₊
    _ ≤ ENNReal.ofReal (C * Real.exp (‖F‖ + |P|) * Real.exp (t * P)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_comm (⌈t⌉₊ : ℝ) P, mul_comm t P]
        calc Real.exp ‖F‖ * (C * Real.exp (P * (⌈t⌉₊ : ℝ)))
            ≤ Real.exp ‖F‖ * (C * (Real.exp |P| * Real.exp (P * t))) := by gcongr
          _ = C * Real.exp (‖F‖ + |P|) * Real.exp (P * t) := by rw [Real.exp_add]; ring

end Upper

section TwoSided

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X]

/-- **Uniform bounds for flow pressure sums from entropy-expansiveness of the time-one map.** Let
`g` be a continuous flow with weak specification on a compact pseudometric space whose time-one map
is entropy-expansive at scale `ε₁ > 0` for `Flow.dynamicalPseudoMetricSpace g 1`, and `F` a
continuous potential with the flow Bowen property and pressure `P`. There exists `ε₀ > 0` such that
for every `0 < ε ≤ ε₀` there exists `C ≥ 1` (independent of `t`) with
`g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t` in `[C⁻¹ * exp (t * P), C * exp (t * P)]` for all
`t ≥ 0`. -/
theorem Flow.exists_forall_flowPressureNetSum_mem_Icc_of_isEntropyExpansive (g : Flow ℝ X)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hexp : @IsEntropyExpansive X (g.dynamicalPseudoMetricSpace 1) (g 1) ε₁)
    (hspec : g.HasWeakSpecification) (F : C(X, ℝ)) (hF : HasFlowBowenProperty g F) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C ≥ 1, ∀ t : ℝ, 0 ≤ t →
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t ∈
        Icc (ENNReal.ofReal (C⁻¹ * Real.exp (t * (flowTopologicalPressure g F).toReal)))
          (ENNReal.ofReal (C * Real.exp (t * (flowTopologicalPressure g F).toReal))) := by
  have : Nonempty X := hspec.nonempty
  have hfin : coverEntropy (g 1) univ < ⊤ := by
    let := g.dynamicalPseudoMetricSpace 1
    exact hexp.coverEntropy_lt_top (g.continuous_toFun 1) hε₁
  have hP : flowTopologicalPressure g F ≠ ⊤ := fun htop ↦ by
    rw [flowTopologicalPressure_def] at htop
    exact hfin.ne ((topologicalPressure_continuousMap_eq_top_iff (g 1)
      ⟨flowTimeOnePotential g F, continuous_flowTimeOnePotential g F⟩).1 htop)
  obtain ⟨ε₀, hε₀, C₁, -, hlow⟩ :=
    g.exists_le_flowPressureNetSum_of_isEntropyExpansive hε₁ hexp F hF
  refine ⟨ε₀, hε₀, fun ε hε hle ↦ ?_⟩
  obtain ⟨C₂, _, hup⟩ := hspec.exists_flowPressureNetSum_le hF hP hε
  obtain ⟨C, hC, hIcc⟩ := ENNReal.exists_ge_one_forall_mem_Icc_of_le_mul_of_le
    (Z := fun t : {t : ℝ // 0 ≤ t} ↦ g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t.val)
    (g := fun t : {t : ℝ // 0 ≤ t} ↦ Real.exp (t.val * (flowTopologicalPressure g F).toReal))
    (fun _ ↦ (Real.exp_pos _).le)
    (fun t ↦ hlow ε hε hle t.val t.property)
    (fun t ↦ hup t.val t.property)
  exact ⟨C, hC, fun t ht ↦ hIcc ⟨t, ht⟩⟩

/-- **Uniform bounds for flow pressure sums of expansive flows.** Let `g` be a Bowen–Walters
expansive continuous flow with weak specification on a compact pseudometric space, and `F` a
continuous potential with the flow Bowen property and pressure `P`. There exists `ε₀ > 0` such that
for every `0 < ε ≤ ε₀` there exists `C ≥ 1` (independent of `t`) with
`g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t` in `[C⁻¹ * exp (t * P), C * exp (t * P)]` for all
`t ≥ 0`. -/
theorem TauCeti.IsExpansiveFlow.exists_forall_flowPressureNetSum_mem_Icc {g : Flow ℝ X}
    (h : IsExpansiveFlow g) (hspec : g.HasWeakSpecification) (F : C(X, ℝ))
    (hF : HasFlowBowenProperty g F) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ C ≥ 1, ∀ t : ℝ, 0 ≤ t →
      g.flowPressureNetSum F {p | dist p.1 p.2 ≤ ε} t ∈
        Icc (ENNReal.ofReal (C⁻¹ * Real.exp (t * (flowTopologicalPressure g F).toReal)))
          (ENNReal.ofReal (C * Real.exp (t * (flowTopologicalPressure g F).toReal))) := by
  obtain ⟨ε₁, hε₁, hexp⟩ := h.exists_isEntropyExpansive
  exact g.exists_forall_flowPressureNetSum_mem_Icc_of_isEntropyExpansive hε₁ (hexp 1) hspec F hF

end TwoSided
