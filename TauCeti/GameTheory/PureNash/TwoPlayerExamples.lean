/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.PureNash
public import Mathlib.Analysis.Convex.Quasiconvex
import TauCeti.Analysis.Convex.Quasiconvex
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Two-player examples of pure Nash equilibria

`IsPureNashEquilibrium.cournot_iff` characterizes the equilibrium of the Cournot duopoly,
and `Set.Nontrivial.not_isPureNashEquilibrium_matchingPenniesPayoff` rules out pure equilibria in
matching pennies.

Cournot satisfies the existence hypotheses. Coordination has a diagonal of equilibria. In pursuit
on `[0, 1]` and matching pennies on `{0, 1} ⊆ ℝ`, continuity holds but quasiconcavity fails.

## References

* A. Ozdaglar, *Continuous and discontinuous games*, MIT 6.254, Lecture 6 (2010),
  §4, Example 3, pp. 6-7 and 6-8, for the coordination game.
-/

public section

open Function Set

namespace TauCeti

/-- Payoff from choosing `t` against `c` in the coordination game. -/
noncomputable def coordinationPayoff (c t : ℝ) : ℝ := t * c - t ^ 2 / 2

@[simp] theorem coordinationPayoff_apply (c t : ℝ) :
    coordinationPayoff c t = t * c - t ^ 2 / 2 := (rfl)

/-- The coordination payoff is strictly concave in the player's own strategy. -/
theorem strictConcaveOn_coordinationPayoff (c : ℝ) :
    StrictConcaveOn ℝ (Icc 0 1) (coordinationPayoff c) := by
  have h := ((LinearMap.mul ℝ ℝ c).concaveOn (convex_Icc 0 1)).sub_strictConvexOn
    (strictConvexOn_mul_norm_sq_add (convex_Icc 0 1) zero_lt_one 0)
  refine h.congr fun t _ ↦ ?_
  simp only [coordinationPayoff_apply, Pi.sub_apply, LinearMap.mul_apply', Real.norm_eq_abs, sq_abs]
  ring

/-- The unique best reply to a feasible opponent in the coordination game is to match. -/
theorem argmaxCorr_coordinationPayoff {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    argmaxCorr (fun _ : ℝ ↦ Icc (0 : ℝ) 1) coordinationPayoff c = {c} := by
  have hm : IsMaxOn (coordinationPayoff c) (Icc 0 1) c := by
    refine isMaxOn_iff.mpr fun t _ ↦ ?_
    simp only [coordinationPayoff_apply]
    linarith [sq_nonneg (t - c)]
  ext x
  rw [mem_argmaxCorr_iff, mem_singleton_iff]
  exact ⟨fun hx ↦ (strictConcaveOn_coordinationPayoff c).eq_of_isMaxOn hx.2 hm hx.1 hc,
    fun hx ↦ hx.symm ▸ And.intro hc hm⟩

/-- The Cournot payoff is twice a coordination payoff with a shifted target. -/
private theorem cournot_eq_two_mul_coordinationPayoff (c t : ℝ) :
    t * (1 - t - c) = 2 * coordinationPayoff ((1 - c) / 2) t := by
  rw [coordinationPayoff_apply]
  ring

/-- The unique Cournot best reply to an opponent producing `c ∈ [0, 1]` is `(1 - c)/2`. -/
theorem argmaxCorr_cournot {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    argmaxCorr (fun _ : ℝ ↦ Icc (0 : ℝ) 1) (fun c t ↦ t * (1 - t - c)) c = {(1 - c) / 2} := by
  have hb : (1 - c) / 2 ∈ Icc (0 : ℝ) 1 := by grind
  rw [← argmaxCorr_coordinationPayoff hb]
  simp only [argmaxCorr_def, cournot_eq_two_mul_coordinationPayoff,
    mul_le_mul_iff_right₀ zero_lt_two]

/-- With quantities in `[0, 1]` and inverse demand `1 - s 0 - s 1`, both players produce
`1 / 3` at the unique pure equilibrium of the Cournot duopoly. -/
theorem IsPureNashEquilibrium.cournot_iff (s : Fin 2 → ℝ) :
    IsPureNashEquilibrium (fun _ ↦ Set.Icc (0 : ℝ) 1)
      (fun i (q : Fin 2 → ℝ) ↦ q i * (1 - q 0 - q 1)) s ↔
      ∀ i, s i = 1 / 3 := by
  by_cases hs : ∀ i, s i ∈ Icc (0 : ℝ) 1
  · have hswap : (fun c t : ℝ ↦ t * (1 - c - t)) = fun c t ↦ t * (1 - t - c) :=
      funext fun c ↦ funext fun t ↦ congrArg (t * ·) (sub_right_comm 1 c t)
    simp only [isPureNashEquilibrium_fin_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      hswap, Fin.forall_fin_two]
    simp only [argmaxCorr_cournot (hs 1), argmaxCorr_cournot (hs 0), mem_singleton_iff]
    grind
  · exact iff_of_false (fun h ↦ hs h.strategy_mem) (fun h ↦ hs fun i ↦ by rw [h]; norm_num)

/-- The coordination equilibria form the entire diagonal of the unit square. -/
theorem IsPureNashEquilibrium.coordination_iff (s : Fin 2 → ℝ) :
    IsPureNashEquilibrium (fun _ ↦ Icc (0 : ℝ) 1)
      (fun i q ↦ q 0 * q 1 - q i ^ 2 / 2) s ↔ s 0 = s 1 ∧ s 0 ∈ Icc (0 : ℝ) 1 := by
  by_cases hs : ∀ i, s i ∈ Icc (0 : ℝ) 1
  · have hswap : (fun c t : ℝ ↦ c * t - t ^ 2 / 2) = coordinationPayoff := by
      funext c t
      rw [coordinationPayoff_apply, mul_comm]
    simp only [isPureNashEquilibrium_fin_two_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      hswap, ← coordinationPayoff_apply]
    rw [argmaxCorr_coordinationPayoff (hs 1), argmaxCorr_coordinationPayoff (hs 0)]
    simp [hs, eq_comm]
  · refine iff_of_false (fun h ↦ hs h.strategy_mem) (fun h ↦ hs ?_)
    rw [Fin.forall_fin_two, ← h.1]
    exact ⟨h.2, h.2⟩

/-- Both coordination payoffs are continuous on the full profile space. -/
theorem continuous_coordination (i : Fin 2) :
    Continuous fun q : Fin 2 → ℝ ↦ q 0 * q 1 - q i ^ 2 / 2 := by fun_prop

/-- Each coordination payoff is strictly concave in the player's own strategy. -/
theorem strictConcaveOn_coordination_update (i : Fin 2) (s : Fin 2 → ℝ) :
    StrictConcaveOn ℝ (Icc 0 1) fun t ↦
      update s i t 0 * update s i t 1 - update s i t i ^ 2 / 2 := by
  refine (strictConcaveOn_coordinationPayoff (s (1 - i))).congr fun t _ ↦ ?_
  fin_cases i <;> norm_num [update_apply, mul_comm]

/-- Each Cournot payoff is continuous on the full profile space. -/
theorem continuous_cournot (i : Fin 2) :
    Continuous fun s : Fin 2 → ℝ ↦ s i * (1 - s 0 - s 1) := by fun_prop

/-- Each Cournot payoff is concave in the firm's own quantity. -/
theorem concaveOn_cournot_update (i : Fin 2) (s : Fin 2 → ℝ) :
    ConcaveOn ℝ (Icc 0 1) fun t ↦ update s i t i * (1 - update s i t 0 - update s i t 1) := by
  have h := (strictConcaveOn_coordinationPayoff ((1 - s (1 - i)) / 2)).concaveOn.smul zero_le_two
  refine h.congr fun t _ ↦ ?_
  simp only [smul_eq_mul, ← cournot_eq_two_mul_coordinationPayoff]
  fin_cases i <;> norm_num [update_apply, sub_right_comm]

/-- The pursuer's unique best reply to a position in the unit interval is to match it. -/
theorem argmaxCorr_pursuit {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    argmaxCorr (fun _ : ℝ ↦ Icc (0 : ℝ) 1) (fun c t ↦ -(t - c) ^ 2) c = {c} := by
  have h (t : ℝ) : -(t - c) ^ 2 = 2 * coordinationPayoff c t - c ^ 2 := by
    rw [coordinationPayoff_apply]
    ring
  rw [← argmaxCorr_coordinationPayoff hc]
  simp only [argmaxCorr_def, h, sub_le_sub_iff_right, mul_le_mul_iff_right₀ zero_lt_two]

/-- The evader's best replies are the farther endpoint, or both endpoints in a tie. -/
theorem mem_argmaxCorr_evasion_iff (c x : ℝ) :
    x ∈ argmaxCorr (fun _ : ℝ ↦ Icc (0 : ℝ) 1) (fun c t ↦ (c - t) ^ 2) c ↔
      x = 0 ∧ 1 / 2 ≤ c ∨ x = 1 ∧ c ≤ 1 / 2 := by
  simp only [mem_argmaxCorr_iff, isMaxOn_iff, mem_Icc, sq_le_sq, abs_eq_max_neg]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, by grind⟩
  have h₀ := h 0 ⟨le_rfl, zero_le_one⟩
  have h₁ := h 1 ⟨zero_le_one, le_rfl⟩
  grind

/-- In pursuit, player zero minimizes the squared separation and player one maximizes it. -/
def pursuitPayoff (i : Fin 2) (q : Fin 2 → ℝ) : ℝ :=
  if i = 0 then -(q 0 - q 1) ^ 2 else (q 0 - q 1) ^ 2

@[simp] theorem pursuitPayoff_apply (i : Fin 2) (q : Fin 2 → ℝ) :
    pursuitPayoff i q = if i = 0 then -(q 0 - q 1) ^ 2 else (q 0 - q 1) ^ 2 := (rfl)

/-- Both pursuit payoffs are continuous on the full profile space. -/
theorem continuous_pursuitPayoff (i : Fin 2) : Continuous (pursuitPayoff i) := by
  rw [funext (pursuitPayoff_apply i)]
  split <;> fun_prop

/-- Against the midpoint the evader's payoff fails quasiconcavity. -/
theorem not_quasiconcaveOn_pursuitPayoff :
    ¬ QuasiconcaveOn ℝ (Icc 0 1) fun t ↦ pursuitPayoff 1 (update (fun _ ↦ 1 / 2) 1 t) := by
  intro h
  have hc := convex_iff_ordConnected.mp (h (1 / 4))
  have hm := hc.out (x := 0) (y := 1) (by norm_num) (by norm_num) (a := 1 / 2) (by norm_num)
  norm_num at hm

/-- Pursuit on the unit interval has no pure equilibrium, even allowing ties for the evader. -/
theorem not_isPureNashEquilibrium_pursuitPayoff (s : Fin 2 → ℝ) :
    ¬ IsPureNashEquilibrium (fun _ ↦ Icc (0 : ℝ) 1) pursuitPayoff s := by
  intro hs
  have h₁ := hs.strategy_mem 1
  simp only [isPureNashEquilibrium_fin_two_iff, pursuitPayoff_apply, ↓reduceIte,
    one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  rw [argmaxCorr_pursuit h₁, mem_singleton_iff, mem_argmaxCorr_evasion_iff] at hs
  grind

/-- Player zero wins one unit on a match and loses one otherwise. Player one gets the opposite. -/
noncomputable def matchingPenniesPayoff {α : Type*} [DecidableEq α] (i : Fin 2)
    (q : Fin 2 → α) : ℝ :=
  if i = 0 then (if q 0 = q 1 then 1 else -1) else (if q 0 = q 1 then -1 else 1)

@[simp] theorem matchingPenniesPayoff_apply {α : Type*} [DecidableEq α] (i : Fin 2)
    (q : Fin 2 → α) : matchingPenniesPayoff i q =
      if i = 0 then (if q 0 = q 1 then 1 else -1) else (if q 0 = q 1 then -1 else 1) := (rfl)

/-- Matching pennies has no pure equilibrium on any common set of at least two strategies, such as
`{0, 1} ⊆ ℝ`, which is nontrivial by `Set.nontrivial_pair`. -/
theorem _root_.Set.Nontrivial.not_isPureNashEquilibrium_matchingPenniesPayoff
    {α : Type*} [DecidableEq α] {S : Set α} (hS : S.Nontrivial) (s : Fin 2 → α) :
    ¬ IsPureNashEquilibrium (fun _ ↦ S) matchingPenniesPayoff s := by
  intro hs
  have hmatch := hs.deviation_le (i := 0) (t := s 1) (hs.strategy_mem 1)
  obtain ⟨t, ht, hne⟩ := hS.exists_ne (s 0)
  have hmiss := hs.deviation_le (i := 1) ht
  grind [matchingPenniesPayoff_apply, update_apply]

/-- The matching-pennies payoffs are continuous on the four feasible real profiles. -/
theorem continuousOn_matchingPenniesPayoff (i : Fin 2) :
    ContinuousOn (matchingPenniesPayoff i) (univ.pi fun _ ↦ ({0, 1} : Set ℝ)) :=
  (Set.Finite.pi fun _ ↦ toFinite _).continuousOn _

/-- In matching pennies on `{0, 1} ⊆ ℝ`, neither payoff is quasiconcave in the player's
own strategy, regardless of the opponent's strategy. -/
theorem not_quasiconcaveOn_matchingPenniesPayoff (i : Fin 2) (s : Fin 2 → ℝ) :
    ¬ QuasiconcaveOn ℝ ({0, 1} : Set ℝ) fun t ↦ matchingPenniesPayoff i (update s i t) :=
  (nontrivial_pair zero_ne_one).not_quasiconcaveOn_of_finite (toFinite _) _

end TauCeti
