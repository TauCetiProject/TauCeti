/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.PureNash
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-player examples of pure Nash equilibria

`IsPureNashEquilibrium.cournot_iff` characterizes the equilibrium of the Cournot duopoly,
and `IsPureNashEquilibrium.not_matching_pennies` rules out pure equilibria in matching pennies.
-/

public section

namespace TauCeti.IsPureNashEquilibrium

/-- With quantities in `[0, 1]` and inverse demand `1 - s 0 - s 1`, both players produce
`1 / 3` at the unique pure equilibrium of the Cournot duopoly. -/
theorem cournot_iff (s : Fin 2 → ℝ) :
    IsPureNashEquilibrium (fun _ ↦ Set.Icc (0 : ℝ) 1)
      (fun i (q : Fin 2 → ℝ) ↦ q i * (1 - q 0 - q 1)) s ↔
      ∀ i, s i = 1 / 3 := by
  let b (i : Fin 2) := (1 - s (if i = 0 then 1 else 0)) / 2
  let u (i : Fin 2) (q : Fin 2 → ℝ) := q i * (1 - q 0 - q 1)
  have hpayoff : ∀ (i : Fin 2) (t : ℝ),
      u i (Function.update s i t) - u i s = (b i - s i) ^ 2 - (b i - t) ^ 2 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> intro t <;>
      simp only [u, b, ite_true, ite_eq_right h01.symm, Function.update_self,
        Function.update_of_ne h01, Function.update_of_ne h01.symm] <;> ring
  constructor
  · intro hs
    have hbest (i : Fin 2) : s i = b i := by
      have hj : s (if i = 0 then 1 else 0) ∈ Set.Icc (0 : ℝ) 1 :=
        hs.strategy_mem (if i = 0 then 1 else 0)
      have hb : b i ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> dsimp only [b] <;> linarith only [hj.1, hj.2]
      have hdev : u i (Function.update s i (b i)) ≤ u i s := hs.deviation_le hb
      nlinarith only [hdev, hpayoff i (b i), sq_nonneg (b i - s i)]
    have h₀ : s 0 = (1 - s 1) / 2 := hbest 0
    have h₁ : s 1 = (1 - s 0) / 2 := hbest 1
    exact Fin.forall_fin_two.mpr ⟨by linarith only [h₀, h₁], by linarith only [h₀, h₁]⟩
  · intro h
    refine isPureNashEquilibrium_iff.mpr ⟨fun i ↦ ?_, fun i t _ ↦ ?_⟩
    · norm_num [h i, Set.mem_Icc]
    · have hbi : b i = s i := by norm_num [b, h]
      have hdiff := hpayoff i t
      rw [hbi, sub_self] at hdiff
      nlinarith only [hdiff, sq_nonneg (s i - t)]

/-- There is no pure equilibrium in matching pennies: player `0` gains one unit on a
match and loses one unit otherwise, and player `1` gets the opposite payoff. The two
pure strategies are represented by `false` and `true`. -/
theorem not_matching_pennies (s : Fin 2 → Bool) :
    ¬ IsPureNashEquilibrium (fun _ ↦ Set.univ)
      (fun i (q : Fin 2 → Bool) ↦
        if i = 0 then (if q 0 = q 1 then (1 : ℝ) else -1) else
          (if q 0 = q 1 then -1 else 1)) s := by
  intro hs
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases h : s 0 = s 1
  · have hd := hs.deviation_le (i := 1) (t := !s 0) (Set.mem_univ _)
    norm_num [Function.update_of_ne h01, Function.update_self, h01.symm, h,
      (Bool.not_ne_self (s 0)).symm] at hd
  · have hd := hs.deviation_le (i := 0) (t := s 1) (Set.mem_univ _)
    norm_num [Function.update_of_ne h01.symm, Function.update_self, h] at hd

end TauCeti.IsPureNashEquilibrium
