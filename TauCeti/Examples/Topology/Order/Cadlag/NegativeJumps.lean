/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Order.Cadlag
public import TauCeti.Topology.Order.Cadlag.NegativeJumps
import TauCeti.Topology.Order.LeftRightLim

/-!
# Examples: negative jumps of càdlàg paths

The path `-1_{[1, ∞)}` is càdlàg with a negative jump at time `1`: its left limit is `0` and its
value at `1` is `-1`, and its last increment over the uniform grid `i / n`, `i ≤ n`, of `[0, 1]`
is `-1` for every `n > 0`. The path `1_{[1, ∞)}` has no negative jump in `(0, 1]` and satisfies the
grid criterion of `IsCadlag.forall_leftLim_le_iff_eventually` on `[0, 1]`.
-/

public section

open Filter Function Set
open scoped NNReal Topology

namespace TauCeti.Examples.CadlagNegativeJumps

/-- `-1_{[1, ∞)}` is càdlàg, fails the no-negative-jump condition on `(0, 1]`, and its last
increment over the uniform grid `i / n`, `i ≤ n`, of `[0, 1]` is `-1` for every `n > 0`. -/
example : IsCadlag (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (-1 : ℝ) else 0) ∧
    ¬ (∀ t ∈ Ioc (0 : ℝ≥0) 1,
      Function.leftLim (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (-1 : ℝ) else 0) t ≤
        (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (-1 : ℝ) else 0) t) ∧
    ∀ n : ℕ, 0 < n →
      (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (-1 : ℝ) else 0)
          (((n - 1 + 1 : ℕ) : ℝ≥0) / n) -
        (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (-1 : ℝ) else 0)
          (((n - 1 : ℕ) : ℝ≥0) / n) = -1 := by
  refine ⟨TauCeti.isCadlag_ite_le (1 : ℝ≥0) (-1) 0, fun h ↦ ?_, fun n hn ↦ ?_⟩
  · have h' := h 1 ⟨zero_lt_one, le_rfl⟩
    have hlim : Function.leftLim
        (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (-1 : ℝ) else 0) 1 = 0 := by
      have hnb : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
      simp
    rw [hlim] at h'
    norm_num at h'
  · have hn0 : (0 : ℝ≥0) < n := by exact_mod_cast hn
    have h1 : (((n - 1 + 1 : ℕ) : ℝ≥0) / n) = 1 := by
      rw [Nat.sub_add_cancel hn]
      exact div_self hn0.ne'
    have h2 : (((n - 1 : ℕ) : ℝ≥0) / n) < 1 := by
      rw [div_lt_one₀ hn0]
      exact_mod_cast (show n - 1 < n by omega)
    rw [h1]
    dsimp only
    rw [ite_eq_left le_rfl, ite_eq_right (not_le.mpr h2)]
    norm_num

/-- `1_{[1, ∞)}` is càdlàg, has no negative jump in `(0, 1]`, and satisfies the grid criterion on
the uniform grids `i / n`, `i ≤ n`, of `[0, 1]`. -/
example : IsCadlag (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) ∧
    (∀ t ∈ Ioc (0 : ℝ≥0) 1,
      Function.leftLim (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) t ≤
        (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) t) ∧
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i < n,
      -ε < (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) ((i + 1) / n : ℝ≥0) -
        (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) (i / n) := by
  have hf := TauCeti.isCadlag_ite_le (1 : ℝ≥0) (1 : ℝ) 0
  have hmono : Monotone (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) := by
    intro a b hab
    by_cases ha : (1 : ℝ≥0) ≤ a
    · have hb : (1 : ℝ≥0) ≤ b := ha.trans hab
      simp [ha, hb]
    · by_cases hb : (1 : ℝ≥0) ≤ b <;> simp [ha, hb]
  have hno : ∀ t ∈ Ioc (0 : ℝ≥0) 1,
      Function.leftLim (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) t ≤
        (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then (1 : ℝ) else 0) t :=
    fun _ _ ↦ hmono.leftLim_le le_rfl
  exact ⟨hf, hno, by
    have h := (hf.forall_leftLim_le_iff_eventually (N := 1)).mp (by simpa using hno)
    simpa using h⟩

end TauCeti.Examples.CadlagNegativeJumps
