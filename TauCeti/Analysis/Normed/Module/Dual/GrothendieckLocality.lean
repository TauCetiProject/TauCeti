/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck
import TauCeti.Analysis.Normed.Module.Dual.ClusterPt
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import Mathlib.Tactic.Positivity

/-!
# A sequential locality criterion for Grothendieck spaces

Goldstine approximation allows a bidual test on a sequence to be performed in a
subspace containing countably many test vectors. A weak-star cluster point of their
bidual evaluations gives the corresponding test in the subspace's bidual.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Lemma 1.30.
-/

public section

open Filter Topology NormedSpace

namespace TauCeti

/-- A seminormed space over a real-like field is Grothendieck if each sequence lies in a Grothendieck subspace.
This gives Lemma 1.30 in Pascal van den Bosch's thesis without requiring closedness. -/
theorem isGrothendieck_of_forall_seq_exists_submodule
    {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (h : ∀ x : ℕ → E, ∃ S : Submodule 𝕜 E, IsGrothendieck 𝕜 S ∧ ∀ n, x n ∈ S) :
    IsGrothendieck 𝕜 E := by
  rw [isGrothendieck_iff_forall_eval_tendsto_zero]
  intro f hf Φ
  have hApprox (n : ℕ) : ∃ x : E, ‖x‖ ≤ ‖Φ‖ ∧
      ∀ k : Fin (n + 1), ‖f k x - Φ (f k)‖ < 1 / (n + 1 : ℝ) := by
    refine StrongDual.exists_norm_le_and_forall_norm_sub_lt Φ (fun k : Fin (n + 1) => f k)
      (fun k => Φ (f k)) (fun k g => ?_) le_rfl (by positivity)
    have he (y : 𝕜) : g y = y * g 1 := by
      conv_lhs => rw [← mul_one y]
      exact g.map_smul y (1 : 𝕜)
    have hcomp : g.comp (f k) = g 1 • f k := by
      ext x
      rw [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, he (f k x), mul_comm]
    rw [hcomp, map_smul, smul_eq_mul, he (Φ (f k)), mul_comm]
  choose x hx hxe using hApprox
  obtain ⟨S, hS, hmem⟩ := h x
  let y (n : ℕ) : S := ⟨x n, hmem n⟩
  let g (k : ℕ) : StrongDual 𝕜 S := (f k).comp S.subtypeL
  have hgy (k : ℕ) : Tendsto (fun n => g k (y n)) atTop (𝓝 (Φ (f k))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ᶠ n in atTop, ‖g k (y n) - Φ (f k)‖ ≤ 1 / (n + 1 : ℝ) := by
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (hxe n ⟨k, Nat.lt_succ_of_le hn⟩).le
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : ∀ᶠ n in atTop, ‖inclusionInDoubleDual 𝕜 S (y n)‖ ≤ ‖Φ‖ :=
    Eventually.of_forall fun n => (double_dual_bound 𝕜 S (y n)).trans (hx n)
  obtain ⟨Ψ, _, hΨ⟩ := hy.exists_mapClusterPt_toWeakDual
  have he (k : ℕ) : Ψ (g k) = Φ (f k) := by
    have hc := hΨ.continuousAt_comp (WeakDual.continuous_eval continuous_id (g k)).continuousAt
    have hc' : MapClusterPt (Ψ (g k)) atTop (fun n => g k (y n)) := hc
    exact eq_of_nhds_neBot (hc'.neBot.mono (inf_le_inf_left _ (hgy k)))
  have ht := isGrothendieck_iff_forall_eval_tendsto_zero.1 hS g
    (fun z => hf z.val) Ψ
  simpa only [he] using ht

end TauCeti
