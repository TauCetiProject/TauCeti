/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck.Basic
import TauCeti.Analysis.Normed.Module.Dual.ClusterPt
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import Mathlib.Tactic.Positivity

/-!
# A sequential locality criterion for Grothendieck spaces

To prove the Grothendieck property, it suffices to find a Grothendieck subspace containing
each given sequence. The subspace need not be closed. Goldstine approximation lets a bidual
test on a sequence be performed in a
subspace containing countably many test vectors. A weak-star cluster point of their
bidual evaluations gives the corresponding test in the subspace's bidual.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Lemma 1.30.
-/

public section

open Filter Topology NormedSpace

namespace TauCeti

/-- A seminormed space over a real-like field is Grothendieck if each sequence lies in a
Grothendieck subspace.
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
    have hg : g = g 1 • ContinuousLinearMap.id 𝕜 𝕜 :=
      ContinuousLinearMap.ext_ring (by simp)
    rw [hg, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, map_smul,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  choose x hx hxe using hApprox
  obtain ⟨S, hS, hmem⟩ := h x
  let y (n : ℕ) : S := ⟨x n, hmem n⟩
  let g (k : ℕ) : StrongDual 𝕜 S := (f k).comp S.subtypeL
  have hgy (k : ℕ) : Tendsto (fun n => g k (y n)) atTop (𝓝 (Φ (f k))) := by
    have hbound : ∀ᶠ n in atTop, ‖g k (y n) - Φ (f k)‖ ≤ 1 / (n + 1 : ℝ) := by
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (hxe n ⟨k, Nat.lt_succ_of_le hn⟩).le
    exact tendsto_sub_nhds_zero_iff.mp
      (squeeze_zero_norm' hbound tendsto_one_div_add_atTop_nhds_zero_nat)
  have hy : ∀ᶠ z in atTop.map y, ‖z‖ ≤ ‖Φ‖ := eventually_map.2 (.of_forall hx)
  obtain ⟨Ψ, _, hΨ⟩ := hy.exists_mapClusterPt_inclusionInDoubleDual (𝕜 := 𝕜)
  have he (k : ℕ) : Ψ (g k) = Φ (f k) :=
    hΨ.apply_eq_of_tendsto_inclusionInDoubleDual (g k) (tendsto_map'_iff.2 (hgy k))
  have ht := isGrothendieck_iff_forall_eval_tendsto_zero.1 hS g
    (fun z => hf z.val) Ψ
  simpa only [he] using ht

end TauCeti
