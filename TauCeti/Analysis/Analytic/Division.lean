/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.NormalForm
import TauCeti.Analysis.Analytic.Order

/-!
# Division of analytic functions

If `f` and `g` are analytic on a set `U`, and `g` vanishes at each point of `U` to finite order, at
most the order of `f`, then `f = g • φ` with `φ` analytic on `U`
(`AnalyticOnNhd.exists_eventuallyEq_smul_of_analyticOrderAt_le`). The quotient `φ` is the
meromorphic normal form of `g⁻¹ • f`. It is nonzero exactly where the two orders agree.

If `U` is open and `‖f‖ ≤ ‖g‖` on `U`, the condition on the orders holds, and `‖φ‖ ≤ 1` on `U`
(`AnalyticOnNhd.exists_eqOn_smul_of_norm_le`).

When the orders of `f` and `g` agree at each point of `U`, `φ` has no zeros on `U`. The theorem
`TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq` in
`TauCeti/Analysis/Complex/DivisorFactorization.lean` applies this case to functions with equal
divisors. The argument by normal forms is due, for that case, to the authors of that file.
-/

public section

open Filter Topology

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Division of analytic functions.** Let `f` and `g` be analytic on `U`, with `g` of finite
order at each point of `U`, at most the order of `f`. Then `f = g • φ` near each point of `U`, with
`φ` analytic on `U`; and `φ` is nonzero exactly at the points of `U` where `f` and `g` have the same
order. -/
theorem AnalyticOnNhd.exists_eventuallyEq_smul_of_analyticOrderAt_le {f : 𝕜 → E} {g : 𝕜 → 𝕜}
    {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U)
    (hg' : ∀ z ∈ U, analyticOrderAt g z ≠ ⊤)
    (h : ∀ z ∈ U, analyticOrderAt g z ≤ analyticOrderAt f z) :
    ∃ φ : 𝕜 → E, AnalyticOnNhd 𝕜 φ U ∧ (∀ z ∈ U, f =ᶠ[𝓝 z] fun w ↦ g w • φ w) ∧
      ∀ z ∈ U, φ z ≠ 0 ↔ analyticOrderAt f z = analyticOrderAt g z := by
  have hm : MeromorphicOn (g⁻¹ • f) U := fun z hz ↦
    (hg z hz).meromorphicAt.inv.smul (hf z hz).meromorphicAt
  set φ := toMeromorphicNFOn (g⁻¹ • f) U
  have hφ : AnalyticOnNhd 𝕜 φ U := fun z hz ↦ by
    refine (meromorphicNFOn_toMeromorphicNFOn _ _ hz).meromorphicOrderAt_nonneg_iff_analyticAt.1 ?_
    rw [meromorphicOrderAt_toMeromorphicNFOn hm hz,
      meromorphicOrderAt_smul (hg z hz).meromorphicAt.inv (hf z hz).meromorphicAt,
      meromorphicOrderAt_inv, (hg z hz).meromorphicOrderAt_eq, (hf z hz).meromorphicOrderAt_eq]
    have hle := add_le_add_right (ENat.map_natCast_strictMono (α := ℤ).monotone (h z hz))
      (-(analyticOrderAt g z).map (Nat.cast : ℕ → ℤ))
    rwa [LinearOrderedAddCommGroupWithTop.neg_add_cancel_of_ne_top
      (ENat.map_eq_top_iff.not.2 (hg' z hz))] at hle
  have heq : ∀ z ∈ U, f =ᶠ[𝓝 z] fun w ↦ g w • φ w := fun z hz ↦ by
    refine ((hf z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hg z hz).smul (hφ z hz)).continuousAt).1 ?_
    have hg0 : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 :=
      (hg z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 ↦
        hg' z hz (analyticOrderAt_eq_top.2 h0)
    filter_upwards [hm.toMeromorphicNFOn_eq_self_on_nhdsNE hz, hg0] with w hw hw0
    have hw' : g w • φ w = g w • ((g w)⁻¹ • f w) := congrArg (g w • ·) hw
    exact (hw'.trans (smul_inv_smul₀ hw0 _)).symm
  refine ⟨φ, hφ, heq, fun z hz ↦ ?_⟩
  rw [analyticOrderAt_congr (heq z hz), analyticOrderAt_fun_smul (hg z hz) (hφ z hz),
    ← (hφ z hz).analyticOrderAt_eq_zero]
  refine ⟨fun h0 ↦ by rw [h0, add_zero], fun h0 ↦ ?_⟩
  exact le_antisymm ((ENat.add_le_add_iff_left (hg' z hz)).1 (by rw [h0, add_zero])) zero_le

/-- **Division of analytic functions, with a bound.** Let `f` and `g` be analytic on the open set
`U`, with `g` of finite order at each point of `U` and `‖f‖ ≤ ‖g‖` on `U`. Then `f = g • φ` on `U`
with `φ` analytic and `‖φ‖ ≤ 1`; and `φ` is nonzero exactly at the points of `U` where `f` and `g`
have the same order. -/
theorem AnalyticOnNhd.exists_eqOn_smul_of_norm_le {f : 𝕜 → E} {g : 𝕜 → 𝕜} {U : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U) (hU : IsOpen U)
    (hg' : ∀ z ∈ U, analyticOrderAt g z ≠ ⊤) (h : ∀ z ∈ U, ‖f z‖ ≤ ‖g z‖) :
    ∃ φ : 𝕜 → E, AnalyticOnNhd 𝕜 φ U ∧ (∀ z ∈ U, ‖φ z‖ ≤ 1) ∧ Set.EqOn f (fun z ↦ g z • φ z) U ∧
      ∀ z ∈ U, φ z ≠ 0 ↔ analyticOrderAt f z = analyticOrderAt g z := by
  obtain ⟨φ, hφ, heq, hφ0⟩ := hf.exists_eventuallyEq_smul_of_analyticOrderAt_le hg hg'
    fun z hz ↦ (hf z hz).analyticOrderAt_le_of_isBigO
      (.of_bound' (Filter.eventually_of_mem (hU.mem_nhds hz) h))
  refine ⟨φ, hφ, fun z hz ↦ ?_, fun z hz ↦ (heq z hz).eq_of_nhds, hφ0⟩
  -- off the zeros of `g` the bound follows by cancellation, and it extends to them by continuity
  have hg0 : ∀ᶠ w in 𝓝[≠] z, g w ≠ 0 :=
    (hg z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 ↦
      hg' z hz (analyticOrderAt_eq_top.2 h0)
  refine le_of_tendsto ((hφ z hz).continuousAt.norm.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {z}ᶜ))) ?_
  filter_upwards [hg0, nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hw0 hw
  have hle := h w hw
  rw [(heq w hw).eq_of_nhds, norm_smul] at hle
  exact le_of_mul_le_mul_left (by simpa using hle) (norm_pos_iff.2 hw0)
