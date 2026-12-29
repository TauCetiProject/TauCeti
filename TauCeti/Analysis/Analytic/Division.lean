/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Division of analytic functions

If `f` and `g` are analytic on a set `U`, and `g` vanishes at each point of `U` to finite order, at
most the order of `f`, then `f = g • φ` with `φ` analytic on `U`
(`AnalyticOnNhd.exists_eventuallyEq_smul_of_analyticOrderAt_le`). The quotient `φ` is the
meromorphic normal form of `g⁻¹ • f`. It is nonzero exactly where the two orders agree.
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
    have hle := h z hz
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hg' z hz)
    rw [← hn] at hle ⊢
    generalize analyticOrderAt f z = k at hle ⊢
    induction k using ENat.recTopCoe with
    | top => simp
    | coe m =>
      have := ENat.natCast_le_natCast.1 hle
      rw [ENat.map_natCast, ENat.map_natCast]
      norm_cast
      omega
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
