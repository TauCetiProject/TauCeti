/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Separability of a space with a compact endomorphism of dense range

A topological vector space over a nontrivially normed field that has a compact linear endomorphism
of dense range is separable (`IsCompactOperator.separableSpace_of_denseRange_self`). The operator
need not be injective, and no norm, completeness or separation axiom is assumed.

For a compact operator from a normed space into a space with countably generated uniformity, the
result is `IsCompactOperator.separableSpace_of_denseRange` in
`TauCeti.Analysis.Normed.Operator.Compact.Basic`. There the source may differ from the target.
-/

public section

open Filter Topology Pointwise

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X] [TopologicalSpace X]
  [Module 𝕜 X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]

/-- A topological vector space over a nontrivially normed field that has a compact linear
endomorphism of dense range is separable. -/
theorem IsCompactOperator.separableSpace_of_denseRange_self {R : X →ₗ[𝕜] X}
    (h : IsCompactOperator R) (hR : DenseRange R) : TopologicalSpace.SeparableSpace X := by
  -- On a normed space the range of a compact operator is separable, but a compact subset of a
  -- topological vector space need not be. Instead, let `R` map the neighbourhood `U` of `0` into
  -- the compact set `K`, and let `‖c‖ > 1`. The range of `R` is dense and lies in the union of the
  -- compact sets `c ^ m • K`, so for each `n` countably many translates of `c ^ (-n) • U` cover
  -- `X`. The images under `R` of their centres, for all `n`, are dense in the range of `R`, because
  -- `c ^ (-n) • K` shrinks to `0`.
  obtain ⟨K, hK, hU⟩ := h
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 (n : ℕ) : c ^ n ≠ 0 := pow_ne_zero n (norm_pos_iff.1 (zero_lt_one.trans hc))
  have hlim : Tendsto (fun n : ℕ ↦ (c ^ n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := c⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)
  -- The range of `R` lies in the union of the compact sets `c ^ m • K`.
  have hS : IsLindelof (⋃ m : ℕ, c ^ m • K) :=
    isLindelof_iUnion fun m ↦ (hK.smul (c ^ m)).isLindelof
  have hRS (x : X) : R x ∈ ⋃ m : ℕ, c ^ m • K := by
    have hx : Tendsto (fun n : ℕ ↦ (c ^ n)⁻¹ • x) atTop (𝓝 0) := by
      simpa using hlim.smul_const x
    obtain ⟨m, hm⟩ := (hx.eventually hU).exists
    exact Set.mem_iUnion.2 ⟨m, (Set.mem_smul_set_iff_inv_smul_mem₀ (hc0 m) _ _).2 <| by
      simpa using hm⟩
  -- For each `n`, countably many translates of `c ^ (-n) • R ⁻¹' K` cover the space.
  have hcover (n : ℕ) : ∃ t : Set X, t.Countable ∧ ∀ x, ∃ y ∈ t, R (c ^ n • (x - y)) ∈ K := by
    obtain ⟨W, hW, hWU⟩ := exists_nhds_zero_half hU
    obtain ⟨t, htc, -, ht⟩ := hS.elim_nhds_subcover (fun y ↦ {x | c ^ n • (x - y) ∈ W}) fun y _ ↦
      (by fun_prop : Continuous fun x ↦ c ^ n • (x - y)).continuousAt.preimage_mem_nhds
        (by simpa using hW)
    refine ⟨t, htc, fun x ↦ ?_⟩
    obtain ⟨_, hxu, u, rfl⟩ := mem_closure_iff_nhds.1 (hR x) {v | c ^ n • (x - v) ∈ W} <|
      (by fun_prop : Continuous fun v ↦ c ^ n • (x - v)).continuousAt.preimage_mem_nhds
        (by simpa using hW)
    obtain ⟨y, hy, huy⟩ := Set.mem_iUnion₂.1 (ht (hRS u))
    refine ⟨y, hy, ?_⟩
    simpa [← smul_add] using hWU _ hxu _ huy
  choose t htc ht using hcover
  refine ⟨R '' ⋃ n, t n, (Set.countable_iUnion htc).image R, .of_closure (hR.mono ?_)⟩
  rintro _ ⟨x, rfl⟩
  refine mem_closure_iff_nhds.2 fun V hV ↦ ?_
  have hV' : ∀ᶠ a : 𝕜 in 𝓝 0, ∀ k ∈ K, R x - a • k ∈ V :=
    hK.eventually_forall_of_forall_eventually fun k _ ↦
      (by fun_prop : Continuous fun p : 𝕜 × X ↦ R x - p.1 • p.2).continuousAt.preimage_mem_nhds
        (by simpa using hV)
  obtain ⟨n, hn⟩ := (hlim.eventually hV').exists
  obtain ⟨y, hy, hyK⟩ := ht n x
  refine ⟨R y, ?_, y, Set.mem_iUnion.2 ⟨n, hy⟩, rfl⟩
  simpa [inv_smul_smul₀ (hc0 n)] using hn _ hyK
