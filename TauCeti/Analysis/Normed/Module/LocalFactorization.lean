/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Uniqueness of the exponent of a local factorization

Near a point `z` of a nontrivially normed field `𝕜`, a function with values in a Hausdorff
topological `𝕜`-module can be written as `(w - z) ^ n • v w` with `v` continuous and nonzero at
`z` for at most one `n` (`TauCeti.eq_of_eventually_sub_pow_smul_eq`). Punctured neighbourhoods
of `z` are nontrivial, and off `z` the power can be cancelled. This is the continuous-factor
analogue of Mathlib's `AnalyticAt.unique_eventuallyEq_pow_smul_ne_zero`, which requires analytic
factors. Two such factorizations of the same function also have the same leading vector `v z`
(`TauCeti.eq_and_eq_of_eventuallyEq_sub_pow_smul`).
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [TopologicalSpace E] [T2Space E] [ContinuousSMul 𝕜 E]

/-- The exponent of a local factorization `(w - z) ^ m • v w`, with `v` continuous and nonzero at
`z`, is unique. -/
theorem eq_of_eventually_sub_pow_smul_eq {z : 𝕜} {m n : ℕ} {u v : 𝕜 → E}
    (hu : ContinuousAt u z) (hu₀ : u z ≠ 0) (hv : ContinuousAt v z) (hv₀ : v z ≠ 0)
    (h : ∀ᶠ w in 𝓝 z, (w - z) ^ m • u w = (w - z) ^ n • v w) : m = n := by
  wlog hmn : m < n generalizing m n u v
  · rcases (not_lt.mp hmn).eq_or_lt with h' | h'
    · exact h'.symm
    · exact (this hv hv₀ hu hu₀ (h.mono fun w hw ↦ hw.symm) h').symm
  exfalso
  -- Off `z`, cancelling `(w - z) ^ m` gives `u w = (w - z) ^ (n - m) • v w`, which tends to `0`.
  have hlim : Tendsto (fun w ↦ (w - z) ^ (n - m) • v w) (𝓝[≠] z) (𝓝 (u z)) := by
    refine (hu.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with w hw hwz
    apply smul_right_injective E (pow_ne_zero m (sub_ne_zero.mpr hwz))
    simp only [hw, smul_smul, ← pow_add, Nat.add_sub_cancel' hmn.le]
  have h0 : Tendsto (fun w ↦ (w - z) ^ (n - m) • v w) (𝓝[≠] z) (𝓝 0) := by
    have hc : ContinuousAt (fun w ↦ (w - z) ^ (n - m) • v w) z :=
      ((continuousAt_id.sub continuousAt_const).pow _).smul hv
    simpa [zero_pow (Nat.sub_ne_zero_of_lt hmn)] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact hu₀ (tendsto_nhds_unique hlim h0)

/-- Two local factorizations `(z - a) ^ m • u z` and `(z - a) ^ n • v z` of the same function,
with `u` and `v` continuous and nonzero at `a`, have the same exponent and the same leading
vector. -/
theorem eq_and_eq_of_eventuallyEq_sub_pow_smul {a : 𝕜} {f u v : 𝕜 → E} {m n : ℕ}
    (hu : ContinuousAt u a) (hv : ContinuousAt v a) (hu₀ : u a ≠ 0) (hv₀ : v a ≠ 0)
    (hfu : f =ᶠ[𝓝 a] fun z ↦ (z - a) ^ m • u z)
    (hfv : f =ᶠ[𝓝 a] fun z ↦ (z - a) ^ n • v z) :
    m = n ∧ u a = v a := by
  obtain rfl : m = n := eq_of_eventually_sub_pow_smul_eq hu hu₀ hv hv₀ (hfu.symm.trans hfv)
  refine ⟨rfl, tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] a)
    hu.continuousWithinAt hv.continuousWithinAt ?_⟩
  -- Off `a`, the common power `(z - a) ^ m` cancels.
  filter_upwards [self_mem_nhdsWithin, (hfu.symm.trans hfv).filter_mono nhdsWithin_le_nhds]
    with z hz heq
  exact smul_right_injective E (pow_ne_zero m (sub_ne_zero.mpr hz)) heq

end TauCeti
