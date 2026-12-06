/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Hahn–Banach for a sublinear function at one vector

For a sublinear function `N : E → ℝ` on a real vector space and a vector `v`, some linear
functional bounded above by `N` agrees with `N` at `v`. This is Mathlib's
`exists_extension_of_le_sublinear` applied to the functional `c • v ↦ c * N v` on the span of `v`.
If `E` is a topological additive group and `N` is bounded above on a neighbourhood of `0`, every
linear functional bounded above by `N` is continuous, so the functional can be taken continuous.

## Main results

* `TauCeti.exists_linearMap_le_sublinear_apply_eq`: a linear functional `g ≤ N` with
  `g v = N v`.
* `TauCeti.exists_continuousLinearMap_le_sublinear_apply_eq`: the same with `g` continuous,
  when `N` is bounded above near `0`.
-/

public section

open Filter Topology

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Hahn–Banach at one vector.** For a positively homogeneous subadditive `N : E → ℝ` and a
vector `v`, some linear functional bounded above by `N` takes the value `N v` at `v`. -/
theorem exists_linearMap_le_sublinear_apply_eq (N : E → ℝ)
    (N_hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) (N_add : ∀ x y, N (x + y) ≤ N x + N y)
    (v : E) : ∃ g : E →ₗ[ℝ] ℝ, (∀ x, g x ≤ N x) ∧ g v = N v := by
  have N_0 : N 0 = 0 := by simpa [two_mul] using N_hom 2 two_pos 0
  have hle (c : ℝ) : c * N v ≤ N (c • v) := by
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h := N_add ((-c) • v) (c • v)
      rw [← add_smul, neg_add_cancel, zero_smul, N_0, N_hom _ (neg_pos.2 hc)] at h
      linarith
    · simp [N_0]
    · exact (N_hom c hc v).ge
  have H (c : ℝ) (hc : c • v = 0) : c • N v = 0 := by
    have h₁ := hle c
    have h₂ := hle (-c)
    rw [hc, N_0] at h₁
    rw [neg_smul, hc, neg_zero, N_0] at h₂
    rw [smul_eq_mul]
    linarith
  obtain ⟨g, hg_eq, hg_le⟩ := exists_extension_of_le_sublinear
    (LinearPMap.mkSpanSingleton' v (N v) H) N N_hom N_add (by
      rintro ⟨w, hw⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul]
      exact hle c)
  exact ⟨g, hg_le, (hg_eq ⟨v, Submodule.mem_span_singleton_self v⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self _ _ _ _)⟩

/-- **Continuous Hahn–Banach at one vector.** On a real vector space with a topology making it a
topological additive group, for a positively homogeneous subadditive `N : E → ℝ` that is bounded
above on a neighbourhood of `0` and a vector `v`, some continuous linear functional bounded above
by `N` takes the value `N v` at `v`. -/
theorem exists_continuousLinearMap_le_sublinear_apply_eq [TopologicalSpace E]
    [IsTopologicalAddGroup E] (N : E → ℝ)
    (N_hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x) (N_add : ∀ x y, N (x + y) ≤ N x + N y)
    {C : ℝ} (hC : ∀ᶠ x in 𝓝 0, N x ≤ C) (v : E) :
    ∃ g : StrongDual ℝ E, (∀ x, g x ≤ N x) ∧ g v = N v := by
  obtain ⟨g, hg_le, hg_v⟩ := exists_linearMap_le_sublinear_apply_eq N N_hom N_add v
  -- `|g| ≤ C` near `0`, since `g ≤ N` at `x` and at `-x`.
  have hneg : ∀ᶠ x in 𝓝 (0 : E), N (-x) ≤ C := by
    simpa using (continuous_neg.tendsto (0 : E)).eventually (p := fun x ↦ N x ≤ C)
      (by simpa using hC)
  have habs : ∀ᶠ x in 𝓝 (0 : E), |g x| ≤ C := (hC.and hneg).mono fun x hx ↦ abs_le.2
    ⟨by linarith [hg_le (-x), map_neg g x], (hg_le x).trans hx.1⟩
  have hC0 : 0 ≤ C := by simpa using habs.self_of_nhds
  -- On the neighbourhood where `n • x` stays in the first one, `|g| ≤ C / n`.
  have hcont : ContinuousAt g 0 := by
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
    have hn0 : (0 : ℝ) < n := (div_nonneg hC0 hε.le).trans_lt hn
    rw [div_lt_iff₀ hε] at hn
    have hs : Tendsto (fun x : E ↦ n • x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_nsmul n).tendsto (0 : E)
    filter_upwards [hs.eventually habs] with x hx
    rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast] at hx
    rw [Real.dist_eq, sub_zero]
    nlinarith
  exact ⟨⟨g, continuous_of_continuousAt_zero g hcont⟩, hg_le, hg_v⟩

end TauCeti
