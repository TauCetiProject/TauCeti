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
# Hahn–Banach for sublinear functions: attaining, splitting, factoring through a linear map

For a sublinear function `N : E → ℝ` on a real vector space and a vector `v`, some linear
functional bounded above by `N` agrees with `N` at `v`. This is Mathlib's
`exists_extension_of_le_sublinear` applied to the functional `c • v ↦ c * N v` on the span of `v`.
If `E` is a topological additive group and `N` is bounded above on a neighbourhood of `0`, every
linear functional bounded above by `N` is continuous, so the functional can be taken continuous.

For sublinear functions `N₁`, `N₂`, a linear functional bounded above by `N₁ + N₂` is the sum of
linear functionals bounded above by `N₁` and by `N₂`. This is `exists_extension_of_le_sublinear`
on `E × E`, for the sublinear function `(u, w) ↦ N₁ u + N₂ w` and the functional `(u, u) ↦ g u`
on the diagonal. In terms of support functions, it says that the set of linear minorants of
`N₁ + N₂` is the sum of the sets of linear minorants of `N₁` and of `N₂`.

For a linear map `A : E →ₗ[ℝ] F` and a sublinear function `N : F → ℝ`, a linear functional
bounded above by `N ∘ A` is `h ∘ A` for a linear functional `h` on `F` bounded above by `N`. This
is `exists_extension_of_le_sublinear` on `E × F`, for the sublinear function `(u, w) ↦ N w` and
the functional `(u, A u) ↦ g u` on the graph of `A`. In terms of support functions, the linear
minorants of `N ∘ A` are the pullbacks along `A` of the linear minorants of `N`.

## Main results

* `TauCeti.exists_linearMap_le_sublinear_apply_eq`: a linear functional `g ≤ N` with
  `g v = N v`.
* `TauCeti.exists_continuousLinearMap_le_sublinear_apply_eq`: the same with `g` continuous,
  when `N` is bounded above near `0`.
* `TauCeti.exists_linearMap_le_sublinear_add_eq`: a linear functional `g ≤ N₁ + N₂` splits as
  `g₁ + g₂` with `g₁ ≤ N₁` and `g₂ ≤ N₂`.
* `TauCeti.exists_linearMap_le_sublinear_comp_eq`: a linear functional `g ≤ N ∘ A` factors as
  `h ∘ A` with `h ≤ N`.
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

/-- **Splitting below a sum of sublinear functions.** For positively homogeneous subadditive
`N₁ N₂ : E → ℝ`, every linear functional bounded above by `N₁ + N₂` is the sum of a linear
functional bounded above by `N₁` and one bounded above by `N₂`. -/
theorem exists_linearMap_le_sublinear_add_eq (N₁ N₂ : E → ℝ)
    (N₁_hom : ∀ c : ℝ, 0 < c → ∀ x, N₁ (c • x) = c * N₁ x)
    (N₁_add : ∀ x y, N₁ (x + y) ≤ N₁ x + N₁ y)
    (N₂_hom : ∀ c : ℝ, 0 < c → ∀ x, N₂ (c • x) = c * N₂ x)
    (N₂_add : ∀ x y, N₂ (x + y) ≤ N₂ x + N₂ y) (g : E →ₗ[ℝ] ℝ) (hg : ∀ x, g x ≤ N₁ x + N₂ x) :
    ∃ g₁ g₂ : E →ₗ[ℝ] ℝ, (∀ x, g₁ x ≤ N₁ x) ∧ (∀ x, g₂ x ≤ N₂ x) ∧ g₁ + g₂ = g := by
  have N₁_0 : N₁ 0 = 0 := by simpa [two_mul] using N₁_hom 2 two_pos 0
  have N₂_0 : N₂ 0 = 0 := by simpa [two_mul] using N₂_hom 2 two_pos 0
  set D : Submodule ℝ (E × E) := LinearMap.ker (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E)
  have hD (p : E × E) : p ∈ D ↔ p.1 = p.2 := by simp [D, sub_eq_zero]
  obtain ⟨L, hL_eq, hL_le⟩ := exists_extension_of_le_sublinear
    ⟨D, (g.comp (LinearMap.fst ℝ E E)).domRestrict D⟩ (fun p => N₁ p.1 + N₂ p.2)
    (fun c hc p => by simp only [Prod.smul_fst, Prod.smul_snd, N₁_hom c hc, N₂_hom c hc]; ring)
    (fun p q => by
      simp only [Prod.fst_add, Prod.snd_add]
      linarith [N₁_add p.1 q.1, N₂_add p.2 q.2])
    (by
      rintro ⟨p, hp⟩
      simpa [(hD p).1 hp] using hg p.2)
  refine ⟨L.comp (LinearMap.inl ℝ E E), L.comp (LinearMap.inr ℝ E E), fun u => ?_, fun w => ?_, ?_⟩
  · simpa [N₂_0] using hL_le (u, 0)
  · simpa [N₁_0] using hL_le (0, w)
  · ext u
    simpa [← map_add] using hL_eq ⟨(u, u), (hD _).2 rfl⟩

/-- **Factoring through a linear map below a sublinear function.** For a linear map
`A : E →ₗ[ℝ] F` and a positively homogeneous subadditive `N : F → ℝ`, every linear functional on
`E` bounded above by `N ∘ A` is `h ∘ A` for a linear functional `h` on `F` bounded above by `N`.
-/
theorem exists_linearMap_le_sublinear_comp_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] F) (N : F → ℝ) (N_hom : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (N_add : ∀ x y, N (x + y) ≤ N x + N y) (g : E →ₗ[ℝ] ℝ) (hg : ∀ x, g x ≤ N (A x)) :
    ∃ h : F →ₗ[ℝ] ℝ, (∀ y, h y ≤ N y) ∧ h ∘ₗ A = g := by
  have N_0 : N 0 = 0 := by simpa [two_mul] using N_hom 2 two_pos 0
  set D : Submodule ℝ (E × F) := LinearMap.ker (A ∘ₗ LinearMap.fst ℝ E F - LinearMap.snd ℝ E F)
  have hD (p : E × F) : p ∈ D ↔ A p.1 = p.2 := by simp [D, sub_eq_zero]
  obtain ⟨L, hL_eq, hL_le⟩ := exists_extension_of_le_sublinear
    ⟨D, (g ∘ₗ LinearMap.fst ℝ E F).domRestrict D⟩ (fun p => N p.2)
    (fun c hc p => N_hom c hc p.2) (fun p q => N_add p.2 q.2)
    (by
      rintro ⟨p, hp⟩
      simpa [← (hD p).1 hp] using hg p.1)
  -- `L` vanishes on `E × {0}`, since `L (u, 0) ≤ N 0 = 0` and likewise at `-u`.
  have hL0 (u : E) : L (u, 0) = 0 := by
    have h₁ := hL_le (u, 0)
    have h₂ := hL_le (-(u, 0))
    simp only [map_neg, Prod.snd_neg, neg_zero, N_0] at h₁ h₂
    linarith
  refine ⟨L ∘ₗ LinearMap.inr ℝ E F, fun y => by simpa using hL_le (0, y), ?_⟩
  ext u
  have h := hL_eq ⟨(u, 0) + (0, A u), (hD _).2 (by simp)⟩
  simp only [LinearPMap.mk_apply, LinearMap.domRestrict_apply, map_add, hL0] at h
  simpa using h

end TauCeti
