/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Hahn–Banach for sublinear functions: attaining at one vector, splitting below a sum

For a sublinear function `N : E → ℝ` on a real vector space and a vector `v`, some linear
functional bounded above by `N` agrees with `N` at `v`. This is Mathlib's
`exists_extension_of_le_sublinear` applied to the functional `c • v ↦ c * N v` on the span of `v`.

For sublinear functions `N₁`, `N₂`, a linear functional bounded above by `N₁ + N₂` is the sum of
linear functionals bounded above by `N₁` and by `N₂`. This is `exists_extension_of_le_sublinear`
on `E × E`, for the sublinear function `(u, w) ↦ N₁ u + N₂ w` and the functional `(u, u) ↦ g u`
on the diagonal. In terms of support functions, it says that the set of linear minorants of
`N₁ + N₂` is the sum of the sets of linear minorants of `N₁` and of `N₂`.

## Main results

* `TauCeti.exists_linearMap_le_sublinear_apply_eq`: a linear functional `g ≤ N` with
  `g v = N v`.
* `TauCeti.exists_linearMap_le_sublinear_add_eq`: a linear functional `g ≤ N₁ + N₂` splits as
  `g₁ + g₂` with `g₁ ≤ N₁` and `g₂ ≤ N₂`.
-/

public section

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
      rw [LinearPMap.mk_apply, LinearMap.domRestrict_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, (hD p).1 hp]
      exact hg p.2)
  refine ⟨L.comp (LinearMap.inl ℝ E E), L.comp (LinearMap.inr ℝ E E), fun u => ?_, fun w => ?_, ?_⟩
  · simpa [N₂_0] using hL_le (u, 0)
  · simpa [N₁_0] using hL_le (0, w)
  · ext u
    have h := hL_eq ⟨(u, u), (hD _).2 rfl⟩
    rw [LinearPMap.mk_apply, LinearMap.domRestrict_apply, LinearMap.comp_apply,
      LinearMap.fst_apply] at h
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact h

end TauCeti
