/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Hahn–Banach for a sublinear function at one vector

For a sublinear function `N : E → ℝ` on a real vector space and a vector `v`, some linear
functional bounded above by `N` agrees with `N` at `v`. This is Mathlib's
`exists_extension_of_le_sublinear` applied to the functional `c • v ↦ c * N v` on the span of `v`.

## Main results

* `TauCeti.exists_linearMap_le_sublinear_apply_eq`: a linear functional `g ≤ N` with
  `g v = N v`.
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

end TauCeti
