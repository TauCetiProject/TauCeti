/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The coefficient of an edge monodromy

In the edge formula of Gross–Siebert, *From real affine geometry to complex geometry*,
equation (1.1), the conormal is primitive and the displacement lies along the edge.
A lift of one under the conormal detects the coefficient. This works over a ring
without a basis or a finite rank assumption, even without tangency of the direction.

For the focus-focus slab the upper chart change sends $(u,v)$ to $(u,v-u)$ and the
lower one is the identity. With downward edge direction the coefficient is one.
-/

public section

namespace LinearMap

open Module Submodule

/-- A unique edge coefficient exists exactly when the map fixes the kernel of the
conormal pointwise and its displacements lie in the edge submodule. -/
theorem existsUnique_transvection_smul_iff {R V : Type*} [Ring R] [AddCommGroup V]
    [Module R V] {f : Dual R V} (hf : Function.Surjective f) {d : V}
    (hd : Function.Injective fun r : R ↦ r • d) (T : V →ₗ[R] V) :
    (∃! κ : R, T = transvection f (κ • d)) ↔
      (∀ x, f x = 0 → T x = x) ∧ (∀ x, T x - x ∈ R ∙ d) := by
  constructor
  · rintro ⟨κ, rfl, -⟩
    constructor
    · intro x hx
      simp [transvection.apply, hx]
    · intro x
      rw [transvection.apply, add_sub_cancel_left]
      exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self d))
  · rintro ⟨hfix, hdir⟩
    obtain ⟨u, hu⟩ := hf 1
    obtain ⟨κ, hk⟩ := mem_span_singleton.mp (hdir u)
    refine ⟨κ, ?_, ?_⟩
    · ext x
      let δ := T - LinearMap.id
      have h : δ (x - f x • u) = 0 := sub_eq_zero.mpr (hfix _ (by simp [hu]))
      rw [map_sub, map_smul, sub_eq_zero] at h
      rw [transvection.apply, hk, add_comm, ← sub_eq_iff_eq_add]
      exact h
    · intro r hr
      apply hd
      change r • d = κ • d
      rw [hk, hr, transvection.apply, hu, one_smul, add_sub_cancel_left]

/-- The focus-focus transport across the upper slab has coefficient one for the
downward primitive edge and the conormal positive on the right half-plane. -/
theorem focusFocus_transvection_iff (κ : ℤ) :
    (∀ m : ℤ × ℤ, transvection (fst ℤ ℤ ℤ) (κ • ((0, -1) : ℤ × ℤ)) m =
      (m.1, m.2 - m.1)) ↔ κ = 1 := by
  constructor
  · intro h
    simpa [transvection.apply] using congrArg Prod.snd (h (1, 0))
  · rintro rfl m
    ext <;> simp [transvection.apply, sub_eq_add_neg]

end LinearMap
