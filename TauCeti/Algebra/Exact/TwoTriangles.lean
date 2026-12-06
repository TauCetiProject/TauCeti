/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-!
# Bijectivity from two meeting exact triangles

If two exact triangles `B → W → I → B` (`a, b, c`) and `I → P → K → I` (`d, e, f`) meet at an
additive group `I` and the composite `d ∘ b : W → P` is bijective, then `c ∘ f : K → B` is
bijective (`AddMonoidHom.bijective_of_two_triangles`).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/Cohomology/ProjectiveLine/TiltedLineFormula.lean`
(`New.Variety.TotalH.bijective_of_two_triangles`).
-/

public section

/-- If two exact triangles `B → W → I → B` (`a, b, c`) and `I → P → K → I` (`d, e, f`) meet at
`I` and the composite `d ∘ b : W → P` is bijective, then `c ∘ f : K → B` is bijective. -/
theorem AddMonoidHom.bijective_of_two_triangles {K P I W B : Type*} [AddMonoid K] [AddZeroClass P]
    [AddGroup I] [AddZeroClass W] [AddZeroClass B] {a : B → W} {b : W →+ I} {c : I →+ B}
    {d : I →+ P} {e : P → K} {f : K →+ I}
    (h_first : Function.Exact a b ∧ Function.Exact b c ∧ Function.Exact c a)
    (h_second : Function.Exact d e ∧ Function.Exact e f ∧ Function.Exact f d)
    (h_bij : Function.Bijective (d.comp b)) : Function.Bijective (c.comp f) := by
  obtain ⟨hab, hbc, hca⟩ := h_first
  obtain ⟨hde, hef, hfd⟩ := h_second
  obtain ⟨h_inj, h_surj⟩ := h_bij
  have h_e_zero : ∀ p, e p = 0 := h_surj.forall.mpr fun w ↦ hde.apply_apply_eq_zero (b w)
  have h_zero (w : W) (hw : d (b w) = 0) : w = 0 := h_inj (hw.trans (map_zero (d.comp b)).symm)
  have h_d_neg (y : K) : d (-(f y)) = 0 := by
    calc d (-(f y)) = d (-(f y)) + d (f y) := by rw [hfd.apply_apply_eq_zero y, add_zero]
      _ = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · simp only [AddMonoidHom.comp_apply] at hxy
    have hsub : c (f x - f y) = 0 := by
      rw [sub_eq_add_neg, map_add, hxy, ← map_add, add_neg_cancel, map_zero]
    obtain ⟨w, hw⟩ := (hbc (f x - f y)).mp hsub
    obtain rfl : w = 0 := h_zero w (by
      rw [hw, sub_eq_add_neg, map_add, hfd.apply_apply_eq_zero x, h_d_neg y, add_zero])
    have hfxy : f x = f y := sub_eq_zero.mp (by rw [← hw, map_zero])
    obtain ⟨z, hz⟩ := (hfd (-(f y))).mp (h_d_neg y)
    have h_f_zero {u : K} (hu : f u = 0) : u = 0 := by
      obtain ⟨p, rfl⟩ := (hef u).mp hu
      exact h_e_zero p
    have hyz : y + z = 0 := h_f_zero (by rw [map_add, hz, add_neg_cancel])
    have hzx : z + x = 0 := h_f_zero (by rw [map_add, hz, hfxy, neg_add_cancel])
    calc x = 0 + x := (zero_add x).symm
      _ = (y + z) + x := by rw [hyz]
      _ = y + (z + x) := add_assoc y z x
      _ = y := by rw [hzx, add_zero]
  · obtain ⟨r, rfl⟩ := (hca y).mp (h_zero (a y) (by rw [hab.apply_apply_eq_zero y, map_zero]))
    obtain ⟨w, hw⟩ := h_surj (d r)
    have hdr : d (r - b w) = 0 := by
      rw [sub_eq_add_neg, map_add, ← hw, AddMonoidHom.comp_apply, ← map_add, add_neg_cancel,
        map_zero]
    obtain ⟨x, hx⟩ := (hfd (r - b w)).mp hdr
    refine ⟨x, ?_⟩
    calc (c.comp f) x = c (f x) := rfl
      _ = c (r - b w) := by rw [hx]
      _ = c (r - b w) + c (b w) := by rw [hbc.apply_apply_eq_zero w, add_zero]
      _ = c r := by rw [← map_add, sub_add_cancel]
