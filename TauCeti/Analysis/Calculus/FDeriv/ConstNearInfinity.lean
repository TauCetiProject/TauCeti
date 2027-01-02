/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# Maps of the plane that are constant near infinity in each variable

A function of one real variable which is constant on `(-∞, -R]` and on `[R, ∞)` agrees near each
point with a translate of itself near a point of `[-(R + 1), R + 1]`
(`TauCeti.exists_mem_Icc_forall_abs_lt_eq`). Consequently, if `κ(s, t)` is constant in both
variables for `s ≤ -R` and for `s ≥ R`, and `τ` is constant on `(-∞, -R]` and on `[R, ∞)`, then
every map `F(κ(s, τ(t)), τ(t))` has at each point the value and the derivative that it has at a
point of the square `[-(R + 1), R + 1]²`
(`TauCeti.exists_mem_Icc_prod_Icc_eq_and_fderiv_eq`). With
`IsCompact.exists_forall_norm_le_of_forall_exists_eq` this bounds such a map and its derivative on
the whole plane, as for frames along a family of complex structures on a strip that is constant
near its ends.
-/

public section

open Set

namespace TauCeti

/-- A function of one variable which is constant on `(-∞, -R]` and on `[R, ∞)` agrees near each
point with a translate of itself near a point of `[-(R + 1), R + 1]`. -/
theorem exists_mem_Icc_forall_abs_lt_eq {X : Type*} {g : ℝ → X} {R : ℝ} (hR : 0 ≤ R)
    {a b : X} (ha : ∀ s ≤ -R, g s = a) (hb : ∀ s, R ≤ s → g s = b) (s : ℝ) :
    ∃ s₀ ∈ Icc (-(R + 1)) (R + 1), ∀ h : ℝ, |h| < 1 → g (s + h) = g (s₀ + h) := by
  rcases le_total s (-(R + 1)) with hs | hs
  · refine ⟨-(R + 1), ⟨le_rfl, by linarith⟩, fun h hh ↦ ?_⟩
    have := (abs_lt.1 hh).2
    rw [ha _ (by linarith), ha _ (by linarith)]
  rcases le_total s (R + 1) with hs' | hs'
  · exact ⟨s, ⟨hs, hs'⟩, fun _ _ ↦ rfl⟩
  · refine ⟨R + 1, ⟨by linarith, le_rfl⟩, fun h hh ↦ ?_⟩
    have := (abs_lt.1 hh).1
    rw [hb _ (by linarith), hb _ (by linarith)]

variable {E G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Let `κ(s, t)` be constant in both variables for `s ≤ -R` and for `s ≥ R`, and let `τ` be
constant on `(-∞, -R]` and on `[R, ∞)`. The map `F(κ(s, τ(t)), τ(t))` has, near each point, the
germ that it has at a point of a fixed square. In particular its value and its derivative at each
point are those at a point of this square. -/
theorem exists_mem_Icc_prod_Icc_eq_and_fderiv_eq {κ : ℝ × ℝ → E} {τ : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) {a b : E} (ha : ∀ s ≤ -R, ∀ t, κ (s, t) = a)
    (hb : ∀ s, R ≤ s → ∀ t, κ (s, t) = b) {c d : ℝ}
    (hc : ∀ t ≤ -R, τ t = c) (hd : ∀ t, R ≤ t → τ t = d) (F : E × ℝ → G) (z : ℝ × ℝ) :
    ∃ z₀ ∈ Icc (-(R + 1)) (R + 1) ×ˢ Icc (-(R + 1)) (R + 1),
      F (κ (z.1, τ z.2), τ z.2) = F (κ (z₀.1, τ z₀.2), τ z₀.2) ∧
      fderiv ℝ (fun w : ℝ × ℝ ↦ F (κ (w.1, τ w.2), τ w.2)) z =
        fderiv ℝ (fun w : ℝ × ℝ ↦ F (κ (w.1, τ w.2), τ w.2)) z₀ := by
  obtain ⟨s₀, hs₀, hs⟩ := exists_mem_Icc_forall_abs_lt_eq (g := fun s t ↦ κ (s, t)) hR
    (a := fun _ ↦ a) (b := fun _ ↦ b) (fun s hs ↦ funext (ha s hs))
    (fun s hs ↦ funext (hb s hs)) z.1
  obtain ⟨t₀, ht₀, ht⟩ := exists_mem_Icc_forall_abs_lt_eq hR hc hd z.2
  have key (h : ℝ × ℝ) (hh : ‖h‖ < 1) : F (κ ((z + h).1, τ (z + h).2), τ (z + h).2) =
      F (κ ((((s₀, t₀) : ℝ × ℝ) + h).1, τ (((s₀, t₀) : ℝ × ℝ) + h).2),
        τ (((s₀, t₀) : ℝ × ℝ) + h).2) := by
    have h₁ := congrFun (hs h.1 ((norm_fst_le h).trans_lt hh)) (τ (z.2 + h.2))
    have h₂ := ht h.2 ((norm_snd_le h).trans_lt hh)
    simp only [Prod.fst_add, Prod.snd_add] at h₁ ⊢
    rw [h₁, h₂]
  refine ⟨(s₀, t₀), ⟨hs₀, ht₀⟩, by simpa using key 0 (by simp), ?_⟩
  rw [← zero_add z, ← fderiv_comp_add_right, ← zero_add ((s₀, t₀) : ℝ × ℝ),
    ← fderiv_comp_add_right]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with h hh
  simpa [add_comm] using key h (by simpa using hh)

end TauCeti
