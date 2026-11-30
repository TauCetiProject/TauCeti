/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Entropy.Pressure.Flow.Bowen

/-!
# Upper bounds from two consecutive flow blocks

Coding a finite Bowen net by two finite orbit covers gives a product upper
bound on its weighted sum. Orbit integral distortion is charged once per block.
-/

public section

open Set MeasureTheory TauCeti
open scoped ENNReal Interval SetRel

namespace Flow

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X}

/-- The orbit integral over adjacent intervals is the sum of the two block
integrals, with the second block based at the cut time. -/
theorem intervalIntegral_add_flow_blocks (g : Flow ℝ X) (F : C(X, ℝ)) (a b : ℝ) (x : X) :
    (∫ t in 0..(a + b), F (g t x)) =
      (∫ t in 0..a, F (g t x)) + ∫ t in 0..b, F (g t (g a x)) := by
  have hshift : (∫ t in 0..b, F (g t (g a x))) = ∫ t in a..(a + b), F (g t x) := by
    simp_rw [← g.map_add]
    rw [intervalIntegral.integral_comp_add_right (fun t ↦ F (g t x)), zero_add, add_comm b]
  rw [hshift, intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_flow g F x _ _) (intervalIntegrable_comp_flow g F x _ _)]

private theorem flowBowenEntourage_of_block_codes {r a b : ℝ}
    {x y u v : X}
    (hx : (x, u) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ r} a)
    (hy : (y, u) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ r} a)
    (hx' : (g a x, v) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ r} b)
    (hy' : (g a y, v) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ r} b) :
    (x, y) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ 2 * r} (a + b) := by
  rw [g.mem_flowBowenEntourage_iff]
  intro t ht
  by_cases hta : t ≤ a
  · have h₁ := (g.mem_flowBowenEntourage_iff.1 hx) t ⟨ht.1, hta⟩
    have h₂ := (g.mem_flowBowenEntourage_iff.1 hy) t ⟨ht.1, hta⟩
    exact (dist_triangle_right _ _ (g t u)).trans (by change dist _ _ ≤ r at h₁ h₂; linarith)
  · have hmem : t - a ∈ Icc 0 b := ⟨by linarith, by linarith [ht.2]⟩
    have h₁ := (g.mem_flowBowenEntourage_iff.1 hx') (t - a) hmem
    have h₂ := (g.mem_flowBowenEntourage_iff.1 hy') (t - a) hmem
    change dist (g (t - a) (g a x)) (g (t - a) v) ≤ r at h₁
    change dist (g (t - a) (g a y)) (g (t - a) v) ≤ r at h₂
    rw [← g.map_add, sub_add_cancel] at h₁ h₂
    exact (dist_triangle_right _ _ (g (t - a) v)).trans (by linarith)

/-- Two finite radius-r orbit covers bound the radius-2r Bowen pressure sum
at the combined horizon. The constants bound the one-sided orbit-integral
distortion for the respective blocks. -/
theorem flowPressureNetSum_le_block_product (g : Flow ℝ X) (F : C(X, ℝ))
    {a b r K L : ℝ} (hr : 0 ≤ r) (E D : Finset X)
    (hE : ∀ x : X, ∃ y ∈ E, (x, y) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ r} a)
    (hD : ∀ x : X, ∃ y ∈ D, (x, y) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ r} b)
    (hK : ∀ x y : X, (x, y) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ r} a →
      (∫ t in 0..a, F (g t x)) ≤ (∫ t in 0..a, F (g t y)) + K)
    (hL : ∀ x y : X, (x, y) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ r} b →
      (∫ t in 0..b, F (g t x)) ≤ (∫ t in 0..b, F (g t y)) + L) :
    g.flowPressureNetSum F {p | dist p.1 p.2 ≤ 2 * r} (a + b) ≤
      ENNReal.ofReal (Real.exp (K + L)) *
        ((∑ x ∈ E, ENNReal.ofReal (Real.exp (∫ t in 0..a, F (g t x)))) *
          (∑ y ∈ D, ENNReal.ofReal (Real.exp (∫ t in 0..b, F (g t y))))) := by
  classical
  choose c hc hclose using hE
  choose d hd hclose' using hD
  let code (x : X) := (c x, d (g a x))
  let A (x : X) := ENNReal.ofReal (Real.exp (∫ t in 0..a, F (g t x)))
  let B (x : X) := ENNReal.ofReal (Real.exp (∫ t in 0..b, F (g t x)))
  refine (g.flowPressureNetSum_le_iff F).2 fun S hS ↦ ?_
  have hinj : (S : Set X).InjOn code := by
    intro x hx y hy he
    by_contra hn
    have h₁ : c x = c y := congrArg Prod.fst he
    have h₂ : d (g a x) = d (g a y) := congrArg Prod.snd he
    have hxy := flowBowenEntourage_of_block_codes (hclose x) (h₁ ▸ hclose y)
      (hclose' (g a x)) (h₂ ▸ hclose' (g a y))
    have hyy : (y, y) ∈ g.flowBowenEntourage {p | dist p.1 p.2 ≤ 2 * r} (a + b) :=
      g.mem_flowBowenEntourage_iff.2 fun t _ ↦ by simpa using (mul_nonneg two_pos.le hr)
    exact Set.disjoint_left.1 (hS hx hy hn) hxy hyy
  have hbound (x : X) :
      ENNReal.ofReal (Real.exp (∫ t in 0..(a + b), F (g t x))) ≤
        ENNReal.ofReal (Real.exp (K + L)) * (A (c x) * B (d (g a x))) := by
    simp only [A, B, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    rw [g.intervalIntegral_add_flow_blocks F a b x]
    linarith [hK _ _ (hclose x), hL _ _ (hclose' (g a x))]
  calc
    _ ≤ ∑ x ∈ S, ENNReal.ofReal (Real.exp (K + L)) * (A (c x) * B (d (g a x))) :=
      Finset.sum_le_sum fun x _ ↦ hbound x
    _ ≤ ∑ p ∈ E ×ˢ D, ENNReal.ofReal (Real.exp (K + L)) * (A p.1 * B p.2) :=
      Finset.sum_le_sum_of_injOn code hinj
        (by intro _ h; obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h;
            exact Finset.mem_product.2 ⟨hc x, hd (g a x)⟩)
        (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ zero_le)
    _ = _ := by
      change _ = ENNReal.ofReal (Real.exp (K + L)) * ((∑ x ∈ E, A x) * ∑ y ∈ D, B y)
      rw [← Finset.mul_sum, Finset.sum_product E D (fun p ↦ A p.1 * B p.2), Finset.sum_mul]
      simp_rw [Finset.mul_sum]

end Flow
