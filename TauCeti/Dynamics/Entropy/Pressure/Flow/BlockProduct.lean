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

variable {X : Type*} [TopologicalSpace X] {g : Flow ℝ X}

private theorem flowBowenEntourage_of_block_codes {V : SetRel X X} {a b : ℝ}
    {x y u v : X}
    (hx : (x, u) ∈ g.flowBowenEntourage V a) (hy : (y, u) ∈ g.flowBowenEntourage V a)
    (hx' : (g a x, v) ∈ g.flowBowenEntourage V b)
    (hy' : (g a y, v) ∈ g.flowBowenEntourage V b) :
    (x, y) ∈ g.flowBowenEntourage (V ○ V.inv) (a + b) := by
  rw [g.mem_flowBowenEntourage_iff]
  intro t ht
  by_cases hta : t ≤ a
  · exact SetRel.prodMk_mem_comp ((g.mem_flowBowenEntourage_iff.1 hx) t ⟨ht.1, hta⟩)
      ((g.mem_flowBowenEntourage_iff.1 hy) t ⟨ht.1, hta⟩)
  · have hmem : t - a ∈ Icc 0 b := ⟨by linarith, by linarith [ht.2]⟩
    have h₁ := (g.mem_flowBowenEntourage_iff.1 hx') (t - a) hmem
    have h₂ := (g.mem_flowBowenEntourage_iff.1 hy') (t - a) hmem
    rw [← g.map_add, sub_add_cancel] at h₁ h₂
    exact SetRel.prodMk_mem_comp h₁ h₂

/-- Two finite orbit covers at scale `V` bound the Bowen pressure sum at scale `V ○ V.inv`
for the combined horizon. The constants bound the one-sided orbit-integral distortion for the
respective blocks. -/
theorem flowPressureNetSum_add_le_mul_sum_mul_sum (g : Flow ℝ X) (F : C(X, ℝ))
    {V : SetRel X X} {a b K L : ℝ} (E D : Finset X)
    (hE : ∀ x : X, ∃ y ∈ E, (x, y) ∈ g.flowBowenEntourage V a)
    (hD : ∀ x : X, ∃ y ∈ D, (x, y) ∈ g.flowBowenEntourage V b)
    (hK : ∀ x y : X, (x, y) ∈ g.flowBowenEntourage V a →
      (∫ t in 0..a, F (g t x)) ≤ (∫ t in 0..a, F (g t y)) + K)
    (hL : ∀ x y : X, (x, y) ∈ g.flowBowenEntourage V b →
      (∫ t in 0..b, F (g t x)) ≤ (∫ t in 0..b, F (g t y)) + L) :
    g.flowPressureNetSum F (V ○ V.inv) (a + b) ≤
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
    -- `V` need not be reflexive, so `(y, y)` lies in the composite entourage via `y`'s own code
    have hyy := flowBowenEntourage_of_block_codes (hclose y) (hclose y)
      (hclose' (g a y)) (hclose' (g a y))
    exact Set.disjoint_left.1 (hS hx hy hn) (SetRel.mem_ball.mpr (SetRel.mem_inv.mpr hxy))
      (SetRel.mem_ball.mpr (SetRel.mem_inv.mpr hyy))
  have hbound (x : X) :
      ENNReal.ofReal (Real.exp (∫ t in 0..(a + b), F (g t x))) ≤
        ENNReal.ofReal (Real.exp (K + L)) * (A (c x) * B (d (g a x))) := by
    simp only [A, B, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    rw [intervalIntegral_comp_flow_add g F a b x]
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
      simp only [A, B]
      rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]

end Flow
