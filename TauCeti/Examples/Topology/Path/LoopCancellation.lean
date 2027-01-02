/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Order.Floor.UniformMesh
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.Order.LoopCancellation
import TauCeti.Topology.UnitInterval.LoopCancellation

/-!
# Regression examples: maximal loop cancellations of explicit paths

A maximal loop cancellation of a map `f` of the unit interval is a closed set `A` containing `0`
and `1` such that `f` takes equal values at two distinct points of `A` exactly when no point of `A`
lies strictly between them. `TauCeti.exists_isClosed_forall_eq_iff` says when there is one. Here
they are computed for some paths:

* if `f` is injective, only the whole interval qualifies, and if `f 0 = f 1`, the set `{0, 1}` does;
* for the path in the unit circle that turns by the angle `2 * π + θ` with `0 ≤ θ < 2 * π`, exactly
  the complements of the open intervals of length `2 * π / (2 * π + θ)` qualify: one full turn is
  removed;
* for total angle `4 * π + θ` with `0 ≤ θ < 2 * π`, there is one gap of two turns or there are two
  gaps of one turn each, and nothing else occurs. Both kinds occur if `0 < θ`; if `θ = 0`, two turns
  fill the whole interval, so the only choice is the single gap between `0` and `1`;
* whichever of these turns are removed, the values that are left are the same: the arc of the angles
  from `0` to `θ` if `0 < θ`, and the single point `1` if `θ = 0`;
* for a path in `ℝ` running from `0` to `1`, back to `0` and again to `1`, one can keep the first or
  the last run;
* for the path in the circle that runs along the upper half circle from `1` to `-1`, back, and then
  along the lower half circle, one choice leaves the upper and another the lower half circle, so
  a path does not determine the arc inside it.

## References

* J. Brazas, *Constructing arcs from paths using Zorn's Lemma*, arXiv:2207.07242.
-/

open Set Real unitInterval

variable {X : Type*} {f : unitInterval → X}

/-! ### Injective maps and loops -/

-- An injective map has no loop to cancel.
example (hf : Function.Injective f) {A : Set unitInterval} (hA : IsClosed A) (h0 : 0 ∈ A)
    (h1 : 1 ∈ A) (hloop : ∀ s ∈ A, ∀ t ∈ A, s < t → (f s = f t ↔ Ioo s t ∩ A = ∅)) :
    A = univ :=
  hf.injOn.eq_univ_of_forall_eq hA h0 h1 fun s hs t ht hst ↦ (hloop s hs t ht hst).2

-- If the whole path is one loop, everything between its ends can be cancelled.
example (hf : f 0 = f 1) : IsClosed ({0, 1} : Set unitInterval) ∧
    ∀ s ∈ ({0, 1} : Set unitInterval), ∀ t ∈ ({0, 1} : Set unitInterval), s < t →
      (f s = f t ↔ Ioo s t ∩ {0, 1} = ∅) := by
  have h : Iic (0 : unitInterval) = {0} :=
    eq_singleton_iff_unique_mem.2 ⟨self_mem_Iic, fun _ ht ↦ le_antisymm ht nonneg'⟩
  refine ⟨(toFinite _).isClosed, ?_⟩
  rw [← singleton_union, ← h]
  exact fun s hs t ht hst ↦ InjOn.eq_iff_Ioo_inter_Iic_union_singleton_top_eq_empty
    (h ▸ injOn_singleton f 0) hf hs ht hst

/-! ### Paths turning around the circle -/

-- Total angle `2 * π + θ`: there is one gap, and it removes one turn.
example {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 2 * π) {A : Set unitInterval} :
    (IsClosed A ∧ 0 ∈ A ∧ 1 ∈ A ∧ ∀ s ∈ A, ∀ t ∈ A, s < t →
      (Circle.exp ((2 * π + θ) * s) = Circle.exp ((2 * π + θ) * t) ↔ Ioo s t ∩ A = ∅)) ↔
      ∃ u v : unitInterval, (v : ℝ) - u = 2 * π / (2 * π + θ) ∧ A = (Ioo u v)ᶜ := by
  have hc : 0 < 2 * π + θ := by positivity
  refine TauCeti.isClosed_and_forall_eq_iff_iff_exists_Ioo ?_ ?_
    fun _ _ ↦ Circle.exp_mul_eq_exp_mul_iff hc.ne'
  · rw [div_le_one hc]
    linarith
  · rw [← mul_div_assoc, lt_div_iff₀ hc]
    linarith

-- Total angle `4 * π + θ`: there is one gap of two turns, or there are two gaps of one turn each.
example {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 2 * π) {A : Set unitInterval} :
    (IsClosed A ∧ 0 ∈ A ∧ 1 ∈ A ∧ ∀ s ∈ A, ∀ t ∈ A, s < t →
      (Circle.exp ((4 * π + θ) * s) = Circle.exp ((4 * π + θ) * t) ↔ Ioo s t ∩ A = ∅)) ↔
      (∃ u v : unitInterval, (v : ℝ) - u = 2 * (2 * π / (4 * π + θ)) ∧ A = (Ioo u v)ᶜ) ∨
      ∃ u v u' v' : unitInterval, v < u' ∧ (v : ℝ) - u = 2 * π / (4 * π + θ) ∧
        (v' : ℝ) - u' = 2 * π / (4 * π + θ) ∧ A = (Ioo u v ∪ Ioo u' v')ᶜ := by
  have hc : 0 < 4 * π + θ := by positivity
  refine TauCeti.isClosed_and_forall_eq_iff_iff_exists_Ioo_or_exists_Ioo_union_Ioo ?_ ?_
    fun _ _ ↦ Circle.exp_mul_eq_exp_mul_iff hc.ne'
  · rw [← mul_div_assoc, div_le_one hc]
    linarith
  · rw [← mul_div_assoc, lt_div_iff₀ hc]
    linarith

-- Both kinds of cancellation of the last example occur when `0 < θ`.
example {θ : ℝ} (hθ : 0 < θ) :
    (∃ u v : unitInterval, (v : ℝ) - u = 2 * (2 * π / (4 * π + θ))) ∧
      ∃ u v u' v' : unitInterval, v < u' ∧ (v : ℝ) - u = 2 * π / (4 * π + θ) ∧
        (v' : ℝ) - u' = 2 * π / (4 * π + θ) := by
  have hc : 0 < 4 * π + θ := by positivity
  have h0 : 0 ≤ 2 * π / (4 * π + θ) := by positivity
  have h1 : 2 * (2 * π / (4 * π + θ)) < 1 := by
    rw [← mul_div_assoc, div_lt_one hc]
    linarith
  exact ⟨⟨0, ⟨_, by positivity, h1.le⟩, sub_zero _⟩, 0, ⟨_, h0, by linarith⟩,
    ⟨1 - 2 * π / (4 * π + θ), by linarith, by linarith⟩, 1, Subtype.mk_lt_mk.2 (by linarith),
    sub_zero _, sub_sub_cancel _ _⟩

-- For total angle `4 * π + θ`, every maximal loop cancellation leaves the values that the path
-- takes until the angle `θ`. They form an arc if `0 < θ`, and are the single point `1` if `θ = 0`.
example {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 2 * π) {A : Set unitInterval} (hA : IsClosed A)
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) (hloop : ∀ s ∈ A, ∀ t ∈ A, s < t →
      (Circle.exp ((4 * π + θ) * s) = Circle.exp ((4 * π + θ) * t) ↔ Ioo s t ∩ A = ∅)) :
    (fun t : unitInterval ↦ Circle.exp ((4 * π + θ) * t)) '' A = Circle.exp '' Icc 0 θ := by
  have hc : 0 < 4 * π + θ := by positivity
  have hfloor : ⌊1 / (2 * π / (4 * π + θ))⌋₊ = 2 := by
    rw [one_div_div]
    refine TauCeti.floor_div_eq_of_mem_Ico two_pi_pos ⟨?_, ?_⟩ <;> push_cast <;> linarith
  rw [TauCeti.image_eq_image_setOf_le_of_forall_eq_iff (by positivity)
    (fun _ _ ↦ Circle.exp_mul_eq_exp_mul_iff hc.ne')
    hA h0 h1 hloop, hfloor]
  have hθ1 : 1 - ((2 : ℕ) : ℝ) * (2 * π / (4 * π + θ)) = θ / (4 * π + θ) := by
    push_cast
    field_simp
    ring
  rw [hθ1]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨mul_nonneg hc.le t.property.1, by
      simpa only [mul_comm] using (le_div_iff₀ hc).1 ht⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x / (4 * π + θ), div_nonneg hx.1 hc.le, (div_le_one hc).2 ?_⟩, ?_, ?_⟩
    · linarith [hx.2, pi_pos]
    · exact div_le_div_of_nonneg_right hx.2 hc.le
    · dsimp only
      rw [mul_div_cancel₀ _ hc.ne']

/-! ### Different choices -/

-- The path in `ℝ` that runs from `0` to `1`, back to `0` and again to `1` at constant speed. One
-- can keep its first run, up to the parameter `1 / 3`, or its last run, from `2 / 3` on.
example {f : unitInterval → ℝ}
    (hf : ∀ t : unitInterval, f t = max (min (3 * (t : ℝ)) (2 - 3 * t)) (3 * t - 2))
    {a b : unitInterval} (ha : (a : ℝ) = 1 / 3) (hb : (b : ℝ) = 2 / 3) :
    (∀ s ∈ Iic a ∪ {1}, ∀ t ∈ Iic a ∪ {1}, s < t →
      (f s = f t ↔ Ioo s t ∩ (Iic a ∪ {1}) = ∅)) ∧
    ∀ s ∈ {0} ∪ Ici b, ∀ t ∈ {0} ∪ Ici b, s < t →
      (f s = f t ↔ Ioo s t ∩ ({0} ∪ Ici b) = ∅) := by
  have hfa (t : unitInterval) (ht : t ≤ a) : f t = 3 * t := by
    have : (t : ℝ) ≤ a := ht
    rw [hf, min_eq_left (by linarith), max_eq_left (by linarith)]
  have hfb (t : unitInterval) (ht : b ≤ t) : f t = 3 * t - 2 := by
    have : (b : ℝ) ≤ t := ht
    rw [hf, min_eq_right (by linarith), max_eq_right (by linarith)]
  have ha1 : f a = f 1 := by
    rw [hfa a le_rfl, hfb 1 le_one', ha, Icc.coe_one]
    norm_num
  have h0b : f 0 = f b := by
    rw [hfa 0 nonneg', hfb b le_rfl, hb, Icc.coe_zero]
    norm_num
  refine ⟨fun s hs t ht hst ↦ InjOn.eq_iff_Ioo_inter_Iic_union_singleton_top_eq_empty
    (fun x hx y hy hxy ↦ ?_) ha1 hs ht hst, fun s hs t ht hst ↦
    InjOn.eq_iff_Ioo_inter_singleton_bot_union_Ici_eq_empty (fun x hx y hy hxy ↦ ?_)
      h0b hs ht hst⟩
  · rw [hfa x hx, hfa y hy] at hxy
    exact Subtype.ext (by linarith)
  · rw [hfb x hx, hfb y hy] at hxy
    exact Subtype.ext (by linarith)

-- The path in the circle that runs along the upper half circle from `1` to `-1`, back to `1`, and
-- then along the lower half circle to `-1`. Keeping the first run leaves the upper half circle.
example {f : unitInterval → Circle}
    (hf : ∀ t : unitInterval, f t = Circle.exp (π * min (3 * (t : ℝ)) (2 - 3 * t)))
    {a : unitInterval} (ha : (a : ℝ) = 1 / 3) :
    (∀ s ∈ Iic a ∪ {1}, ∀ t ∈ Iic a ∪ {1}, s < t →
      (f s = f t ↔ Ioo s t ∩ (Iic a ∪ {1}) = ∅)) ∧
      f '' (Iic a ∪ {1}) = {z : Circle | 0 ≤ (z : ℂ).im} := by
  have hfa (t : unitInterval) (ht : t ≤ a) : f t = Circle.exp (π * (3 * t)) := by
    have : (t : ℝ) ≤ a := ht
    rw [hf, min_eq_left (by linarith)]
  have hra (t : unitInterval) (ht : t ≤ a) : π * (3 * t) ∈ Icc 0 π := by
    have : (t : ℝ) ≤ a := ht
    exact ⟨by have := t.property.1; positivity, mul_le_of_le_one_right pi_pos.le (by linarith)⟩
  have ha1 : f a = f 1 := by
    rw [hfa a le_rfl, hf, ha, Icc.coe_one, min_eq_right (by norm_num), Circle.exp_eq_exp]
    exact ⟨1, by push_cast; ring⟩
  refine ⟨fun s hs t ht hst ↦ InjOn.eq_iff_Ioo_inter_Iic_union_singleton_top_eq_empty
    (fun x hx y hy hxy ↦ ?_) ha1 hs ht hst, ?_⟩
  · rw [hfa x hx, hfa y hy] at hxy
    have := Circle.exp_injOn_Icc (by linarith [pi_pos]) (hra x hx) (hra y hy) hxy
    exact Subtype.ext (by linarith [mul_left_cancel₀ pi_ne_zero this])
  rw [image_union, image_singleton, ← ha1, union_singleton,
    insert_eq_of_mem (mem_image_of_mem f self_mem_Iic)]
  refine Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [mem_ofPred_eq, hfa t ht, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact sin_nonneg_of_mem_Icc (hra t ht)
  · have h0 := Complex.arg_nonneg_iff.2 hz
    have h1 := (div_le_one pi_pos).2 (Complex.arg_le_pi z)
    have h2 : 0 ≤ Complex.arg z / π := by positivity
    have hle : (⟨Complex.arg z / π / 3, by linarith, by linarith⟩ : unitInterval) ≤ a :=
      Subtype.coe_le_coe.1 (by rw [ha]; dsimp only; linarith)
    refine ⟨_, hle, ?_⟩
    rw [hfa _ hle, mul_div_cancel₀ _ three_ne_zero, mul_div_cancel₀ _ pi_ne_zero, Circle.exp_arg]

-- Keeping the last run of the same path leaves the lower half circle.
example {f : unitInterval → Circle}
    (hf : ∀ t : unitInterval, f t = Circle.exp (π * min (3 * (t : ℝ)) (2 - 3 * t)))
    {b : unitInterval} (hb : (b : ℝ) = 2 / 3) :
    (∀ s ∈ {0} ∪ Ici b, ∀ t ∈ {0} ∪ Ici b, s < t →
      (f s = f t ↔ Ioo s t ∩ ({0} ∪ Ici b) = ∅)) ∧
      f '' ({0} ∪ Ici b) = {z : Circle | (z : ℂ).im ≤ 0} := by
  have hfb (t : unitInterval) (ht : b ≤ t) : f t = Circle.exp (π * (2 - 3 * t)) := by
    have : (b : ℝ) ≤ t := ht
    rw [hf, min_eq_right (by linarith)]
  have hrb (t : unitInterval) (ht : b ≤ t) : π * (2 - 3 * t) ∈ Icc (-π) 0 := by
    have : (b : ℝ) ≤ t := ht
    have := t.property.2
    constructor <;> nlinarith [pi_pos]
  have h0b : f 0 = f b := by
    rw [hf 0, hfb b le_rfl, hb, Icc.coe_zero, min_eq_left (by norm_num)]
    norm_num
  refine ⟨fun s hs t ht hst ↦ InjOn.eq_iff_Ioo_inter_singleton_bot_union_Ici_eq_empty
    (fun x hx y hy hxy ↦ ?_) h0b hs ht hst, ?_⟩
  · rw [hfb x hx, hfb y hy] at hxy
    have := Circle.exp_injOn_Icc (by linarith [pi_pos]) (hrb x hx) (hrb y hy) hxy
    exact Subtype.ext (by linarith [mul_left_cancel₀ pi_ne_zero this])
  rw [image_union, image_singleton, h0b, singleton_union,
    insert_eq_of_mem (mem_image_of_mem f self_mem_Ici)]
  refine Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨t, ht, rfl⟩
    rw [mem_ofPred_eq, hfb t ht, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact sin_nonpos_of_nonpos_of_neg_pi_le (hrb t ht).2 (hrb t ht).1
  · -- The inverse of `z` lies in the upper half circle.
    have h0 : 0 ≤ Complex.arg (z⁻¹ : Circle) := Complex.arg_nonneg_iff.2 (by
      rw [Circle.coe_inv_eq_conj, Complex.conj_im]
      exact neg_nonneg.2 hz)
    have h1 := (div_le_one pi_pos).2 (Complex.arg_le_pi (z⁻¹ : Circle))
    have h2 : 0 ≤ Complex.arg (z⁻¹ : Circle) / π := by positivity
    have hle : b ≤ (⟨(2 + Complex.arg (z⁻¹ : Circle) / π) / 3, by linarith, by linarith⟩ :
        unitInterval) := Subtype.coe_le_coe.1 (by rw [hb]; dsimp only; linarith)
    refine ⟨_, hle, ?_⟩
    rw [hfb _ hle, mul_div_cancel₀ _ three_ne_zero, sub_add_cancel_left, mul_neg,
      mul_div_cancel₀ _ pi_ne_zero, Circle.exp_neg, Circle.exp_arg, inv_inv]
