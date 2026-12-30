/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Convex.Star

/-!
# Bi-Lipschitz radial rescaling of star-shaped sets

An open set star-shaped about every point of a ball has a Lipschitz gauge relative to the
centre of that ball. This lets one use radial coordinates even on nonconvex sets, for
example the patches cut out by boundary charts of a Lipschitz domain.

For two such nonempty bounded sets the radial change of coordinates is globally bi-Lipschitz.
We use Yury Kudryashov's `gaugeRescaleEquiv` from Mathlib, deriving continuity in both
directions from quantitative bounds. The translation to prescribed centres follows
`TauCeti.exists_homeomorph_image_eq_of_mem_interior` in `TauCeti.Analysis.Convex.Gauge.Rescale`.
-/

public section

open Metric Set
open scoped Pointwise NNReal

namespace TauCeti

/-- The gauge of a set star-shaped about every point of `t` is subadditive with the
increment measured by the gauge of `t`. Adapted from Mathlib's `gauge_add_le` in
`Mathlib.Analysis.Convex.Gauge` by Yaël Dillies and Bhavik Mehta. -/
theorem gauge_add_le_of_forall_starConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s t : Set E} (ht : Absorbent ℝ t) (h : ∀ z ∈ t, StarConvex ℝ z s) (x y : E) :
    gauge s (x + y) ≤ gauge s x + gauge t y := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [gauge_empty, gauge_nonneg]
  have ha := ht.mono (hs.subset_of_forall_starConvex h)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨a, ha, ha', u, hu, rfl⟩ :=
    exists_lt_of_gauge_lt ha (lt_add_of_pos_right (gauge s x) (half_pos hε))
  obtain ⟨b, hb, hb', v, hv, rfl⟩ :=
    exists_lt_of_gauge_lt ht (lt_add_of_pos_right (gauge t y) (half_pos hε))
  refine (gauge_le_of_mem (a := a + b) (by positivity) ?_).trans_lt (by linarith)
  rw [mem_smul_set_iff_inv_smul_mem₀ (by positivity : a + b ≠ 0), smul_add, add_comm,
    smul_smul, smul_smul]
  refine h v hv hu (by positivity) (by positivity) ?_
  rw [← mul_add, add_comm, inv_mul_cancel₀ (by positivity)]

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s t : Set E}

/-- A ball of star centres gives the same Lipschitz bound for the gauge as an inscribed
ball in the convex case. -/
theorem lipschitzWith_gauge_of_forall_starConvex {r : ℝ≥0} (hr : 0 < r)
    (h : ∀ z ∈ ball (0 : E) r, StarConvex ℝ z s) :
    LipschitzWith r⁻¹ (gauge s) := by
  refine LipschitzWith.of_le_add_mul _ fun x y ↦ ?_
  calc
    gauge s x = gauge s (y + (x - y)) := by simp
    _ ≤ gauge s y + gauge (ball (0 : E) r) (x - y) :=
      gauge_add_le_of_forall_starConvex (absorbent_ball_zero hr) h _ _
    _ = _ := by rw [gauge_ball r.coe_nonneg, div_eq_inv_mul, NNReal.coe_inv, dist_eq_norm]

/-- A bound on the outer radius of an absorbent set gives a lower bound on its gauge. -/
theorem norm_le_mul_gauge {R : ℝ} (hs : Absorbent ℝ s)
    (h : s ⊆ closedBall 0 R) (x : E) : ‖x‖ ≤ R * gauge s x := by
  rcases le_or_gt R 0 with hR | hR
  · obtain ⟨a, _, y, hy, rfl⟩ := hs.gauge_set_nonempty (x := x)
    have hyR := mem_closedBall_zero_iff.mp (h hy)
    have hz := le_antisymm hR ((norm_nonneg _).trans hyR)
    simp [hz, norm_smul, le_antisymm (hyR.trans hR) (norm_nonneg _)]
  rw [mul_comm, ← div_le_iff₀ hR, ← gauge_closedBall hR.le]
  exact gauge_mono hs h x

/-- A global Lipschitz bound for radial rescaling. Only the target needs a bound on
its outer radius. The estimate holds through the origin, where the quotient of gauges
need not be continuous. -/
theorem lipschitzWith_gaugeRescale {K L R : ℝ≥0} (hs : LipschitzWith K (gauge s))
    (ht : LipschitzWith L (gauge t)) (hR : ∀ x, ‖x‖ ≤ R * gauge t x) :
    LipschitzWith (K * R * (2 + R * L)) (gaugeRescale s t) := by
  let c (x : E) := gauge s x / gauge t x
  have hc (x) : 0 ≤ c x := div_nonneg (gauge_nonneg _) (gauge_nonneg _)
  have hbound (x) : gauge s x ≤ K * (R : ℝ) * gauge t x := by
    rw [mul_assoc]
    exact (le_abs_self _).trans ((hs.norm_le_mul gauge_zero x).trans
      (mul_le_mul_of_nonneg_left (hR x) K.coe_nonneg))
  have hmul (x) : c x * gauge t x = gauge s x := by
    rcases eq_or_ne (gauge t x) 0 with hx | hx
    · rw [hx, mul_zero]
      exact le_antisymm (gauge_nonneg _) (by simpa [hx] using hbound x)
    exact div_mul_cancel₀ _ hx
  have hle (x) : c x ≤ K * (R : ℝ) :=
    div_le_of_le_mul₀ (gauge_nonneg _) (by positivity) (hbound x)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  -- Cancel the denominator against the length of the vector it multiplies.
  have hd : |c x - c y| * gauge t y ≤ K * R * (L * dist x y) + K * dist x y := by
    rw [← abs_of_nonneg (gauge_nonneg (s := t) y), ← abs_mul, sub_mul, hmul]
    have he : c x * gauge t y - gauge s y =
        c x * (gauge t y - gauge t x) + (gauge s x - gauge s y) := by
      rw [mul_sub, hmul]; ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add ?_ (by simpa [Real.dist_eq] using hs.dist_le_mul x y))
    rw [abs_mul, abs_of_nonneg (hc x)]
    exact mul_le_mul (hle x) (by simpa [Real.dist_eq, dist_comm y x] using ht.dist_le_mul y x)
      (abs_nonneg _) (by positivity)
  rw [gaugeRescale_def, gaugeRescale_def, dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c x • y) _).trans ?_
  rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (hc x), ← dist_eq_norm]
  calc
    _ ≤ K * R * dist x y + |c x - c y| * (R * gauge t y) :=
      add_le_add (mul_le_mul_of_nonneg_right (hle x) dist_nonneg)
        (mul_le_mul_of_nonneg_left (hR y) (abs_nonneg _))
    _ ≤ _ := by
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hd R.coe_nonneg]

end TauCeti

/-- On an open star-shaped neighbourhood, the strict unit sublevel of the gauge
recovers the set itself. -/
theorem StarConvex.gauge_lt_one_iff_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] {s : Set E}
    (h : StarConvex ℝ 0 s) (hs : IsOpen s) (hne : s.Nonempty) {x : E} :
    gauge s x < 1 ↔ x ∈ s := by
  have ha := absorbent_nhds_zero (𝕜 := ℝ) (hs.mem_nhds (h.mem hne))
  exact ⟨fun hx ↦ by_contra fun hn ↦ hx.not_ge (one_le_gauge_of_notMem h (ha x) hn),
    gauge_lt_one_of_mem_of_isOpen hs⟩

namespace TauCeti

/-- Collect the translated hypotheses needed for the two directions of the radial map. -/
private theorem translated_gauge_bounds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {p : E} {r R : ℝ≥0}
    (hs : IsOpen s) (hne : s.Nonempty) (hr : 0 < r)
    (hstar : ∀ z ∈ ball p r, StarConvex ℝ z s) (hb : s ⊆ closedBall p R) :
    Absorbent ℝ (-p +ᵥ s) ∧ Bornology.IsVonNBounded ℝ (-p +ᵥ s) ∧
      LipschitzWith r⁻¹ (gauge (-p +ᵥ s)) ∧
      (∀ x, ‖x‖ ≤ R * gauge (-p +ᵥ s) x) ∧ (∀ x, gauge (-p +ᵥ s) x < 1 ↔ x ∈ -p +ᵥ s) := by
  have ht : ∀ z ∈ ball (0 : E) r, StarConvex ℝ z (-p +ᵥ s) := by
    intro z hz
    have hm : p + z ∈ ball p r := by simpa [mem_ball, dist_eq_norm] using hz
    simpa only [neg_add_cancel_left, ← image_vadd, vadd_eq_add] using
      (hstar _ hm).add_left (-p)
  have ht₀ := ht 0 (mem_ball_self hr)
  have hn : (-p +ᵥ s).Nonempty := hne.vadd_set
  have ha := absorbent_nhds_zero (𝕜 := ℝ) ((hs.vadd (-p)).mem_nhds (ht₀.mem hn))
  have hB : -p +ᵥ s ⊆ closedBall (0 : E) R := by
    simpa only [Metric.vadd_closedBall, vadd_eq_add, neg_add_cancel] using
      (vadd_set_mono hb : -p +ᵥ s ⊆ -p +ᵥ closedBall p R)
  exact ⟨ha, NormedSpace.isVonNBounded_of_isBounded ℝ (isBounded_closedBall.subset hB),
    lipschitzWith_gauge_of_forall_starConvex hr ht, norm_le_mul_gauge ha hB,
    fun _ ↦ ht₀.gauge_lt_one_iff_mem (hs.vadd (-p)) hn⟩

/-- Two nonempty open sets star-shaped about balls are related by an ambient
bi-Lipschitz homeomorphism sending the specified centres to one another.
The constants depend only on the radii of the balls of star centres and the outer radii. -/
theorem _root_.IsOpen.exists_homeomorph_image_eq_of_forall_starConvex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s t : Set E}
    {p q : E} {r R u U : ℝ≥0} (hs : IsOpen s) (ht : IsOpen t)
    (hsne : s.Nonempty) (htne : t.Nonempty) (hr : 0 < r) (hu : 0 < u)
    (hstar : ∀ z ∈ ball p r, StarConvex ℝ z s) (htstar : ∀ z ∈ ball q u, StarConvex ℝ z t)
    (hsb : s ⊆ closedBall p R) (htb : t ⊆ closedBall q U) :
    ∃ e : E ≃ₜ E, e p = q ∧ e '' s = t ∧ LipschitzWith (r⁻¹ * U * (2 + U * u⁻¹)) e ∧
      LipschitzWith (u⁻¹ * R * (2 + R * r⁻¹)) e.symm := by
  obtain ⟨sa, sb, sl, sn, sm⟩ := translated_gauge_bounds hs hsne hr hstar hsb
  obtain ⟨ta, tb, tl, tn, tm⟩ := translated_gauge_bounds ht htne hu htstar htb
  have hf := lipschitzWith_gaugeRescale (R := U) sl tl tn
  have hg := lipschitzWith_gaugeRescale (R := R) tl sl sn
  let f : E ≃ₜ E := ⟨gaugeRescaleEquiv _ _ sa sb ta tb, hf.continuous, hg.continuous⟩
  have hf_apply (x) : f x = gaugeRescale (-p +ᵥ s) (-q +ᵥ t) x := rfl
  have him : f '' (-p +ᵥ s) = -q +ᵥ t := by
    rw [eq_comm, ← Set.preimage_eq_iff_eq_image f.bijective]
    ext x
    rw [mem_preimage, ← tm, ← sm, hf_apply, gauge_gaugeRescale _ ta tb]
  let e := (Homeomorph.addLeft (-p)).trans (f.trans (Homeomorph.addLeft q))
  have he : ⇑e = fun x ↦ q + f (-p + x) := by ext; simp [e]
  refine ⟨e, by simp [he, hf_apply], ?_, ?_, ?_⟩
  · rw [he]
    simpa only [← image_vadd, vadd_eq_add, image_image] using
      congrArg (fun A ↦ q +ᵥ A) him |>.trans (vadd_neg_vadd q t)
  · simpa only [he, hf_apply, Function.comp_def, one_mul, mul_one] using
      (isometry_add_left q).lipschitzWith.comp (hf.comp (isometry_add_left (-p)).lipschitzWith)
  · have hg_apply (x) : f.symm x = gaugeRescale (-q +ᵥ t) (-p +ᵥ s) x := rfl
    have he' : ⇑e.symm = fun x ↦ p + f.symm (-q + x) := by
      ext; simp [e, Homeomorph.addLeft_symm]
    simpa only [he', hg_apply, Function.comp_def, one_mul, mul_one] using
      (isometry_add_left p).lipschitzWith.comp (hg.comp (isometry_add_left (-q)).lipschitzWith)

end TauCeti
