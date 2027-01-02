/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Order.Monotone.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fencing a monotone function from below

Mathlib's fencing lemmas, such as `image_le_of_liminf_slope_right_lt_deriv_boundary'`, compare a
continuous function with a boundary `B` through its right slopes at the points where the two meet.
For a lower bound on a monotone function `f` continuity is not needed: the jumps of `f` go upwards,
so they cannot carry its graph below that of `B`. The comparison therefore applies to functions
such as the mass of the `r`-neighbourhood of a set, which may jump as `r` grows.

## Main results

* `MonotoneOn.le_image_of_frequently_lt_slope`: if `f` is monotone on `[a, b]`, `B a ≤ f a`, and
  `f` has right slopes above `B' x` arbitrarily close to each point `x` where `f x = B x`, then
  `B ≤ f` on `[a, b]`.
-/

public section

open Filter Set Topology

/-- **Fencing a monotone function from below.** Let `f` be monotone on `[a, b]` and let `B` be
continuous on `[a, b]` with right derivative `B'` on `[a, b)`. Suppose that `B a ≤ f a` and that,
at each point `x` of `[a, b)` with `f x = B x`, some `r > B' x` is exceeded by the slopes of `f`
between `x` and points `z > x` arbitrarily close to `x`. Then `B ≤ f` on `[a, b]`. The function `f`
need not be continuous. -/
theorem MonotoneOn.le_image_of_frequently_lt_slope {f B B' : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Icc a b)) (ha : B a ≤ f a) (hB : ContinuousOn B (Icc a b))
    (hB' : ∀ x ∈ Ico a b, HasDerivWithinAt B (B' x) (Ici x) x)
    (bound : ∀ x ∈ Ico a b, f x = B x → ∃ r > B' x, ∃ᶠ z in 𝓝[>] x, r < slope f x z) :
    ∀ ⦃x⦄, x ∈ Icc a b → B x ≤ f x := by
  intro x hx
  refine mem_of_csSup_mem_of_forall_exists_gt (s := {t | B t ≤ f t}) ?_ ha hx.1 ?_
  · -- At the supremum `c`, monotonicity gives `B t ≤ f t ≤ f c` for `t ≤ c`, and `B` is continuous.
    set S := {t | B t ≤ f t} ∩ Icc a x
    have hne : S.Nonempty := ⟨a, ha, left_mem_Icc.2 hx.1⟩
    have hbdd : BddAbove S := ⟨x, fun t ht ↦ ht.2.2⟩
    have hc : sSup S ∈ Icc a b :=
      ⟨le_csSup hbdd ⟨ha, left_mem_Icc.2 hx.1⟩, (csSup_le hne fun t ht ↦ ht.2.2).trans hx.2⟩
    have hcl := hB.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := f (sSup S)))
    refine (closure_minimal (fun t ht ↦ ?_) hcl (csSup_mem_closure hne hbdd)).2
    have ht' : t ∈ Icc a b := ⟨ht.2.1, ht.2.2.trans hx.2⟩
    exact ⟨ht', ht.1.trans (hf ht' hc (le_csSup hbdd ht))⟩
  · rintro t ⟨htB, hat, htx⟩
    have htb : t < b := htx.trans_le hx.2
    have hIoc : Ioc t x ∈ 𝓝[>] t := Ioc_mem_nhdsGT htx
    rcases (show B t ≤ f t from htB).lt_or_eq with hlt | heq
    · -- Below the graph of `f`, continuity of `B` and monotonicity of `f` suffice.
      have hBt := (hB t ⟨hat, htb.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ⟨hat, htb⟩)
      obtain ⟨u, huB, hu⟩ := ((hBt.eventually_lt_const hlt).and hIoc).exists
      exact ⟨u, huB.le.trans (hf ⟨hat, htb.le⟩ ⟨hat.trans hu.1.le, hu.2.trans hx.2⟩ hu.1.le), hu⟩
    · -- At a contact point compare the slopes of `f` and `B`.
      obtain ⟨r, hr, hfr⟩ := bound t ⟨hat, htb⟩ heq.symm
      have hBr := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1
        (hB' t ⟨hat, htb⟩).Ioi_of_Ici |>.eventually_lt_const hr
      obtain ⟨u, hfu, hBu, hu⟩ := (hfr.and_eventually (hBr.and hIoc)).exists
      refine ⟨u, ?_, hu⟩
      have := hBu.trans hfu
      rw [slope_def_field, slope_def_field, div_lt_div_iff_of_pos_right (sub_pos.2 hu.1), heq,
        sub_lt_sub_iff_right] at this
      exact this.le
