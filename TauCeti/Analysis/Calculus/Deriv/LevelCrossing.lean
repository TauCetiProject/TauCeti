/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Crossing a scalar level

Let `g : ℝ → ℝ` be continuous on `[a, b]`, and suppose that at every point of `[a, b]` where `g`
takes the value `c` it is differentiable with positive derivative. Then `g` can cross the level
`c` only upwards: once `g ≥ c`, it stays strictly above `c` at every later time of `[a, b]`
(`TauCeti.lt_image_of_deriv_pos_boundary`), and once `g ≤ c`, it was strictly below `c` at every
earlier time (`TauCeti.image_lt_of_deriv_pos_boundary`).

No differentiability is assumed away from the level. The statements are the strict, one-level
counterpart of Mathlib's fencing inequalities such as `image_le_of_deriv_right_lt_deriv_boundary`,
which assume a derivative estimate at every point of `[a, b)`. They are what is needed to show
that the trajectories of a vector field which crosses a hypersurface transversally in one
direction cross it only in that direction.

A uniform derivative lower bound also gives a crossing inside an open interval for
levels close to the value at an interior reference point. The absolute derivative version
allows either direction.

## Main results

* `TauCeti.lt_image_of_deriv_pos_boundary`: if `c ≤ g a`, then `c < g t` for every `t ∈ (a, b]`.
* `TauCeti.image_lt_of_deriv_pos_boundary`: if `g b ≤ c`, then `g t < c` for every `t ∈ [a, b)`.
* `TauCeti.existsUnique_level_of_le_abs_deriv`: quantitative existence and uniqueness.
* `TauCeti.surjective_of_le_abs_deriv`: a real function whose absolute derivative is bounded
  below by a positive constant is surjective.

## References

* B. Kleiner and J. Lott, *Notes on Perelman's papers*, Theorem 46.1.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter Set Topology

variable {g g' : ℝ → ℝ} {a b c : ℝ}

namespace TauCeti

/-- **A level crossed with positive derivative is crossed only upwards.** Let `g` be continuous
on `[a, b]`, with a positive derivative at every point of `[a, b]` where it takes the value `c`.
If `c ≤ g a`, then `c < g t` for every `t ∈ (a, b]`. -/
theorem lt_image_of_deriv_pos_boundary (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Icc a b, g t = c → HasDerivAt g (g' t) t ∧ 0 < g' t) (ha : c ≤ g a) :
    ∀ ⦃t⦄, t ∈ Ioc a b → c < g t := by
  -- First `c ≤ g` on `[a, b]`, by continuous induction.
  have hle : Icc a b ⊆ {t | c ≤ g t} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ha fun x ⟨hx, hxab⟩ y hy ↦ ?_
    · rw [inter_comm]
      exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hnhds : Icc a b ∈ 𝓝[>] x := Icc_mem_nhdsGT_of_mem hxab
    rcases (show c ≤ g x from hx).lt_or_eq with hlt | heq
    · -- Above the level, `g` stays above it for a while by continuity.
      have : ∀ᶠ s in 𝓝[>] x, c < g s := nhdsWithin_le_of_mem hnhds
        (hg x (Ico_subset_Icc_self hxab) (Ioi_mem_nhds hlt))
      exact (this.and (Ioc_mem_nhdsGT hy)).exists.imp fun s hs ↦ ⟨hs.1.le, hs.2⟩
    · -- On the level, `g` increases for a while since its derivative is positive.
      obtain ⟨hd, hpos⟩ := hg' x (Ico_subset_Icc_self hxab) heq.symm
      exact ((hd.hasDerivWithinAt.eventually_nhdsGT_lt_of_pos hpos).and
        (Ioc_mem_nhdsGT hy)).exists.imp fun s hs ↦ ⟨(heq.trans_lt hs.1).le, hs.2⟩
  -- A later return to the level would be approached from below, contradicting `c ≤ g`.
  intro t ht
  refine (hle (Ioc_subset_Icc_self ht)).lt_of_ne fun heq ↦ ?_
  obtain ⟨hd, hpos⟩ := hg' t (Ioc_subset_Icc_self ht) heq.symm
  obtain ⟨s, hs, hsab⟩ := ((hd.hasDerivWithinAt.eventually_nhdsLT_lt_of_pos hpos).and
    (Ioo_mem_nhdsLT ht.1)).exists
  exact (heq ▸ hs).not_ge (hle ⟨hsab.1.le, hsab.2.le.trans ht.2⟩)

/-- **A level crossed with positive derivative is crossed only upwards, looking backwards.** Let
`g` be continuous on `[a, b]`, with a positive derivative at every point of `[a, b]` where it takes
the value `c`. If `g b ≤ c`, then `g t < c` for every `t ∈ [a, b)`. -/
theorem image_lt_of_deriv_pos_boundary (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Icc a b, g t = c → HasDerivAt g (g' t) t ∧ 0 < g' t) (hb : g b ≤ c) :
    ∀ ⦃t⦄, t ∈ Ico a b → g t < c := fun _ ht ↦ not_le.1 fun hct ↦
  (lt_image_of_deriv_pos_boundary (hg.mono (Icc_subset_Icc_left ht.1))
    (fun s hs ↦ hg' s (Icc_subset_Icc_left ht.1 hs)) hct ⟨ht.2, le_rfl⟩).not_ge hb

/-- A positive derivative lower bound on `(a, b)` forces a unique crossing of each level
whose distance from `F x₀` is less than the bound times the distance from `x₀` to the nearer
endpoint. The strict bound forces `x₀` to lie in the interval. -/
theorem existsUnique_level_of_le_deriv {F : ℝ → ℝ} {a b x₀ m c : ℝ}
    (hm : 0 < m)
    (hderiv : ∀ t ∈ Ioo a b, m ≤ deriv F t)
    (hcenter : |F x₀ - c| < m * min (x₀ - a) (b - x₀)) :
    ∃! t : ℝ, t ∈ Ioo a b ∧ F t = c := by
  have hpos (t : ℝ) (ht : t ∈ Ioo a b) : 0 < deriv F t := hm.trans_le (hderiv t ht)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : DifferentiableAt ℝ F t :=
    differentiableAt_of_deriv_ne_zero (hpos t ht).ne'
  have hF : ContinuousOn F (Ioo a b) :=
    fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  have hdiv : |F x₀ - c| / m < min (x₀ - a) (b - x₀) :=
    (div_lt_iff₀ hm).2 (by simpa only [mul_comm] using hcenter)
  obtain ⟨δ, hδ, hδmin⟩ := exists_between hdiv
  have hδpos : 0 < δ := (div_nonneg (abs_nonneg _) hm.le).trans_lt hδ
  have hδa : δ < x₀ - a := hδmin.trans_le (min_le_left _ _)
  have hδb : δ < b - x₀ := hδmin.trans_le (min_le_right _ _)
  have hsub : Icc (x₀ - δ) (x₀ + δ) ⊆ Ioo a b := fun t ht ↦
    ⟨(by linarith : a < x₀ - δ).trans_le ht.1,
      ht.2.trans_lt (by linarith : x₀ + δ < b)⟩
  have hx : x₀ ∈ Icc (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hle : x₀ - δ ≤ x₀ + δ := hx.1.trans hx.2
  have hFc := hF.mono hsub
  have hbound (t : ℝ) (ht : t ∈ interior (Icc (x₀ - δ) (x₀ + δ))) : m ≤ deriv F t :=
    hderiv t (hsub (interior_subset ht))
  have hdc : DifferentiableOn ℝ F (interior (Icc (x₀ - δ) (x₀ + δ))) :=
    fun t ht ↦ (hd t (hsub (interior_subset ht))).differentiableWithinAt
  have hmean := (convex_Icc (x₀ - δ) (x₀ + δ)).mul_sub_le_image_sub_of_le_deriv hFc hdc hbound
  have hl := hmean (x₀ - δ) ⟨le_rfl, hle⟩ x₀ hx hx.1
  have hr := hmean x₀ hx (x₀ + δ) ⟨hle, le_rfl⟩ hx.2
  have hlδ : m * δ ≤ F x₀ - F (x₀ - δ) := by linarith only [hl]
  have hrδ : m * δ ≤ F (x₀ + δ) - F x₀ := by linarith only [hr]
  have hvalues : F (x₀ - δ) < c ∧ c < F (x₀ + δ) := by
    have hc := abs_lt.mp ((div_lt_iff₀ hm).1 hδ)
    rw [mul_comm δ m] at hc
    exact ⟨by linarith only [hlδ, hc.2], by linarith only [hrδ, hc.1]⟩
  obtain ⟨t, ht, htc⟩ := intermediate_value_Ioo hle hFc hvalues
  have htab := hsub (Ioo_subset_Icc_self ht)
  have hmono := strictMonoOn_of_deriv_pos (convex_Ioo a b) hF
    (fun t ht ↦ hpos t (interior_subset ht))
  exact ⟨t, ⟨htab, htc⟩, fun s hs ↦ hmono.injOn hs.1 htab (hs.2.trans htc.symm)⟩

/-- A positive lower bound on the absolute derivative gives a unique crossing in the open
interval when the error at the reference point is less than the lower bound times the distance
to the nearer endpoint. -/
theorem existsUnique_level_of_le_abs_deriv {F : ℝ → ℝ} {a b x₀ m c : ℝ}
    (hm : 0 < m)
    (hderiv : ∀ t ∈ Ioo a b, m ≤ |deriv F t|)
    (hcenter : |F x₀ - c| < m * min (x₀ - a) (b - x₀)) :
    ∃! t : ℝ, t ∈ Ioo a b ∧ F t = c := by
  have hne (t : ℝ) (ht : t ∈ Ioo a b) : deriv F t ≠ 0 :=
    abs_pos.mp (hm.trans_le (hderiv t ht))
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivWithinAt F (deriv F t) (Ioo a b) t :=
    (differentiableAt_of_deriv_ne_zero (hne t ht)).hasDerivAt.hasDerivWithinAt
  rcases (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b) hd hne).symm
    with hpos | hneg
  · exact existsUnique_level_of_le_deriv hm
      (fun t ht ↦ by simpa only [abs_of_pos (hpos t ht)] using hderiv t ht) hcenter
  · have hn (t : ℝ) (ht : t ∈ Ioo a b) : m ≤ deriv (fun s ↦ -F s) t := by
      rw [deriv.fun_neg]
      simpa only [abs_of_neg (hneg t ht)] using hderiv t ht
    have hc : |(-F x₀) - (-c)| < m * min (x₀ - a) (b - x₀) := by
      simpa only [neg_sub_neg, abs_sub_comm] using hcenter
    obtain ⟨t, ht, hu⟩ := existsUnique_level_of_le_deriv hm hn hc
    exact ⟨t, ⟨ht.1, neg_injective ht.2⟩,
      fun s hs ↦ hu s ⟨hs.1, congrArg Neg.neg hs.2⟩⟩

/-- A function on the real line whose absolute derivative is bounded away from zero takes
every real value. The lower bound already implies differentiability. -/
theorem surjective_of_le_abs_deriv {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x, c ≤ |deriv f x|) : Function.Surjective f := by
  intro y
  let r := |f 0 - y| / c + 1
  have hcenter : |f 0 - y| < c * min (0 - -r) (r - 0) := by
    rw [zero_sub, neg_neg, sub_zero, min_self, mul_comm, ← div_lt_iff₀ hc]
    exact lt_add_one _
  obtain ⟨x, ⟨-, hx⟩, -⟩ := existsUnique_level_of_le_abs_deriv hc (fun t _ ↦ hf t) hcenter
  exact ⟨x, hx⟩

end TauCeti
