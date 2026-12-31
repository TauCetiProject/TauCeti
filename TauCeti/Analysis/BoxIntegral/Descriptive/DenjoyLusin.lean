/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoxIntegral.Descriptive.RestrictedVariation
import TauCeti.Analysis.BoxIntegral.Descriptive.LusinN
import TauCeti.MeasureTheory.Covering.OneDim
import TauCeti.MeasureTheory.Function.Jacobian.ImageBound

/-!
# The Denjoy–Lusin theorem: VBG* functions are differentiable almost everywhere

A function `F : ℝ → ℝ` which is `VBG*` on an arbitrary set `E` is differentiable at almost every
point of `E`. The derivative is the ordinary one, not only the derivative within `E`: this is the
gain of the restricted variation, which sees `F` between the points of `E`, over the variation
on `E`.

For `ACG*` functions, which are `VBG*` and have Lusin's property (N), it follows that a function
with `deriv F ≥ 0` almost everywhere is monotone.

## Main results

* `TauCeti.IsVBGStarOn.ae_differentiableAt`: a function `VBG*` on `E` is differentiable at almost
  every point of `E`;
* `TauCeti.IsACGStarOn.monotoneOn_of_ae_deriv_nonneg`: a function `ACG*` on an order-connected set,
  with nonnegative derivative almost everywhere there, is monotone.

## Implementation notes

It is enough to treat a set `P` on which the restricted variation of `F` is finite. Let `V x` be the
restricted variation of `F` on `P ∩ (-∞, x]`, a monotone function. For `u < v` in `P` the
oscillation of `F` on `[u, v]` is at most `V v - V u`. Almost every `x ∈ P` is a point of
differentiability of `V` and of `F` restricted to `P`, and a density point of `P`. A point `y` near
such an `x` lies between points `u ≤ y ≤ v` of `P` at distance `o(y - x)` from each other, so that
`|F y - F v| ≤ V v - V u = o(y - x)`, and the derivative within `P` is the full derivative.

## References

* B. S. Thomson, *Real Functions*, Lecture Notes in Mathematics 1170, Springer, 1985,
  Theorem (44.1), p. 103.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace TauCeti

variable {F V : ℝ → ℝ} {E P : Set ℝ}

/-- Let `F` and `V` have derivatives `L` and `M` within `P` at `x`, let the oscillation of `F` about
its value at the right end of an interval with endpoints in `P` be at most the increment of `V`,
and let every `y` near `x` have points of `P` on both sides at distance at most `ε |y - x|`, for
each `ε > 0`. Then `F` has the full derivative `L` at `x`. -/
private theorem hasDerivAt_of_abs_sub_le {x L M : ℝ} (hF : HasDerivWithinAt F L P x)
    (hV : HasDerivWithinAt V M P x)
    (hFV : ∀ u ∈ P, ∀ v ∈ P, ∀ t ∈ Icc u v, |F t - F v| ≤ V v - V u)
    (hP : ∀ ε > 0, ∀ᶠ y in 𝓝 x, (P ∩ Icc (y - ε * |y - x|) y).Nonempty ∧
      (P ∩ Icc y (y + ε * |y - x|)).Nonempty) : HasDerivAt F L x := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hC : 0 < 6 + 2 * |M| + |L| := by positivity
  obtain ⟨η, hη, hη1, hηc⟩ : ∃ η > 0, η ≤ 1 ∧ η * (6 + 2 * |M| + |L|) ≤ c :=
    ⟨min 1 (c / (6 + 2 * |M| + |L|)), by positivity, min_le_left _ _,
      (le_div_iff₀ hC).1 (min_le_right _ _)⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (((hasDerivWithinAt_iff_isLittleO.1 hF).def hη).and
      ((hasDerivWithinAt_iff_isLittleO.1 hV).def hη)))
  filter_upwards [hP η hη, Metric.ball_mem_nhds x (half_pos hr)] with y hy hyr
  obtain ⟨⟨u, huP, hu⟩, v, hvP, hv⟩ := hy
  rw [mem_ball, Real.dist_eq] at hyr
  simp only [Real.dist_eq, Real.norm_eq_abs, smul_eq_mul] at hball ⊢
  have hh : η * |y - x| ≤ |y - x| := mul_le_of_le_one_left (abs_nonneg _) hη1
  -- Points of `P` this close to `y` satisfy the two derivative estimates at `x`.
  have key (z : ℝ) (hz : z ∈ P) (hzy : |z - y| ≤ η * |y - x|) :
      |F z - F x - (z - x) * L| ≤ η * (2 * |y - x|) ∧
        |V z - V x - (z - x) * M| ≤ η * (2 * |y - x|) := by
    have hzx : |z - x| ≤ 2 * |y - x| := by linarith [abs_sub_le z y x]
    have h := hball (hzx.trans_lt (by linarith)) hz
    exact ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩
  have huy : |u - y| ≤ η * |y - x| := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
  have hvy : |v - y| ≤ η * |y - x| := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
  have hLv : |(v - y) * L| ≤ η * |y - x| * |L| := by rw [abs_mul]; gcongr
  have hMv : |(v - u) * M| ≤ 2 * (η * |y - x|) * |M| := by
    rw [abs_mul]
    gcongr
    linarith [abs_sub_le v y u, abs_sub_comm y u]
  have h₁ := (abs_le.1 (hFV u huP v hvP y ⟨hu.2, hv.1⟩))
  have h₂ := abs_le.1 (key u huP huy).2
  have h₃ := abs_le.1 (key v hvP hvy).2
  have h₄ := abs_le.1 (key v hvP hvy).1
  have h₅ := mul_le_mul_of_nonneg_right hηc (abs_nonneg (y - x))
  rw [abs_le] at hLv hMv ⊢
  constructor <;> linarith

/-- Adding an interval `[c, d]` with endpoints in `P` to the families with endpoints in
`P ∩ (-∞, c]`: the restricted variation grows by at least the oscillation of `F` on `[c, d]`. -/
private theorem eVariationStarOn_inter_Iic_add_ediam_le {c d : ℝ} (hc : c ∈ P) (hd : d ∈ P)
    (hcd : c ≤ d) :
    eVariationStarOn F (P ∩ Iic c) + ediam (F '' Icc c d) ≤ eVariationStarOn F (P ∩ Iic d) := by
  have : Nonempty {p // IsIntervalFamilyIn (P ∩ Iic c) p} :=
    ⟨(0, fun _ ↦ 0), by simp [IsIntervalFamilyIn]⟩
  rw [eVariationStarOn, ENNReal.iSup_add]
  refine iSup_le fun ⟨p, hp⟩ ↦ ?_
  let I : Option ℕ → ℝ × ℝ := fun o ↦ o.elim (c, d) p.2
  have h := sum_ediam_image_Icc_le_eVariationStarOn (F := F) (E := P ∩ Iic d)
    (s := (Finset.range p.1).insertNone) (I := I) ?_ ?_
  · rw [Finset.sum_insertNone] at h
    rw [add_comm]
    exact h
  · rintro (_ | i) hi
    · exact ⟨⟨hc, hcd⟩, ⟨hd, le_rfl⟩, hcd⟩
    · have := hp.1 i (by simpa using hi)
      exact ⟨⟨this.1.1, this.1.2.trans hcd⟩, ⟨this.2.1.1, this.2.1.2.trans hcd⟩, this.2.2⟩
  · have hdisj (i : ℕ) (hi : i < p.1) : Disjoint (Ioo c d) (Ioo (p.2 i).1 (p.2 i).2) :=
      disjoint_left.2 fun t ht ht' ↦ (ht.1.trans ht'.2).not_ge (hp.1 i hi).2.1.2
    rintro (_ | i) hi (_ | j) hj hij
    · exact absurd rfl hij
    · exact hdisj j (by simpa using hj)
    · exact (hdisj i (by simpa using hi)).symm
    · exact hp.2 (by simpa using hi) (by simpa using hj) (by simpa using hij)

/-- A function with finite restricted variation on `P` is differentiable at almost every point of
`P`. -/
private theorem ae_differentiableAt_of_eVariationStarOn_ne_top (h : eVariationStarOn F P ≠ ∞) :
    ∀ᵐ x, x ∈ P → DifferentiableAt ℝ F x := by
  have hfin (x : ℝ) : eVariationStarOn F (P ∩ Iic x) ≠ ∞ :=
    ne_top_of_le_ne_top h (eVariationStarOn_mono inter_subset_left)
  let V (x : ℝ) : ℝ := (eVariationStarOn F (P ∩ Iic x)).toReal
  have hV : Monotone V := fun x y hxy ↦
    ENNReal.toReal_mono (hfin y) (eVariationStarOn_mono (by gcongr))
  have hFV : ∀ u ∈ P, ∀ v ∈ P, ∀ t ∈ Icc u v, |F t - F v| ≤ V v - V u := by
    intro u hu v hv t ht
    have huv := ht.1.trans ht.2
    have h₁ : eVariationStarOn F (P ∩ Iic u) + edist (F t) (F v) ≤
        eVariationStarOn F (P ∩ Iic v) := le_trans (by
      gcongr
      exact edist_le_ediam_of_mem (mem_image_of_mem F ht)
        (mem_image_of_mem F (right_mem_Icc.2 huv)))
      (eVariationStarOn_inter_Iic_add_ediam_le hu hv huv)
    have h₂ := ENNReal.toReal_mono (hfin v) h₁
    rw [ENNReal.toReal_add (hfin u) (edist_ne_top _ _), ← dist_edist, Real.dist_eq] at h₂
    exact le_sub_iff_add_le'.2 h₂
  have hBV : BoundedVariationOn F P := ne_top_of_le_ne_top h eVariationOn_le_eVariationStarOn
  have hdens : ∀ᵐ x, ∀ n : ℕ, x ∈ P → ∀ᶠ y in 𝓝 x,
      (P ∩ Icc (y - 1 / ((n : ℝ) + 1) * |y - x|) y).Nonempty ∧
        (P ∩ Icc y (y + 1 / ((n : ℝ) + 1) * |y - x|)).Nonempty :=
    ae_all_iff.2 fun n ↦ Real.ae_eventually_nonempty_inter_Icc P Nat.one_div_pos_of_nat
  filter_upwards [hBV.locallyBoundedVariationOn.ae_differentiableWithinAt_of_mem,
    hV.ae_differentiableAt, hdens] with x hFx hVx hx hxP
  refine (hasDerivAt_of_abs_sub_le (hFx hxP).hasDerivWithinAt hVx.hasDerivAt.hasDerivWithinAt hFV
    fun ε hε ↦ ?_).differentiableAt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx n hxP] with y hy
  exact ⟨hy.1.mono (by gcongr), hy.2.mono (by gcongr)⟩

/-- **The Denjoy–Lusin theorem.** A function which is `VBG*` on an arbitrary set `E` is
differentiable, as a function on the line, at almost every point of `E`. -/
theorem IsVBGStarOn.ae_differentiableAt (h : IsVBGStarOn F E) :
    ∀ᵐ x, x ∈ E → DifferentiableAt ℝ F x := by
  obtain ⟨S, rfl, hS⟩ := h
  filter_upwards [ae_all_iff.2 fun n ↦ ae_differentiableAt_of_eVariationStarOn_ne_top (hS n)]
    with x hx hxS
  obtain ⟨n, hn⟩ := mem_iUnion.1 hxS
  exact hx n hn

/-- **Monotonicity of `ACG*` functions.** A function which is `ACG*` on an order-connected set `E`,
with `deriv F x ≥ 0` for almost every `x ∈ E`, is monotone on `E`. Differentiability is not
assumed: it holds almost everywhere by `TauCeti.IsVBGStarOn.ae_differentiableAt`. -/
theorem IsACGStarOn.monotoneOn_of_ae_deriv_nonneg [hE : E.OrdConnected] (h : IsACGStarOn F E)
    (h0 : ∀ᵐ x, x ∈ E → 0 ≤ deriv F x) : MonotoneOn F E :=
  h.hasLusinN.monotoneOn_of_ae_deriv_nonneg hE h.1
    (h.isVBGStarOn.ae_differentiableAt.mono fun _ hx hxE ↦ hx (interior_subset hxE))
    (h0.mono fun _ hx hxE ↦ hx (interior_subset hxE))

end TauCeti
