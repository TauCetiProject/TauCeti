/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Int.Face
public import Mathlib.Analysis.Convex.Function

/-!
# Regularity of supporting values of integer-indexed height sequences

For a two-sided height sequence `a : ℤ → WithTop ℝ`, the pairs of a slope and an intercept of its
supporting lines form a convex set in the plane. Its projection to the slopes is the set where
the supporting value `TauCeti.intSupportingValue a σ` is not `⊥`; this set is therefore convex,
and on it the real supporting value is concave. No convexity or admissibility of `a` is needed.

Unlike in the one-sided case the set of slopes need not be a half-line: for the heights `|n|` the
supporting value is `0` when `|σ| ≤ 1` and `⊥` otherwise.

## Main results

* `TauCeti.convex_setOf_isIntSupportingLine`: the supporting lines form a convex set.
* `TauCeti.convex_setOf_intSupportingValue_ne_bot`: the slopes with supporting value not `⊥` form a
  convex set.
* `TauCeti.concaveOn_intSupportingValue_toReal`: the real supporting value is concave.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Graduate Texts in Mathematics 58, Springer, 1984, Chapter IV §§3–4.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

namespace TauCeti

/-- The supporting lines of a two-sided sequence, as pairs of a slope and an intercept, form a
convex set. -/
theorem convex_setOf_isIntSupportingLine (a : ℤ → WithTop ℝ) :
    Convex ℝ {p : ℝ × ℝ | IsIntSupportingLine a p.1 p.2} := by
  intro p hp q hq u v hu hv huv
  refine isIntSupportingLine_iff_forall.mpr fun n => ?_
  have hpn : ((p.2 + p.1 * n : ℝ) : WithTop ℝ) ≤ a n := isIntSupportingLine_iff_forall.mp hp n
  have hqn : ((q.2 + q.1 * n : ℝ) : WithTop ℝ) ≤ a n := isIntSupportingLine_iff_forall.mp hq n
  generalize a n = z at hpn hqn ⊢
  induction z using WithTop.recTopCoe with
  | top => exact le_top
  | coe r =>
    rw [WithTop.coe_le_coe] at hpn hqn ⊢
    calc (u • p + v • q).2 + (u • p + v • q).1 * n
        = u * (p.2 + p.1 * n) + v * (q.2 + q.1 * n) := by
          simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
      _ ≤ r := convex_Iic r hpn hqn hu hv huv

/-- The slopes at which the supporting value of a two-sided sequence is not `⊥` form a convex
set. Unlike in the one-sided case it need not be a half-line. -/
theorem convex_setOf_intSupportingValue_ne_bot (a : ℤ → WithTop ℝ) :
    Convex ℝ {σ | intSupportingValue a σ ≠ ⊥} := by
  have himage : {σ | intSupportingValue a σ ≠ ⊥} =
      LinearMap.fst ℝ ℝ ℝ '' {p : ℝ × ℝ | IsIntSupportingLine a p.1 p.2} := by
    refine Set.ext fun σ => ⟨fun hσ => ?_, ?_⟩
    · obtain ⟨c, hc⟩ := intSupportingValue_ne_bot_iff.mp hσ
      exact ⟨(σ, c), isIntSupportingLine_iff_forall.mpr hc, rfl⟩
    · rintro ⟨⟨σ, c⟩, hc, rfl⟩
      exact intSupportingValue_ne_bot_iff.mpr ⟨c, isIntSupportingLine_iff_forall.mp hc⟩
  rw [himage]
  exact (convex_setOf_isIntSupportingLine a).linear_image _

/-- The real supporting value of a two-sided sequence is concave on the slopes where the
supporting value is not `⊥`. For the empty sequence it is the constant zero. No convexity or
admissibility is required. -/
theorem concaveOn_intSupportingValue_toReal (a : ℤ → WithTop ℝ) :
    ConcaveOn ℝ {σ | intSupportingValue a σ ≠ ⊥}
      (fun σ => (intSupportingValue a σ).toReal) := by
  obtain rfl | ha := eq_or_ne a ⊤
  · simpa using concaveOn_const (0 : ℝ) (convex_setOf_intSupportingValue_ne_bot ⊤)
  -- The hypograph is the set of supporting lines.
  refine concaveOn_of_convex_hypograph ?_
  convert convex_setOf_isIntSupportingLine a using 1
  refine Set.ext fun p => ⟨fun ⟨hσ, hc⟩ => isIntSupportingLine_iff.mpr
    ((EReal.coe_le_coe_iff.mpr hc).trans (EReal.coe_toReal_le hσ)), fun hc => ?_⟩
  have hc' := isIntSupportingLine_iff.mp hc
  exact ⟨ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hc', EReal.coe_le_coe_iff.mp
    (hc'.trans (EReal.le_coe_toReal (mt intSupportingValue_eq_top_iff.mp ha)))⟩

/-! ### Examples -/

/-- The supporting value of the heights `|n|` is `0` at every slope `σ` with `|σ| ≤ 1`. -/
example {σ : ℝ} (hσ : |σ| ≤ 1) :
    intSupportingValue (fun n : ℤ => ((|(n : ℝ)| : ℝ) : WithTop ℝ)) σ = 0 := by
  refine (intSupportingValue_eq_of_forall_le_of_eq (c := 0) (i := 0)
    (fun n => WithTop.coe_le_coe.mpr ?_) (by simp)).trans EReal.coe_zero
  rw [zero_add]
  calc σ * n ≤ |σ| * |(n : ℝ)| := (le_abs_self _).trans_eq (abs_mul σ n)
    _ ≤ |(n : ℝ)| := mul_le_of_le_one_left (abs_nonneg _) hσ

/-- The supporting value of the heights `|n|` is `⊥` at every slope `σ` with `1 < |σ|`. -/
example {σ : ℝ} (hσ : 1 < |σ|) :
    intSupportingValue (fun n : ℤ => ((|(n : ℝ)| : ℝ) : WithTop ℝ)) σ = ⊥ := by
  refine intSupportingValue_eq_bot_iff.mpr fun c => ?_
  -- Far out on the side of the sign of `σ` the line lies above the heights.
  obtain ⟨m, hm⟩ := exists_nat_gt (-c / (|σ| - 1))
  rw [div_lt_iff₀ (sub_pos.mpr hσ)] at hm
  rcases abs_cases σ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hm
  · exact ⟨m, WithTop.coe_lt_coe.mpr (by rw [Int.cast_natCast, Nat.abs_cast]; linarith)⟩
  · exact ⟨-m, WithTop.coe_lt_coe.mpr (by
      rw [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]; linarith)⟩

end TauCeti
