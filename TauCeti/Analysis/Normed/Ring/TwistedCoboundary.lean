/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.UnitBall

/-!
# Elements near one as twisted coboundaries of two ring homomorphisms

Let `f, g : A →+* B` be bounded homomorphisms of ultrametric normed rings, with `A` complete, such
that every `y : B` is a difference `f x - g x` with `‖x‖ ≤ C * ‖y‖`. This file passes from this
additive statement to the multiplicative one: every `b : B` that is close enough to `1` satisfies
`f u = b * g u` for a unit `u` of `A` with `‖u - 1‖ ≤ C * ‖b - 1‖`.

One step of the approximation takes `b - 1 = f x - g x` and `u = 1 + x`. Then
`(f u)⁻¹ * b * g u - 1 = (f u)⁻¹ * (b - 1) * g x`, which is quadratically small in `b - 1`.

## Main results

* `RingHom.exists_units_map_eq_mul_map`: the statement above, if both homomorphisms are bounded by
  `M` and the numbers `C * ‖b - 1‖` and `M * (C * ‖b - 1‖)` are less than one.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: Foundations*, Lemma 2.7.2. The case
  `A = R₁ × R₂`, with the two homomorphisms that factor through the projections, is the
  factorization of that lemma, and the proof here is the same iteration.
-/

public section

open Filter Topology
open scoped NNReal

namespace RingHom

variable {A B : Type*} [NormedRing A] [IsUltrametricDist A] [NormedRing B] [IsUltrametricDist B]

/-- One step of the approximation: the error `b - 1` is replaced by one of norm at most
`M * (C * ‖b - 1‖) * ‖b - 1‖`. -/
private theorem exists_units_norm_map_inv_mul_mul_map_sub_one_le [HasSummableGeomSeries A]
    {f g : A →+* B} {M C : ℝ≥0} (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ M * ‖x‖)
    (hfg : ∀ y, ∃ x, f x - g x = y ∧ ‖x‖ ≤ C * ‖y‖) {b : B} (hb : C * ‖b - 1‖ < 1)
    (hb' : M * (C * ‖b - 1‖) < 1) :
    ∃ u : Aˣ, ‖(u : A) - 1‖ ≤ C * ‖b - 1‖ ∧
      ‖f ↑u⁻¹ * b * g u - 1‖ ≤ M * (C * ‖b - 1‖) * ‖b - 1‖ := by
  obtain ⟨x, hx, hxC⟩ := hfg (b - 1)
  have hx1 : ‖-x‖ < 1 := by rw [norm_neg]; exact hxC.trans_lt hb
  obtain ⟨u, hu⟩ := IsUnit.one_sub_of_norm_lt_one hx1
  have hinv : ‖(↑u⁻¹ : A) - 1‖ = ‖x‖ := by
    rw [← Ring.inverse_unit, hu, TauCeti.norm_inverse_one_sub_sub_one hx1, norm_neg]
  rw [sub_neg_eq_add] at hu
  refine ⟨u, by simpa [hu] using hxC, ?_⟩
  -- the new error is `(f u)⁻¹ * ((b - 1) * g x)`
  have hbx : b * g u - f u = (b - 1) * g x := by
    simp only [hu, map_add, map_one, eq_add_of_sub_eq hx]
    noncomm_ring
  have herr : f ↑u⁻¹ * b * g u - 1 = (b - 1) * g x + f (↑u⁻¹ - 1) * ((b - 1) * g x) := by
    have hfu : f ↑u⁻¹ * b * g u - 1 = f ↑u⁻¹ * (b * g u - f u) := by
      rw [mul_sub, ← map_mul, Units.inv_mul, map_one, mul_assoc]
    rw [hfu, hbx, map_sub, map_one]
    noncomm_ring
  have hgx : ‖(b - 1) * g x‖ ≤ M * (C * ‖b - 1‖) * ‖b - 1‖ := by
    rw [mul_comm _ ‖b - 1‖]
    exact norm_mul_le_of_le le_rfl ((hg x).trans (by gcongr))
  have hfx : ‖f (↑u⁻¹ - 1)‖ ≤ 1 := by
    refine (hf _).trans (le_trans ?_ hb'.le)
    rw [hinv]
    gcongr
  rw [herr]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans <| max_le hgx <|
    (TauCeti.norm_mul_le_of_norm_le_one_left hfx _).trans hgx

/-- The iteration: units `w k` whose errors decrease geometrically and whose consecutive differences
do so too. -/
private theorem exists_seq_units_norm_map_inv_mul_mul_map_sub_one_le [HasSummableGeomSeries A]
    {f g : A →+* B} {M C : ℝ≥0} (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ M * ‖x‖)
    (hfg : ∀ y, ∃ x, f x - g x = y ∧ ‖x‖ ≤ C * ‖y‖) {b : B} (hb : C * ‖b - 1‖ < 1)
    (hb' : M * (C * ‖b - 1‖) < 1) :
    ∃ w : ℕ → Aˣ, (∀ k, ‖(w k : A) - 1‖ ≤ C * ‖b - 1‖) ∧
      (∀ k, ‖f ↑(w k)⁻¹ * b * g (w k) - 1‖ ≤ (M * (C * ‖b - 1‖)) ^ k * ‖b - 1‖) ∧
      ∀ k, ‖(w k : A) - w (k + 1)‖ ≤ C * ‖b - 1‖ * (M * (C * ‖b - 1‖)) ^ k := by
  -- One long step: the bounds for the error, for the distance to `1` and for the differences all
  -- speak about the same recursively chosen sequence.
  set t : ℝ := M * (C * ‖b - 1‖) with ht
  have ht0 : 0 ≤ t := by positivity
  let e : Aˣ → B := fun w ↦ f ↑w⁻¹ * b * g w - 1
  have hstep (w : Aˣ) : ∃ v : Aˣ, ‖e w‖ ≤ ‖b - 1‖ →
      ‖(v : A) - 1‖ ≤ C * ‖e w‖ ∧ ‖e (w * v)‖ ≤ t * ‖e w‖ := by
    by_cases hw : ‖e w‖ ≤ ‖b - 1‖
    · have hw' : C * ‖e w‖ ≤ C * ‖b - 1‖ := by gcongr
      have hw'' : M * (C * ‖e w‖) ≤ t := by rw [ht]; gcongr
      obtain ⟨v, hv, hv'⟩ := exists_units_norm_map_inv_mul_mul_map_sub_one_le hf hg hfg
        (hw'.trans_lt hb) (hw''.trans_lt hb')
      have hwv : e (w * v) = f ↑v⁻¹ * (f ↑w⁻¹ * b * g w) * g v - 1 := by
        simp only [e, mul_inv_rev, Units.val_mul, map_mul, mul_assoc]
      exact ⟨v, fun _ ↦ ⟨hv, hwv ▸ hv'.trans (by gcongr)⟩⟩
    · exact ⟨1, fun h ↦ absurd h hw⟩
  choose v hv using hstep
  obtain ⟨w, hw0, hws⟩ : ∃ w : ℕ → Aˣ, w 0 = 1 ∧ ∀ k, w (k + 1) = w k * v (w k) :=
    ⟨fun k ↦ k.rec 1 fun _ w ↦ w * v w, rfl, fun _ ↦ rfl⟩
  have hle (k : ℕ) : t ^ k * ‖b - 1‖ ≤ ‖b - 1‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht0 hb'.le)
  have he (k : ℕ) : ‖e (w k)‖ ≤ t ^ k * ‖b - 1‖ := by
    induction k with
    | zero => simp [e, hw0]
    | succ k ih =>
      rw [hws, pow_succ', mul_assoc]
      exact (hv _ (ih.trans (hle k))).2.trans (by gcongr)
  have hvk (k : ℕ) : ‖(v (w k) : A) - 1‖ ≤ C * (t ^ k * ‖b - 1‖) :=
    (hv _ ((he k).trans (hle k))).1.trans (by gcongr; exact he k)
  -- a unit at distance less than one from `1` preserves norms
  have hdiff (k : ℕ) (hk : ‖(w k : A) - 1‖ ≤ C * ‖b - 1‖) :
      ‖(w (k + 1) : A) - w k‖ ≤ C * (t ^ k * ‖b - 1‖) := by
    have : (w (k + 1) : A) - w k = (1 + ((w k : A) - 1)) * ((v (w k) : A) - 1) := by
      rw [hws, Units.val_mul, add_sub_cancel, mul_sub, mul_one]
    rw [this, TauCeti.norm_one_add_mul_of_norm_lt_one (hk.trans_lt hb)]
    exact hvk k
  have hw (k : ℕ) : ‖(w k : A) - 1‖ ≤ C * ‖b - 1‖ := by
    induction k with
    | zero => simp only [hw0, Units.val_one, sub_self, norm_zero]; positivity
    | succ k ih =>
      rw [← sub_add_sub_cancel _ (w k : A) 1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans <|
        max_le ((hdiff k ih).trans (by gcongr; exact hle k)) ih
  refine ⟨w, hw, he, fun k ↦ ?_⟩
  rw [norm_sub_rev, mul_assoc, mul_comm ‖b - 1‖]
  exact hdiff k (hw k)

/-- **Elements near one are twisted coboundaries.** Let `f, g : A →+* B` be homomorphisms of
ultrametric normed rings with `‖f x‖ ≤ M * ‖x‖` and `‖g x‖ ≤ M * ‖x‖`, let `A` be complete, and
suppose that every `y : B` has the form `f x - g x` with `‖x‖ ≤ C * ‖y‖`. If `C * ‖b - 1‖ < 1` and
`M * (C * ‖b - 1‖) < 1`, then `f u = b * g u` for a unit `u` of `A` with
`‖u - 1‖ ≤ C * ‖b - 1‖`. -/
theorem exists_units_map_eq_mul_map [CompleteSpace A] {f g : A →+* B} {M C : ℝ≥0}
    (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ M * ‖x‖)
    (hfg : ∀ y, ∃ x, f x - g x = y ∧ ‖x‖ ≤ C * ‖y‖) {b : B} (hb : C * ‖b - 1‖ < 1)
    (hb' : M * (C * ‖b - 1‖) < 1) :
    ∃ u : Aˣ, ‖(u : A) - 1‖ ≤ C * ‖b - 1‖ ∧ f u = b * g u := by
  obtain ⟨w, hw, he, hd⟩ :=
    exists_seq_units_norm_map_inv_mul_mul_map_sub_one_le hf hg hfg hb hb'
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (SeminormedAddCommGroup.cauchySeq_of_le_geometric hb' hd)
  have hx1 : ‖x - 1‖ ≤ C * ‖b - 1‖ := le_of_tendsto' (hx.sub_const 1).norm hw
  obtain ⟨u, hu⟩ := IsUnit.one_sub_of_norm_lt_one (x := 1 - x)
    (by rw [norm_sub_rev]; exact hx1.trans_lt hb)
  rw [sub_sub_cancel] at hu
  refine ⟨u, by rwa [hu], ?_⟩
  -- pass to the limit in `f (w k) * (1 + error) = b * g (w k)`
  have he0 : Tendsto (fun k ↦ f ↑(w k)⁻¹ * b * g (w k) - 1) atTop (𝓝 0) :=
    squeeze_zero_norm he <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb').mul_const ‖b - 1‖
  have hfx := ((AddMonoidHomClass.continuous_of_bound f M hf).tendsto x).comp hx
  have hgx := ((AddMonoidHomClass.continuous_of_bound g M hg).tendsto x).comp hx
  have hlim := hfx.mul (he0.const_add 1)
  rw [add_zero, mul_one] at hlim
  rw [hu]
  refine tendsto_nhds_unique hlim ((hgx.const_mul b).congr fun k ↦ ?_)
  simp only [Function.comp_apply, add_sub_cancel, ← mul_assoc, ← map_mul, Units.mul_inv, map_one,
    one_mul]

end RingHom
