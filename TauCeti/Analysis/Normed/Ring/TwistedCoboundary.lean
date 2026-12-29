/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Group.Ultra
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

There is also a relative version, for a closed additive subgroup `J` of `B`. If every small `y : B`
is close to a sum `x + (f w - g w)` with `x ∈ J`, where none of the terms is larger than `y`, then
every `b` near `1` satisfies `b * g u = f u * (1 + x)` for a unit `u` of `A` near `1` and some
`x ∈ J`.

## Main results

* `RingHom.exists_units_map_eq_mul_map`: the statement above, if both homomorphisms are bounded by
  `M` and the numbers `C * ‖b - 1‖` and `M * (C * ‖b - 1‖)` are less than one.
* `RingHom.exists_units_mul_map_eq_map_mul_one_add`: the relative version.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: Foundations*, Lemma 2.7.2. The case
  `A = R₁ × R₂`, with the two homomorphisms that factor through the projections, is the
  factorization of that lemma, and the proof here is the same iteration. The relative version is
  the iteration in the proof of Lemma 7.1.2.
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

/-- Multiplication by an element at distance less than one from `1` preserves norms. -/
private theorem norm_mul_of_norm_sub_one_lt_one {a : A} (ha : ‖a - 1‖ < 1) (z : A) :
    ‖a * z‖ = ‖z‖ := by
  simpa using TauCeti.norm_one_add_mul_of_norm_lt_one ha z

/-- One step of the approximation for `exists_units_mul_map_eq_map_mul_one_add`. If the error
`b * g u - f u * (1 + x)` has norm at most `ε ≤ δ`, then it can be made smaller by the factor
`max κ δ` when `u` and `x` move by at most `ε`. -/
private theorem exists_norm_mul_map_sub_map_mul_le [HasSummableGeomSeries A] {f g : A →+* B}
    {J : AddSubgroup B} {b : B} {δ κ ε : ℝ} (hδ : δ < 1) (hεδ : ε ≤ δ)
    (hfg : ∀ y, ‖y‖ ≤ ε → ∃ x ∈ J, ∃ w, ‖x‖ ≤ ε ∧ ‖w‖ ≤ ε ∧ ‖f w‖ ≤ ε ∧ ‖g w‖ ≤ ε ∧
      ‖y - (x + (f w - g w))‖ ≤ κ * ε)
    {u : A} {x : B} (hu : ‖u - 1‖ ≤ δ) (hfu : ‖f u - 1‖ ≤ δ) (hgu : ‖g u - 1‖ ≤ δ) (hx : ‖x‖ ≤ δ)
    (hb : ‖b * g u - f u * (1 + x)‖ ≤ ε) :
    ∃ (u' : A) (x' : B), ‖u' - u‖ ≤ ε ∧ ‖f u' - f u‖ ≤ ε ∧ ‖g u' - g u‖ ≤ ε ∧ x' - x ∈ J ∧
      ‖x' - x‖ ≤ ε ∧ ‖b * g u' - f u' * (1 + x')‖ ≤ max κ δ * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hb
  obtain ⟨v, rfl⟩ : IsUnit u := by
    simpa using IsUnit.one_sub_of_norm_lt_one (x := 1 - u) (by rw [norm_sub_rev]; linarith)
  replace hfu := hfu.trans_lt hδ
  -- Write the error as `f u * e` and split `e`.
  have hfe : f v * (f ↑v⁻¹ * (b * g v - f v * (1 + x))) = b * g v - f v * (1 + x) := by
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  have he : ‖f ↑v⁻¹ * (b * g v - f v * (1 + x))‖ ≤ ε := by
    rwa [← norm_mul_of_norm_sub_one_lt_one hfu, hfe]
  generalize f ↑v⁻¹ * (b * g v - f v * (1 + x)) = e at hfe he
  obtain ⟨y, hyJ, w, hy, hw, hfw, hgw, hr⟩ := hfg e he
  refine ⟨v * (1 + w), x + y, ?_, ?_, ?_, by simpa, by simpa, ?_⟩
  · rwa [mul_add, mul_one, add_sub_cancel_left,
      norm_mul_of_norm_sub_one_lt_one (hu.trans_lt hδ)]
  · rwa [map_mul, map_add, map_one, mul_add, mul_one, add_sub_cancel_left,
      norm_mul_of_norm_sub_one_lt_one hfu]
  · rwa [map_mul, map_add, map_one, mul_add, mul_one, add_sub_cancel_left,
      norm_mul_of_norm_sub_one_lt_one (hgu.trans_lt hδ)]
  · have hbv : b * g v = f v * (1 + x + e) := by rw [mul_add, hfe]; abel
    have herr : b * g (v * (1 + w)) - f (v * (1 + w)) * (1 + (x + y)) =
        f v * (e - (y + (f w - g w)) + ((x + e) * g w - f w * (x + y))) := by
      rw [map_mul g, ← mul_assoc, hbv]
      simp only [map_mul, map_add, map_one]
      noncomm_ring
    have hxe : ‖x + e‖ ≤ δ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (he.trans hεδ))
    have hxy : ‖x + y‖ ≤ δ :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (hy.trans hεδ))
    rw [herr, norm_mul_of_norm_sub_one_lt_one hfu, max_mul_of_nonneg _ _ hε]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hr
      ((IsUltrametricDist.norm_sub_le_max _ _).trans (max_le (norm_mul_le_of_le hxe hgw) ?_)))
    rw [mul_comm δ]
    exact norm_mul_le_of_le hfw hxy

omit [IsUltrametricDist A] [IsUltrametricDist B] in
/-- If `u k` tends to a unit `v` and the errors `b * g (u k) - f (u k) * (1 + x k)` tend to zero for
a bounded sequence `x`, then `x` converges. No completeness is needed. -/
private theorem tendsto_of_tendsto_mul_map_sub_map_mul {f g : A →+* B} {b : B} {δ : ℝ} {v : Aˣ}
    {u : ℕ → A} {x : ℕ → B} (hf : Tendsto (fun k ↦ f (u k)) atTop (𝓝 (f v)))
    (hg : Tendsto (fun k ↦ g (u k)) atTop (𝓝 (g v))) (hx : ∀ k, ‖x k‖ ≤ δ)
    (h : Tendsto (fun k ↦ b * g (u k) - f (u k) * (1 + x k)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (f ↑v⁻¹ * (b * g v) - 1)) := by
  have h1 : Tendsto (fun k ↦ (f v - f (u k)) * (1 + x k)) atTop (𝓝 0) := by
    refine Tendsto.zero_mul_isBoundedUnder_le (by simpa using hf.const_sub (f v))
      (isBoundedUnder_of ⟨‖(1 : B)‖ + δ, fun k ↦ ?_⟩)
    exact (norm_add_le _ _).trans (by gcongr; exact hx k)
  have h2 := ((((hg.const_mul b).sub h).add h1).const_mul (f ↑v⁻¹)).sub_const 1
  rw [sub_zero, add_zero] at h2
  refine h2.congr fun k ↦ ?_
  rw [sub_sub_cancel, ← add_mul, add_sub_cancel, ← mul_assoc, ← map_mul, Units.inv_mul, map_one,
    one_mul, add_sub_cancel_left]

/-- **Elements near one as twisted coboundaries up to a closed subgroup.** Let `f, g : A →+* B` be
continuous homomorphisms of ultrametric normed rings, with `A` complete, let `J` be a closed
additive subgroup of `B`, and let `δ, κ < 1`. Suppose that for every `ε ∈ (0, δ]`, every `y : B`
with `‖y‖ ≤ ε` is a sum `x + (f w - g w)` up to an error of norm at most `κ * ε`, where `x ∈ J` and
where `x`, `w`, `f w` and `g w` have norm at most `ε`. If `‖b - 1‖ ≤ δ`, then
`b * g u = f u * (1 + x)` for a unit `u` of `A` and an element `x ∈ J`, where `u - 1`, `f u - 1`,
`g u - 1` and `x` have norm at most `δ`.

Compared with `exists_units_map_eq_mul_map`, the elements of `B` need not be differences
`f x - g x`, and the part of `b` that cannot be removed remains as the factor `1 + x`. -/
theorem exists_units_mul_map_eq_map_mul_one_add [CompleteSpace A] {f g : A →+* B}
    (hf : Continuous f) (hg : Continuous g) {J : AddSubgroup B} (hJ : IsClosed (J : Set B)) {b : B}
    {δ κ : ℝ} (hδ : δ < 1) (hκ : κ < 1)
    (hfg : ∀ ε, 0 < ε → ε ≤ δ → ∀ y, ‖y‖ ≤ ε → ∃ x ∈ J, ∃ w, ‖x‖ ≤ ε ∧ ‖w‖ ≤ ε ∧ ‖f w‖ ≤ ε ∧
      ‖g w‖ ≤ ε ∧ ‖y - (x + (f w - g w))‖ ≤ κ * ε)
    (hb : ‖b - 1‖ ≤ δ) :
    ∃ (u : Aˣ), ∃ x ∈ J, b * g u = f u * (1 + x) ∧ ‖(u : A) - 1‖ ≤ δ ∧ ‖f u - 1‖ ≤ δ ∧
      ‖g u - 1‖ ≤ δ ∧ ‖x‖ ≤ δ := by
  rcases ((norm_nonneg _).trans hb).eq_or_lt with rfl | hδ0
  · obtain rfl : b = 1 := by simpa [sub_eq_zero] using hb
    exact ⟨1, 0, J.zero_mem, by simp⟩
  set t := max κ δ
  have ht0 : 0 < t := lt_max_of_lt_right hδ0
  have ht1 : t < 1 := max_lt hκ hδ
  have hle (k : ℕ) : t ^ k * δ ≤ δ := mul_le_of_le_one_left hδ0.le (pow_le_one₀ ht0.le ht1.le)
  -- The pairs `(u, x)` that satisfy the bounds, with an error at most `ε`.
  let P (ε : ℝ) (p : A × B) : Prop := ‖p.1 - 1‖ ≤ δ ∧ ‖f p.1 - 1‖ ≤ δ ∧ ‖g p.1 - 1‖ ≤ δ ∧
    p.2 ∈ J ∧ ‖p.2‖ ≤ δ ∧ ‖b * g p.1 - f p.1 * (1 + p.2)‖ ≤ ε
  have hstep (k : ℕ) (p : {p // P (t ^ k * δ) p}) :
      ∃ p' : {p // P (t ^ (k + 1) * δ) p}, ‖p.val.1 - p'.val.1‖ ≤ δ * t ^ k := by
    obtain ⟨⟨u, x⟩, hu, hfu, hgu, hxJ, hx, he⟩ := p
    obtain ⟨u', x', hu', hfu', hgu', hxJ', hx', he'⟩ := exists_norm_mul_map_sub_map_mul_le hδ
      (hle k) (hfg _ (by positivity) (hle k)) hu hfu hgu hx he
    refine ⟨⟨(u', x'),
      IsUltrametricDist.norm_le_of_norm_sub_le hu (by simpa using hu'.trans (hle k)),
      IsUltrametricDist.norm_le_of_norm_sub_le hfu (by simpa using hfu'.trans (hle k)),
      IsUltrametricDist.norm_le_of_norm_sub_le hgu (by simpa using hgu'.trans (hle k)),
      by simpa using J.add_mem hxJ' hxJ,
      IsUltrametricDist.norm_le_of_norm_sub_le hx (hx'.trans (hle k)),
      he'.trans_eq (by ring)⟩, ?_⟩
    rwa [norm_sub_rev, mul_comm δ]
  choose next hnext using hstep
  let p (k : ℕ) : {p // P (t ^ k * δ) p} :=
    k.rec ⟨(1, 0), by simp [P, hδ0.le, J.zero_mem, hb]⟩ next
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    (SeminormedAddCommGroup.cauchySeq_of_le_geometric (u := fun k ↦ (p k).val.1) ht1
      fun k ↦ hnext k (p k))
  have hu1 : ‖u - 1‖ ≤ δ := le_of_tendsto' (hu.sub_const 1).norm fun k ↦ (p k).property.1
  obtain ⟨v, rfl⟩ : IsUnit u := by
    simpa using IsUnit.one_sub_of_norm_lt_one (x := 1 - u) (by rw [norm_sub_rev]; linarith)
  have hfu := (hf.tendsto v).comp hu
  have hgu := (hg.tendsto v).comp hu
  -- The second components converge as well, because the error tends to zero.
  have hx : Tendsto (fun k ↦ (p k).val.2) atTop (𝓝 (f ↑v⁻¹ * (b * g v) - 1)) := by
    refine tendsto_of_tendsto_mul_map_sub_map_mul hfu hgu (fun k ↦ (p k).property.2.2.2.2.1)
      (squeeze_zero_norm (fun k ↦ (p k).property.2.2.2.2.2) ?_)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1).mul_const δ
  refine ⟨v, _, hJ.mem_of_tendsto hx (.of_forall fun k ↦ (p k).property.2.2.2.1), ?_, hu1,
    le_of_tendsto' (hfu.sub_const 1).norm fun k ↦ (p k).property.2.1,
    le_of_tendsto' (hgu.sub_const 1).norm fun k ↦ (p k).property.2.2.1,
    le_of_tendsto' hx.norm fun k ↦ (p k).property.2.2.2.2.1⟩
  rw [add_sub_cancel, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

end RingHom
