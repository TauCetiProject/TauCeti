/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Group.Ultra

/-!
# Elements near one as twisted coboundaries of two ring homomorphisms

Let `f, g : A →+* B` be bounded homomorphisms of ultrametric normed rings, with `A` complete, such
that every `y : B` is a difference `f x - g x` with `‖x‖ ≤ C * ‖y‖`. This file passes from this
additive statement to the multiplicative one: every `b : B` that is close enough to `1` satisfies
`f u = b * g u` for a unit `u` of `A` with `‖u - 1‖ ≤ C * ‖b - 1‖`.

This is a special case of a relative version, for a closed additive submonoid `J` of `B`. There it
is enough that every small `y : B` is a sum `x + (f w - g w)` with `x ∈ J`, up to an error smaller
than `y` by a fixed factor, and with bounds for the terms. Then every `b` near `1` satisfies
`b * g u = f u * (1 + x)` for a unit `u` of `A` near `1` and some `x ∈ J`.

The equation is solved by successive approximation. One step splits the error
`b * g u - f u * (1 + x)` as `y + (f w - g w)` and replaces `u` by `u + w` and `x` by `x + y`. The
errors decrease geometrically.

## Main results

* `RingHom.exists_units_mul_map_eq_map_mul_one_add`: the relative version.
* `RingHom.exists_units_map_eq_mul_map`: the first statement above, if both homomorphisms are
  bounded by `M` and the numbers `C * ‖b - 1‖` and `M * (C * ‖b - 1‖)` are less than one.

## References

* K. S. Kedlaya, R. Liu, *Relative p-adic Hodge theory: Foundations*, Lemma 2.7.2. The case
  `A = R₁ × R₂` of `RingHom.exists_units_map_eq_mul_map`, with the two homomorphisms that factor
  through the projections, is the factorization of that lemma. The relative version is the iteration
  in the proof of Lemma 7.1.2.
-/

public section

open Filter Topology
open scoped NNReal

namespace RingHom

/-- One step of the approximation for `exists_units_mul_map_eq_map_mul_one_add`. If the error
`b * g u - f u * (1 + x)` has norm at most `ε ≤ δ`, then one can move `u` by at most `C * ε` and `x`
by at most `ε` such that the new error has norm at most `max κ (M * δ) * ε`. -/
private theorem exists_norm_mul_map_sub_map_mul_le {A B : Type*} [SeminormedRing A]
    [SeminormedRing B] [IsUltrametricDist B] {f g : A →+* B} {J : AddSubmonoid B} {b : B}
    {δ κ ε : ℝ} {C M : ℝ≥0}
    (hfg : ∀ y, ‖y‖ ≤ ε → ∃ x ∈ J, ∃ w, ‖x‖ ≤ ε ∧ ‖w‖ ≤ C * ε ∧ ‖f w‖ ≤ M * ε ∧ ‖g w‖ ≤ M * ε ∧
      ‖y - (x + (f w - g w))‖ ≤ κ * ε)
    (hεδ : ε ≤ δ) (hb : ‖b - 1‖ ≤ δ) {u : A} {x : B} (hfu : ‖f u - 1‖ ≤ M * δ) (hx : ‖x‖ ≤ δ)
    (he : ‖b * g u - f u * (1 + x)‖ ≤ ε) :
    ∃ (u' : A) (x' : B), ‖u' - u‖ ≤ C * ε ∧ ‖f u' - f u‖ ≤ M * ε ∧ ‖g u' - g u‖ ≤ M * ε ∧
      x' - x ∈ J ∧ ‖x' - x‖ ≤ ε ∧ ‖b * g u' - f u' * (1 + x')‖ ≤ max κ (M * δ) * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans he
  -- Split the error and add the two parts to `u` and `x`. The new error consists of the error of
  -- the splitting, which is at most `κ * ε`, and of products, which are at most `M * δ * ε`.
  obtain ⟨y, hyJ, w, hy, hw, hfw, hgw, hr⟩ := hfg _ he
  refine ⟨u + w, x + y, by simpa, by simpa, by simpa, by simpa, by simpa, ?_⟩
  have herr : b * g (u + w) - f (u + w) * (1 + (x + y)) =
      b * g u - f u * (1 + x) - (y + (f w - g w)) +
        ((b - 1) * g w - (f u - 1) * y - f w * (x + y)) := by
    simp only [map_add]
    noncomm_ring
  have hxy : ‖x + y‖ ≤ δ :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (hy.trans hεδ))
  rw [herr, max_mul_of_nonneg _ _ hε]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hr
    ((IsUltrametricDist.norm_sub_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)) ?_)))
  · exact (norm_mul_le_of_le hb hgw).trans_eq (by ring)
  · exact norm_mul_le_of_le hfu hy
  · exact (norm_mul_le_of_le hfw hxy).trans_eq (by ring)

variable {A B : Type*} [NormedRing A] [IsUltrametricDist A] [CompleteSpace A]

/-- **Elements near one as twisted coboundaries up to a closed submonoid.** Let `f, g : A →+* B` be
continuous homomorphisms from a complete ultrametric normed ring to an ultrametric seminormed ring,
let `J` be a closed additive submonoid of `B`, and let `κ`, `C * δ` and `M * δ` be less than one.
Suppose that for every `ε ∈ (0, δ]`, every `y : B` with `‖y‖ ≤ ε` is a sum `x + (f w - g w)` up to
an error of norm at most `κ * ε`, where `x ∈ J`, and where `x` has norm at most `ε`, `w` at most
`C * ε`, and `f w` and `g w` at most `M * ε`. If `‖b - 1‖ ≤ δ`, then `b * g u = f u * (1 + x)` for a
unit `u` of `A` and an element `x ∈ J`, where `u - 1` has norm at most `C * δ`, `f u - 1` and
`g u - 1` have norm at most `M * δ`, and `x` has norm at most `δ`. -/
theorem exists_units_mul_map_eq_map_mul_one_add [SeminormedRing B] [IsUltrametricDist B]
    {f g : A →+* B} (hf : Continuous f) (hg : Continuous g) {J : AddSubmonoid B}
    (hJ : IsClosed (J : Set B)) {b : B} {δ κ : ℝ} {C M : ℝ≥0} (hCδ : C * δ < 1) (hMδ : M * δ < 1)
    (hκ : κ < 1) (hfg : ∀ ε, 0 < ε → ε ≤ δ → ∀ y, ‖y‖ ≤ ε → ∃ x ∈ J, ∃ w, ‖x‖ ≤ ε ∧ ‖w‖ ≤ C * ε ∧
      ‖f w‖ ≤ M * ε ∧ ‖g w‖ ≤ M * ε ∧ ‖y - (x + (f w - g w))‖ ≤ κ * ε)
    (hb : ‖b - 1‖ ≤ δ) :
    ∃ (u : Aˣ), ∃ x ∈ J, b * g u = f u * (1 + x) ∧ ‖(u : A) - 1‖ ≤ C * δ ∧ ‖f u - 1‖ ≤ M * δ ∧
      ‖g u - 1‖ ≤ M * δ ∧ ‖x‖ ≤ δ := by
  rcases ((norm_nonneg _).trans hb).eq_or_lt with rfl | hδ0
  · have hb0 := inseparable_zero_iff_norm.2 (hb.antisymm (norm_nonneg _))
    exact ⟨1, b - 1, (hb0.mem_closed_iff hJ).2 J.zero_mem, by simpa using hb⟩
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt one_pos (max_lt hκ hMδ))
  obtain ⟨ht0, ht⟩ := max_lt_iff.1 ht
  have hle (k : ℕ) : t ^ k * δ ≤ δ := mul_le_of_le_one_left hδ0.le (pow_le_one₀ ht0.le ht1.le)
  have hle' (K : ℝ≥0) (k : ℕ) : K * (t ^ k * δ) ≤ K * δ := by gcongr; exact hle k
  -- The pairs `(u, x)` that satisfy the bounds, with an error at most `ε`.
  let P (ε : ℝ) (p : A × B) : Prop := ‖p.1 - 1‖ ≤ C * δ ∧ ‖f p.1 - 1‖ ≤ M * δ ∧
    ‖g p.1 - 1‖ ≤ M * δ ∧ p.2 ∈ J ∧ ‖p.2‖ ≤ δ ∧ ‖b * g p.1 - f p.1 * (1 + p.2)‖ ≤ ε
  have hstep (k : ℕ) (p : {p // P (t ^ k * δ) p}) :
      ∃ p' : {p // P (t ^ (k + 1) * δ) p}, ‖p.val.1 - p'.val.1‖ ≤ C * δ * t ^ k := by
    obtain ⟨⟨u, x⟩, hu, hfu, hgu, hxJ, hx, he⟩ := p
    obtain ⟨u', x', hu', hfu', hgu', hxJ', hx', he'⟩ := exists_norm_mul_map_sub_map_mul_le
      (hfg _ (by positivity) (hle k)) (hle k) hb hfu hx he
    refine ⟨⟨(u', x'),
      IsUltrametricDist.norm_le_of_norm_sub_le hu (by simpa using hu'.trans (hle' C k)),
      IsUltrametricDist.norm_le_of_norm_sub_le hfu (by simpa using hfu'.trans (hle' M k)),
      IsUltrametricDist.norm_le_of_norm_sub_le hgu (by simpa using hgu'.trans (hle' M k)),
      by simpa using J.add_mem hxJ' hxJ,
      IsUltrametricDist.norm_le_of_norm_sub_le hx (hx'.trans (hle k)),
      he'.trans (by rw [pow_succ', mul_assoc]; gcongr)⟩, ?_⟩
    exact (norm_sub_rev _ _).trans_le (hu'.trans_eq (by ring))
  choose next hnext using hstep
  let p (k : ℕ) : {p // P (t ^ k * δ) p} := k.rec
    ⟨(1, 0), by simpa [P, hδ0.le, J.zero_mem, hb] using ⟨by positivity, by positivity⟩⟩ next
  have hp (k : ℕ) := (p k).property
  simp only [P, forall_and] at hp
  obtain ⟨hpu, hpf, hpg, hpJ, hpx, hpe⟩ := hp
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    (SeminormedAddCommGroup.cauchySeq_of_le_geometric ht1 fun k ↦ hnext k (p k))
  have hunit {a : A} (ha : ‖a - 1‖ ≤ C * δ) : IsUnit a := by
    simpa using IsUnit.one_sub_of_norm_lt_one (x := 1 - a) (by rw [norm_sub_rev]; linarith)
  have hu1 : ‖u - 1‖ ≤ C * δ := le_of_tendsto' (hu.sub_const 1).norm hpu
  obtain ⟨v, rfl⟩ := hunit hu1
  have hfu := (hf.tendsto v).comp hu
  have hgu := (hg.tendsto v).comp hu
  -- The second components converge as well, because the error tends to zero.
  have hx : Tendsto (fun k ↦ (p k).val.2) atTop (𝓝 (f ↑v⁻¹ * (b * g v) - 1)) := by
    have he := squeeze_zero_norm hpe
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1).mul_const δ)
    have hinv := (hf.tendsto _).comp ((NormedRing.inverse_continuousAt v).tendsto.comp hu)
    rw [← sub_zero (b * g v), ← Ring.inverse_unit]
    refine ((hinv.mul ((hgu.const_mul b).sub he)).sub_const 1).congr fun k ↦ ?_
    simp [← mul_assoc, ← map_mul, Ring.inverse_mul_cancel _ (hunit (hpu k))]
  refine ⟨v, _, hJ.mem_of_tendsto hx (.of_forall hpJ), ?_, hu1,
    le_of_tendsto' (hfu.sub_const 1).norm hpf, le_of_tendsto' (hgu.sub_const 1).norm hpg,
    le_of_tendsto' hx.norm hpx⟩
  rw [add_sub_cancel]
  simpa using ((v.map (f : A →* B)).mul_inv_cancel_left (b * g v)).symm

/-- **Elements near one are twisted coboundaries.** Let `f, g : A →+* B` be homomorphisms of
ultrametric normed rings with `‖f x‖ ≤ M * ‖x‖` and `‖g x‖ ≤ M * ‖x‖`, let `A` be complete, and
suppose that every `y : B` has the form `f x - g x` with `‖x‖ ≤ C * ‖y‖`. If `C * ‖b - 1‖ < 1` and
`M * (C * ‖b - 1‖) < 1`, then `f u = b * g u` for a unit `u` of `A` with
`‖u - 1‖ ≤ C * ‖b - 1‖`. -/
theorem exists_units_map_eq_mul_map [NormedRing B] [IsUltrametricDist B] {f g : A →+* B} {M C : ℝ≥0}
    (hf : ∀ x, ‖f x‖ ≤ M * ‖x‖) (hg : ∀ x, ‖g x‖ ≤ M * ‖x‖)
    (hfg : ∀ y, ∃ x, f x - g x = y ∧ ‖x‖ ≤ C * ‖y‖) {b : B} (hb : C * ‖b - 1‖ < 1)
    (hb' : M * (C * ‖b - 1‖) < 1) :
    ∃ u : Aˣ, ‖(u : A) - 1‖ ≤ C * ‖b - 1‖ ∧ f u = b * g u := by
  have hsplit (ε : ℝ) (y : B) (hy : ‖y‖ ≤ ε) : ∃ x ∈ (⊥ : AddSubmonoid B), ∃ w, ‖x‖ ≤ ε ∧
      ‖w‖ ≤ C * ε ∧ ‖f w‖ ≤ (M * C : ℝ≥0) * ε ∧ ‖g w‖ ≤ (M * C : ℝ≥0) * ε ∧
      ‖y - (x + (f w - g w))‖ ≤ 0 * ε := by
    obtain ⟨w, rfl, hw⟩ := hfg y
    have hwε : ‖w‖ ≤ C * ε := hw.trans (by gcongr)
    have hM : M * ‖w‖ ≤ (M * C : ℝ≥0) * ε := by
      rw [NNReal.coe_mul, mul_assoc]
      gcongr
    exact ⟨0, zero_mem _, w, by simpa using (norm_nonneg _).trans hy, hwε, (hf w).trans hM,
      (hg w).trans hM, by simp⟩
  obtain ⟨u, x, hx, h, hu, -⟩ := exists_units_mul_map_eq_map_mul_one_add
    (AddMonoidHomClass.continuous_of_bound f M hf) (AddMonoidHomClass.continuous_of_bound g M hg)
    (by simp) hb (by simpa [mul_assoc] using hb') one_pos (fun ε _ _ ↦ hsplit ε) le_rfl
  obtain rfl := AddSubmonoid.mem_bot.1 hx
  exact ⟨u, hu, by simpa using h.symm⟩

end RingHom
