/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Eps
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.Subdifferential.BrondstedRockafellar

/-!
# The subdifferential determines a convex function up to a constant

Let `f` be a proper lower semicontinuous convex function on a real Banach space, and let `g` be
lower semicontinuous. If every continuous linear subgradient of `f` is a subgradient of `g` at the
same point, then `f = g + c` for a real constant `c`. In particular two proper lower semicontinuous
convex functions with the same subdifferential differ by a constant: a convex potential is
determined, up to a constant, by its subgradients. Only the inclusion `∂f(x) ⊆ ∂g(x)` is assumed,
and `g` is not assumed to be convex or finite anywhere; both follow. Conversely, adding a real
constant does not change the subdifferential (`TauCeti.subdifferential_add_const`).

For an arbitrary pairing, two lower semicontinuous functions that have a common `ε`-subgradient at
each point of a segment, for every `ε > 0`, have the same increment along it.

## Main results

* `TauCeti.toReal_sub_toReal_eq_of_forall_epsSubdifferential_inter_nonempty`: functions with common
  `ε`-subgradients along a segment have the same increment.
* `Convex.exists_eq_add_const_of_subdifferential_subset`: the uniqueness theorem on a real Banach
  space, for continuous linear subgradients.
* `Convex.exists_eq_add_const_of_subdifferential_innerₗ_subset`: the uniqueness theorem on a real
  Hilbert space, for subgradients with respect to the inner product.

## References

* R. T. Rockafellar, On the maximal monotonicity of subdifferential mappings, *Pacific J. Math.*
  33 (1970), 209–216, Theorem B.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Chapter 22.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

section Pairing

/-- Suppose that the increment of `φ` over each interval `[t - h, t]` is at most that of `ψ` over
`[t, t + h]`, whenever both lie in `[0, 1]`. Then the increment of `φ` over `[0, 1]` is at most that
of `ψ`, provided that `φ` is lower semicontinuous at `1` and `ψ` at `0`, along `[0, 1]`. -/
private theorem sub_le_sub_of_forall_step {φ ψ : ℝ → ℝ}
    (hφ : LowerSemicontinuousWithinAt φ (Icc 0 1) 1)
    (hψ : LowerSemicontinuousWithinAt ψ (Icc 0 1) 0)
    (hstep : ∀ t h : ℝ, 0 ≤ h → 0 ≤ t - h → t + h ≤ 1 → φ t - φ (t - h) ≤ ψ (t + h) - ψ t) :
    φ 1 - φ 0 ≤ ψ 1 - ψ 0 := by
  -- Sum the inequalities over the partition with step `(n + 1)⁻¹`.
  have hsum (n : ℕ) : φ (1 - 1 / ((n : ℝ) + 1)) - φ 0 ≤ ψ 1 - ψ (1 / ((n : ℝ) + 1)) := by
    set h : ℝ := 1 / ((n : ℝ) + 1)
    have hh : 0 < h := by positivity
    have hn : ((n : ℝ) + 1) * h = 1 := mul_one_div_cancel (by positivity)
    have key (k : ℕ) (hk : k ≤ n) : φ (k * h) - φ 0 ≤ ψ ((k + 1) * h) - ψ h := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hkn : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
        have hs := hstep ((k + 1) * h) h hh.le (by nlinarith [k.cast_nonneg (α := ℝ)])
          (by nlinarith)
        rw [show ((k : ℝ) + 1) * h - h = k * h by ring,
          show ((k : ℝ) + 1) * h + h = (k + 1 + 1) * h by ring] at hs
        push_cast
        linarith [ih (by omega)]
    have := key n le_rfl
    rwa [hn, show (n : ℝ) * h = 1 - h by linarith] at this
  -- Let the step tend to `0`.
  have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n ↦
      ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩⟩
  have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝[Icc 0 1] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    · filter_upwards [(tendsto_nhdsWithin_iff.1 h0).2] with n hn
      exact ⟨sub_nonneg.2 hn.2, sub_le_self _ hn.1⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn1, hn0⟩ := ((h1.eventually (hφ _ (sub_lt_self _ (half_pos hε)))).and
    (h0.eventually (hψ _ (sub_lt_self _ (half_pos hε))))).exists
  linarith [hsum n]

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [AddCommMonoid F] [Module ℝ F]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {f g : E → EReal} {x z : E}

/-- One inequality in
`TauCeti.toReal_sub_toReal_eq_of_forall_epsSubdifferential_inter_nonempty`. -/
private theorem toReal_sub_toReal_le_of_forall_epsSubdifferential_inter_nonempty
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (h : ∀ p ∈ segment ℝ x z, ∀ ε : ℝ, 0 < ε →
      (epsSubdifferential B ε f p ∩ epsSubdifferential B ε g p).Nonempty) :
    (f z).toReal - (f x).toReal ≤ (g z).toReal - (g x).toReal := by
  set L : ℝ → E := ⇑(AffineMap.lineMap x z : ℝ →ᵃ[ℝ] E)
  have hL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : L t ∈ segment ℝ x z := by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ ht
  have hLc : Continuous L := AffineMap.lineMap_continuous
  have hLsub (s t : ℝ) : L s - L t = (s - t) • (z - x) := by
    simp only [L, AffineMap.lineMap_apply_module']
    module
  have hfin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((f (L t)).toReal : EReal) = f (L t) ∧ ((g (L t)).toReal : EReal) = g (L t) := by
    obtain ⟨y, hyf, hyg⟩ := h (L t) (hL t ht) 1 one_pos
    exact ⟨EReal.coe_toReal (ne_top_of_mem_epsSubdifferential B hyf)
        (ne_bot_of_mem_epsSubdifferential B hyf),
      EReal.coe_toReal (ne_top_of_mem_epsSubdifferential B hyg)
        (ne_bot_of_mem_epsSubdifferential B hyg)⟩
  -- The real representative of a lower semicontinuous function finite on the segment is lower
  -- semicontinuous along it.
  have hlsc {k : E → EReal} (hk : LowerSemicontinuous k)
      (hkfin : ∀ t ∈ Icc (0 : ℝ) 1, ((k (L t)).toReal : EReal) = k (L t)) {t : ℝ}
      (ht : t ∈ Icc (0 : ℝ) 1) :
      LowerSemicontinuousWithinAt (fun t ↦ (k (L t)).toReal) (Icc 0 1) t := by
    intro a (ha : a < (k (L t)).toReal)
    rw [← EReal.coe_lt_coe_iff, hkfin t ht] at ha
    filter_upwards [nhdsWithin_le_nhds (hLc.continuousAt.eventually (hk (L t) a ha)),
      self_mem_nhdsWithin] with s hs hsI
    rw [← hkfin s hsI] at hs
    exact EReal.coe_lt_coe_iff.1 hs
  have key := sub_le_sub_of_forall_step (φ := fun t ↦ (f (L t)).toReal)
    (ψ := fun t ↦ (g (L t)).toReal) (hlsc hf (fun t ht ↦ (hfin t ht).1) (by simp))
    (hlsc hg (fun t ht ↦ (hfin t ht).2) (by simp)) fun t s hs h0 h1 ↦ ?_
  · simpa [L] using key
  -- A common `ε`-subgradient `y` at `L t` has `s * B (z - x) y` between the two increments.
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsub : t - s ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
  have hadd : t + s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h1⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y, hyf, hyg⟩ := h (L t) (hL t ht) (ε / 2) (half_pos hε)
  have hf' := add_le_of_mem_epsSubdifferential B hyf (L (t - s))
  have hg' := add_le_of_mem_epsSubdifferential B hyg (L (t + s))
  rw [hLsub, map_smul, LinearMap.smul_apply, smul_eq_mul, ← (hfin t ht).1, ← (hfin _ hsub).1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hf'
  rw [hLsub, map_smul, LinearMap.smul_apply, smul_eq_mul, ← (hfin t ht).2, ← (hfin _ hadd).2,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hg'
  linarith

/-- **Common approximate subgradients determine increments.** Let `f` and `g` be lower
semicontinuous. If at every point of the segment from `x` to `z` and for every `ε > 0` they have a
common `ε`-subgradient, then `f z - f x = g z - g x`; the hypothesis makes these four values
finite. -/
theorem toReal_sub_toReal_eq_of_forall_epsSubdifferential_inter_nonempty
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (h : ∀ p ∈ segment ℝ x z, ∀ ε : ℝ, 0 < ε →
      (epsSubdifferential B ε f p ∩ epsSubdifferential B ε g p).Nonempty) :
    (f z).toReal - (f x).toReal = (g z).toReal - (g x).toReal :=
  (toReal_sub_toReal_le_of_forall_epsSubdifferential_inter_nonempty hf hg h).antisymm <|
    toReal_sub_toReal_le_of_forall_epsSubdifferential_inter_nonempty hg hf fun p hp ε hε ↦ by
      rw [inter_comm]
      exact h p hp ε hε

end Pairing

section Banach

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f g : E → EReal}

/-- A property that holds near `p` holds at some `x` with a subgradient `y` of `f` for which `f x`
exceeds `f p` by at most `δ` and `|y (x - p)| ≤ δ`. -/
private theorem exists_mem_subdifferential_of_eventually (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) {p : E} (hbot : f p ≠ ⊥) (htop : f p ≠ ⊤) {P : E → Prop}
    (hP : ∀ᶠ x in 𝓝 p, P x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : E, ∃ y ∈ subdifferential (topDualPairing ℝ E).flip f x,
      P x ∧ f x ≤ f p + δ ∧ |y (x - p)| ≤ δ := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hP
  obtain ⟨x, y, hy, hxp, hfx, hyx⟩ :=
    hf.exists_mem_subdifferential_le_add hlsc hbot htop (lt_min hr hδ)
  refine ⟨x, y, hy, hball (mem_closedBall_iff_norm.2 (hxp.trans (min_le_left _ _))),
    hfx.trans ?_, hyx.trans (min_le_right _ _)⟩
  gcongr
  exact min_le_right _ _

/-- If the subgradients of `f` are subgradients of `g`, and `g` is finite at the end points of a
segment on which `f` is finite, then `g` is finite on the segment. -/
private theorem ne_top_of_mem_segment (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (h : ∀ x, subdifferential (topDualPairing ℝ E).flip f x ⊆
      subdifferential (topDualPairing ℝ E).flip g x)
    {x z p : E} (hx : g x ≠ ⊤) (hz : g z ≠ ⊤) (hp : p ∈ segment ℝ x z)
    (hpbot : f p ≠ ⊥) (hptop : f p ≠ ⊤) : g p ≠ ⊤ := by
  intro hgp
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  set M : ℝ := a * (g x).toReal + b * (g z).toReal
  -- Near `p` the values of `g` exceed `M + 1`, but `f` has a subgradient there at some `w`.
  have hM : ((M + 1 : ℝ) : EReal) < g (a • x + b • z) := hgp.symm ▸ EReal.coe_lt_top _
  obtain ⟨w, y, hy, hgw, -, hyw⟩ :
      ∃ w : E, ∃ y ∈ subdifferential (topDualPairing ℝ E).flip f w,
        ((M + 1 : ℝ) : EReal) < g w ∧ _ ∧ |y (w - (a • x + b • z))| ≤ 1 :=
    exists_mem_subdifferential_of_eventually hf hlsc hpbot hptop (hg _ _ hM) one_pos
  have hyg := h w hy
  have hx' := toReal_add_le_toReal_of_mem_subdifferential _ hyg hx
  have hz' := toReal_add_le_toReal_of_mem_subdifferential _ hyg hz
  rw [← EReal.coe_toReal (ne_top_of_mem_subdifferential _ hyg)
    (ne_bot_of_mem_subdifferential _ hyg), EReal.coe_lt_coe_iff] at hgw
  rw [LinearMap.flip_apply, topDualPairing_apply, map_sub] at hx' hz'
  -- Averaging the subgradient inequalities at `x` and `z` bounds `g w` by `M + 1`.
  have hyw' := (abs_le.1 hyw).2
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at hyw'
  have havg : (g w).toReal + (a * y x + b * y z - y w) ≤ M :=
    calc (g w).toReal + (a * y x + b * y z - y w)
        = a * ((g w).toReal + (y x - y w)) + b * ((g w).toReal + (y z - y w)) := by
          linear_combination (y w - (g w).toReal) * hab
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hz' hb)
  linarith

/-- If the subgradients of `f` are subgradients of `g`, then `f` and `g` have a common
`ε`-subgradient, for every `ε > 0`, at each point where both are finite. -/
private theorem epsSubdifferential_inter_nonempty (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (h : ∀ x, subdifferential (topDualPairing ℝ E).flip f x ⊆
      subdifferential (topDualPairing ℝ E).flip g x)
    {p : E} (hfbot : f p ≠ ⊥) (hftop : f p ≠ ⊤) (hgtop : g p ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    (epsSubdifferential (topDualPairing ℝ E).flip ε f p ∩
      epsSubdifferential (topDualPairing ℝ E).flip ε g p).Nonempty := by
  -- A subgradient of `k` at `x` close to `p`, with `y (x - p)` small, is an `ε`-subgradient at `p`.
  have key {k : E → EReal} (hkbot : k p ≠ ⊥) (hktop : k p ≠ ⊤) {x : E} {y : StrongDual ℝ E}
      (hy : y ∈ subdifferential (topDualPairing ℝ E).flip k x)
      (hkx : (((k p).toReal - ε / 2 : ℝ) : EReal) < k x) (hyx : |y (x - p)| ≤ ε / 2) :
      y ∈ epsSubdifferential (topDualPairing ℝ E).flip ε k p := by
    rw [mem_epsSubdifferential_iff_of_mem_subdifferential _ hy]
    rw [← EReal.coe_toReal (ne_top_of_mem_subdifferential _ hy)
      (ne_bot_of_mem_subdifferential _ hy)] at hkx ⊢
    rw [EReal.coe_lt_coe_iff] at hkx
    rw [← EReal.coe_toReal hktop hkbot, ← EReal.coe_add, EReal.coe_le_coe_iff,
      LinearMap.flip_apply, topDualPairing_apply, ← neg_sub x p, map_neg]
    linarith [(abs_le.1 hyx).2]
  have hlt {k : E → EReal} (hkbot : k p ≠ ⊥) (hktop : k p ≠ ⊤) :
      (((k p).toReal - ε / 2 : ℝ) : EReal) < k p := by
    conv_rhs => rw [← EReal.coe_toReal hktop hkbot]
    exact EReal.coe_lt_coe_iff.2 (sub_lt_self _ (half_pos hε))
  -- `g` never takes the value `⊥`, because it has a subgradient somewhere.
  have hgbot : g p ≠ ⊥ := by
    obtain ⟨x, y, hy, -⟩ := hf.exists_mem_subdifferential_le_add hlsc hfbot hftop one_pos
    exact apply_ne_bot_of_mem_subdifferential _ (h x hy) p
  obtain ⟨x, y, hy, ⟨hfx, hgx⟩, -, hyx⟩ := exists_mem_subdifferential_of_eventually hf hlsc
    hfbot hftop ((hlsc p _ (hlt hfbot hftop)).and (hg p _ (hlt hgbot hgtop))) (half_pos hε)
  exact ⟨y, key hfbot hftop hy hfx hyx, key hgbot hgtop (h x hy) hgx hyx⟩

/-- **The subdifferential determines a convex function up to a constant.** Let `f` be a lower
semicontinuous convex function on a complete seminormed real space, such as a real Banach space,
that never takes the value `⊥` and is not identically `⊤`, and let `g` be lower semicontinuous. If
every continuous linear subgradient of `f` is a subgradient of `g` at the same point, then
`f = g + c` for a real constant `c`. -/
theorem _root_.Convex.exists_eq_add_const_of_subdifferential_subset
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) (hdom : ∃ x, f x ≠ ⊤)
    (hlsc : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (h : ∀ x, subdifferential (topDualPairing ℝ E).flip f x ⊆
      subdifferential (topDualPairing ℝ E).flip g x) :
    ∃ c : ℝ, ∀ x, f x = g x + c := by
  obtain ⟨p₀, hp₀⟩ := hdom
  obtain ⟨x₀, y₀, hy₀, -⟩ := hf.exists_mem_subdifferential_le_add hlsc (hbot p₀) hp₀ one_pos
  have hf₀ := ne_top_of_mem_subdifferential _ hy₀
  have hg₀ := ne_top_of_mem_subdifferential _ (h x₀ hy₀)
  have hgbot := apply_ne_bot_of_mem_subdifferential _ (h x₀ hy₀)
  set c : ℝ := (f x₀).toReal - (g x₀).toReal
  -- `f = g + c` at every point where `f` has a subgradient.
  have heq {z : E} {y : StrongDual ℝ E} (hy : y ∈ subdifferential (topDualPairing ℝ E).flip f z) :
      f z = g z + c := by
    have hfz := ne_top_of_mem_subdifferential _ hy
    have hgz := ne_top_of_mem_subdifferential _ (h z hy)
    have hinc := toReal_sub_toReal_eq_of_forall_epsSubdifferential_inter_nonempty hlsc hg
      (x := x₀) (z := z) fun p hp ε hε ↦ by
        have hfp : f p ≠ ⊤ := (convex_setOf_ne_top hf).segment_subset hf₀ hfz hp
        exact epsSubdifferential_inter_nonempty hf hlsc hg h (hbot p) hfp
          (ne_top_of_mem_segment hf hlsc hg h hg₀ hgz hp (hbot p) hfp) hε
    rw [← EReal.coe_toReal hfz (hbot z), ← EReal.coe_toReal hgz (hgbot z), ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    linarith
  refine ⟨c, fun w ↦ le_antisymm ?_ ?_⟩
  · -- `f` is the supremum of its supporting affine functions, and these lie below `g + c`.
    refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ ?_
    obtain ⟨x, y, hy, hlt⟩ := hf.exists_mem_subdifferential_lt_add hlsc hbot ⟨p₀, hp₀⟩ hr
    refine hlt.le.trans ?_
    rw [heq hy, add_right_comm]
    exact add_le_add_left (add_le_of_mem_subdifferential _ (h x hy) w) _
  · -- Approximate `w` by points with a subgradient, along which `f` tends to `f w`.
    rcases eq_or_ne (f w) ⊤ with hw | hw
    · exact hw ▸ le_top
    suffices hgw : g w ≤ (((f w).toReal - c : ℝ) : EReal) by
      refine (add_le_add_left hgw _).trans_eq ?_
      rw [← EReal.coe_add, sub_add_cancel, EReal.coe_toReal hw (hbot w)]
    refine EReal.ge_of_forall_gt_iff_ge.1 fun r hr ↦ EReal.coe_le_coe_iff.2 ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x, y, hy, hrx, hfx, -⟩ :
        ∃ x : E, ∃ y ∈ subdifferential (topDualPairing ℝ E).flip f x,
          (r : EReal) < g x ∧ f x ≤ f w + ε ∧ _ :=
      exists_mem_subdifferential_of_eventually hf hlsc (hbot w) hw (hg w _ hr) hε
    rw [heq hy, ← EReal.coe_toReal (ne_top_of_mem_subdifferential _ (h x hy)) (hgbot x),
      ← EReal.coe_toReal hw (hbot w), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hfx
    rw [← EReal.coe_toReal (ne_top_of_mem_subdifferential _ (h x hy)) (hgbot x),
      EReal.coe_lt_coe_iff] at hrx
    linarith

end Banach

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f g : H → EReal}

/-- **Uniqueness of convex potentials on a Hilbert space.** Let `f` be a lower semicontinuous
convex function on a real Hilbert space that never takes the value `⊥` and is not identically `⊤`,
and let `g` be lower semicontinuous. If every subgradient of `f` for the inner product is a
subgradient of `g` at the same point, then `f = g + c` for a real constant `c`. -/
theorem _root_.Convex.exists_eq_add_const_of_subdifferential_innerₗ_subset
    (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hbot : ∀ x, f x ≠ ⊥) (hdom : ∃ x, f x ≠ ⊤)
    (hlsc : LowerSemicontinuous f) (hg : LowerSemicontinuous g)
    (h : ∀ x, subdifferential (innerₗ H) f x ⊆ subdifferential (innerₗ H) g x) :
    ∃ c : ℝ, ∀ x, f x = g x + c :=
  hf.exists_eq_add_const_of_subdifferential_subset hbot hdom hlsc hg fun x ↦ by
    simpa only [subdifferential_topDualPairing_flip_eq_image_toDual] using image_mono (h x)

end Hilbert

end TauCeti
