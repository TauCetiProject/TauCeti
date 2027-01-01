/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.EReal.Lemmas
public import TauCeti.Data.EReal.Module
import TauCeti.Data.ENNReal.Weights
import TauCeti.Topology.Instances.ENNReal.Dense
import TauCeti.Topology.Instances.EReal.Affine

/-!
# Convexity and `[0, ∞]`

Convexity with weights in `ℝ≥0∞` is convexity with weights in `ℝ≥0`, since two weights with sum `1`
are finite. This is `ENNReal.convex_iff` for sets, and `ENNReal.convexOn_iff` and
`ENNReal.concaveOn_iff` for functions, for example with values in `ℝ≥0∞` or in `EReal`. So a concave
function with weights in `ℝ≥0`, such as the logarithm on `[0, ∞]`, can be used on a set of measures
or of functions which is convex with weights in `ℝ≥0∞`.

A continuous function `f : [0, ∞] → [-∞, ∞]` which is finite on `(0, ∞)` is concave, with weights
in `ℝ≥0`, if and only if the real function which it defines on `(0, ∞)` is concave
(`Continuous.concaveOn_ennreal_ereal_iff`). The restriction to `(0, ∞)` of a concave function is
concave also without the continuity (`ConcaveOn.real_of_ennreal_ereal`). So a concavity inequality
at `0` or `∞`, where `f` may be infinite, follows from the inequality for real functions.

For a function `f : [0, ∞] → [0, ∞]` which is convex on a set, with weights in `ℝ≥0`:

* `ConvexOn.add_mul_apply_div_le`: the convexity inequality for weights with any sum;
* `ConvexOn.sub_mul_apply_le`: the three-point inequality between finite points;
* `ConvexOn.convexOn_toReal_comp_ofReal`: the real function `x ↦ (f (ENNReal.ofReal x)).toReal` is
  convex on every convex set of nonnegative reals where `f` is convex and finite.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace ENNReal

variable {E β : Type*} [AddCommMonoid E] [MulAction ℝ≥0∞ E] {s : Set E}

/-- A set is convex with weights in `ℝ≥0∞` if and only if it is convex with weights in `ℝ≥0`. -/
protected theorem convex_iff : Convex ℝ≥0∞ s ↔ Convex ℝ≥0 s :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by
    simpa only [zero_le, true_imp_iff, smul_def] using forall_add_eq_one_iff

variable [AddCommMonoid β] [PartialOrder β] [MulAction ℝ≥0∞ β] {f : E → β}

/-- A function is convex with weights in `ℝ≥0∞` if and only if it is convex with weights in
`ℝ≥0`. -/
protected theorem convexOn_iff : ConvexOn ℝ≥0∞ s f ↔ ConvexOn ℝ≥0 s f :=
  and_congr ENNReal.convex_iff <|
    forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by
      simpa only [zero_le, true_imp_iff, smul_def] using forall_add_eq_one_iff

/-- A function is concave with weights in `ℝ≥0∞` if and only if it is concave with weights in
`ℝ≥0`. -/
protected theorem concaveOn_iff : ConcaveOn ℝ≥0∞ s f ↔ ConcaveOn ℝ≥0 s f :=
  and_congr ENNReal.convex_iff <|
    forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by
      simpa only [zero_le, true_imp_iff, smul_def] using forall_add_eq_one_iff

end ENNReal

/-- `ENNReal.ofReal` commutes with combinations of nonnegative reals with weights in `ℝ≥0`. -/
private theorem smul_ofReal_add_smul_ofReal (a b : ℝ≥0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a • ENNReal.ofReal x + b • ENNReal.ofReal y = ENNReal.ofReal (a * x + b * y) := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul, NNReal.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.smul_def,
    smul_eq_mul]

/-- For a function `f` on `[0, ∞]` with real values on `(0, ∞)` given by a function `g`, a concavity
inequality for `f` between two points of `(0, ∞)` is the one for `g`. -/
private theorem smul_add_smul_le_iff {f : ℝ≥0∞ → EReal} {g : ℝ → ℝ}
    (hfg : ∀ x, 0 < x → f (ENNReal.ofReal x) = g x) {a b : ℝ≥0} (hab : a + b = 1) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    a • f (ENNReal.ofReal x) + b • f (ENNReal.ofReal y) ≤
      f (a • ENNReal.ofReal x + b • ENNReal.ofReal y) ↔
    (a : ℝ) • g x + (b : ℝ) • g y ≤ g ((a : ℝ) • x + (b : ℝ) • y) := by
  have hpos : 0 < (a : ℝ) * x + b * y :=
    convex_Ioi (0 : ℝ) hx hy a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)
  simp only [smul_ofReal_add_smul_ofReal a b hx.le hy.le, hfg _ hpos, hfg x hx, hfg y hy,
    smul_eq_mul]
  norm_cast

/-- If a function on `[0, ∞]`, with real values on `(0, ∞)` given by a function `g`, is concave,
then `g` is concave on `(0, ∞)`. The function need not be continuous. -/
theorem ConcaveOn.real_of_ennreal_ereal {f : ℝ≥0∞ → EReal} {g : ℝ → ℝ} (hf : ConcaveOn ℝ≥0 univ f)
    (hfg : ∀ x, 0 < x → f (ENNReal.ofReal x) = g x) : ConcaveOn ℝ (Ioi 0) g := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have hab' : a + b = 1 := by exact_mod_cast hab
  exact (smul_add_smul_le_iff hfg hab' hx hy).1
    (hf.2 (mem_univ _) (mem_univ _) zero_le zero_le hab')

/-- A continuous function on `[0, ∞]`, with real values on `(0, ∞)` given by a function `g`, is
concave if and only if `g` is concave on `(0, ∞)`. -/
theorem Continuous.concaveOn_ennreal_ereal_iff {f : ℝ≥0∞ → EReal} {g : ℝ → ℝ} (hf : Continuous f)
    (hfg : ∀ x, 0 < x → f (ENNReal.ofReal x) = g x) :
    ConcaveOn ℝ≥0 univ f ↔ ConcaveOn ℝ (Ioi 0) g := by
  refine ⟨fun h ↦ h.real_of_ennreal_ereal hfg,
    fun h ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩⟩
  -- The inequality is a closed condition on `(x, y)`, since addition on `EReal` is lower
  -- semicontinuous. So it passes to the limit from `(0, ∞)`.
  have hright : Continuous fun p : ℝ≥0∞ × ℝ≥0∞ ↦ f (a • p.1 + b • p.2) := by
    simp only [ENNReal.smul_def, smul_eq_mul]
    fun_prop (disch := simp)
  refine (ENNReal.dense_image_ofReal_Ioi.prod ENNReal.dense_image_ofReal_Ioi).induction
    (P := fun p ↦ a • f p.1 + b • f p.2 ≤ f (a • p.1 + b • p.2)) ?_
    (EReal.lowerSemicontinuous_add.isClosed_epigraph.preimage
      ((((hf.const_smul a).comp continuous_fst).prodMk
        ((hf.const_smul b).comp continuous_snd)).prodMk hright))
    (x, y)
  rintro ⟨_, _⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  exact (smul_add_smul_le_iff hfg hab hu hv).2
    (h.2 hu hv a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab))

namespace ConvexOn

variable {f : ℝ≥0∞ → ℝ≥0∞} {t : Set ℝ≥0∞} {x y z : ℝ≥0∞}

/-- The convexity inequality for a function which is convex on a set of `[0, ∞]`, for two weights
`a` and `b` whose sum need not be `1`. -/
theorem add_mul_apply_div_le (hf : ConvexOn ℝ≥0 t f) (a b : ℝ≥0) (hx : x ∈ t) (hy : y ∈ t) :
    (a + b) * f ((a * x + b * y) / (a + b)) ≤ a * f x + b * f y := by
  rcases eq_or_ne (a + b) 0 with h | h
  · simp [← ENNReal.coe_add, h]
  have hmul (c : ℝ≥0) (t : ℝ≥0∞) : (c / (a + b)) • t = c * t / (a + b) := by
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_div h, ENNReal.coe_add,
      ENNReal.mul_div_right_comm]
  have hconv := hf.2 hx hy zero_le zero_le
    (show a / (a + b) + b / (a + b) = 1 by rw [← add_div, div_self h])
  simp only [hmul, ← ENNReal.add_div] at hconv
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (.inl (mod_cast h)) (.inl (by simp))).1 hconv

/-- The three-point inequality for a function which is convex on a set of `[0, ∞]`, with weights in
`ℝ≥0`: between finite points of the set, the graph of `f` lies below its chords. -/
theorem sub_mul_apply_le (hf : ConvexOn ℝ≥0 t f) (hyt : y ∈ t) (hzt : z ∈ t) (hyx : y ≤ x)
    (hxz : x ≤ z) (hz : z ≠ ∞) : (z - y) * f x ≤ (z - x) * f y + (x - y) * f z := by
  lift z to ℝ≥0 using hz
  lift x to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hxz
  lift y to ℝ≥0 using ne_top_of_le_ne_top ENNReal.coe_ne_top hyx
  norm_cast at hyx hxz
  rcases (hyx.trans hxz).eq_or_lt with rfl | hyz
  · simp
  have hd : z - y ≠ 0 := (tsub_pos_of_lt hyz).ne'
  have hx : ((z - x) * y + (x - y) * z) / (z - y) = x := by
    rw [div_eq_iff hd, ← NNReal.coe_inj]
    push_cast [NNReal.coe_sub hxz, NNReal.coe_sub hyx, NNReal.coe_sub hyz.le]
    ring
  have h := hf.add_mul_apply_div_le (z - x) (x - y) hyt hzt
  rw [← ENNReal.coe_add, tsub_add_tsub_cancel hxz hyx] at h
  norm_cast at h
  rw [hx] at h
  exact_mod_cast h

/-- The real function `x ↦ (f (ENNReal.ofReal x)).toReal` of a function `f` on `[0, ∞]` which
is convex on a set `t` is convex on every convex set of nonnegative reals which `ENNReal.ofReal`
maps to `t` and where `f` is finite. -/
theorem convexOn_toReal_comp_ofReal (hf : ConvexOn ℝ≥0 t f) {s : Set ℝ} (hs : Convex ℝ s)
    (h0 : s ⊆ Ici 0) (hst : MapsTo ENNReal.ofReal s t) (h : ∀ x ∈ s, f (ENNReal.ofReal x) ≠ ∞) :
    ConvexOn ℝ s fun x ↦ (f (ENNReal.ofReal x)).toReal := by
  refine ⟨hs, fun x hx y hy u v hu hv huv ↦ ?_⟩
  lift u to ℝ≥0 using hu
  lift v to ℝ≥0 using hv
  have hle := hf.2 (hst hx) (hst hy) zero_le zero_le (mod_cast huv)
  have hfin (w : ℝ≥0) {z : ℝ} (hz : z ∈ s) : (w : ℝ≥0∞) * f (ENNReal.ofReal z) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (h z hz)
  rw [smul_ofReal_add_smul_ofReal u v (h0 hx) (h0 hy)] at hle
  simp only [ENNReal.smul_def, smul_eq_mul] at hle
  simpa [ENNReal.toReal_add (hfin u hx) (hfin v hy)] using
    ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin u hx, hfin v hy⟩) hle

end ConvexOn
