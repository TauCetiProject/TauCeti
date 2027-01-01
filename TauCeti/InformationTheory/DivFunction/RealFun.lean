/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.InformationTheory.DivFunction.Basic

import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Topology.Instances.ENNReal.DenseRange
import TauCeti.Topology.Order.NeighborhoodBasis

/-!
# The real function of a divergence function and its supporting lines

A divergence function `f : ℝ≥0∞ → ℝ≥0∞` has a real version `f.realFun : ℝ → ℝ`, which is convex on
the nonnegative reals at which `f` is finite. At each point of the open interval `(xmin, xmax)`
between the end points of the effective domain, its right derivative `f.rightDeriv` selects the
slope of a supporting line. This interval does not contain `0`, even when `f 0 ≠ ∞`. The main result
is that, at finite points, `f` is the supremum of these supporting lines at rational points: this
turns an inequality for `f` under an integral or a conditional expectation into countably many
inequalities for affine functions.

## Main definitions

* `TauCeti.DivFunction.realFun`: the function `x ↦ (f (ENNReal.ofReal x)).toReal`.
* `TauCeti.DivFunction.rightDeriv`: the right derivative of `f.realFun`.

## Main statements

* `TauCeti.DivFunction.convexOn_realFun`, `TauCeti.DivFunction.continuousOn_realFun`: `f.realFun` is
  convex on the nonnegative reals at which `f` is finite, in particular on `(xmin, xmax)`
  (`TauCeti.DivFunction.convexOn_realFun_Ioo`), and continuous where `f` is finite.
* `TauCeti.DivFunction.hasDerivWithinAt_realFun`: `f.rightDeriv` is the right derivative of
  `f.realFun` on `(xmin, xmax)`.
* `TauCeti.DivFunction.rightDeriv_nonpos`, `TauCeti.DivFunction.rightDeriv_nonneg`: `f.rightDeriv`
  is nonpositive before `1` and nonnegative from `1` on.
* `TauCeti.DivFunction.ennrealOfReal_realFun_add_rightDeriv_mul_le`: at finite points, `f` lies
  above its supporting lines.
* `TauCeti.DivFunction.iSup_ennrealOfReal_realFun_add_rightDeriv_mul`: at finite points, `f` is
  the supremum of its supporting lines at rational points.
* `TauCeti.DivFunction.exists_mul_le_apply_add`: if `f ∞ ≠ 0`, then `f` grows at least linearly.
* `TauCeti.DivFunction.apply_top_eq_zero_or_eq_top`: the value at `∞` is `0` or `∞`.
* `TauCeti.DivFunction.apply_eq_zero_iff`: if `f` is strictly convex on a neighbourhood of `1`,
  then `1` is its only zero.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/DivFunction/Basic.lean` by Rémy Degenne and Lorenzo Luccioli, definitions
`DivFunction.realFun` and `DivFunction.rightDeriv` and the section `RealFun`. The supremum of the
supporting lines replaces `DivFunction.le_of_forall_rat_tangent_le`, with a different proof.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace DivFunction

variable (f g : DivFunction)

/-- The real function `x ↦ (f (ENNReal.ofReal x)).toReal` of a divergence function `f`. It is
constant equal to `(f 0).toReal` on the negative reals, and where `f` is infinite it takes the junk
value `0`. -/
noncomputable def realFun (x : ℝ) : ℝ := (f (ENNReal.ofReal x)).toReal

/-- The right derivative of the real function of `f`. At a point of the open interval `(xmin, xmax)`
it is the slope of a supporting line of `f`
(`TauCeti.DivFunction.ennrealOfReal_realFun_add_rightDeriv_mul_le`). -/
noncomputable def rightDeriv (x : ℝ) : ℝ := derivWithin f.realFun (Ioi x) x

lemma realFun_def (x : ℝ) : f.realFun x = (f (ENNReal.ofReal x)).toReal := (rfl)

lemma rightDeriv_def (x : ℝ) : f.rightDeriv x = derivWithin f.realFun (Ioi x) x := (rfl)

@[simp] lemma realFun_one : f.realFun 1 = 0 := by simp [realFun_def]

@[simp] lemma realFun_nonneg (x : ℝ) : 0 ≤ f.realFun x := ENNReal.toReal_nonneg

@[simp] lemma realFun_toReal {x : ℝ≥0∞} (hx : x ≠ ∞) : f.realFun x.toReal = (f x).toReal := by
  rw [realFun_def, ENNReal.ofReal_toReal hx]

variable {f} in
@[simp] lemma ennrealOfReal_realFun {x : ℝ} (hx : f (ENNReal.ofReal x) ≠ ∞) :
    ENNReal.ofReal (f.realFun x) = f (ENNReal.ofReal x) := ENNReal.ofReal_toReal hx

@[simp] lemma realFun_zero : (0 : DivFunction).realFun = 0 := by ext; simp [realFun_def]

variable {f g} in
lemma realFun_add {x : ℝ} (hf : f (ENNReal.ofReal x) ≠ ∞) (hg : g (ENNReal.ofReal x) ≠ ∞) :
    (f + g).realFun x = f.realFun x + g.realFun x := by
  simp [realFun_def, ENNReal.toReal_add hf hg]

@[simp] lemma realFun_smul (c : ℝ≥0) : (c • f).realFun = c • f.realFun := by
  ext; simp [realFun_def, ENNReal.toReal_smul]

/-! ### Convexity and continuity -/

/-- The real function of `f` is convex on the set of nonnegative reals at which `f` is finite. -/
lemma convexOn_realFun : ConvexOn ℝ {x | 0 ≤ x ∧ f (ENNReal.ofReal x) ≠ ∞} f.realFun := by
  have key {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      f (ENNReal.ofReal (a * x + b * y))
        ≤ ENNReal.ofReal a * f (ENNReal.ofReal x) + ENNReal.ofReal b * f (ENNReal.ofReal y) := by
    lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simpa [ENNReal.smul_def] using f.convexOn.2 (mem_univ (ENNReal.ofReal x))
      (mem_univ (ENNReal.ofReal y)) (zero_le (a := a)) (zero_le (a := b)) (mod_cast hab)
  refine ⟨fun x ⟨hx, hfx⟩ y ⟨hy, hfy⟩ a b ha hb hab ↦
    ⟨by simp only [smul_eq_mul]; positivity, ne_top_of_le_ne_top (by finiteness)
      (key hx hy ha hb hab)⟩, fun x ⟨hx, hfx⟩ y ⟨hy, hfy⟩ a b ha hb hab ↦ ?_⟩
  refine (ENNReal.toReal_mono (by finiteness) (key hx hy ha hb hab)).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, realFun_def,
    smul_eq_mul]

variable {f} in
/-- The real function of a divergence function which is finite on `(0, ∞)` is convex on `(0, ∞)`. -/
lemma convexOn_realFun_Ioi (hf : ∀ x, x ≠ 0 → x ≠ ∞ → f x ≠ ∞) : ConvexOn ℝ (Ioi 0) f.realFun :=
  f.convexOn_realFun.subset (fun x (hx : 0 < x) ↦
    ⟨hx.le, hf _ (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top⟩) (convex_Ioi 0)

/-- The real function of `f` is continuous where `f` is finite. -/
lemma continuousOn_realFun : ContinuousOn f.realFun {x | f (ENNReal.ofReal x) ≠ ∞} :=
  ENNReal.continuousOn_toReal.comp (f.continuous.comp ENNReal.continuous_ofReal).continuousOn
    fun _ hx ↦ hx

/-- A real number lies in the open interval `(xmin, xmax)`, once sent to `ℝ≥0∞`, if and only if it
is larger than the real number `xmin.toReal` and its image is smaller than `xmax`. -/
lemma ennrealOfReal_mem_Ioo_iff {x : ℝ} :
    ENNReal.ofReal x ∈ Ioo f.xmin f.xmax ↔ f.xmin.toReal < x ∧ ENNReal.ofReal x < f.xmax := by
  rw [mem_Ioo, ENNReal.lt_ofReal_iff_toReal_lt f.xmin_ne_top]

lemma preimage_ennrealOfReal_Ioo_subset :
    ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax ⊆ {x | 0 ≤ x ∧ f (ENNReal.ofReal x) ≠ ∞} :=
  fun _ hx ↦ ⟨(ENNReal.ofReal_pos.1 (bot_le.trans_lt hx.1)).le, ne_top_of_mem_Ioo hx⟩

/-- The set of reals in the open interval `(xmin, xmax)` is open. -/
lemma isOpen_preimage_ennrealOfReal_Ioo : IsOpen (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) :=
  isOpen_Ioo.preimage ENNReal.continuous_ofReal

/-- The point `1` lies in the interior of the set of nonnegative reals at which `f` is finite. -/
lemma one_mem_interior_setOf_ne_top :
    (1 : ℝ) ∈ interior {x | 0 ≤ x ∧ f (ENNReal.ofReal x) ≠ ∞} :=
  interior_maximal f.preimage_ennrealOfReal_Ioo_subset f.isOpen_preimage_ennrealOfReal_Ioo
    (by simp)

/-- The real function of `f` is convex on the open interval `(xmin, xmax)`. -/
lemma convexOn_realFun_Ioo : ConvexOn ℝ (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) f.realFun :=
  f.convexOn_realFun.subset f.preimage_ennrealOfReal_Ioo_subset
    (ordConnected_Ioo.preimage_mono ENNReal.ofReal_mono).convex

variable {f} in
/-- At a point of the open interval `(xmin, xmax)`, `f.rightDeriv` is the right derivative of the
real function of `f`. -/
lemma hasDerivWithinAt_realFun {x : ℝ} (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax) :
    HasDerivWithinAt f.realFun (f.rightDeriv x) (Ioi x) x :=
  f.convexOn_realFun_Ioo.hasDerivWithinAt_rightDeriv_of_mem_interior
    (f.isOpen_preimage_ennrealOfReal_Ioo.interior_eq.symm ▸ hx)

@[simp] lemma rightDeriv_zero : (0 : DivFunction).rightDeriv = 0 := by
  ext x
  simp [rightDeriv_def]

variable {f g} in
/-- The right derivative is additive on the intersection of the open intervals `(xmin, xmax)` of the
two functions. -/
lemma rightDeriv_add {x : ℝ} (hf : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax)
    (hg : ENNReal.ofReal x ∈ Ioo g.xmin g.xmax) :
    (f + g).rightDeriv x = f.rightDeriv x + g.rightDeriv x := by
  have hfg : (f + g).realFun =ᶠ[𝓝 x] f.realFun + g.realFun := by
    filter_upwards [f.isOpen_preimage_ennrealOfReal_Ioo.mem_nhds hf,
      g.isOpen_preimage_ennrealOfReal_Ioo.mem_nhds hg] with y hfy hgy
    exact realFun_add (ne_top_of_mem_Ioo hfy) (ne_top_of_mem_Ioo hgy)
  exact (((hasDerivWithinAt_realFun hf).add (hasDerivWithinAt_realFun hg)).congr_of_eventuallyEq
    (hfg.filter_mono nhdsWithin_le_nhds) hfg.self_of_nhds).derivWithin (uniqueDiffWithinAt_Ioi x)

@[simp] lemma rightDeriv_smul (c : ℝ≥0) : (c • f).rightDeriv = c • f.rightDeriv := by
  ext x
  simp [rightDeriv_def, derivWithin_const_smul_field]

/-- The right derivative of `f` is nondecreasing on the open interval `(xmin, xmax)`. -/
lemma monotoneOn_rightDeriv : MonotoneOn f.rightDeriv (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) := by
  have h := f.convexOn_realFun_Ioo.monotoneOn_rightDeriv
  rw [f.isOpen_preimage_ennrealOfReal_Ioo.interior_eq] at h
  exact h.congr fun x _ ↦ (f.rightDeriv_def x).symm

/-- The right derivative of `f` is nonnegative from `1` on, also where `f` is infinite. -/
lemma rightDeriv_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ f.rightDeriv x := by
  by_cases hd : DifferentiableWithinAt ℝ f.realFun (Ioi x) x
  swap
  · exact (derivWithin_zero_of_not_differentiableWithinAt hd).ge
  refine IsLocalMinOn.hasDerivWithinAt_Ici_nonneg ?_ hd.hasDerivWithinAt.Ici_of_Ioi
  -- `f.realFun` takes the junk value `0` where `f` is infinite, which is at most its other values
  by_cases hfx : f (ENNReal.ofReal x) = ∞
  · exact .of_forall fun y ↦ by simp [realFun_def, hfx]
  have hfin : ∀ᶠ y in 𝓝 x, f (ENNReal.ofReal y) ≠ ∞ :=
    (f.continuous.comp ENNReal.continuous_ofReal).continuousAt.eventually_ne hfx
  filter_upwards [hfin.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hfy hxy
  have hx' : 1 ≤ ENNReal.ofReal x := ENNReal.one_le_ofReal.2 hx
  have hxy' := ENNReal.ofReal_le_ofReal hxy
  exact ENNReal.toReal_mono hfy (f.monotoneOn hx' (hx'.trans hxy') hxy')

/-- The right derivative of `f` is nonpositive before `1`, also where `f` is infinite and at the
negative reals. -/
lemma rightDeriv_nonpos {x : ℝ} (hx : x < 1) : f.rightDeriv x ≤ 0 := by
  by_cases hd : DifferentiableWithinAt ℝ f.realFun (Ioi x) x
  swap
  · exact (derivWithin_zero_of_not_differentiableWithinAt hd).le
  have hd' := hd.hasDerivWithinAt.Ici_of_Ioi
  refine IsLocalMaxOn.hasDerivWithinAt_Ici_nonpos ?_ hd'
  by_cases hfx : f (ENNReal.ofReal x) = ∞
  · -- near `x`, `f` is large and `f.realFun` is near its junk value `0`, so `f` is infinite
    have hx0 : f.realFun x = 0 := by simp [realFun_def, hfx]
    have hlt : ∀ᶠ y in 𝓝[≥] x, f.realFun y < 1 :=
      hd'.continuousWithinAt.eventually_lt_const (by simp [hx0])
    have hgt : ∀ᶠ y in 𝓝 x, 1 < f (ENNReal.ofReal y) :=
      (f.continuous.comp ENNReal.continuous_ofReal).continuousAt.eventually_const_lt (by simp [hfx])
    filter_upwards [hlt, hgt.filter_mono nhdsWithin_le_nhds] with y hy1 hy2
    have hfy : f (ENNReal.ofReal y) = ∞ := by
      by_contra hfy
      rw [← ennrealOfReal_realFun hfy, ENNReal.one_lt_ofReal] at hy2
      exact hy1.not_gt hy2
    simp [realFun_def, hfx, hfy]
  · filter_upwards [(eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with y hy1 hxy
    exact ENNReal.toReal_mono hfx (f.antitoneOn (ENNReal.ofReal_le_one.2 hx.le)
      (ENNReal.ofReal_le_one.2 hy1.le) (ENNReal.ofReal_le_ofReal hxy))

/-! ### Supporting lines -/

variable {f}

/-- The real function of `f` lies above its supporting lines at the points of the open interval
`(xmin, xmax)`. -/
lemma realFun_add_rightDeriv_mul_le {x y : ℝ} (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax)
    (hy : 0 ≤ y) (hfy : f (ENNReal.ofReal y) ≠ ∞) :
    f.realFun x + f.rightDeriv x * (y - x) ≤ f.realFun y :=
  f.convexOn_realFun.add_rightDeriv_mul_sub_le
    (interior_maximal f.preimage_ennrealOfReal_Ioo_subset f.isOpen_preimage_ennrealOfReal_Ioo hx)
    ⟨hy, hfy⟩

/-- A divergence function lies above its supporting lines at the points of the open interval
`(xmin, xmax)`. This can fail at `y = ∞`, where the left side is the value of the line at `0`. -/
lemma ennrealOfReal_realFun_add_rightDeriv_mul_le {x : ℝ} {y : ℝ≥0∞}
    (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax) (hy : y ≠ ∞) :
    ENNReal.ofReal (f.realFun x + f.rightDeriv x * (y.toReal - x)) ≤ f y := by
  by_cases hfy : f y = ∞
  · simp [hfy]
  rw [ENNReal.ofReal_le_iff_le_toReal hfy, ← realFun_toReal f hy]
  exact realFun_add_rightDeriv_mul_le hx ENNReal.toReal_nonneg (by rwa [ENNReal.ofReal_toReal hy])

/-- A bound for `f` at the rational points of `(a, b)` holds on `[a, b]`. -/
private lemma le_of_forall_rat_mem_Ioo {a b S z : ℝ≥0∞} (hab : a < b)
    (h : ∀ q : ℚ, ENNReal.ofReal q ∈ Ioo a b → f (ENNReal.ofReal q) ≤ S) (hz : z ∈ Icc a b) :
    f z ≤ S := by
  have hclosed : IsClosed {x | f x ≤ S} := isClosed_le f.continuous continuous_const
  rw [← closure_Ioo hab.ne] at hz
  refine closure_minimal ((ENNReal.denseRange_ofReal_ratCast.open_subset_closure_inter
    isOpen_Ioo).trans (closure_minimal ?_ hclosed)) hclosed hz
  rintro _ ⟨hq, q, rfl⟩
  exact h q hq

/-- At a finite point, a divergence function is the supremum of its supporting lines at the rational
points of the open interval `(xmin, xmax)`. Replacing the negative values of the lines by `0` does
not change the supremum. -/
theorem iSup_ennrealOfReal_realFun_add_rightDeriv_mul {y : ℝ≥0∞} (hy : y ≠ ∞) :
    ⨆ (q : ℚ) (_ : ENNReal.ofReal q ∈ Ioo f.xmin f.xmax),
      ENNReal.ofReal (f.realFun q + f.rightDeriv q * (y.toReal - q)) = f y := by
  refine le_antisymm (iSup₂_le fun q hq ↦ ennrealOfReal_realFun_add_rightDeriv_mul_le hq hy) ?_
  set S := ⨆ (q : ℚ) (_ : ENNReal.ofReal q ∈ Ioo f.xmin f.xmax),
      ENNReal.ofReal (f.realFun q + f.rightDeriv q * (y.toReal - q))
  -- the supremum bounds `f` at the rational points of the effective domain between `y` and `1`
  have key {q : ℚ} (hq : ENNReal.ofReal q ∈ Ioo f.xmin f.xmax)
      (h : y.toReal ≤ q ∧ (q : ℝ) < 1 ∨ 1 < (q : ℝ) ∧ q ≤ y.toReal) :
      f (ENNReal.ofReal q) ≤ S := by
    have hslope : 0 ≤ f.rightDeriv q * (y.toReal - q) := by
      rcases h with ⟨hyq, hq1⟩ | ⟨hq1, hqy⟩
      · exact mul_nonneg_of_nonpos_of_nonpos (f.rightDeriv_nonpos hq1) (sub_nonpos.2 hyq)
      · exact mul_nonneg (f.rightDeriv_nonneg hq1.le) (sub_nonneg.2 hqy)
    rw [← ennrealOfReal_realFun (ne_top_of_mem_Ioo hq)]
    exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hslope)).trans
      (le_iSup₂_of_le q hq le_rfl)
  rcases lt_trichotomy y 1 with hy1 | rfl | hy1
  · -- the bound extends to `z = max y xmin`, and `f z = ∞` if `z ≠ y`
    have hlt := max_lt hy1 f.xmin_lt_one
    have hz : f (max y f.xmin) ≤ S := le_of_forall_rat_mem_Ioo hlt (fun q hq ↦ by
      obtain ⟨hyq, hmq⟩ := max_lt_iff.1 hq.1
      exact key ⟨hmq, hq.2.trans f.one_lt_xmax⟩ (.inl
        ⟨((ENNReal.lt_ofReal_iff_toReal_lt hy).1 hyq).le, ENNReal.ofReal_lt_one.1 hq.2⟩))
      (left_mem_Icc.2 hlt.le)
    rcases le_or_gt f.xmin y with h | h
    · rwa [max_eq_left h] at hz
    · rw [max_eq_right h.le, apply_xmin h.ne_bot, top_le_iff] at hz
      simp [hz]
  · simp
  · -- the bound extends to `z = min y xmax`, and `f z = ∞` if `z ≠ y`
    have hlt := lt_min hy1 f.one_lt_xmax
    have hz : f (min y f.xmax) ≤ S := le_of_forall_rat_mem_Ioo hlt (fun q hq ↦ by
      obtain ⟨hqy, hqm⟩ := lt_min_iff.1 hq.2
      exact key ⟨f.xmin_lt_one.trans hq.1, hqm⟩ (.inr
        ⟨ENNReal.one_lt_ofReal.1 hq.1, (ENNReal.ofReal_le_iff_le_toReal hy).1 hqy.le⟩))
      (right_mem_Icc.2 hlt.le)
    rcases le_or_gt y f.xmax with h | h
    · rwa [min_eq_left h] at hz
    · rw [min_eq_right h.le, apply_xmax h.ne_top, top_le_iff] at hz
      simp [hz]

/-- A divergence function which does not vanish at `∞` grows at least linearly. -/
theorem exists_mul_le_apply_add (hf : f ∞ ≠ 0) :
    ∃ c ≠ 0, ∃ d ≠ ∞, ∀ y, c * y ≤ f y + d := by
  obtain ⟨x, ⟨hx1, hx⟩, hfx⟩ := ((f.continuous.continuousAt.eventually_ne hf).filter_mono
    nhdsWithin_le_nhds).exists_mem_Ioo_left ENNReal.one_lt_top
  -- a supporting line which is positive at `x > 1` is nonpositive at `1`, so its slope is positive
  rw [← iSup_ennrealOfReal_realFun_add_rightDeriv_mul hx.ne] at hfx
  simp only [ne_eq, ENNReal.iSup_eq_zero, not_forall, ENNReal.ofReal_eq_zero, not_le] at hfx
  obtain ⟨q, hq, hpos⟩ := hfx
  have h1 := realFun_add_rightDeriv_mul_le (y := 1) hq zero_le_one (by simp)
  rw [realFun_one] at h1
  have hx1' : 1 < x.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hx.ne).2 hx1
  have hc : 0 < f.rightDeriv q := by nlinarith
  refine ⟨ENNReal.ofReal (f.rightDeriv q), by simpa using hc,
    ENNReal.ofReal (f.rightDeriv q * q - f.realFun q), ENNReal.ofReal_ne_top, fun y ↦ ?_⟩
  have hclosed : IsClosed {y | ENNReal.ofReal (f.rightDeriv q) * y
      ≤ f y + ENNReal.ofReal (f.rightDeriv q * q - f.realFun q)} :=
    isClosed_le (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top) (by fun_prop)
  have hy_mem : y ∈ closure (Iio ∞) := by
    rw [closure_Iio' ⟨0, mem_Iio.2 ENNReal.zero_lt_top⟩]
    exact mem_Iic.2 le_top
  refine hclosed.closure_subset_iff.2 (fun y hy ↦ ?_) hy_mem
  rw [mem_Iio] at hy
  rw [mem_ofPred_eq]
  calc ENNReal.ofReal (f.rightDeriv q) * y
    _ = ENNReal.ofReal (f.realFun q + f.rightDeriv q * (y.toReal - q)
          + (f.rightDeriv q * q - f.realFun q)) := by
      rw [← ENNReal.ofReal_toReal hy.ne, ← ENNReal.ofReal_mul hc.le,
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_add_le.trans
      (add_le_add_left (ennrealOfReal_realFun_add_rightDeriv_mul_le hq hy.ne) _)

/-- The value at `∞` of a divergence function is `0` or `∞`. -/
theorem apply_top_eq_zero_or_eq_top : f ∞ = 0 ∨ f ∞ = ∞ := by
  refine or_iff_not_imp_left.2 fun hf ↦ ?_
  obtain ⟨c, hc, d, hd, h⟩ := exists_mul_le_apply_add hf
  simpa [ENNReal.mul_top hc, hd] using h ∞

/-! ### Zeros -/

/-- If `f` is strictly convex on a neighbourhood of `1`, then `1` is the only zero of `f`. -/
theorem apply_eq_zero_iff {s : Set ℝ} (hs : s ∈ 𝓝 1) (hf : StrictConvexOn ℝ s f.realFun)
    {x : ℝ≥0∞} : f x = 0 ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hs' : ∀ᶠ z in 𝓝 1, ENNReal.toReal z ∈ s :=
    ENNReal.tendsto_toReal ENNReal.one_ne_top (by simpa using hs)
  -- by strict convexity `1` is the only zero near `1`, and there is another one if `x ≠ 1`
  have key {z : ℝ≥0∞} (hz : z.toReal ∈ s) (hfz : f z = 0) (hz_top : z ≠ ∞) : z = 1 := by
    have hmin {w : ℝ} (hw : f.realFun w = 0) : IsMinOn f.realFun s w :=
      fun v _ ↦ hw.trans_le (f.realFun_nonneg v)
    rw [← ENNReal.toReal_eq_one_iff]
    exact hf.eq_of_isMinOn (hmin (by simp [realFun_toReal f hz_top, hfz])) (hmin f.realFun_one)
      hz (mem_of_mem_nhds hs)
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · obtain ⟨z, ⟨hxz, hz1⟩, hz⟩ :=
      (hs'.filter_mono nhdsWithin_le_nhds).exists_mem_Ioo_left hx1
    exact absurd (key hz
      (nonpos_iff_eq_zero.1 ((f.antitoneOn hx1.le hz1.le hxz.le).trans_eq hx)) hz1.ne_top) hz1.ne
  · rfl
  · obtain ⟨z, ⟨hz1, hzx⟩, hz⟩ :=
      (hs'.filter_mono nhdsWithin_le_nhds).exists_mem_Ioo_right hx1
    exact absurd (key hz
      (nonpos_iff_eq_zero.1 ((f.monotoneOn hz1.le hx1.le hzx.le).trans_eq hx)) hzx.ne_top) hz1.ne'

end DivFunction

end TauCeti
