/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.InformationTheory.DivFunction.Basic

import TauCeti.Analysis.Convex.Deriv

/-!
# The real function of a divergence function and its supporting lines

A divergence function `f : ℝ≥0∞ → ℝ≥0∞` has a real version `f.realFun : ℝ → ℝ`, which is convex on
the nonnegative reals at which `f` is finite. The slopes of its supporting lines are the values of
its right derivative `f.rightDeriv`. The main result is that, at finite points, `f` is the supremum
of its supporting lines at rational points: this turns an inequality for `f` under an integral or a
conditional expectation into countably many inequalities for affine functions.

## Main definitions

* `TauCeti.DivFunction.realFun`: the function `x ↦ (f (ENNReal.ofReal x)).toReal`.
* `TauCeti.DivFunction.rightDeriv`: the right derivative of `f.realFun`.

## Main statements

* `TauCeti.DivFunction.convexOn_realFun`, `TauCeti.DivFunction.continuousOn_realFun`: `f.realFun` is
  convex and continuous where `f` is finite, in particular on the interior of the effective domain
  (`TauCeti.DivFunction.convexOn_realFun_Ioo`).
* `TauCeti.DivFunction.ofReal_realFun_add_rightDeriv_mul_le`: `f` lies above its supporting lines.
* `TauCeti.DivFunction.iSup_ofReal_realFun_add_rightDeriv_mul`: `f` is the supremum of its
  supporting lines at rational points.
* `TauCeti.DivFunction.eq_zero_iff`: if `f` is strictly convex on a neighbourhood of `1`, then `1`
  is its only zero.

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

/-- The right derivative of the real function of `f`. At an interior point of the effective domain
it is the slope of a supporting line of `f`
(`TauCeti.DivFunction.ofReal_realFun_add_rightDeriv_mul_le`). -/
noncomputable def rightDeriv (x : ℝ) : ℝ := derivWithin f.realFun (Ioi x) x

lemma realFun_def (x : ℝ) : f.realFun x = (f (ENNReal.ofReal x)).toReal := (rfl)

lemma rightDeriv_def (x : ℝ) : f.rightDeriv x = derivWithin f.realFun (Ioi x) x := (rfl)

@[simp] lemma realFun_one : f.realFun 1 = 0 := by simp [realFun_def]

lemma realFun_nonneg (x : ℝ) : 0 ≤ f.realFun x := ENNReal.toReal_nonneg

lemma realFun_toReal {x : ℝ≥0∞} (hx : x ≠ ∞) : f.realFun x.toReal = (f x).toReal := by
  rw [realFun_def, ENNReal.ofReal_toReal hx]

variable {f} in
lemma ofReal_realFun {x : ℝ} (hx : f (ENNReal.ofReal x) ≠ ∞) :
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
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

/-- The real function of `f` is continuous where `f` is finite. -/
lemma continuousOn_realFun : ContinuousOn f.realFun {x | f (ENNReal.ofReal x) ≠ ∞} :=
  ENNReal.continuousOn_toReal.comp (f.continuous.comp ENNReal.continuous_ofReal).continuousOn
    fun _ hx ↦ hx

lemma preimage_ofReal_Ioo_subset :
    ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax ⊆ {x | 0 ≤ x ∧ f (ENNReal.ofReal x) ≠ ∞} :=
  fun _ hx ↦ ⟨(ENNReal.ofReal_pos.1 (bot_le.trans_lt hx.1)).le, ne_top_of_mem_Ioo hx⟩

/-- The interior of the effective domain of `f`, as a set of reals, is open. -/
lemma isOpen_preimage_ofReal_Ioo : IsOpen (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) :=
  isOpen_Ioo.preimage ENNReal.continuous_ofReal

/-- The real function of `f` is convex on the interior of the effective domain. -/
lemma convexOn_realFun_Ioo : ConvexOn ℝ (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) f.realFun :=
  f.convexOn_realFun.subset f.preimage_ofReal_Ioo_subset
    (ordConnected_Ioo.preimage_mono ENNReal.ofReal_mono).convex

/-- The right derivative of `f` is nondecreasing on the interior of the effective domain. -/
lemma monotoneOn_rightDeriv : MonotoneOn f.rightDeriv (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) := by
  have h := f.convexOn_realFun_Ioo.monotoneOn_rightDeriv
  rw [f.isOpen_preimage_ofReal_Ioo.interior_eq] at h
  exact h.congr fun x _ ↦ (f.rightDeriv_def x).symm

/-! ### Supporting lines -/

variable {f}

/-- The real function of `f` lies above its supporting lines at the interior points of the effective
domain. -/
lemma realFun_add_rightDeriv_mul_le {x y : ℝ} (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax)
    (hy : 0 ≤ y) (hfy : f (ENNReal.ofReal y) ≠ ∞) :
    f.realFun x + f.rightDeriv x * (y - x) ≤ f.realFun y :=
  f.convexOn_realFun.add_rightDeriv_mul_sub_le
    (interior_maximal f.preimage_ofReal_Ioo_subset f.isOpen_preimage_ofReal_Ioo hx) ⟨hy, hfy⟩

/-- A divergence function lies above its supporting lines at the interior points of the effective
domain. This can fail at `y = ∞`, where the left side is the value of the line at `0`. -/
lemma ofReal_realFun_add_rightDeriv_mul_le {x : ℝ} {y : ℝ≥0∞}
    (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax) (hy : y ≠ ∞) :
    ENNReal.ofReal (f.realFun x + f.rightDeriv x * (y.toReal - x)) ≤ f y := by
  by_cases hfy : f y = ∞
  · simp [hfy]
  rw [ENNReal.ofReal_le_iff_le_toReal hfy, ← realFun_toReal f hy]
  exact realFun_add_rightDeriv_mul_le hx ENNReal.toReal_nonneg (by rwa [ENNReal.ofReal_toReal hy])

/-- The right derivative of `f` is nonpositive before `1` and nonnegative after `1`: a supporting
line at `x` increases from `x` to a point `y` on the side opposite to `1`. -/
private lemma rightDeriv_mul_sub_nonneg {x y : ℝ} (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax)
    (h : y ≤ x ∧ x < 1 ∨ 1 < x ∧ x ≤ y) : 0 ≤ f.rightDeriv x * (y - x) := by
  have h1 := realFun_add_rightDeriv_mul_le (y := 1) hx zero_le_one (by simp)
  rw [realFun_one] at h1
  have h0 := f.realFun_nonneg x
  rcases h with ⟨hyx, hx1⟩ | ⟨hx1, hxy⟩
  · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by linarith)
  · exact mul_nonneg (by nlinarith) (by linarith)

/-- A bound for `f` at the rational points of `(a, b)` holds on `[a, b]`. -/
private lemma le_of_forall_rat_mem_Ioo {a b S z : ℝ≥0∞} (hab : a < b)
    (h : ∀ q : ℚ, ENNReal.ofReal q ∈ Ioo a b → f (ENNReal.ofReal q) ≤ S) (hz : z ∈ Icc a b) :
    f z ≤ S := by
  have hdense : Dense (range fun q : ℚ ↦ ENNReal.ofReal q) :=
    dense_of_exists_between fun _ _ hlt ↦
      let ⟨q, _, h₁, h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
      ⟨_, mem_range_self q, h₁, h₂⟩
  have hclosed : IsClosed {x | f x ≤ S} := isClosed_le f.continuous continuous_const
  rw [← closure_Ioo hab.ne] at hz
  refine closure_minimal ((hdense.open_subset_closure_inter isOpen_Ioo).trans
    (closure_minimal ?_ hclosed)) hclosed hz
  rintro _ ⟨hq, q, rfl⟩
  exact h q hq

/-- At a finite point, a divergence function is the supremum of its supporting lines at the rational
points of the interior of the effective domain. Replacing the negative values of the lines by `0`
does not change the supremum. -/
theorem iSup_ofReal_realFun_add_rightDeriv_mul {y : ℝ≥0∞} (hy : y ≠ ∞) :
    ⨆ (q : ℚ) (_ : ENNReal.ofReal q ∈ Ioo f.xmin f.xmax),
      ENNReal.ofReal (f.realFun q + f.rightDeriv q * (y.toReal - q)) = f y := by
  refine le_antisymm (iSup₂_le fun q hq ↦ ofReal_realFun_add_rightDeriv_mul_le hq hy) ?_
  set S := ⨆ (q : ℚ) (_ : ENNReal.ofReal q ∈ Ioo f.xmin f.xmax),
      ENNReal.ofReal (f.realFun q + f.rightDeriv q * (y.toReal - q))
  -- the supremum bounds `f` at the rational points of the effective domain between `y` and `1`
  have key {q : ℚ} (hq : ENNReal.ofReal q ∈ Ioo f.xmin f.xmax)
      (h : y.toReal ≤ q ∧ (q : ℝ) < 1 ∨ 1 < (q : ℝ) ∧ q ≤ y.toReal) :
      f (ENNReal.ofReal q) ≤ S := by
    rw [← ofReal_realFun (ne_top_of_mem_Ioo hq)]
    exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (rightDeriv_mul_sub_nonneg hq h))).trans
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

/-! ### Zeros -/

/-- If `f` is strictly convex on a neighbourhood of `1`, then `1` is the only zero of `f`. -/
theorem eq_zero_iff {s : Set ℝ} (hs : s ∈ 𝓝 1) (hf : StrictConvexOn ℝ s f.realFun) {x : ℝ≥0∞} :
    f x = 0 ↔ x = 1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hs' : ENNReal.toReal ⁻¹' s ∈ 𝓝 1 :=
    ENNReal.tendsto_toReal ENNReal.one_ne_top (by simpa using hs)
  -- by strict convexity `1` is the only zero near `1`, and there is another one if `x ≠ 1`
  have key {z : ℝ≥0∞} (hz : z.toReal ∈ s) (hfz : f z = 0) (hz_top : z ≠ ∞) : z = 1 := by
    have hmin {w : ℝ} (hw : f.realFun w = 0) : IsMinOn f.realFun s w :=
      fun v _ ↦ hw.trans_le (f.realFun_nonneg v)
    rw [← ENNReal.toReal_eq_one_iff]
    exact hf.eq_of_isMinOn (hmin (by simp [realFun_toReal f hz_top, hfz])) (hmin f.realFun_one)
      hz (mem_of_mem_nhds hs)
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · obtain ⟨u, hu, hsub⟩ := exists_Ioc_subset_of_mem_nhds hs' ⟨x, hx1⟩
    obtain ⟨z, hz, hz1⟩ := exists_between (max_lt hu hx1)
    obtain ⟨huz, hxz⟩ := max_lt_iff.1 hz
    exact absurd (key (hsub ⟨huz, hz1.le⟩)
      (nonpos_iff_eq_zero.1 ((f.antitoneOn hx1.le hz1.le hxz.le).trans_eq hx)) hz1.ne_top) hz1.ne
  · rfl
  · obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hs' ⟨x, hx1⟩
    obtain ⟨z, hz1, hz⟩ := exists_between (lt_min hu hx1)
    obtain ⟨hzu, hzx⟩ := lt_min_iff.1 hz
    exact absurd (key (hsub ⟨hz1.le, hzu⟩)
      (nonpos_iff_eq_zero.1 ((f.monotoneOn hz1.le hx1.le hzx.le).trans_eq hx)) hzx.ne_top) hz1.ne'

end DivFunction

end TauCeti
