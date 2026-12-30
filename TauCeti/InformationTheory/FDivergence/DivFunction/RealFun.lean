/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.InformationTheory.FDivergence.DivFunction.Basic
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Topology.Instances.ENNReal

/-!
# The real function of a divergence function, and its supporting lines

To a divergence function `f : [0, ∞] → [0, ∞]` one associates the real function
`f.realFun x = (f (ENNReal.ofReal x)).toReal`. It is convex and continuous on the interior
`{x | ENNReal.ofReal x ∈ Ioo f.xmin f.xmax}` of the effective domain of `f`, so that it has a right
derivative `f.rightDeriv` there. On `[0, ∞)`, the divergence function lies above its supporting
lines at the points of that interior, and it is the supremum of its supporting lines at the rational
ones. This countable supremum is what gives Jensen's inequality, for integrals and for conditional
expectations.

## Main definitions

* `TauCeti.DivFunction.realFun`: the real function of a divergence function.
* `TauCeti.DivFunction.rightDeriv`: its right derivative.

## Main results

* `TauCeti.DivFunction.convexOn_realFun`, `TauCeti.DivFunction.continuousOn_realFun`: the real
  function is convex and continuous on the interior of the effective domain.
* `TauCeti.DivFunction.rightDeriv_add`: the right derivative is additive at the points which are in
  the interior of both effective domains.
* `TauCeti.DivFunction.rightDeriv_smul`: the right derivative commutes with the multiplication by a
  scalar, at every real number.
* `TauCeti.DivFunction.ennrealOfReal_realFun_add_rightDeriv_mul_sub_le`: at finite arguments, a
  divergence function lies above its supporting lines at the points of the interior of the effective
  domain.
* `TauCeti.DivFunction.apply_eq_iSup_rat`: at finite arguments, a divergence function is the
  supremum of its supporting lines at the rational points of the interior of the effective domain.
* `TauCeti.DivFunction.exists_mul_le_apply_add`: a divergence function which does not vanish at `∞`
  grows at least linearly.
* `TauCeti.DivFunction.apply_eq_zero_iff`: if the real function is strictly convex near `1`, then
  `1` is the only zero.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/DivFunction/Basic.lean` by Rémy Degenne and Lorenzo Luccioli, declarations
`realFun`, `rightDeriv` and their lemmas, `apply_add_le_apply_add`, `le_of_forall_rat_tangent_le`
and `eq_zero_iff`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.DivFunction

variable (f : DivFunction)

/-- The real function `x ↦ (f (ENNReal.ofReal x)).toReal` of a divergence function `f`. -/
noncomputable def realFun (x : ℝ) : ℝ := (f (ENNReal.ofReal x)).toReal

/-- The right derivative of the real function of a divergence function. It is meaningful at the
points `x` of the interior of the effective domain, that is for
`ENNReal.ofReal x ∈ Ioo f.xmin f.xmax`. -/
noncomputable def rightDeriv (x : ℝ) : ℝ := derivWithin f.realFun (Ioi x) x

theorem realFun_def (x : ℝ) : f.realFun x = (f (ENNReal.ofReal x)).toReal := (rfl)

theorem rightDeriv_def (x : ℝ) : f.rightDeriv x = derivWithin f.realFun (Ioi x) x := (rfl)

@[simp]
theorem realFun_one : f.realFun 1 = 0 := by simp [realFun_def]

@[simp]
theorem realFun_zero : (0 : DivFunction).realFun = 0 := by
  ext x
  simp [realFun_def]

theorem realFun_nonneg (x : ℝ) : 0 ≤ f.realFun x := ENNReal.toReal_nonneg

@[simp]
theorem realFun_toReal {x : ℝ≥0∞} (hx : x ≠ ∞) : f.realFun x.toReal = (f x).toReal := by
  rw [realFun_def, ENNReal.ofReal_toReal hx]

variable {f} in
@[simp]
theorem ennrealOfReal_realFun {x : ℝ} (hx : f (ENNReal.ofReal x) ≠ ∞) :
    ENNReal.ofReal (f.realFun x) = f (ENNReal.ofReal x) :=
  ENNReal.ofReal_toReal hx

variable {f} in
theorem realFun_add {g : DivFunction} {x : ℝ} (hf : f (ENNReal.ofReal x) ≠ ∞)
    (hg : g (ENNReal.ofReal x) ≠ ∞) : (f + g).realFun x = f.realFun x + g.realFun x := by
  simp [realFun_def, ENNReal.toReal_add hf hg]

@[simp]
theorem realFun_smul (c : ℝ≥0) (x : ℝ) : (c • f).realFun x = c * f.realFun x := by
  simp [realFun_def, ENNReal.smul_def]

/-! ### Convexity and continuity -/

/-- The real function of `f` is convex on the set of all the nonnegative reals at which `f` is
finite, end points included. -/
theorem convexOn_realFun_setOf_ne_top :
    ConvexOn ℝ {x : ℝ | 0 ≤ x ∧ f (ENNReal.ofReal x) ≠ ∞} f.realFun := by
  have key {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      f (ENNReal.ofReal (a * x + b * y))
        ≤ ENNReal.ofReal a * f (ENNReal.ofReal x) + ENNReal.ofReal b * f (ENNReal.ofReal y) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul ha,
      ENNReal.ofReal_mul hb]
    simpa only [ENNReal.smul_def, smul_eq_mul, ENNReal.ofNNReal_toNNReal] using
      f.convexOn.2 (mem_univ (ENNReal.ofReal x)) (mem_univ (ENNReal.ofReal y))
        (zero_le (a := a.toNNReal)) (zero_le (a := b.toNNReal))
        (by rw [← Real.toNNReal_add ha hb, hab, Real.toNNReal_one])
  refine ⟨fun x ⟨hx, hfx⟩ y ⟨hy, hfy⟩ a b ha hb hab ↦ ⟨by simp only [smul_eq_mul]; positivity,
    ne_top_of_le_ne_top (by finiteness) (key hx hy ha hb hab)⟩,
    fun x ⟨hx, hfx⟩ y ⟨hy, hfy⟩ a b ha hb hab ↦ ?_⟩
  have h := ENNReal.toReal_mono (by finiteness) (key hx hy ha hb hab)
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] at h

variable {f} in
/-- The real function of a divergence function which is finite on `(0, ∞)` is convex on `(0, ∞)`. -/
theorem convexOn_realFun_Ioi (hf : ∀ x, x ≠ 0 → x ≠ ∞ → f x ≠ ∞) :
    ConvexOn ℝ (Ioi 0) f.realFun :=
  f.convexOn_realFun_setOf_ne_top.subset (fun x (hx : 0 < x) ↦
    ⟨hx.le, hf _ (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top⟩) (convex_Ioi 0)

/-- The interior of the effective domain, as a set of real numbers, is open. -/
theorem isOpen_ennrealOfReal_preimage_Ioo : IsOpen (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) :=
  isOpen_Ioo.preimage ENNReal.continuous_ofReal

variable {f} in
theorem pos_of_ennrealOfReal_mem_Ioo {x : ℝ} (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax) : 0 < x :=
  ENNReal.ofReal_pos.1 (pos_of_gt hx.1)

/-- The interior of the effective domain is contained in the interior of the set of nonnegative
reals at which `f` is finite. -/
private theorem ennrealOfReal_preimage_Ioo_subset_interior :
    ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax
      ⊆ interior {x : ℝ | 0 ≤ x ∧ f (ENNReal.ofReal x) ≠ ∞} :=
  interior_maximal (fun _ hx ↦ ⟨(pos_of_ennrealOfReal_mem_Ioo hx).le, apply_ne_top_of_mem_Ioo hx⟩)
    f.isOpen_ennrealOfReal_preimage_Ioo

/-- The real function of a divergence function is convex on the interior of its effective
domain. -/
theorem convexOn_realFun : ConvexOn ℝ (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) f.realFun :=
  f.convexOn_realFun_setOf_ne_top.subset
    (f.ennrealOfReal_preimage_Ioo_subset_interior.trans interior_subset)
    (ordConnected_Ioo.preimage_mono ENNReal.ofReal_mono).convex

/-- The real function of a divergence function is continuous on the interior of its effective
domain. -/
theorem continuousOn_realFun : ContinuousOn f.realFun (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) :=
  f.convexOn_realFun.continuousOn f.isOpen_ennrealOfReal_preimage_Ioo

/-! ### The right derivative and the supporting lines -/

variable {f}

/-- `f.rightDeriv` is the right derivative of the real function in the interior of the effective
domain. -/
theorem hasDerivWithinAt_rightDeriv {x : ℝ} (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax) :
    HasDerivWithinAt f.realFun (f.rightDeriv x) (Ioi x) x :=
  f.convexOn_realFun_setOf_ne_top.hasDerivWithinAt_rightDeriv_of_mem_interior
    (f.ennrealOfReal_preimage_Ioo_subset_interior hx)

@[simp]
theorem rightDeriv_zero : (0 : DivFunction).rightDeriv = 0 := by
  ext x
  simp [rightDeriv_def]

/-- The right derivative is additive in the interior of the two effective domains. -/
theorem rightDeriv_add {g : DivFunction} {x : ℝ} (hf : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax)
    (hg : ENNReal.ofReal x ∈ Ioo g.xmin g.xmax) :
    (f + g).rightDeriv x = f.rightDeriv x + g.rightDeriv x := by
  have h : (f + g).realFun =ᶠ[𝓝 x] f.realFun + g.realFun := by
    filter_upwards [f.isOpen_ennrealOfReal_preimage_Ioo.mem_nhds hf,
      g.isOpen_ennrealOfReal_preimage_Ioo.mem_nhds hg] with y hfy hgy
      using realFun_add (apply_ne_top_of_mem_Ioo hfy) (apply_ne_top_of_mem_Ioo hgy)
  rw [rightDeriv_def, h.derivWithin_eq_of_nhds]
  exact ((hasDerivWithinAt_rightDeriv hf).add (hasDerivWithinAt_rightDeriv hg)).derivWithin
    (uniqueDiffWithinAt_Ioi x)

@[simp]
theorem rightDeriv_smul (c : ℝ≥0) (x : ℝ) : (c • f).rightDeriv x = c * f.rightDeriv x := by
  simp only [rightDeriv_def, funext (f.realFun_smul c), derivWithin_const_mul_field]

variable (f) in
/-- The right derivative is monotone in the interior of the effective domain. -/
theorem monotoneOn_rightDeriv :
    MonotoneOn f.rightDeriv (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) :=
  f.convexOn_realFun_setOf_ne_top.monotoneOn_rightDeriv.mono
    f.ennrealOfReal_preimage_Ioo_subset_interior

/-- The real function of a divergence function lies above its supporting lines, at the nonnegative
points where the divergence function is finite. -/
theorem realFun_add_rightDeriv_mul_sub_le {x y : ℝ} (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax)
    (hy : 0 ≤ y) (hfy : f (ENNReal.ofReal y) ≠ ∞) :
    f.realFun x + f.rightDeriv x * (y - x) ≤ f.realFun y :=
  f.convexOn_realFun_setOf_ne_top.add_rightDeriv_mul_sub_le
    (f.ennrealOfReal_preimage_Ioo_subset_interior hx) ⟨hy, hfy⟩

/-- At finite arguments, a divergence function lies above its supporting lines, also where its value
is infinite. -/
theorem ennrealOfReal_realFun_add_rightDeriv_mul_sub_le {x : ℝ}
    (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax) {y : ℝ≥0∞} (hy : y ≠ ∞) :
    ENNReal.ofReal (f.realFun x + f.rightDeriv x * (y.toReal - x)) ≤ f y := by
  rcases eq_or_ne (f y) ∞ with hfy | hfy
  · simp [hfy]
  · refine ENNReal.ofReal_le_of_le_toReal ?_
    rw [← f.realFun_toReal hy]
    exact realFun_add_rightDeriv_mul_sub_le hx ENNReal.toReal_nonneg
      (by rwa [ENNReal.ofReal_toReal hy])

/-- The supporting line at `x` is at most `0` at `1`, where the divergence function vanishes. -/
private theorem realFun_le_rightDeriv_mul {x : ℝ} (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax) :
    f.realFun x ≤ f.rightDeriv x * (x - 1) := by
  have h := realFun_add_rightDeriv_mul_sub_le hx zero_le_one (by simp)
  rw [f.realFun_one] at h
  linarith

/-- The right derivative is nonpositive at the points of the interior of the effective domain to the
left of `1`. -/
theorem rightDeriv_nonpos {x : ℝ} (hx : f.xmin < ENNReal.ofReal x) (hx1 : x < 1) :
    f.rightDeriv x ≤ 0 := by
  have hx' : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax :=
    ⟨hx, (ENNReal.ofReal_lt_one.2 hx1).trans f.one_lt_xmax⟩
  nlinarith [realFun_le_rightDeriv_mul hx', f.realFun_nonneg x]

/-- The right derivative is nonnegative at `1` and at the points of the interior of the effective
domain to the right of `1`. -/
theorem rightDeriv_nonneg {x : ℝ} (hx1 : 1 ≤ x) (hx : ENNReal.ofReal x < f.xmax) :
    0 ≤ f.rightDeriv x := by
  -- the real function has its minimum at `1`
  have h1 : 0 ≤ f.rightDeriv 1 := by
    have h := hasDerivWithinAt_rightDeriv (f := f) (x := 1) (by simpa using f.one_mem_Ioo)
    have hm : IsMinOn f.realFun (Ici 1) 1 := fun y _ ↦ by simpa using f.realFun_nonneg y
    exact hm.isLocalMinOn.hasDerivWithinAt_Ici_nonneg (hasDerivWithinAt_Ioi_iff_Ici.1 h)
  exact h1.trans (f.monotoneOn_rightDeriv (by simpa using f.one_mem_Ioo)
    ⟨f.xmin_lt_one.trans_le (ENNReal.one_le_ofReal.2 hx1), hx⟩ hx1)

/-- **At finite arguments, a divergence function is the supremum of its supporting lines at rational
points** of the interior of its effective domain. This can fail at `∞`, where the right side is read
with `∞.toReal = 0`. -/
theorem apply_eq_iSup_rat {y : ℝ≥0∞} (hy : y ≠ ∞) :
    f y = ⨆ (q : ℚ) (_ : ENNReal.ofReal q ∈ Ioo f.xmin f.xmax),
      ENNReal.ofReal (f.realFun q + f.rightDeriv q * (y.toReal - q)) := by
  refine le_antisymm ?_ (iSup₂_le fun q hq ↦ ennrealOfReal_realFun_add_rightDeriv_mul_sub_le hq hy)
  -- the supporting line at a point `q` between `1` and `y` is at least `f q` at `y`
  have key (q : ℚ) (hq : ENNReal.ofReal q ∈ Ioo f.xmin f.xmax)
      (h : 0 ≤ f.rightDeriv q * (y.toReal - q)) :
      f (ENNReal.ofReal q) ≤ ⨆ (q : ℚ) (_ : ENNReal.ofReal q ∈ Ioo f.xmin f.xmax),
        ENNReal.ofReal (f.realFun q + f.rightDeriv q * (y.toReal - q)) := by
    refine le_iSup₂_of_le q hq ?_
    rw [← ennrealOfReal_realFun (apply_ne_top_of_mem_Ioo hq)]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right h)
  rcases lt_trichotomy y 1 with hy1 | rfl | hy1
  · -- `z` is `y`, or the lower end of the effective domain, where `f` is infinite
    obtain ⟨z, hz, hyz, hz1, hfz⟩ : ∃ z, f.xmin ≤ z ∧ y ≤ z ∧ z < 1 ∧ f y ≤ f z := by
      rcases le_or_gt f.xmin y with h | h
      · exact ⟨y, h, le_rfl, hy1, le_rfl⟩
      · exact ⟨f.xmin, le_rfl, h.le, f.xmin_lt_one,
          (apply_xmin_eq_top (ne_bot_of_gt h)).symm ▸ le_top⟩
    refine hfz.trans (f.continuous.continuousOn.le_of_forall_rat_mem_Ioo hz1
      (left_mem_Icc.2 hz1.le) fun q hq ↦ ?_)
    have hq' : f.xmin < ENNReal.ofReal q := hz.trans_lt hq.1
    refine key q ⟨hq', hq.2.trans f.one_lt_xmax⟩ (mul_nonneg_of_nonpos_of_nonpos
      (rightDeriv_nonpos hq' (ENNReal.ofReal_lt_one.1 hq.2)) (sub_nonpos.2 ?_))
    exact ((ENNReal.lt_ofReal_iff_toReal_lt hy).1 (hyz.trans_lt hq.1)).le
  · simp
  · -- `z` is `y`, or the upper end of the effective domain, where `f` is infinite
    obtain ⟨z, hz, hyz, hz1, hfz⟩ : ∃ z, z ≤ f.xmax ∧ z ≤ y ∧ 1 < z ∧ f y ≤ f z := by
      rcases le_or_gt y f.xmax with h | h
      · exact ⟨y, h, le_rfl, hy1, le_rfl⟩
      · exact ⟨f.xmax, le_rfl, h.le, f.one_lt_xmax,
          (apply_xmax_eq_top h.ne_top).symm ▸ le_top⟩
    refine hfz.trans (f.continuous.continuousOn.le_of_forall_rat_mem_Ioo hz1
      (right_mem_Icc.2 hz1.le) fun q hq ↦ ?_)
    have hq' : ENNReal.ofReal q < f.xmax := hq.2.trans_le hz
    refine key q ⟨f.xmin_lt_one.trans hq.1, hq'⟩ (mul_nonneg
      (rightDeriv_nonneg (ENNReal.one_lt_ofReal.1 hq.1).le hq') (sub_nonneg.2 ?_))
    exact (ENNReal.ofReal_le_iff_le_toReal hy).1 (hq.2.le.trans hyz)

/-! ### Growth at infinity -/

/-- A divergence function which does not vanish at `∞` grows at least linearly. -/
theorem exists_mul_le_apply_add (hf : f ∞ ≠ 0) :
    ∃ c d : ℝ≥0, c ≠ 0 ∧ ∀ y : ℝ≥0∞, c * y ≤ f y + d := by
  -- `f` does not vanish at some interior point `x > 1`, where the supporting line has slope `> 0`
  have hmax : f f.xmax ≠ 0 := by
    rcases eq_or_ne f.xmax ∞ with h | h
    · rwa [h]
    · simp [apply_xmax_eq_top h]
  have : (𝓝[<] f.xmax).NeBot := nhdsLT_neBot_of_exists_lt ⟨1, f.one_lt_xmax⟩
  obtain ⟨x, hfx, hx⟩ := (((f.continuous.continuousAt.eventually_ne hmax).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT f.one_lt_xmax)).exists
  lift x to ℝ≥0 using hx.2.ne_top
  have hx' : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax := by
    simpa using ⟨f.xmin_lt_one.trans hx.1, hx.2⟩
  have hx1 : (1 : ℝ) < x := mod_cast hx.1
  have hpos : 0 < f.realFun x := by
    rw [realFun_def]
    exact ENNReal.toReal_pos (by simpa using hfx) (apply_ne_top_of_mem_Ioo hx')
  have hc : 0 < f.rightDeriv x := pos_of_mul_pos_left
    (hpos.trans_le (realFun_le_rightDeriv_mul hx')) (sub_pos.2 hx1).le
  refine ⟨(f.rightDeriv x).toNNReal, (f.rightDeriv x * x).toNNReal,
    (Real.toNNReal_pos.2 hc).ne', fun y ↦ ?_⟩
  simp only [ENNReal.ofNNReal_toNNReal]
  -- by continuity it suffices to treat finite `y`
  refine le_on_closure (s := Iio ∞) (f := fun y ↦ ENNReal.ofReal (f.rightDeriv x) * y)
    (g := fun y ↦ f y + ENNReal.ofReal (f.rightDeriv x * x)) (fun y hy ↦ ?_)
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousOn
    (f.continuous.add continuous_const).continuousOn
    (by simp [closure_Iio' (a := (∞ : ℝ≥0∞)) ⟨0, ENNReal.zero_lt_top⟩])
  calc ENNReal.ofReal (f.rightDeriv x) * y
      = ENNReal.ofReal (f.rightDeriv x * y.toReal) := by
        rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hy.ne]
    _ ≤ ENNReal.ofReal (f.realFun x + f.rightDeriv x * (y.toReal - x) + f.rightDeriv x * x) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ f y + ENNReal.ofReal (f.rightDeriv x * x) := by
        refine ENNReal.ofReal_add_le.trans ?_
        gcongr
        exact ennrealOfReal_realFun_add_rightDeriv_mul_sub_le hx' hy.ne

/-- The value at `∞` of a divergence function is `0` or `∞`. -/
theorem apply_top_eq_zero_or_eq_top : f ∞ = 0 ∨ f ∞ = ∞ := by
  refine or_iff_not_imp_left.2 fun hf ↦ ?_
  obtain ⟨c, d, hc, h⟩ := exists_mul_le_apply_add hf
  simpa [ENNReal.mul_top (ENNReal.coe_ne_zero.2 hc)] using h ∞

/-! ### Zeros -/

/-- If the real function of `f` is strictly convex on a neighbourhood of `1`, then `1` is the only
zero of `f`. -/
theorem apply_eq_zero_iff {a b : ℝ} (ha : a < 1) (hb : 1 < b)
    (hf : StrictConvexOn ℝ (Ioo a b) f.realFun) {x : ℝ≥0∞} : f x = 0 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  -- strict convexity excludes a second zero `z` of the real function in `(a, b)`
  have key {z : ℝ} (hz : z ∈ Ioo a b) (hfz : f (ENNReal.ofReal z) = 0) : z = 1 :=
    hf.eq_of_isMinOn (fun y _ ↦ by simp [realFun_def, hfz])
      (fun y _ ↦ by simp [f.realFun_nonneg y]) hz ⟨ha, hb⟩
  -- and `f` vanishes between `x` and `1`
  rcases lt_trichotomy x 1 with hx | hx | hx
  · obtain ⟨z, hz, hz1⟩ := exists_between (max_lt ha ((ENNReal.toReal_lt_of_lt_ofReal
      (by simpa using hx)) : x.toReal < 1))
    have hxz : x ≤ ENNReal.ofReal z :=
      ((ENNReal.lt_ofReal_iff_toReal_lt hx.ne_top).2 ((le_max_right _ _).trans_lt hz)).le
    refine absurd (key ⟨(le_max_left _ _).trans_lt hz, hz1.trans hb⟩ ?_) hz1.ne
    exact nonpos_iff_eq_zero.1 (h ▸ f.antitoneOn hx.le (ENNReal.ofReal_le_one.2 hz1.le) hxz)
  · exact hx
  · obtain ⟨z, h1z, hz⟩ := exists_between (lt_min hx (ENNReal.one_lt_ofReal.2 hb))
    have hz_top : z ≠ ∞ := hz.ne_top
    have hfz : f z = 0 := nonpos_iff_eq_zero.1
      (h ▸ f.monotoneOn h1z.le hx.le (hz.le.trans (min_le_left _ _)))
    have h1z' : 1 < z.toReal := by simpa using ENNReal.toReal_strict_mono hz_top h1z
    refine absurd (key ⟨ha.trans h1z', ?_⟩ (by rwa [ENNReal.ofReal_toReal hz_top])) h1z'.ne'
    exact (ENNReal.lt_ofReal_iff_toReal_lt hz_top).1 (hz.trans_le (min_le_right _ _))

end TauCeti.DivFunction
