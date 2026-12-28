/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Instances.ENNReal.Lemmas

import TauCeti.Analysis.Convex.ENNReal

/-!
# Divergence functions

A divergence function is a convex continuous function `f : ℝ≥0∞ → ℝ≥0∞` with `f 1 = 0`. These are
the functions `f` for which the `f`-divergence `∫ f (dμ/dν) dν + f'(∞) μ_s(X)` of two measures is
defined, for instance `|1 - x|` for the total variation and `x log x + 1 - x` for the
Kullback–Leibler divergence. The value `∞` is allowed, at `0`, at `∞` and also at positive reals.
Continuity only adds information at the end points of the interval `{f ≠ ∞}`: a convex function is
continuous in the interior.

## Main definitions

* `TauCeti.DivFunction`: divergence functions. They form an `ℝ≥0`-module for the pointwise
  operations.
* `TauCeti.DivFunction.xmin`, `TauCeti.DivFunction.xmax`: the end points of the effective domain
  `{x | f x ≠ ∞}`.

## Main statements

* `TauCeti.DivFunction.antitoneOn`, `TauCeti.DivFunction.monotoneOn`: a divergence function is
  antitone on `[0, 1]` and monotone on `[1, ∞]`.
* `TauCeti.DivFunction.ordConnected_setOf_ne_top`, `TauCeti.DivFunction.xmin_lt_one`,
  `TauCeti.DivFunction.one_lt_xmax`: the effective domain is an interval, and `xmin < 1 < xmax`.
  The function is infinite at `xmin` if `xmin ≠ 0` (`TauCeti.DivFunction.apply_xmin`) and at `xmax`
  if `xmax ≠ ∞` (`TauCeti.DivFunction.apply_xmax`).
* `TauCeti.DivFunction.le_of_forall_ne_zero_ne_top`,
  `TauCeti.DivFunction.eq_of_forall_ne_zero_ne_top`: an inequality or an equality between two
  divergence functions on `(0, ∞)` holds on `[0, ∞]`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, Copyright (c) 2024 Rémy Degenne: file
`Statlib/Divergence/FDiv/DivFunction/Basic.lean` by Rémy Degenne and Lorenzo Luccioli, structure
`DivFunction` and the sections `Monotone`, `EffectiveDomain`, `Module` and `ExtensionByContinuity`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- A divergence function: a convex and continuous function `ℝ≥0∞ → ℝ≥0∞` which vanishes at `1`.
These are the functions used to define `f`-divergences. -/
structure DivFunction where
  /-- The underlying function. -/
  toFun : ℝ≥0∞ → ℝ≥0∞
  apply_one' : toFun 1 = 0
  convexOn' : ConvexOn ℝ≥0 univ toFun
  continuous' : Continuous toFun

namespace DivFunction

instance : FunLike DivFunction ℝ≥0∞ ℝ≥0∞ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] lemma coe_mk (f : ℝ≥0∞ → ℝ≥0∞) (h₁ h₂ h₃) : ⇑(⟨f, h₁, h₂, h₃⟩ : DivFunction) = f := (rfl)

@[simp] lemma toFun_eq_coe (f : DivFunction) : f.toFun = f := (rfl)

@[ext] lemma ext {f g : DivFunction} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

variable (f g : DivFunction)

@[simp] lemma apply_one : f 1 = 0 := f.apply_one'

lemma convexOn : ConvexOn ℝ≥0 univ f := f.convexOn'

@[fun_prop]
lemma continuous : Continuous f := f.continuous'

@[fun_prop]
lemma measurable : Measurable f := f.continuous.measurable

/-! ### Module structure -/

section Module

instance : Zero DivFunction where
  zero := ⟨0, by simp, convexOn_const _ convex_univ, continuous_const⟩

instance : Inhabited DivFunction := ⟨0⟩

noncomputable instance : Add DivFunction where
  add f g := ⟨f + g, by simp, f.convexOn.add g.convexOn, f.continuous.add g.continuous⟩

noncomputable instance : SMul ℝ≥0 DivFunction where
  smul c f := ⟨c • ⇑f, by simp, f.convexOn.smul zero_le, f.continuous.const_smul c⟩

@[simp, norm_cast] lemma coe_zero : ⇑(0 : DivFunction) = 0 := (rfl)

@[simp, norm_cast] lemma coe_add : ⇑(f + g) = f + g := (rfl)

@[simp, norm_cast] lemma coe_smul (c : ℝ≥0) : ⇑(c • f) = c • ⇑f := (rfl)

noncomputable instance : AddCommMonoid DivFunction where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  nsmul := nsmulRec

noncomputable instance : Module ℝ≥0 DivFunction where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_smul]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp
  add_smul _ _ _ := by ext; simp [add_smul]
  zero_smul _ := by ext; simp

end Module

/-! ### Monotonicity on both sides of `1` -/

/-- A divergence function is nonincreasing on `[0, 1]`. -/
lemma antitoneOn : AntitoneOn f (Iic 1) := fun x _ y hy hxy ↦ by
  simpa using f.convexOn.le_on_segment (mem_univ x) (mem_univ 1)
    (ENNReal.Icc_subset_segment ENNReal.one_ne_top ⟨hxy, hy⟩)

/-- A divergence function is nondecreasing on `[1, ∞]`. -/
lemma monotoneOn : MonotoneOn f (Ici 1) := by
  have key {x y : ℝ≥0∞} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≠ ∞) : f x ≤ f y := by
    simpa using f.convexOn.le_on_segment (mem_univ 1) (mem_univ y)
      (ENNReal.Icc_subset_segment hy ⟨hx, hxy⟩)
  intro x hx y _ hxy
  rcases eq_or_ne y ∞ with rfl | hy
  · rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    refine (isClosed_le continuous_const f.continuous).closure_subset_iff.2
      (fun z (hz : z ∈ Ioo x ∞) ↦ key hx hz.1.le hz.2.ne) ?_
    rw [closure_Ioo hxy.ne]
    exact right_mem_Icc.2 le_top
  · exact key hx hxy hy

/-! ### The effective domain -/

/-- The lower end point of the effective domain `{x | f x ≠ ∞}` of a divergence function. -/
noncomputable def xmin : ℝ≥0∞ := sInf {x | f x ≠ ∞}

/-- The upper end point of the effective domain `{x | f x ≠ ∞}` of a divergence function. -/
noncomputable def xmax : ℝ≥0∞ := sSup {x | f x ≠ ∞}

variable {f g} {x y : ℝ≥0∞}

lemma xmin_le (hx : f x ≠ ∞) : f.xmin ≤ x := sInf_le hx

lemma le_xmax (hx : f x ≠ ∞) : x ≤ f.xmax := le_sSup hx

lemma xmin_lt_iff : f.xmin < y ↔ ∃ x < y, f x ≠ ∞ := by
  simp [xmin, sInf_lt_iff, and_comm]

lemma lt_xmax_iff : y < f.xmax ↔ ∃ x > y, f x ≠ ∞ := by
  simp [xmax, lt_sSup_iff, and_comm]

lemma apply_of_lt_xmin (hx : x < f.xmin) : f x = ∞ := by
  contrapose! hx
  exact xmin_le hx

lemma apply_of_xmax_lt (hx : f.xmax < x) : f x = ∞ := by
  contrapose! hx
  exact le_xmax hx

variable (f) in
/-- The effective domain of a divergence function is an interval. -/
lemma ordConnected_setOf_ne_top : OrdConnected {x | f x ≠ ∞} := by
  refine ordConnected_iff.2 fun a ha b hb _ z hz ↦ ?_
  rcases le_total z 1 with hz1 | hz1
  · exact ne_top_of_le_ne_top ha (f.antitoneOn (hz.1.trans hz1) hz1 hz.1)
  · exact ne_top_of_le_ne_top hb (f.monotoneOn hz1 (hz1.trans hz.2) hz.2)

/-- A divergence function is finite between the end points of its effective domain. -/
lemma ne_top_of_mem_Ioo (hx : x ∈ Ioo f.xmin f.xmax) : f x ≠ ∞ := by
  obtain ⟨a, hax, ha⟩ := xmin_lt_iff.1 hx.1
  obtain ⟨b, hxb, hb⟩ := lt_xmax_iff.1 hx.2
  exact f.ordConnected_setOf_ne_top.out ha hb ⟨hax.le, hxb.le⟩

variable (f) in
lemma xmin_lt_one : f.xmin < 1 := by
  obtain ⟨a, ha, hfa⟩ := (f.continuous.continuousAt.eventually_ne (by simp) :
    ∀ᶠ a in 𝓝 1, f a ≠ ∞).exists_lt
  exact xmin_lt_iff.2 ⟨a, ha, hfa⟩

variable (f) in
lemma one_lt_xmax : 1 < f.xmax := by
  obtain ⟨a, ha, hfa⟩ := (f.continuous.continuousAt.eventually_ne (by simp) :
    ∀ᶠ a in 𝓝 1, f a ≠ ∞).exists_gt
  exact lt_xmax_iff.2 ⟨a, ha, hfa⟩

variable (f) in
lemma xmin_ne_top : f.xmin ≠ ∞ := f.xmin_lt_one.ne_top

/-- If the lower end point of the effective domain is not `0`, then `f` is infinite there. -/
lemma apply_xmin (h : f.xmin ≠ 0) : f f.xmin = ∞ := by
  refine (isClosed_eq f.continuous continuous_const).closure_subset_iff.2
    (fun _ (hx : _ ∈ Iio f.xmin) ↦ apply_of_lt_xmin hx) ?_
  rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h⟩]
  exact self_mem_Iic

/-- If the upper end point of the effective domain is not `∞`, then `f` is infinite there. -/
lemma apply_xmax (h : f.xmax ≠ ∞) : f f.xmax = ∞ := by
  refine (isClosed_eq f.continuous continuous_const).closure_subset_iff.2
    (fun _ (hx : _ ∈ Ioi f.xmax) ↦ apply_of_xmax_lt hx) ?_
  rw [closure_Ioi' ⟨∞, h.lt_top⟩]
  exact self_mem_Ici

@[simp] lemma xmin_zero : (0 : DivFunction).xmin = 0 := by simp [xmin]

@[simp] lemma xmax_zero : (0 : DivFunction).xmax = ∞ := by simp [xmax]

@[simp] lemma xmin_add : (f + g).xmin = max f.xmin g.xmin := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_) (max_le ?_ ?_)
  · -- a point just above both lower end points and below `1` is in both effective domains
    obtain ⟨z, hz, hzy⟩ := exists_between (lt_min hy (max_lt f.xmin_lt_one g.xmin_lt_one))
    obtain ⟨hzy, hz1⟩ := lt_min_iff.1 hzy
    obtain ⟨hfz, hgz⟩ := max_lt_iff.1 hz
    refine (xmin_le ?_).trans hzy.le
    simpa using ⟨ne_top_of_mem_Ioo ⟨hfz, hz1.trans f.one_lt_xmax⟩,
      ne_top_of_mem_Ioo ⟨hgz, hz1.trans g.one_lt_xmax⟩⟩
  all_goals
    refine sInf_le_sInf fun x hx ↦ ?_
    simp_all

@[simp] lemma xmax_add : (f + g).xmax = min f.xmax g.xmax := by
  refine le_antisymm (le_min ?_ ?_) (le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_)
  rotate_left 2
  · -- a point just below both upper end points and above `1` is in both effective domains
    obtain ⟨z, hyz, hz⟩ := exists_between (max_lt hy (lt_min f.one_lt_xmax g.one_lt_xmax))
    obtain ⟨hyz, hz1⟩ := max_lt_iff.1 hyz
    obtain ⟨hfz, hgz⟩ := lt_min_iff.1 hz
    refine hyz.le.trans (le_xmax ?_)
    simpa using ⟨ne_top_of_mem_Ioo ⟨f.xmin_lt_one.trans hz1, hfz⟩,
      ne_top_of_mem_Ioo ⟨g.xmin_lt_one.trans hz1, hgz⟩⟩
  all_goals
    refine sSup_le_sSup fun x hx ↦ ?_
    simp_all

@[simp] lemma xmin_smul {c : ℝ≥0} (hc : c ≠ 0) : (c • f).xmin = f.xmin := by
  simp [xmin, ENNReal.smul_def, ENNReal.mul_eq_top, hc]

@[simp] lemma xmax_smul {c : ℝ≥0} (hc : c ≠ 0) : (c • f).xmax = f.xmax := by
  simp [xmax, ENNReal.smul_def, ENNReal.mul_eq_top, hc]

/-! ### Extension by continuity from `(0, ∞)` -/

/-- An inequality between two divergence functions on `(0, ∞)` holds on `[0, ∞]`. -/
lemma le_of_forall_ne_zero_ne_top (h : ∀ x, x ≠ 0 → x ≠ ∞ → f x ≤ g x) (x : ℝ≥0∞) : f x ≤ g x :=
  le_on_closure (s := Ioo 0 ∞) (fun y hy ↦ h y hy.1.ne' hy.2.ne) f.continuous.continuousOn
    g.continuous.continuousOn (by simp [closure_Ioo ENNReal.zero_ne_top])

/-- Two divergence functions which agree on `(0, ∞)` are equal. -/
lemma eq_of_forall_ne_zero_ne_top (h : ∀ x, x ≠ 0 → x ≠ ∞ → f x = g x) : f = g :=
  ext fun x ↦ le_antisymm (le_of_forall_ne_zero_ne_top (fun y h0 hy ↦ (h y h0 hy).le) x)
    (le_of_forall_ne_zero_ne_top (fun y h0 hy ↦ (h y h0 hy).ge) x)

end DivFunction

end TauCeti
