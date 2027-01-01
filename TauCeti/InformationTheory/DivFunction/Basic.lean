/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import TauCeti.Analysis.Convex.Segment.ENNReal
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Divergence functions

A divergence function is a convex continuous function `f : ℝ≥0∞ → ℝ≥0∞` with `f 1 = 0`. These are
the functions `f` for which the `f`-divergence `∫ f (dμ/dν) dν + f'(∞) μ_s(X)` of two measures is
defined, for instance `|1 - x|` for the total variation and `x log x + 1 - x` for the
Kullback–Leibler divergence. The value `∞` is allowed, at `0`, at `∞` and also at positive reals.
Convexity alone gives continuity at the points of `(0, ∞)` in the interior of `{f ≠ ∞}`. Continuity
is an extra condition at `0`, at `∞` and where `f` becomes infinite. At `∞` it rules out an isolated
finite value, which convexity over `ℝ≥0` allows, so that `{f ≠ ∞}` is an interval of `[0, ∞]`.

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
* `TauCeti.DivFunction.xmin_eq_zero_iff`, `TauCeti.DivFunction.xmax_eq_top_iff`: the end points are
  `0` and `∞` exactly when the function is finite on `(0, 1)`, respectively on `(1, ∞)`.
* `TauCeti.DivFunction.ne_top_iff_mem_Ioo`: at a point of `(0, ∞)`, the function is finite exactly
  when the point is in the open interval `(xmin, xmax)`.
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

instance : IsZeroApply DivFunction where

instance : Inhabited DivFunction := ⟨0⟩

noncomputable instance : Add DivFunction where
  add f g := ⟨f + g, by simp, f.convexOn.add g.convexOn, f.continuous.add g.continuous⟩

instance : IsAddApply DivFunction where

noncomputable instance : SMul ℝ≥0 DivFunction where
  smul c f := ⟨c • ⇑f, by simp, f.convexOn.smul zero_le, f.continuous.const_smul c⟩

instance : IsSMulApply ℝ≥0 DivFunction where

noncomputable instance : SMul ℕ DivFunction where
  smul n f := (n : ℝ≥0) • f

instance : IsSMulApply ℕ DivFunction where
  smul_apply f n x := Nat.cast_smul_eq_nsmul ℝ≥0 n (f x)

noncomputable instance : AddCommMonoid DivFunction := fast_instance% FunLike.addCommMonoid

noncomputable instance : Module ℝ≥0 DivFunction := fast_instance% FunLike.module

end Module

/-! ### Monotonicity on both sides of `1` -/

/-- A divergence function is nonincreasing on `[0, 1]`. -/
lemma antitoneOn : AntitoneOn f (Iic 1) := fun x _ y hy hxy ↦ by
  simpa using f.convexOn.le_on_segment (mem_univ x) (mem_univ 1)
    (ENNReal.Icc_subset_segment ENNReal.one_ne_top ⟨hxy, hy⟩)

/-- A divergence function is nondecreasing on `[1, ∞]`. -/
lemma monotoneOn : MonotoneOn f (Ici 1) := by
  have h : MonotoneOn f (Ico 1 ∞) := fun x hx y hy hxy ↦ by
    simpa using f.convexOn.le_on_segment (mem_univ 1) (mem_univ y)
      (ENNReal.Icc_subset_segment hy.2.ne ⟨hx.1, hxy⟩)
  simpa [insert_right_Ico] using h.insert_of_continuousWithinAt
    (right_nhdsWithin_Ico_neBot ENNReal.one_lt_top) f.continuous.continuousWithinAt

/-! ### The effective domain -/

/-- The lower end point of the effective domain `{x | f x ≠ ∞}` of a divergence function. -/
noncomputable def xmin : ℝ≥0∞ := sInf {x | f x ≠ ∞}

/-- The upper end point of the effective domain `{x | f x ≠ ∞}` of a divergence function. -/
noncomputable def xmax : ℝ≥0∞ := sSup {x | f x ≠ ∞}

lemma xmin_def : f.xmin = sInf {x | f x ≠ ∞} := (rfl)

lemma xmax_def : f.xmax = sSup {x | f x ≠ ∞} := (rfl)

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
lemma ne_top_of_mem_Ioo (hx : x ∈ Ioo f.xmin f.xmax) : f x ≠ ∞ :=
  f.ordConnected_setOf_ne_top.Ioo_sInf_sSup_subset hx

variable (f) in
@[simp] lemma xmin_lt_one : f.xmin < 1 := by
  obtain ⟨a, ha, hfa⟩ := (f.continuous.continuousAt.eventually_ne (by simp) :
    ∀ᶠ a in 𝓝 1, f a ≠ ∞).exists_lt
  exact xmin_lt_iff.2 ⟨a, ha, hfa⟩

variable (f) in
@[simp] lemma one_lt_xmax : 1 < f.xmax := by
  obtain ⟨a, ha, hfa⟩ := (f.continuous.continuousAt.eventually_ne (by simp) :
    ∀ᶠ a in 𝓝 1, f a ≠ ∞).exists_gt
  exact lt_xmax_iff.2 ⟨a, ha, hfa⟩

variable (f) in
@[simp] lemma xmin_ne_top : f.xmin ≠ ∞ := f.xmin_lt_one.ne_top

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

/-- At a point of `(0, ∞)`, a divergence function is finite exactly when the point is strictly
between the end points of the effective domain. -/
lemma ne_top_iff_mem_Ioo (h0 : x ≠ 0) (hx : x ≠ ∞) : f x ≠ ∞ ↔ x ∈ Ioo f.xmin f.xmax := by
  refine ⟨fun h ↦ ⟨(xmin_le h).lt_of_ne ?_, (le_xmax h).lt_of_ne ?_⟩, ne_top_of_mem_Ioo⟩
  · rintro rfl
    exact h (apply_xmin h0)
  · rintro rfl
    exact h (apply_xmax hx)

/-- The lower end point of the effective domain is `0` if and only if the divergence function is
finite on `(0, 1)`. -/
lemma xmin_eq_zero_iff : f.xmin = 0 ↔ ∀ x ∈ Ioo 0 1, f x ≠ ∞ := by
  refine ⟨fun h x hx ↦ ne_top_of_mem_Ioo ⟨h ▸ hx.1, hx.2.trans f.one_lt_xmax⟩, fun h ↦ ?_⟩
  by_contra h0
  exact h _ ⟨pos_iff_ne_zero.2 h0, f.xmin_lt_one⟩ (apply_xmin h0)

/-- The upper end point of the effective domain is `∞` if and only if the divergence function is
finite on `(1, ∞)`. -/
lemma xmax_eq_top_iff : f.xmax = ∞ ↔ ∀ x ∈ Ioo 1 ∞, f x ≠ ∞ := by
  refine ⟨fun h x hx ↦ ne_top_of_mem_Ioo ⟨f.xmin_lt_one.trans hx.1, h ▸ hx.2⟩, fun h ↦ ?_⟩
  by_contra h0
  exact h _ ⟨f.one_lt_xmax, lt_top_iff_ne_top.2 h0⟩ (apply_xmax h0)

@[simp] lemma xmin_zero : (0 : DivFunction).xmin = 0 := by simp [xmin]

@[simp] lemma xmax_zero : (0 : DivFunction).xmax = ∞ := by simp [xmax]

private lemma setOf_add_ne_top : {x | (f + g) x ≠ ∞} = {x | f x ≠ ∞} ∩ {x | g x ≠ ∞} := by
  ext x
  simp

/-- The points strictly between the end points of both effective domains are in the effective domain
of the sum. -/
private lemma Ioo_max_min_subset :
    Ioo (max f.xmin g.xmin) (min f.xmax g.xmax) ⊆ {x | (f + g) x ≠ ∞} := by
  rw [setOf_add_ne_top, ← Ioo_inter_Ioo]
  exact inter_subset_inter (fun _ ↦ ne_top_of_mem_Ioo) fun _ ↦ ne_top_of_mem_Ioo

private lemma max_xmin_lt_min_xmax : max f.xmin g.xmin < min f.xmax g.xmax :=
  (max_lt f.xmin_lt_one g.xmin_lt_one).trans (lt_min f.one_lt_xmax g.one_lt_xmax)

@[simp] lemma xmin_add : (f + g).xmin = max f.xmin g.xmin := by
  refine le_antisymm ((sInf_le_sInf Ioo_max_min_subset).trans_eq
    (csInf_Ioo max_xmin_lt_min_xmax)) ?_
  rw [xmin_def (f + g), setOf_add_ne_top]
  exact le_sInf_inter

@[simp] lemma xmax_add : (f + g).xmax = min f.xmax g.xmax := by
  refine le_antisymm ?_ ((csSup_Ioo max_xmin_lt_min_xmax).symm.trans_le
    (sSup_le_sSup Ioo_max_min_subset))
  rw [xmax_def (f + g), setOf_add_ne_top]
  exact sSup_inter_le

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
