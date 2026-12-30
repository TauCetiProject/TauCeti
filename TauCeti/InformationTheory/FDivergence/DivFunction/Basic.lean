/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.Convex.Segment.ENNReal
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Topology.Instances.ENNReal

/-!
# Divergence functions

A *divergence function* is a convex continuous function `f : ℝ≥0∞ → ℝ≥0∞` with `f 1 = 0`. These are
the functions `f` for which one forms the `f`-divergence
`∫⁻ f (dμ/dν) dν + f'(∞) * μ_s univ` of two measures. The value `∞` is allowed, at finite points
too: for instance the function equal to `(x - 1) / (2 - x)` on `[1, 2)`, to `0` on `[0, 1]` and to
`∞` on `[2, ∞]` is a divergence function.

Convexity gives continuity in the interior of the effective domain `{x | f x ≠ ∞}` only. Continuity
on `[0, ∞]` rules out the indicator of `{0}`, and the function equal to `0` on `[0, 2]` and to `∞`
on `(2, ∞]`. It is what makes a divergence function determined by its values on `(0, ∞)`.

## Main definitions

* `TauCeti.DivFunction`: the type of divergence functions, with its `ℝ≥0`-module structure.
* `TauCeti.DivFunction.xmin`, `TauCeti.DivFunction.xmax`: the end points of the effective domain
  `{x | f x ≠ ∞}`.

## Main results

* `TauCeti.DivFunction.antitoneOn`, `TauCeti.DivFunction.monotoneOn`: a divergence function is
  antitone on `[0, 1]` and monotone on `[1, ∞]`.
* `TauCeti.DivFunction.ordConnected_setOf_ne_top`, `TauCeti.DivFunction.xmin_lt_one`,
  `TauCeti.DivFunction.one_lt_xmax`: the effective domain is an interval, with `1` in its interior.
* `TauCeti.DivFunction.mem_Ioo_xmin_xmax_iff`: a point of `(0, ∞)` is in the interior of the
  effective domain if and only if the function is finite there.
* `TauCeti.DivFunction.Ioo_xmin_xmax_add`: the interior of the effective domain of a sum is the
  intersection of the two interiors.
* `TauCeti.DivFunction.le_of_forall_ne_zero_ne_top`,
  `TauCeti.DivFunction.eq_of_forall_ne_zero_ne_top`: inequalities and equalities on `(0, ∞)` extend
  to `[0, ∞]`.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0: file
`Statlib/Divergence/FDiv/DivFunction/Basic.lean`, Copyright (c) 2024 Rémy Degenne, by Rémy Degenne
and Lorenzo Luccioli, declarations `DivFunction`, `monotoneOn`, `antitoneOn`, `xmin`, `xmax` and
their lemmas, the module structure, `le_of_forall_ne_zero_ne_top` and `eq_of_forall_ne_zero_ne_top`.

## References

* F. Liese, I. Vajda, *On divergences and informations in statistics and information theory*, IEEE
  Trans. Inform. Theory 52 (2006), 4394–4412.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- A divergence function: a convex continuous function on `[0, ∞]` which vanishes at `1`. -/
structure DivFunction where
  /-- The underlying function. -/
  toFun : ℝ≥0∞ → ℝ≥0∞
  /-- A divergence function vanishes at `1`. -/
  one : toFun 1 = 0
  /-- A divergence function is convex, for weights in `ℝ≥0`. -/
  convexOn' : ConvexOn ℝ≥0 univ toFun
  /-- A divergence function is continuous on `[0, ∞]`. -/
  continuous' : Continuous toFun

namespace DivFunction

instance : FunLike DivFunction ℝ≥0∞ ℝ≥0∞ where
  coe := toFun
  coe_injective f g h := by cases f; congr

@[ext]
theorem ext {f g : DivFunction} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp]
theorem coe_mk (φ : ℝ≥0∞ → ℝ≥0∞) (h1 : φ 1 = 0) (hφ : ConvexOn ℝ≥0 univ φ) (hc : Continuous φ) :
    ⇑(⟨φ, h1, hφ, hc⟩ : DivFunction) = φ := (rfl)

@[simp]
theorem toFun_eq_coe (f : DivFunction) : f.toFun = ⇑f := (rfl)

section Basic

variable (f : DivFunction)

@[simp]
theorem apply_one : f 1 = 0 := f.one

theorem convexOn : ConvexOn ℝ≥0 univ f := f.convexOn'

@[fun_prop]
theorem continuous : Continuous f := f.continuous'

@[fun_prop]
theorem measurable : Measurable f := f.continuous.measurable

/-- A divergence function is monotone on `[1, ∞]`. -/
theorem monotoneOn : MonotoneOn f (Ici 1) := by
  have key {x y : ℝ≥0∞} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≠ ∞) : f x ≤ f y := by
    have hmem : x ∈ segment ℝ≥0 1 y := by
      rw [ENNReal.segment_eq_Icc (hx.trans hxy) hy]
      exact ⟨hx, hxy⟩
    simpa using f.convexOn.le_on_segment (mem_univ _) (mem_univ _) hmem
  intro x hx y _ hxy
  rcases eq_or_ne y ∞ with rfl | hy
  · rcases hxy.eq_or_lt with rfl | hx_lt
    · exact le_rfl
    · refine le_on_closure (f := fun _ ↦ f x) (s := Ioo x ∞) (fun z hz ↦ key hx hz.1.le hz.2.ne)
        continuousOn_const f.continuous.continuousOn ?_
      rw [closure_Ioo hx_lt.ne]
      exact right_mem_Icc.2 le_top
  · exact key hx hxy hy

/-- A divergence function is antitone on `[0, 1]`. -/
theorem antitoneOn : AntitoneOn f (Iic 1) := by
  intro x _ y hy hxy
  have hmem : y ∈ segment ℝ≥0 x 1 := by
    rw [ENNReal.segment_eq_Icc (hxy.trans hy) ENNReal.one_ne_top]
    exact ⟨hxy, hy⟩
  simpa using f.convexOn.le_on_segment (mem_univ _) (mem_univ _) hmem

end Basic

section EffectiveDomain

/-- The lower end point of the effective domain `{x | f x ≠ ∞}` of a divergence function. -/
noncomputable def xmin (f : DivFunction) : ℝ≥0∞ := sInf {x | f x ≠ ∞}

/-- The upper end point of the effective domain `{x | f x ≠ ∞}` of a divergence function. -/
noncomputable def xmax (f : DivFunction) : ℝ≥0∞ := sSup {x | f x ≠ ∞}

variable (f : DivFunction)

theorem xmin_def : f.xmin = sInf {x | f x ≠ ∞} := (rfl)

theorem xmax_def : f.xmax = sSup {x | f x ≠ ∞} := (rfl)

theorem eventually_apply_ne_top_nhds_one : ∀ᶠ x in 𝓝 1, f x ≠ ∞ :=
  f.continuous.continuousAt.eventually_ne (by simp)

@[simp]
theorem xmin_lt_one : f.xmin < 1 := by
  obtain ⟨a, ha, hfa⟩ := f.eventually_apply_ne_top_nhds_one.exists_lt
  exact sInf_lt_iff.2 ⟨a, hfa, ha⟩

@[simp]
theorem one_lt_xmax : 1 < f.xmax := by
  obtain ⟨a, ha, hfa⟩ := f.eventually_apply_ne_top_nhds_one.exists_gt
  exact lt_sSup_iff.2 ⟨a, hfa, ha⟩

theorem one_mem_Ioo : 1 ∈ Ioo f.xmin f.xmax := ⟨f.xmin_lt_one, f.one_lt_xmax⟩

/-- The effective domain of a divergence function is an interval. -/
theorem ordConnected_setOf_ne_top : OrdConnected {x | f x ≠ ∞} := by
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rcases le_total z 1 with h | h
  · exact ne_top_of_le_ne_top hx (f.antitoneOn (hz.1.trans h) h hz.1)
  · exact ne_top_of_le_ne_top hy (f.monotoneOn h (h.trans hz.2) hz.2)

variable {f} {x : ℝ≥0∞}

theorem apply_eq_top_of_lt_xmin (hx : x < f.xmin) : f x = ∞ :=
  not_not.1 fun h ↦ hx.not_ge (sInf_le h)

theorem apply_eq_top_of_xmax_lt (hx : f.xmax < x) : f x = ∞ :=
  not_not.1 fun h ↦ hx.not_ge (le_sSup h)

theorem apply_ne_top_of_mem_Ioo (hx : x ∈ Ioo f.xmin f.xmax) : f x ≠ ∞ :=
  f.ordConnected_setOf_ne_top.Ioo_sInf_sSup_subset hx

/-- A divergence function is infinite at the lower end of its effective domain, unless it is `0`. -/
theorem apply_xmin_eq_top (h : f.xmin ≠ 0) : f f.xmin = ∞ := by
  refine (isClosed_singleton.preimage f.continuous).closure_subset_iff.2
    (fun _ hx ↦ apply_eq_top_of_lt_xmin (mem_Iio.1 hx)) ?_
  rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h⟩]
  exact self_mem_Iic

/-- A divergence function is infinite at the upper end of its effective domain, unless it is `∞`. -/
theorem apply_xmax_eq_top (h : f.xmax ≠ ∞) : f f.xmax = ∞ := by
  refine (isClosed_singleton.preimage f.continuous).closure_subset_iff.2
    (fun _ hx ↦ apply_eq_top_of_xmax_lt (mem_Ioi.1 hx)) ?_
  rw [closure_Ioi' ⟨∞, h.lt_top⟩]
  exact self_mem_Ici

/-- A point of `(0, ∞)` is in the interior of the effective domain if and only if the divergence
function is finite there. -/
theorem mem_Ioo_xmin_xmax_iff (hx0 : x ≠ 0) (hx : x ≠ ∞) :
    x ∈ Ioo f.xmin f.xmax ↔ f x ≠ ∞ := by
  refine ⟨apply_ne_top_of_mem_Ioo, fun h ↦ ⟨(sInf_le h).lt_of_ne ?_, (le_sSup h).lt_of_ne ?_⟩⟩
  · rintro rfl
    exact h (apply_xmin_eq_top hx0)
  · rintro rfl
    exact h (apply_xmax_eq_top hx)

/-- The lower end of the effective domain is `0` if and only if the divergence function is finite
on `(0, 1)`. -/
theorem xmin_eq_zero_iff : f.xmin = 0 ↔ ∀ x ∈ Ioo 0 1, f x ≠ ∞ := by
  refine ⟨fun h x hx ↦ apply_ne_top_of_mem_Ioo ⟨h ▸ hx.1, hx.2.trans f.one_lt_xmax⟩, fun h ↦ ?_⟩
  by_contra h0
  exact h _ ⟨pos_iff_ne_zero.2 h0, f.xmin_lt_one⟩ (apply_xmin_eq_top h0)

/-- The upper end of the effective domain is `∞` if and only if the divergence function is finite
on `(1, ∞)`. -/
theorem xmax_eq_top_iff : f.xmax = ∞ ↔ ∀ x ∈ Ioo 1 ∞, f x ≠ ∞ := by
  refine ⟨fun h x hx ↦ apply_ne_top_of_mem_Ioo ⟨f.xmin_lt_one.trans hx.1, h ▸ hx.2⟩, fun h ↦ ?_⟩
  by_contra h0
  exact h _ ⟨f.one_lt_xmax, lt_top_iff_ne_top.2 h0⟩ (apply_xmax_eq_top h0)

end EffectiveDomain

section Module

instance : Zero DivFunction where
  zero := ⟨0, rfl, convexOn_const 0 convex_univ, continuous_const⟩

instance : IsZeroApply DivFunction where

instance : Add DivFunction where
  add f g := ⟨fun x ↦ f x + g x, by simp, f.convexOn.add g.convexOn,
    f.continuous.add g.continuous⟩

instance : IsAddApply DivFunction where

noncomputable instance : SMul ℝ≥0 DivFunction where
  smul c f := ⟨fun x ↦ c • f x, by simp, f.convexOn.smul zero_le, f.continuous.const_smul c⟩

instance : IsSMulApply ℝ≥0 DivFunction where

noncomputable instance : SMul ℕ DivFunction where
  smul n f := (n : ℝ≥0) • f

instance : IsSMulApply ℕ DivFunction where
  smul_apply f n x := Nat.cast_smul_eq_nsmul ℝ≥0 n (f x)

noncomputable instance : AddCommMonoid DivFunction := fast_instance% FunLike.addCommMonoid

noncomputable instance : Module ℝ≥0 DivFunction := fast_instance% FunLike.module

@[simp]
theorem xmin_zero : (0 : DivFunction).xmin = 0 := xmin_eq_zero_iff.2 (by simp)

@[simp]
theorem xmax_zero : (0 : DivFunction).xmax = ∞ := xmax_eq_top_iff.2 (by simp)

variable (f g : DivFunction)

/-- The interior of the effective domain of a sum is the intersection of the interiors of the
effective domains. -/
theorem Ioo_xmin_xmax_add :
    Ioo (f + g).xmin (f + g).xmax = Ioo f.xmin f.xmax ∩ Ioo g.xmin g.xmax := by
  ext x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  rcases eq_or_ne x ∞ with rfl | hx
  · simp
  · simp only [mem_inter_iff, mem_Ioo_xmin_xmax_iff hx0 hx, add_apply, ENNReal.add_ne_top]

/-- The lower end of the effective domain of a sum is the larger of the two lower ends. -/
@[simp]
theorem xmin_add : (f + g).xmin = max f.xmin g.xmin := by
  have h := congrArg sInf ((Ioo_xmin_xmax_add f g).trans Ioo_inter_Ioo)
  rwa [csInf_Ioo ((f + g).xmin_lt_one.trans (f + g).one_lt_xmax),
    csInf_Ioo ((max_lt f.xmin_lt_one g.xmin_lt_one).trans (lt_min f.one_lt_xmax g.one_lt_xmax))]
    at h

/-- The upper end of the effective domain of a sum is the smaller of the two upper ends. -/
@[simp]
theorem xmax_add : (f + g).xmax = min f.xmax g.xmax := by
  have h := congrArg sSup ((Ioo_xmin_xmax_add f g).trans Ioo_inter_Ioo)
  rwa [csSup_Ioo ((f + g).xmin_lt_one.trans (f + g).one_lt_xmax),
    csSup_Ioo ((max_lt f.xmin_lt_one g.xmin_lt_one).trans (lt_min f.one_lt_xmax g.one_lt_xmax))]
    at h

variable {f}

@[simp]
theorem xmin_smul {c : ℝ≥0} (hc : c ≠ 0) : (c • f).xmin = f.xmin := by
  simp [xmin_def, hc, ENNReal.smul_def, ENNReal.mul_eq_top]

@[simp]
theorem xmax_smul {c : ℝ≥0} (hc : c ≠ 0) : (c • f).xmax = f.xmax := by
  simp [xmax_def, hc, ENNReal.smul_def, ENNReal.mul_eq_top]

end Module

section ExtensionByContinuity

variable {f g : DivFunction}

/-- An inequality between two divergence functions on `(0, ∞)` holds on `[0, ∞]`. -/
theorem le_of_forall_ne_zero_ne_top (h : ∀ x, x ≠ 0 → x ≠ ∞ → f x ≤ g x) (x : ℝ≥0∞) :
    f x ≤ g x :=
  le_on_closure (s := Ioo 0 ∞) (fun y hy ↦ h y hy.1.ne' hy.2.ne) f.continuous.continuousOn
    g.continuous.continuousOn (ENNReal.dense_Ioo_zero_top x)

/-- Two divergence functions which agree on `(0, ∞)` are equal. -/
theorem eq_of_forall_ne_zero_ne_top (h : ∀ x, x ≠ 0 → x ≠ ∞ → f x = g x) : f = g :=
  ext fun x ↦ le_antisymm (le_of_forall_ne_zero_ne_top (fun y hy0 hy ↦ (h y hy0 hy).le) x)
    (le_of_forall_ne_zero_ne_top (fun y hy0 hy ↦ (h y hy0 hy).ge) x)

end ExtensionByContinuity

end DivFunction

end TauCeti
