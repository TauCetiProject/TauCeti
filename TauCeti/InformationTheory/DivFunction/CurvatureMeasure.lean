/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.DivFunction.RealFun
public import TauCeti.MeasureTheory.Measure.Stieltjes.EReal.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Convex.CurvatureMeasure
import TauCeti.Analysis.Convex.Deriv
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Measure.Glue
import TauCeti.MeasureTheory.Measure.Stieltjes.EReal.Linear

/-!
# The curvature measure of a divergence function

The *curvature measure* of a divergence function `f` is its second derivative, as a measure on
`[0, ∞]`. It is the Stieltjes measure of the right derivative of `f`, extended by `⊥` to the left of
the effective domain `{f ≠ ∞}` and by `⊤` to its right. Since the right derivative can be infinite,
this is an extended-real Stieltjes function. At the end points of the effective domain, the
curvature measure can have infinite mass: the zero function has an atom of infinite mass at `0`.

The main result is Taylor's formula at `1`, which recovers `f` from its right derivative at `1` and
its curvature measure `γ`. For `1 ≤ b` and for `b ≤ 1` respectively,

`f b = f'(1) (b - 1) + ∫_{(1, b]} (b - x) γ(dx)`,
`f b + f'(1) (1 - b) = ∫_{(b, 1]} (x - b) γ(dx)`.

Both formulas hold in `[0, ∞]`, also where `f` is infinite. The formula on the right of `1` also
covers `b = ∞`.

The Stieltjes measure on `ℝ`, before it is transported to `[0, ∞]`, is
`f.rightDerivStieltjes.measure`.

## Main definitions

* `TauCeti.DivFunction.rightDerivStieltjes`: the right derivative of `f`, as an extended-real
  Stieltjes function.
* `TauCeti.DivFunction.curvatureMeasure`: the curvature measure of `f`, on `ℝ≥0∞`.

## Main statements

* `TauCeti.DivFunction.curvatureMeasure_Ioc`: for finite `a` and `b`, the mass of `(a, b]` is the
  increment of the right derivative.
* `TauCeti.DivFunction.restrict_curvatureMeasure_add`, `TauCeti.DivFunction.curvatureMeasure_smul`:
  the curvature measure is additive on the open interval `(xmin, xmax)` of the sum, and homogeneous
  for nonzero factors.
* `TauCeti.DivFunction.restrict_curvatureMeasure_eq_map_withDensity`: if `f` is twice differentiable
  on the open interval `(xmin, xmax)`, the curvature measure is `f''(x) dx` on that interval.
* `TauCeti.DivFunction.taylor_one_right`, `TauCeti.DivFunction.taylor_one_left`: Taylor's formula at
  `1`.

## References

* F. Liese, I. Vajda, *On divergences and informations in statistics and information theory*, IEEE
  Trans. Inform. Theory 52 (2006), 4394–4412.

## Provenance

Adapted from Statlib (https://github.com/stat-lib/statlib), commit
`8c95743db43600d829d675bf3f8675be65e1ef10`, Apache 2.0, by Rémy Degenne and Lorenzo Luccioli:
file `Statlib/Divergence/FDiv/DivFunction/RightDerivStieltjes.lean` (Copyright (c) 2024 Rémy
Degenne), declarations `rightDerivAux`, `rightDerivStieltjes` and the lemmas on its values and on
the module operations, and file `Statlib/Divergence/FDiv/DivFunction/CurvatureMeasure.lean`
(Copyright (c) 2024 Lorenzo Luccioli), declarations `curvatureMeasure`, `curvatureMeasure_add`,
`curvatureMeasure_smul`, `taylor_one_right` and `taylor_one_left`. Both files are adapted from
testing-lower-bounds (https://github.com/RemyDegenne/testing-lower-bounds). Here additivity is
stated on the open interval `(xmin, xmax)` of the sum, without assumptions on its end points,
Taylor's formula at the finite values of `f` is deduced from the formula for convex functions, and
the formula on the right of `1` also covers `b = ∞`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace DivFunction

variable (f g : DivFunction) {x y : ℝ} {a b : ℝ≥0∞}

/-! ### The right derivative as a Stieltjes function -/

/-- `⊥` up to `xmin`, `⊤` from `xmax` on, and the right derivative in between. Its right limit is
`rightDerivStieltjes`: the two can differ at `xmin`. -/
private noncomputable def rightDerivAux (x : ℝ) : EReal :=
  if x ≤ f.xmin.toReal then ⊥
  else if f.xmax ≤ ENNReal.ofReal x then ⊤
  else (f.rightDeriv x : EReal)

private lemma monotone_rightDerivAux : Monotone f.rightDerivAux := fun x y hxy ↦ by
  unfold rightDerivAux
  by_cases hx : x ≤ f.xmin.toReal
  · simp [hx]
  have hy : ¬y ≤ f.xmin.toReal := fun h ↦ hx (hxy.trans h)
  by_cases hy' : f.xmax ≤ ENNReal.ofReal y
  · simp [hy, hy']
  have hx' : ¬f.xmax ≤ ENNReal.ofReal x := fun h ↦ hy' (h.trans (ENNReal.ofReal_le_ofReal hxy))
  simp only [hx, hy, hx', hy', ite_false, EReal.coe_le_coe_iff]
  exact f.monotoneOn_rightDeriv
    (f.ennrealOfReal_mem_Ioo_iff.2 ⟨not_le.1 hx, not_le.1 hx'⟩)
    (f.ennrealOfReal_mem_Ioo_iff.2 ⟨not_le.1 hy, not_le.1 hy'⟩) hxy

/-- The right derivative of a divergence function, as a monotone right-continuous function
`ℝ → EReal`. It is `⊥` below `xmin`, `⊤` from `xmax` on, and `f.rightDeriv` in between. Its value
at `xmin` is determined by right-continuity. -/
noncomputable def rightDerivStieltjes : ERealStieltjes :=
  f.monotone_rightDerivAux.erealStieltjes

/-- The Stieltjes function is the right limit of the function which is `⊥` up to `xmin`, `⊤` from
`xmax` on, and `f.rightDeriv` in between. -/
lemma rightDerivStieltjes_apply (x : ℝ) :
    f.rightDerivStieltjes x = Function.rightLim (fun y ↦ if y ≤ f.xmin.toReal then (⊥ : EReal)
      else if f.xmax ≤ ENNReal.ofReal y then ⊤ else (f.rightDeriv y : EReal)) x := by
  rw [rightDerivStieltjes, Monotone.erealStieltjes_apply]
  rfl

private lemma rightDerivStieltjes_eq_of_eventuallyEq {l : EReal}
    (h : ∀ᶠ y in 𝓝[>] x, f.rightDerivAux y = l) : f.rightDerivStieltjes x = l := by
  rw [rightDerivStieltjes, Monotone.erealStieltjes_apply]
  exact rightLim_eq_of_tendsto (tendsto_const_nhds.congr' (h.mono fun _ ↦ Eq.symm))

variable {f} in
/-- The right derivative is `⊥` below the effective domain. -/
lemma rightDerivStieltjes_of_lt_xmin (hx : x < f.xmin.toReal) : f.rightDerivStieltjes x = ⊥ := by
  refine f.rightDerivStieltjes_eq_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact ite_eq_left hy.2.le

private lemma rightDerivStieltjes_of_xmax_le (hx : f.xmax ≤ ENNReal.ofReal x) :
    f.rightDerivStieltjes x = ⊤ := by
  refine f.rightDerivStieltjes_eq_of_eventuallyEq ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  have hx' : f.xmin.toReal < x :=
    (ENNReal.lt_ofReal_iff_toReal_lt f.xmin_ne_top).1
      ((f.xmin_lt_one.trans f.one_lt_xmax).trans_le hx)
  rw [rightDerivAux, ite_eq_right (hx'.trans hy).not_ge,
    ite_eq_left (hx.trans (ENNReal.ofReal_le_ofReal hy.le))]

variable {f} in
/-- The right derivative at a point of `[xmin, xmax)` is the limit of `f.rightDeriv` from the right.
At `xmin` this limit can be `⊥`. -/
lemma tendsto_rightDeriv_nhdsGT (hx : f.xmin.toReal ≤ x) (hx' : ENNReal.ofReal x < f.xmax) :
    Tendsto (fun y ↦ (f.rightDeriv y : EReal)) (𝓝[>] x) (𝓝 (f.rightDerivStieltjes x)) := by
  rw [rightDerivStieltjes, Monotone.erealStieltjes_apply]
  refine (f.monotone_rightDerivAux.tendsto_rightLim x).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((ENNReal.continuous_ofReal.tendsto x).eventually_lt_const hx')] with y (hy : x < y) hy'
  rw [rightDerivAux, ite_eq_right (hx.trans_lt hy).not_ge, ite_eq_right hy'.not_ge]

variable {f} in
/-- On the open interval `(xmin, xmax)`, the Stieltjes function is the right derivative. -/
lemma rightDerivStieltjes_of_mem_Ioo (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax) :
    f.rightDerivStieltjes x = f.rightDeriv x := by
  obtain ⟨hx₁, hx₂⟩ := f.ennrealOfReal_mem_Ioo_iff.1 hx
  have hS := f.isOpen_preimage_ennrealOfReal_Ioo
  have hcont : ContinuousWithinAt f.rightDeriv (Ioi x) x := by
    have h := f.convexOn_realFun_Ioo.continuousWithinAt_rightDeriv (x := x)
      (by rwa [hS.interior_eq])
    exact (h.mono Ioi_subset_Ici_self).congr (fun y _ ↦ f.rightDeriv_def y) (f.rightDeriv_def x)
  exact tendsto_nhds_unique (tendsto_rightDeriv_nhdsGT hx₁.le hx₂)
    (continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt hcont)

@[simp]
lemma rightDerivStieltjes_one : f.rightDerivStieltjes 1 = f.rightDeriv 1 :=
  rightDerivStieltjes_of_mem_Ioo (by simp)

/-- The right derivative is `⊤` exactly from the upper end point of the effective domain on. -/
@[simp]
lemma rightDerivStieltjes_eq_top_iff :
    f.rightDerivStieltjes x = ⊤ ↔ f.xmax ≤ ENNReal.ofReal x := by
  refine ⟨fun h ↦ not_lt.1 fun hx ↦ ?_, f.rightDerivStieltjes_of_xmax_le⟩
  -- a point of `(x, ∞)` in the effective domain where the derivative is finite
  obtain ⟨y, ⟨hxy, h1⟩, hy⟩ : ∃ y, (x < y ∧ f.xmin.toReal < y) ∧ ENNReal.ofReal y < f.xmax := by
    have h : ∀ᶠ y in 𝓝[>] (max x f.xmin.toReal), ENNReal.ofReal y < f.xmax := by
      refine nhdsWithin_le_nhds
        ((ENNReal.continuous_ofReal.tendsto _).eventually_lt_const ?_)
      rw [ENNReal.ofReal_max, ENNReal.ofReal_toReal f.xmin_ne_top]
      exact max_lt hx (f.xmin_lt_one.trans f.one_lt_xmax)
    obtain ⟨y, hy, hy'⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨y, max_lt_iff.1 hy', hy⟩
  have := f.rightDerivStieltjes.mono hxy.le
  rw [h, rightDerivStieltjes_of_mem_Ioo (f.ennrealOfReal_mem_Ioo_iff.2 ⟨h1, hy⟩)] at this
  exact EReal.coe_ne_top _ (top_le_iff.1 this)

/-- The right derivative is not `⊥` above the lower end point of the effective domain. -/
lemma rightDerivStieltjes_ne_bot (hx : f.xmin.toReal < x) : f.rightDerivStieltjes x ≠ ⊥ := by
  by_cases h : f.xmax ≤ ENNReal.ofReal x
  · simp [(f.rightDerivStieltjes_eq_top_iff).2 h]
  · rw [rightDerivStieltjes_of_mem_Ioo (f.ennrealOfReal_mem_Ioo_iff.2 ⟨hx, not_le.1 h⟩)]
    exact EReal.coe_ne_bot _

/-- The right derivative of the zero function jumps from `⊥` to `0` at `0`. -/
@[simp]
lemma rightDerivStieltjes_zero_apply (x : ℝ) :
    (0 : DivFunction).rightDerivStieltjes x = if x < 0 then ⊥ else 0 := by
  split_ifs with hx
  · exact rightDerivStieltjes_of_lt_xmin (by simpa using hx)
  have hpos : EqOn (0 : DivFunction).rightDerivStieltjes 0 (Ioi 0) := fun y (hy : 0 < y) ↦ by
    simp only [rightDerivStieltjes_of_mem_Ioo (f := 0) (x := y) (by simpa using hy),
      rightDeriv_zero, Pi.zero_apply, EReal.coe_zero]
  rcases (not_lt.1 hx).eq_or_lt with rfl | hx'
  · -- at `0`, by right-continuity
    exact tendsto_nhds_unique_of_eventuallyEq
      (((0 : DivFunction).rightDerivStieltjes.right_continuous 0).mono Ioi_subset_Ici_self)
      tendsto_const_nhds hpos.eventuallyEq_nhdsWithin
  · exact hpos hx'

/-- The right derivative of a sum is the sum of the right derivatives. -/
@[simp]
lemma rightDerivStieltjes_add :
    (f + g).rightDerivStieltjes = f.rightDerivStieltjes + g.rightDerivStieltjes := by
  -- the two sides can be compared directly away from the lower end points
  refine ERealStieltjes.ext_of_eventuallyEq_cofinite ?_
  filter_upwards [eventually_cofinite_ne f.xmin.toReal, eventually_cofinite_ne g.xmin.toReal]
    with y hf hg
  by_cases htop : (f + g).xmax ≤ ENNReal.ofReal y
  · rw [(rightDerivStieltjes_eq_top_iff _).2 htop, eq_comm, ERealStieltjes.add_apply_eq_top_iff]
    simpa [min_le_iff] using htop
  have hlt := not_le.1 htop
  rw [xmax_add, lt_min_iff] at hlt
  by_cases hbot : y < (f + g).xmin.toReal
  · rw [rightDerivStieltjes_of_lt_xmin hbot, eq_comm, ERealStieltjes.add_apply_eq_bot_iff]
    rw [xmin_add, ENNReal.toReal_max f.xmin_ne_top g.xmin_ne_top, lt_max_iff] at hbot
    rcases hbot with hbot | hbot
    · exact .inl ⟨rightDerivStieltjes_of_lt_xmin hbot, by simpa using hlt.2⟩
    · exact .inr ⟨by simpa using hlt.1, rightDerivStieltjes_of_lt_xmin hbot⟩
  rw [not_lt, xmin_add, ENNReal.toReal_max f.xmin_ne_top g.xmin_ne_top, max_le_iff] at hbot
  have hfy : ENNReal.ofReal y ∈ Ioo f.xmin f.xmax :=
    f.ennrealOfReal_mem_Ioo_iff.2 ⟨hbot.1.lt_of_ne' hf, hlt.1⟩
  have hgy : ENNReal.ofReal y ∈ Ioo g.xmin g.xmax :=
    g.ennrealOfReal_mem_Ioo_iff.2 ⟨hbot.2.lt_of_ne' hg, hlt.2⟩
  have hfgy : ENNReal.ofReal y ∈ Ioo (f + g).xmin (f + g).xmax := by
    rw [xmin_add, xmax_add]
    exact ⟨max_lt hfy.1 hgy.1, lt_min hfy.2 hgy.2⟩
  have hf' := rightDerivStieltjes_of_mem_Ioo hfy
  have hg' := rightDerivStieltjes_of_mem_Ioo hgy
  rw [rightDerivStieltjes_of_mem_Ioo hfgy, rightDeriv_add hfy hgy,
    ERealStieltjes.add_apply_eq_add (.inl (hf' ▸ EReal.coe_ne_top _))
      (.inl (hf' ▸ EReal.coe_ne_bot _)), hf', hg', EReal.coe_add]

variable {f} in
/-- The right derivative is homogeneous for nonzero factors. For the factor `0`, the left side is
the right derivative of `0`, which is `⊥` at the negative reals, while the right side is `0`. -/
@[simp]
lemma rightDerivStieltjes_smul {c : ℝ≥0} (hc : c ≠ 0) :
    (c • f).rightDerivStieltjes = c • f.rightDerivStieltjes := by
  refine ERealStieltjes.ext_of_eventuallyEq_cofinite ?_
  filter_upwards [eventually_cofinite_ne f.xmin.toReal] with y hy
  have hc' : (0 : EReal) < ((c : ℝ≥0∞) : EReal) := by
    simpa [EReal.coe_ennreal_pos] using pos_iff_ne_zero.2 hc
  rw [ERealStieltjes.smul_apply]
  by_cases htop : f.xmax ≤ ENNReal.ofReal y
  · rw [(f.rightDerivStieltjes_eq_top_iff).2 htop,
      ((c • f).rightDerivStieltjes_eq_top_iff).2 (by rwa [xmax_smul hc]),
      EReal.mul_top_of_pos hc']
  rcases hy.lt_or_gt with hbot | hbot
  · rw [rightDerivStieltjes_of_lt_xmin hbot,
      rightDerivStieltjes_of_lt_xmin (by rwa [xmin_smul hc]), EReal.mul_bot_of_pos hc']
  have hfy : ENNReal.ofReal y ∈ Ioo f.xmin f.xmax :=
    f.ennrealOfReal_mem_Ioo_iff.2 ⟨hbot, not_le.1 htop⟩
  have hcy : ENNReal.ofReal y ∈ Ioo (c • f).xmin (c • f).xmax := by
    rwa [xmin_smul hc, xmax_smul hc]
  have hd : (c • f).rightDeriv y = c * f.rightDeriv y := by simp [NNReal.smul_def]
  rw [rightDerivStieltjes_of_mem_Ioo hfy, rightDerivStieltjes_of_mem_Ioo hcy, hd, EReal.coe_mul,
    EReal.coe_nnreal_eq_coe_real]

/-! ### The curvature measure -/

/-- The curvature measure of a divergence function `f`: the Stieltjes measure of its right
derivative, seen on `ℝ≥0∞`. -/
noncomputable def curvatureMeasure : Measure ℝ≥0∞ :=
  f.rightDerivStieltjes.measure.map ENNReal.ofReal

lemma curvatureMeasure_def :
    f.curvatureMeasure = f.rightDerivStieltjes.measure.map ENNReal.ofReal :=
  (rfl)

instance : SFinite f.curvatureMeasure := by
  rw [curvatureMeasure]
  infer_instance

@[simp]
lemma curvatureMeasure_singleton_top : f.curvatureMeasure {∞} = 0 := by
  have h : ENNReal.ofReal ⁻¹' {∞} = ∅ := by ext; simp
  rw [curvatureMeasure, Measure.map_apply ENNReal.measurable_ofReal (measurableSet_singleton _), h,
    measure_empty]

/-- The Stieltjes measure of the right derivative does not charge the negative reals, so it is the
image of the curvature measure in `ℝ`. -/
@[simp]
lemma map_toReal_curvatureMeasure :
    f.curvatureMeasure.map ENNReal.toReal = f.rightDerivStieltjes.measure := by
  rw [curvatureMeasure, Measure.map_map ENNReal.measurable_toReal ENNReal.measurable_ofReal]
  refine (Measure.map_congr ?_).trans Measure.map_id
  have h : ∀ᵐ x ∂f.rightDerivStieltjes.measure, 0 ≤ x := by
    refine ae_iff.2 (measure_mono_null (fun x hx ↦ ?_)
      f.rightDerivStieltjes.measure_setOf_eq_bot)
    exact rightDerivStieltjes_of_lt_xmin ((not_le.1 hx).trans_le ENNReal.toReal_nonneg)
  filter_upwards [h] with x hx using ENNReal.toReal_ofReal hx

/-- The curvature measure of `(a, b]` is the increment of the right derivative between `a` and `b`,
for finite `a` and `b`. -/
lemma curvatureMeasure_Ioc (ha : a ≠ ∞) (hb : b ≠ ∞) :
    f.curvatureMeasure (Ioc a b) =
      (f.rightDerivStieltjes b.toReal - f.rightDerivStieltjes a.toReal).toENNReal := by
  rw [curvatureMeasure, Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioc,
    ENNReal.preimage_ofReal_Ioc ha hb, ERealStieltjes.measure_Ioc]

variable {f} in
/-- The mass of an interval with end points in the open interval `(xmin, xmax)`, in terms of
`f.rightDeriv`. -/
lemma measure_rightDerivStieltjes_Ioc (hx : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax)
    (hy : ENNReal.ofReal y ∈ Ioo f.xmin f.xmax) :
    f.rightDerivStieltjes.measure (Ioc x y) =
      ENNReal.ofReal (f.rightDeriv y - f.rightDeriv x) := by
  rw [ERealStieltjes.measure_Ioc, rightDerivStieltjes_of_mem_Ioo hx,
    rightDerivStieltjes_of_mem_Ioo hy, ← EReal.coe_sub, EReal.real_coe_toENNReal]

/-- The curvature measure of the zero function is an atom of infinite mass at `0`: its right
derivative jumps there from `⊥` to `0`. -/
@[simp]
lemma curvatureMeasure_zero : (0 : DivFunction).curvatureMeasure = ∞ • Measure.dirac 0 := by
  set F := (0 : DivFunction).rightDerivStieltjes with hF
  have hbot (x : ℝ) (hx : x < 0) : F x = ⊥ := by simp [hF, hx]
  have h0 : F 0 = 0 := by simp [hF]
  have htop : Tendsto F atTop (𝓝 0) :=
    tendsto_const_nhds.congr'
      ((eventually_ge_atTop 0).mono fun x hx ↦ by simp [hF, hx.not_gt])
  have hatom : F.measure {0} = ∞ :=
    F.measure_singleton_eq_top_iff.2 fun x hx ↦ by simp [h0, hbot x hx]
  have hae : ∀ᵐ x ∂F.measure, x ∈ ({0} : Set ℝ) := by
    refine measure_mono_null (t := {x | F x = ⊥} ∪ Ioi 0) (fun x (hx : x ≠ 0) ↦ ?_)
      (measure_union_null F.measure_setOf_eq_bot (by simp [F.measure_Ioi htop, h0]))
    exact hx.lt_or_gt.imp (hbot x) id
  have h : F.measure = ∞ • Measure.dirac 0 := by
    rw [← hatom, ← Measure.restrict_singleton, Measure.restrict_eq_self_of_ae_mem hae]
  rw [curvatureMeasure, ← hF, h, Measure.map_smul _ ENNReal.measurable_ofReal.aemeasurable]
  simp [Measure.map_dirac]

/-- The curvature measure is additive on the open interval `(xmin, xmax)` of `f + g`. It is not
additive at the end points: `0` has infinite mass at `0`, which `0 + g = g` need not have. -/
lemma restrict_curvatureMeasure_add :
    (f + g).curvatureMeasure.restrict (Ioo (f + g).xmin (f + g).xmax) =
      (f.curvatureMeasure + g.curvatureMeasure).restrict (Ioo (f + g).xmin (f + g).xmax) := by
  set S := ENNReal.ofReal ⁻¹' Ioo (f + g).xmin (f + g).xmax with hS
  -- `S` is in the region to which `ERealStieltjes.measure_add` restricts the sum
  have hsub : S ⊆ {x | (f.rightDerivStieltjes + g.rightDerivStieltjes) x ≠ ⊥ ∧
      ∀ y < x, (f.rightDerivStieltjes + g.rightDerivStieltjes) y ≠ ⊤} := fun x hx ↦ by
    rw [← rightDerivStieltjes_add]
    refine ⟨by rw [rightDerivStieltjes_of_mem_Ioo hx]; exact EReal.coe_ne_bot _, fun y hy ↦ ?_⟩
    rw [Ne, rightDerivStieltjes_eq_top_iff, not_le]
    exact (ENNReal.ofReal_le_ofReal hy.le).trans_lt hx.2
  -- the identity on `ℝ`, before both sides are transported to `ℝ≥0∞`
  have hsum : (f + g).rightDerivStieltjes.measure.restrict S =
      (f.rightDerivStieltjes.measure + g.rightDerivStieltjes.measure).restrict S := by
    have hSm : MeasurableSet S := ENNReal.measurable_ofReal measurableSet_Ioo
    rw [rightDerivStieltjes_add, ERealStieltjes.measure_add, Measure.restrict_restrict hSm,
      inter_eq_left.2 hsub]
  simp only [curvatureMeasure_def, ← Measure.map_add _ _ ENNReal.measurable_ofReal,
    Measure.restrict_map ENNReal.measurable_ofReal measurableSet_Ioo]
  rw [← hS, hsum]

variable {f} in
/-- The curvature measure is homogeneous for nonzero factors. The factor `0` must be excluded, see
`TauCeti.DivFunction.curvatureMeasure_zero`. -/
@[simp]
lemma curvatureMeasure_smul {c : ℝ≥0} (hc : c ≠ 0) :
    (c • f).curvatureMeasure = c • f.curvatureMeasure := by
  rw [curvatureMeasure, curvatureMeasure, rightDerivStieltjes_smul hc,
    ERealStieltjes.measure_smul, Measure.map_smul _ ENNReal.measurable_ofReal.aemeasurable]

/-! ### Twice differentiable functions -/

variable {f} in
/-- If `f` is twice differentiable on the open interval `(xmin, xmax)`, then on that interval the
Stieltjes measure of its right derivative is `f''(x) dx`. -/
lemma restrict_measure_rightDerivStieltjes_eq_withDensity {f' f'' : ℝ → ℝ}
    (hf' : ∀ x, ENNReal.ofReal x ∈ Ioo f.xmin f.xmax → HasDerivAt f.realFun (f' x) x)
    (hf'' : ∀ x, ENNReal.ofReal x ∈ Ioo f.xmin f.xmax → HasDerivAt f' (f'' x) x) :
    f.rightDerivStieltjes.measure.restrict (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax) =
      (volume.restrict (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax)).withDensity
        fun x ↦ ENNReal.ofReal (f'' x) := by
  set S := ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax
  have hSo : IsOpen S := f.isOpen_preimage_ennrealOfReal_Ioo
  rw [← restrict_withDensity hSo.measurableSet]
  -- it is enough to compare the two measures near each point, on an interval `(p, q]`
  refine restrict_eq_restrict_of_forall_nhds fun x hx ↦ ?_
  obtain ⟨p, q, hxpq, hpqx, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hSo.mem_nhds hx)
  have hpq : p ≤ q := hxpq.1.trans hxpq.2
  rw [Icc_mem_nhds_iff] at hpqx
  refine ⟨Ioc p q, Ioc_mem_nhds hpqx.1 hpqx.2, ?_⟩
  have : IsFiniteMeasure (f.rightDerivStieltjes.measure.restrict (Ioc p q)) := by
    refine isFiniteMeasure_restrict.2 (ERealStieltjes.measure_Ioc_lt_top _ ?_ ?_).ne
    · rw [rightDerivStieltjes_of_mem_Ioo (hsub (left_mem_Icc.2 hpq))]
      exact EReal.coe_ne_bot _
    · rw [rightDerivStieltjes_of_mem_Ioo (hsub (right_mem_Icc.2 hpq))]
      exact EReal.coe_ne_top _
  refine Measure.ext_of_Ioc _ _ fun a b _ ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
    Ioc_inter_Ioc]
  rcases le_or_gt (b ⊓ q) (a ⊔ p) with h | h
  · simp [Ioc_eq_empty_of_le h]
  have hl : a ⊔ p ∈ S := hsub ⟨le_sup_right, h.le.trans inf_le_right⟩
  have hr : b ⊓ q ∈ S := hsub ⟨le_sup_right.trans h.le, inf_le_right⟩
  have hf : ConvexOn ℝ S f.realFun := f.convexOn_realFun_Ioo
  rw [measure_rightDerivStieltjes_Ioc hl hr, hf.withDensity_Ioc_eq_ofReal_rightDeriv_sub
    (f' := f') (f'' := f'') (hSo.interior_eq.symm ▸ hf') (hSo.interior_eq.symm ▸ hf'')
    (hSo.interior_eq.symm ▸ hl) (hSo.interior_eq.symm ▸ hr), rightDeriv_def, rightDeriv_def]

variable {f} in
/-- **The curvature measure of a twice differentiable divergence function is `f''(x) dx`** on the
open interval `(xmin, xmax)`. -/
lemma restrict_curvatureMeasure_eq_map_withDensity {f' f'' : ℝ → ℝ}
    (hf' : ∀ x, ENNReal.ofReal x ∈ Ioo f.xmin f.xmax → HasDerivAt f.realFun (f' x) x)
    (hf'' : ∀ x, ENNReal.ofReal x ∈ Ioo f.xmin f.xmax → HasDerivAt f' (f'' x) x) :
    f.curvatureMeasure.restrict (Ioo f.xmin f.xmax) =
      ((volume.restrict (ENNReal.ofReal ⁻¹' Ioo f.xmin f.xmax)).withDensity
        fun x ↦ ENNReal.ofReal (f'' x)).map ENNReal.ofReal := by
  rw [curvatureMeasure, Measure.restrict_map ENNReal.measurable_ofReal measurableSet_Ioo,
    restrict_measure_rightDerivStieltjes_eq_withDensity hf' hf'']

/-! ### Taylor's formula at `1` -/

private lemma setLIntegral_Ioc_curvatureMeasure (ha : a ≠ ∞) (hb : b ≠ ∞) {h : ℝ≥0∞ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ x in Ioc a b, h x ∂f.curvatureMeasure =
      ∫⁻ x in Ioc a.toReal b.toReal, h (ENNReal.ofReal x) ∂f.rightDerivStieltjes.measure := by
  rw [curvatureMeasure, setLIntegral_map measurableSet_Ioc hh ENNReal.measurable_ofReal,
    ENNReal.preimage_ofReal_Ioc ha hb]

/-- Taylor's formula on the right of `1`, at a finite value of `f`. -/
private lemma taylor_one_right_of_ne_top (hb : 1 ≤ b) (hb' : b ≠ ∞) (hfb : f b ≠ ∞) :
    f b = ENNReal.ofReal (f.rightDeriv 1) * (b - 1) +
      ∫⁻ x in Ioc 1 b, b - x ∂f.curvatureMeasure := by
  obtain ⟨t, ht0, rfl⟩ : ∃ t, 0 ≤ t ∧ ENNReal.ofReal t = b :=
    ⟨b.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb'⟩
  have ht1 : 1 ≤ t := ENNReal.one_le_ofReal.1 hb
  have h1 := f.one_mem_interior_setOf_ne_top
  have htS : t ∈ {x | 0 ≤ x ∧ f (ENNReal.ofReal x) ≠ ∞} := ⟨ht0, hfb⟩
  have hγ (s : ℝ) (hs : s ∈ Ioo 1 t) : f.rightDerivStieltjes.measure (Ioc 1 s) =
      ENNReal.ofReal (derivWithin f.realFun (Ioi s) s - derivWithin f.realFun (Ioi 1) 1) := by
    rw [← rightDeriv_def, ← rightDeriv_def]
    refine measure_rightDerivStieltjes_Ioc (f := f) (x := 1) (y := s) (by simp) ⟨?_, ?_⟩
    · exact f.xmin_lt_one.trans (ENNReal.one_lt_ofReal.2 hs.1)
    · exact ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans_le ht1)).2 hs.2).trans_le
        (le_xmax hfb)
  have hd : 0 ≤ f.rightDeriv 1 := f.rightDeriv_nonneg le_rfl
  -- the integral is the gap between `f.realFun t` and the supporting line at `1`
  have hgap : 0 ≤ f.realFun t - f.rightDeriv 1 * (t - 1) := by
    have h := f.convexOn_realFun.add_rightDeriv_mul_sub_le h1 htS
    rw [realFun_one, zero_add, ← rightDeriv_def] at h
    exact sub_nonneg.2 h
  have hint : ∫⁻ x in Ioc 1 (ENNReal.ofReal t), ENNReal.ofReal t - x ∂f.curvatureMeasure =
      ENNReal.ofReal (f.realFun t - f.rightDeriv 1 * (t - 1)) := by
    have hcongr : ∫⁻ x in Ioc 1 t, ENNReal.ofReal t - ENNReal.ofReal x
          ∂f.rightDerivStieltjes.measure =
        ∫⁻ x in Ioc 1 t, ENNReal.ofReal (t - x) ∂f.rightDerivStieltjes.measure :=
      setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        (ENNReal.ofReal_sub _ (zero_le_one.trans hx.1.le)).symm
    rw [f.setLIntegral_Ioc_curvatureMeasure ENNReal.one_ne_top hb' (by fun_prop),
      ENNReal.toReal_one, ENNReal.toReal_ofReal ht0, hcongr,
      f.convexOn_realFun.setLIntegral_Ioc_ofReal_const_sub h1 htS ht1
        ((f.continuousOn_realFun.mono fun _ h ↦ And.right h) t htS) hγ]
    simp only [realFun_one, zero_add, ← rightDeriv_def]
  have hline : 0 ≤ f.rightDeriv 1 * (t - 1) := mul_nonneg hd (sub_nonneg.2 ht1)
  -- split `f.realFun t` into the line and the gap, then move the identity to `ℝ≥0∞`
  calc f (ENNReal.ofReal t)
      = ENNReal.ofReal (f.rightDeriv 1 * (t - 1) + (f.realFun t - f.rightDeriv 1 * (t - 1))) := by
        rw [add_sub_cancel, ennrealOfReal_realFun hfb]
    _ = _ := by
        rw [ENNReal.ofReal_add hline hgap, hint, ENNReal.ofReal_mul hd,
          ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]

/-- Taylor's formula on the left of `1`, at a finite value of `f`. -/
private lemma taylor_one_left_of_ne_top (hb : b ≤ 1) (hfb : f b ≠ ∞) :
    f b + ENNReal.ofReal (f.rightDeriv 1) * (1 - b) =
      ∫⁻ x in Ioc b 1, x - b ∂f.curvatureMeasure := by
  have hb' : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  obtain ⟨t, ht0, rfl⟩ : ∃ t, 0 ≤ t ∧ ENNReal.ofReal t = b :=
    ⟨b.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb'⟩
  have ht1 : t ≤ 1 := ENNReal.ofReal_le_one.1 hb
  have h1 := f.one_mem_interior_setOf_ne_top
  have htS : t ∈ {x | 0 ≤ x ∧ f (ENNReal.ofReal x) ≠ ∞} := ⟨ht0, hfb⟩
  have hγ (s : ℝ) (hs : s ∈ Ioo t 1) : f.rightDerivStieltjes.measure (Ioc s 1) =
      ENNReal.ofReal (derivWithin f.realFun (Ioi 1) 1 - derivWithin f.realFun (Ioi s) s) := by
    rw [← rightDeriv_def, ← rightDeriv_def]
    refine measure_rightDerivStieltjes_Ioc (f := f) (x := s) (y := 1) ⟨?_, ?_⟩ (by simp)
    · exact (xmin_le hfb).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (ht0.trans_lt hs.1)).2 hs.1)
    · exact (ENNReal.ofReal_le_one.2 hs.2.le).trans_lt f.one_lt_xmax
  have hd : 0 ≤ f.rightDeriv 1 := f.rightDeriv_nonneg le_rfl
  -- the integral is the gap between `f.realFun t` and the supporting line at `1`
  have hint : ∫⁻ x in Ioc (ENNReal.ofReal t) 1, x - ENNReal.ofReal t ∂f.curvatureMeasure =
      ENNReal.ofReal (f.realFun t + f.rightDeriv 1 * (1 - t)) := by
    have hcongr : ∫⁻ x in Ioc t 1, ENNReal.ofReal x - ENNReal.ofReal t
          ∂f.rightDerivStieltjes.measure =
        ∫⁻ x in Ioc t 1, ENNReal.ofReal (x - t) ∂f.rightDerivStieltjes.measure :=
      setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ (ENNReal.ofReal_sub _ ht0).symm
    rw [f.setLIntegral_Ioc_curvatureMeasure hb' ENNReal.one_ne_top (by fun_prop),
      ENNReal.toReal_one, ENNReal.toReal_ofReal ht0, hcongr,
      f.convexOn_realFun.setLIntegral_Ioc_ofReal_sub_const htS h1 ht1
        ((f.continuousOn_realFun.mono fun _ h ↦ And.right h) t htS) hγ]
    simp only [realFun_one, zero_add, ← rightDeriv_def]
    congr 1
    ring
  rw [hint, ENNReal.ofReal_add (f.realFun_nonneg _) (mul_nonneg hd (sub_nonneg.2 ht1)),
    ennrealOfReal_realFun hfb, ENNReal.ofReal_mul hd, ENNReal.ofReal_sub _ ht0, ENNReal.ofReal_one]

/-- Taylor's formula on the right of `1`, at `∞` when `f` vanishes there. Then `f` vanishes on
`[1, ∞]`, so both terms of the right side are zero. -/
private lemma taylor_one_right_of_apply_top_eq_zero (h : f ∞ = 0) :
    f ∞ = ENNReal.ofReal (f.rightDeriv 1) * (∞ - 1) +
      ∫⁻ x in Ioc 1 ∞, ∞ - x ∂f.curvatureMeasure := by
  have hf (x : ℝ) (hx : 1 ≤ x) : f (ENNReal.ofReal x) = 0 :=
    nonpos_iff_eq_zero.1 <| h ▸ f.monotoneOn (ENNReal.one_le_ofReal.2 hx) (mem_Ici.2 le_top) le_top
  have hd (x : ℝ) (hx : 1 ≤ x) : f.rightDeriv x = 0 := by
    have h0 : EqOn f.realFun 0 (Ici 1) := fun y hy ↦ by simp [realFun_def, hf y hy]
    rw [rightDeriv_def, derivWithin_congr (h0.mono fun y hy ↦ hx.trans (le_of_lt hy)) (h0 hx)]
    simp
  have hF (x : ℝ) (hx : 1 ≤ x) : f.rightDerivStieltjes x = 0 := by
    have hmem : ENNReal.ofReal x ∈ Ioo f.xmin f.xmax :=
      (f.ne_top_iff_mem_Ioo (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hx)).ne'
        ENNReal.ofReal_ne_top).1 (by simp [hf x hx])
    rw [rightDerivStieltjes_of_mem_Ioo hmem, hd x hx, EReal.coe_zero]
  have hγ : f.curvatureMeasure (Ioc 1 ∞) = 0 := by
    have hpre : ENNReal.ofReal ⁻¹' Ioc 1 ∞ = Ioi 1 := by ext; simp
    have hlim : Tendsto f.rightDerivStieltjes atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun x hx ↦ (hF x hx).symm)
    rw [curvatureMeasure, Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioc, hpre,
      f.rightDerivStieltjes.measure_Ioi hlim, hF 1 le_rfl, sub_zero, EReal.toENNReal_zero]
  rw [h, hd 1 le_rfl, ENNReal.ofReal_zero, zero_mul, zero_add, setLIntegral_measure_zero _ _ hγ]

/-- **Taylor's formula at `1` for a divergence function, on the right.** -/
theorem taylor_one_right (hb : 1 ≤ b) :
    f b = ENNReal.ofReal (f.rightDeriv 1) * (b - 1) +
      ∫⁻ x in Ioc 1 b, b - x ∂f.curvatureMeasure := by
  by_cases hfb : f b ≠ ∞
  · rcases eq_or_ne b ∞ with rfl | hb'
    · exact f.taylor_one_right_of_apply_top_eq_zero
        (f.apply_top_eq_zero_or_eq_top.resolve_right hfb)
    · exact f.taylor_one_right_of_ne_top hb hb' hfb
  rw [not_not] at hfb
  -- `f b = ∞`, so the right side dominates `f t → ∞` as `t → xmax`
  have hxb : f.xmax ≤ b := not_lt.1 fun h ↦ ne_top_of_mem_Ioo ⟨f.xmin_lt_one.trans_le hb, h⟩ hfb
  have hlim : Tendsto f (𝓝[<] f.xmax) (𝓝 ∞) := by
    have hxmax : f f.xmax = ∞ := by
      rcases eq_or_ne f.xmax ∞ with h | h
      · have hb' : b = ∞ := top_le_iff.1 (h ▸ hxb)
        rw [h]
        exact hb' ▸ hfb
      · exact apply_xmax h
    rw [← hxmax]
    exact f.continuous.continuousWithinAt
  have := nhdsLT_neBot_of_exists_lt ⟨1, f.one_lt_xmax⟩
  rw [hfb, eq_comm, ← top_le_iff]
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT f.one_lt_xmax] with t ht
  have htb : t ≤ b := ht.2.le.trans hxb
  rw [f.taylor_one_right_of_ne_top ht.1.le ht.2.ne_top
    (ne_top_of_mem_Ioo ⟨f.xmin_lt_one.trans ht.1, ht.2⟩)]
  exact add_le_add (mul_le_mul_right (tsub_le_tsub_right htb 1) _)
    ((lintegral_mono fun x ↦ tsub_le_tsub_right htb x).trans
      (lintegral_mono_set (Ioc_subset_Ioc_right htb)))

/-- **Taylor's formula at `1` for a divergence function, on the left.** -/
theorem taylor_one_left (hb : b ≤ 1) :
    f b + ENNReal.ofReal (f.rightDeriv 1) * (1 - b) =
      ∫⁻ x in Ioc b 1, x - b ∂f.curvatureMeasure := by
  by_cases hfb : f b ≠ ∞
  · exact f.taylor_one_left_of_ne_top hb hfb
  rw [not_not] at hfb
  -- `b` is below the effective domain: the right side dominates `f t → ∞` as `t → xmin`
  have hbx : b ≤ f.xmin := not_lt.1 fun h ↦ ne_top_of_mem_Ioo ⟨h, hb.trans_lt f.one_lt_xmax⟩ hfb
  have hxmin : f f.xmin = ∞ := by
    rcases hbx.eq_or_lt with h | h
    · rwa [← h]
    · exact apply_xmin h.ne_bot
  have hlim : Tendsto f (𝓝[>] f.xmin) (𝓝 ∞) := by
    rw [← hxmin]
    exact f.continuous.continuousWithinAt
  have := nhdsGT_neBot_of_exists_gt ⟨1, f.xmin_lt_one⟩
  rw [hfb, top_add, eq_comm, ← top_le_iff]
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT f.xmin_lt_one] with t ht
  have hbt : b ≤ t := hbx.trans ht.1.le
  have hft : f t ≠ ∞ := ne_top_of_mem_Ioo ⟨ht.1, ht.2.trans f.one_lt_xmax⟩
  refine le_self_add.trans ((f.taylor_one_left_of_ne_top ht.2.le hft).trans_le ?_)
  exact (lintegral_mono fun x ↦ tsub_le_tsub_left hbt x).trans
    (lintegral_mono_set (Ioc_subset_Ioc_left hbt))

end DivFunction

end TauCeti
