/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Concat
public import TauCeti.Probability.Process.SkorokhodSpace.Unit.Basic

import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Topology.Instances.NNReal
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.UnitInterval.NNReal
import TauCeti.Topology.UnitInterval.OrderIso

/-!
# Restricting half-line càdlàg paths to the unit interval

The restriction of a half-line càdlàg path `x` to `[0, t]`, rescaled to the unit interval, is
`TauCeti.Cadlag.restrictUnit t x = (s ↦ x (t s))`. In the other direction,
`TauCeti.Cadlag.extendUnit f = (t ↦ f (min t 1))` freezes a path of the unit interval at its final
value. Restricting the extension to `[0,1]` gives back the path
(`TauCeti.Cadlag.restrictUnit_one_extendUnit`), and extending a rescaled restriction to `[0, t]`
gives the path stopped at `t`, up to the rescaling
(`TauCeti.Cadlag.timeChange_extendUnit_restrictUnit`).

For the J1 topologies, `extendUnit` is continuous, and `restrictUnit t` is continuous at every
path continuous at `t`. The hypothesis is needed: the paths `1_{[0, 1 - 1/n)}` converge to
`1_{[0, 1)}`, but their restrictions to `[0,1]` stay at distance `1` from that of the limit, since
time changes of `[0,1]` fix `1`. The extensions of these restrictions do converge, so the injection
`extendUnit` is not an embedding. For the same reason, when `t > 0` the final value can be
prescribed separately: the restriction to `[0, t]` of `concat t x y`, whose final value is `y 0`, is
jointly continuous in `(x, y)` at every `x` continuous at `t`
(`TauCeti.Cadlag.continuousAt_restrictUnit_concat`).

Convergence on the half-line is convergence of all restrictions at continuity times of the limit
(`TauCeti.Cadlag.tendsto_iff_tendsto_restrictUnit`), which reduces functional limit theorems on
`[0,∞)` to the unit interval.

## Main declarations

* `TauCeti.Cadlag.restrictUnit`, `TauCeti.Cadlag.extendUnit`: the two maps.
* `TauCeti.Cadlag.jumpSize_restrictUnit`, `TauCeti.Cadlag.jumpSize_extendUnit`: the jumps of a
  rescaled restriction, and those of an extension at times of `[0, 1]`.
* `TauCeti.Cadlag.continuousAt_restrictUnit`: continuity of the rescaled restriction.
* `TauCeti.Cadlag.continuousAt_restrictUnit_concat`,
  `TauCeti.Cadlag.continuous_restrictUnit_concat`: joint continuity of the restriction of a
  concatenation at the end of the interval.
* `TauCeti.Cadlag.freeze`: the path that stays at its left limit at `t` from time `t` on, which is
  continuous at `t`; `TauCeti.Cadlag.restrictUnit_concat_freeze` recovers the restriction to
  `[0, t]` from it and from the value at `t`.
* `TauCeti.Cadlag.continuous_extendUnit`: continuity of the extension.
* `TauCeti.Cadlag.continuous_freeze_extendUnit`: continuity of the extension frozen at its left
  limit at `1`.
* `TauCeti.Cadlag.continuous_concat_extendUnit`: joint continuity of the continuation of a path of
  the unit interval by a half-line path started at time `1`.
* `TauCeti.Cadlag.exists_continuous_comp_restrictUnit_eq_stop`: the stopped path is a continuous
  function of the restriction.
* `TauCeti.Cadlag.tendsto_iff_tendsto_restrictUnit`: J1 convergence through restrictions.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §16,
  Lemma 1, p. 167, and Theorem 16.2, p. 169.
* I. Kortchemski, *random-trees-lean* v1.0.1, github.com/igor-kortchemski/random-trees-lean,
  commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`: earlier versions, without rescaling, between
  the path spaces of `[0,T]` and `[0,a]` for `a ≤ T`, namely `BGW.Skorokhod.restrict` and
  `BGW.Skorokhod.extendConst` in `BGW/Skorokhod/Restrict.lean`, and
  `BGW.Skorokhod.continuousAt_restrict` in `BGW/Skorokhod/RestrictContinuity.lean` (statement
  reference only).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal unitInterval

namespace TauCeti.Cadlag

variable {E : Type*}

section Defs

variable [TopologicalSpace E]

/-- The restriction of `x` to `[0, t]`, rescaled to the unit interval: `s ↦ x (t s)`. -/
noncomputable def restrictUnit (t : ℝ≥0) (x : Cadlag E) : CadlagUnit E :=
  ⟨fun s ↦ x (t * unitInterval.toNNReal s), x.isCadlag.comp_monotone
    (fun _ _ h ↦ mul_le_mul_right (unitInterval.strictMono_toNNReal.monotone h) t)
    (continuous_const.mul unitInterval.toNNReal_continuous)⟩

/-- The extension of a path of the unit interval by its final value: `t ↦ f (min t 1)`. -/
noncomputable def extendUnit (f : CadlagUnit E) : Cadlag E :=
  ⟨fun t ↦ f (projIcc (0 : ℝ) 1 zero_le_one t), f.isCadlag.comp_monotone
    ((monotone_projIcc _).comp NNReal.coe_mono)
    (continuous_projIcc.comp NNReal.continuous_coe)⟩

/-- The rescaled restriction at `s` is the path at `t s`. -/
@[simp] theorem restrictUnit_apply (t : ℝ≥0) (x : Cadlag E) (s : I) :
    restrictUnit t x s = x (t * unitInterval.toNNReal s) := (rfl)

/-- The extension at `t` is the path at the projection `min t 1` of `t` onto the unit interval. -/
@[simp] theorem extendUnit_apply (f : CadlagUnit E) (t : ℝ≥0) :
    extendUnit f t = f (projIcc (0 : ℝ) 1 zero_le_one t) := (rfl)

/-- Restricting to the degenerate interval `[0, 0]` gives the constant path at the initial
value. -/
@[simp] theorem restrictUnit_zero (x : Cadlag E) : restrictUnit 0 x = .const (x 0) := by
  ext s
  simp

/-- Two paths which agree on `[0, t]` have the same rescaled restriction to `[0, t]`. -/
theorem restrictUnit_congr {t : ℝ≥0} {x y : Cadlag E} (h : ∀ s ≤ t, x s = y s) :
    restrictUnit t x = restrictUnit t y := by
  ext s
  simpa using h _ (mul_le_of_le_one_right' (unitInterval.toNNReal_le_one s))

/-- The restriction to `[0, t]` depends only on the path up to time `t`. -/
@[simp] theorem restrictUnit_stop (t : ℝ≥0) (x : Cadlag E) :
    restrictUnit t (stop t x) = restrictUnit t x := by
  ext s
  simp [mul_le_of_le_one_right']

/-- Rescaled restrictions of constant paths are constant. -/
@[simp] theorem restrictUnit_const (t : ℝ≥0) (e : E) :
    restrictUnit t (const e) = .const e := by
  ext s
  simp

/-- The extension of a constant path is constant. -/
@[simp] theorem extendUnit_const (e : E) : extendUnit (.const e) = const e := by
  ext t
  simp

/-- Extending a path of the unit interval and restricting it to `[0, 1]` gives it back. -/
@[simp] theorem restrictUnit_one_extendUnit (f : CadlagUnit E) :
    restrictUnit 1 (extendUnit f) = f := by
  ext s
  simp

/-- A path of the unit interval is determined by its extension. -/
theorem extendUnit_injective : Function.Injective (extendUnit (E := E)) :=
  Function.LeftInverse.injective restrictUnit_one_extendUnit

/-- The extension of a path is continuous at a time of `[0, 1]` exactly when the path is. -/
@[simp] theorem continuousAt_coe_extendUnit_iff {f : CadlagUnit E} {t : I} :
    ContinuousAt (extendUnit f) (unitInterval.toNNReal t) ↔ ContinuousAt f t := by
  constructor <;> intro h
  · simpa [Function.comp_def] using h.comp unitInterval.toNNReal_continuous.continuousAt
  · have hproj : projIcc (0 : ℝ) 1 zero_le_one (unitInterval.toNNReal t) = t := by simp
    have hc : Continuous fun s : ℝ≥0 ↦ projIcc (0 : ℝ) 1 zero_le_one s :=
      continuous_projIcc.comp NNReal.continuous_coe
    exact (ContinuousAt.comp (g := f) (by rwa [hproj]) hc.continuousAt).congr
      (.of_forall fun s ↦ (extendUnit_apply f s).symm)

/-- The left limit of the extension of a path at a time of `[0, 1]` is that of the path. -/
@[simp] theorem leftLim_extendUnit (f : CadlagUnit E) (t : I) :
    Function.leftLim (extendUnit f) (unitInterval.toNNReal t) = Function.leftLim f t := by
  rw [← unitInterval.leftLim_comp_toNNReal]
  exact congrArg (Function.leftLim · t) (funext fun s ↦ by simp)

/-- Extending the rescaled restriction to `[0, t]` and undoing the rescaling stops the path
at `t`. -/
theorem timeChange_extendUnit_restrictUnit {t : ℝ≥0} (ht : 0 < t) (x : Cadlag E) :
    (extendUnit (restrictUnit t x)).timeChange (OrderIso.mulLeft₀ t⁻¹ (inv_pos.2 ht)) =
      stop t x := by
  ext s
  simp only [timeChange_apply, OrderIso.mulLeft₀_apply, extendUnit_apply, restrictUnit_apply,
    unitInterval.toNNReal_projIcc, Real.toNNReal_coe, stop_apply]
  rw [mul_min, mul_one, mul_inv_cancel_left₀ ht.ne']

/-- Extending the restriction to `[0, 1]` stops the path at `1`. -/
@[simp] theorem extendUnit_restrictUnit_one (x : Cadlag E) :
    extendUnit (restrictUnit 1 x) = stop 1 x := by
  ext s
  simp

/-- Continuing the extension of a path by its final value from time `1` on does not change it. -/
@[simp] theorem concat_extendUnit_const (f : CadlagUnit E) :
    concat 1 (extendUnit f) (const (f 1)) = extendUnit f := by
  have h1 : extendUnit f 1 = f 1 := by simp
  rw [← h1, concat_const_eq_stop, ← extendUnit_restrictUnit_one, restrictUnit_one_extendUnit]

/-- The path `x` frozen at its left limit at `t`: it follows `x` before time `t` and stays at the
left limit of `x` at `t` from then on. This removes the jump at `t`, so it is an element of the
subtype of the paths continuous at `t`. For `t = 0` it is the constant path at `x 0`. -/
noncomputable def freeze (t : ℝ≥0) (x : Cadlag E) : {y : Cadlag E // ContinuousAt y t} :=
  ⟨concat t x (const (Function.leftLim x t)), continuousAt_coe_concat_const_leftLim t x⟩

/-- The frozen path is the concatenation at `t` of the path and of the constant path at its left
limit. -/
@[simp] theorem coe_freeze (t : ℝ≥0) (x : Cadlag E) :
    (freeze t x : Cadlag E) = concat t x (const (Function.leftLim x t)) := (rfl)

/-- The rescaled restriction to `[0, t]` is recovered from the frozen path and the value at `t`. -/
theorem restrictUnit_concat_freeze (t : ℝ≥0) (x : Cadlag E) :
    restrictUnit t (concat t (freeze t x) (const (x t))) = restrictUnit t x := by
  simp [concat_const_eq_stop]

end Defs

section Jumps

variable [PseudoMetricSpace E]

/-- The jump of the rescaled restriction to `[0, T]` at `s` is the jump of the path at `T s`. -/
@[simp] theorem jumpSize_restrictUnit (x : Cadlag E) (T : ℝ≥0) (s : I) :
    (restrictUnit T x).jumpSize s = x.jumpSize (T * unitInterval.toNNReal s) := by
  rcases eq_zero_or_pos T with rfl | hT
  · simp
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have hs : 0 < s := unitInterval.pos_iff_ne_zero.2 hs
  have hφ : Tendsto (fun u ↦ T * unitInterval.toNNReal u) (𝓝[<] s)
      (𝓝[<] (T * unitInterval.toNNReal s)) :=
    ((continuous_const.mul unitInterval.toNNReal_continuous).continuousWithinAt).tendsto_nhdsWithin
      fun u hu ↦ mul_lt_mul_of_pos_left (unitInterval.strictMono_toNNReal hu) hT
  have hlim : Tendsto (restrictUnit T x) (𝓝[<] s)
      (𝓝 (Function.leftLim x (T * unitInterval.toNNReal s))) :=
    ((x.isCadlag.tendsto_nhdsLT_leftLim _).comp hφ).congr fun u ↦ (restrictUnit_apply T x u).symm
  rw [CadlagUnit.jumpSize_eq_dist_of_tendsto hs hlim, jumpSize_eq_dist, restrictUnit_apply]

/-- The jumps of the extension at times of `[0, 1]` are those of the path. -/
@[simp] theorem jumpSize_extendUnit (f : CadlagUnit E) (t : I) :
    (extendUnit f).jumpSize (unitInterval.toNNReal t) = f.jumpSize t := by
  simpa using ((extendUnit f).jumpSize_restrictUnit 1 t).symm

end Jumps

variable [PseudoEMetricSpace E]

/-- **Restriction is J1 continuous** at every path continuous at the end `t` of the interval. -/
theorem continuousAt_restrictUnit {t : ℝ≥0} {x : Cadlag E} (hx : ContinuousAt x t) :
    ContinuousAt (restrictUnit t) x := by
  rcases eq_zero_or_pos t with rfl | ht
  · simpa only [funext restrictUnit_zero, Function.comp_def] using
      (CadlagUnit.isometry_const.continuous.comp continuous_eval_zero).continuousAt
  obtain ⟨m, hmt, hm, hxm⟩ := exists_orderIso_apply_eq_of_continuousAt
    (tendsto_id (x := 𝓝 x)) hx
  -- The clocks fixing `t` induce clocks of the unit interval.
  choose r hr using fun z ↦ (m z).exists_restrict_unitInterval (hmt z)
  refine CadlagUnit.tendsto_iff_exists_orderIso.2 ⟨r, ?_, ?_⟩
  · have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.ne'
    have hlim : Tendsto (fun z ↦ (t : ℝ≥0∞)⁻¹ * ⨆ u, edist (m z u) u) (𝓝 x) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hm (Or.inr (ENNReal.inv_ne_top.2 ht0))
    refine tendsto_nhds_bot_mono' hlim fun z ↦ iSup_le fun s ↦ ?_
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl ht0)
      (Or.inl ENNReal.coe_ne_top)]
    refine le_trans (le_of_eq ?_) (le_iSup _ (t * unitInterval.toNNReal s))
    rw [← hr, NNReal.edist_mul_left, unitInterval.isometry_toNNReal.edist_eq, mul_comm]
  · refine tendsto_nhds_bot_mono' (hxm t) fun z ↦ iSup_le fun s ↦ ?_
    rw [restrictUnit_apply, restrictUnit_apply, hr]
    have hs : t * unitInterval.toNNReal s ≤ t :=
      mul_le_of_le_one_right' (unitInterval.toNNReal_le_one s)
    exact le_iSup₂ (f := fun u (_ : u ∈ Iic t) ↦ edist (id z (m z u)) (x u)) _ (mem_Iic.2 hs)

/-- The restriction to `[0, t]` of a concatenation at `t` is controlled by the restriction of the
first path and by the initial value of the second one, which is the value at the final time. -/
private theorem edist_restrictUnit_concat_le (t : ℝ≥0) (x x' y y' : Cadlag E) :
    edist (restrictUnit t (concat t x y)) (restrictUnit t (concat t x' y')) ≤
      max (edist (restrictUnit t x) (restrictUnit t x')) (edist (y 0) (y' 0)) := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp
  have hlt {s : I} (hs : s ≠ 1) : t * unitInterval.toNNReal s < t :=
    mul_lt_of_lt_one_right ht
      (unitInterval.toNNReal_lt_one_iff.2 (unitInterval.lt_one_iff_ne_one.2 hs))
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  obtain ⟨hx, hy⟩ := max_lt_iff.1 hc
  obtain ⟨r, hr, hxr⟩ := CadlagUnit.exists_orderIso_of_edist_lt hx
  have hr1 : r 1 = 1 := r.map_top
  refine CadlagUnit.edist_le_of_orderIso r (fun s ↦ (hr s).le) fun s ↦ ?_
  rcases eq_or_ne s 1 with rfl | hs
  · simpa [hr1] using hy.le
  · have hrs : r s ≠ 1 := fun h ↦ hs (r.injective (h.trans hr1.symm))
    simpa [hlt hs, hlt hrs] using (hxr s).le

/-- **Joint continuity of the restriction of a concatenation.** For `t > 0`, the rescaled
restriction to `[0, t]` of `concat t x y` is that of `x` with its final value replaced by `y 0`; for
`t = 0` it is the constant path at `y 0`. It is J1 continuous at every pair whose first path is
continuous at `t`, although the concatenation itself may jump at `t`. -/
theorem continuousAt_restrictUnit_concat {t : ℝ≥0} {x y : Cadlag E} (hx : ContinuousAt x t) :
    ContinuousAt (fun p : Cadlag E × Cadlag E ↦ restrictUnit t (concat t p.1 p.2)) (x, y) := by
  rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
  have h₁ := tendsto_iff_edist_tendsto_0.1
    ((continuousAt_restrictUnit hx).comp (continuousAt_fst (p := (x, y))))
  have h₂ := tendsto_iff_edist_tendsto_0.1
    ((continuous_eval_zero (E := E)).comp continuous_snd |>.tendsto (x, y))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h₁.max h₂)
    (fun _ ↦ zero_le) fun p ↦ edist_restrictUnit_concat_le t p.1 x p.2 y

/-- On the pairs `(x, y)` with `x` continuous at `t`, the rescaled restriction to `[0, t]` of
`concat t x y` is a J1 continuous function of the pair. -/
theorem continuous_restrictUnit_concat (t : ℝ≥0) :
    Continuous fun p : {x : Cadlag E // ContinuousAt x t} × Cadlag E ↦
      restrictUnit t (concat t p.1 p.2) :=
  continuous_iff_continuousAt.2 fun p ↦ (continuousAt_restrictUnit_concat p.1.property).comp
    (f := fun p : {x : Cadlag E // ContinuousAt x t} × Cadlag E ↦ ((p.1 : Cadlag E), p.2))
    (by fun_prop)

/-- **Continuing a path of the unit interval by a half-line path** started at time `1` is jointly J1
continuous, even at paths that jump at `1`, since time changes of the unit interval fix `1`. -/
theorem continuous_concat_extendUnit :
    Continuous fun p : CadlagUnit E × Cadlag E ↦ concat 1 (extendUnit p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨f, y⟩ ↦ ?_
  obtain ⟨r, hr, hfr⟩ := CadlagUnit.tendsto_iff_exists_orderIso.1
    (continuousAt_fst (p := (f, y)))
  choose φ hφ hφ' using fun p ↦ (r p).exists_extend_unitInterval
  refine tendsto_concat_of_orderIso (r := φ) (fun p ↦ hφ' p 1 le_rfl) (fun t ht ↦ ?_) ?_
    continuousAt_snd
  · obtain ⟨s, rfl⟩ := unitInterval.mem_range_toNNReal.2 ht.le
    simp only [hφ]
    exact (unitInterval.toNNReal_continuous.tendsto s).comp (tendsto_iff_edist_tendsto_0.2
      (tendsto_nhds_bot_mono' hr fun p ↦ le_iSup (fun s ↦ edist (r p s) s) s))
  · refine tendsto_nhds_bot_mono' hfr fun p ↦ iSup₂_le fun t ht ↦ ?_
    obtain ⟨s, rfl⟩ := unitInterval.mem_range_toNNReal.2 (le_of_lt ht)
    simpa [hφ] using le_iSup (fun s ↦ edist (p.1 (r p s)) (f s)) s

/-- The extension from the unit interval to the half-line is J1 continuous. -/
theorem continuous_extendUnit : Continuous (extendUnit (E := E)) := by
  rw [← funext concat_extendUnit_const]
  exact continuous_concat_extendUnit.comp
    (continuous_id.prodMk (Cadlag.continuous_const.comp CadlagUnit.continuous_eval_one))

/-- Freezing the extension of a path of the unit interval at its left limit at `1` is J1 continuous,
even at paths that jump at `1`. -/
theorem continuous_freeze_extendUnit :
    Continuous fun f : CadlagUnit E ↦ freeze 1 (extendUnit f) := by
  have h (f : CadlagUnit E) : Function.leftLim (extendUnit f) 1 = Function.leftLim f 1 := by
    simpa using leftLim_extendUnit f 1
  refine continuous_induced_rng.2 ?_
  simpa only [Function.comp_def, coe_freeze, h, id_eq] using continuous_concat_extendUnit.comp
    (continuous_id.prodMk (Cadlag.continuous_const.comp CadlagUnit.continuous_leftLim_one))

/-- The path stopped at `t` is a J1 continuous function of the rescaled restriction to `[0, t]`. -/
theorem exists_continuous_comp_restrictUnit_eq_stop (t : ℝ≥0) :
    ∃ c : CadlagUnit E → Cadlag E, Continuous c ∧ c ∘ restrictUnit t = stop t := by
  rcases eq_zero_or_pos t with rfl | ht
  · exact ⟨extendUnit, continuous_extendUnit, funext fun x ↦ by simp⟩
  exact ⟨fun f ↦ (extendUnit f).timeChange (OrderIso.mulLeft₀ t⁻¹ (inv_pos.2 ht)),
    (continuous_timeChange (OrderIso.mulLeft₀ t⁻¹ (inv_pos.2 ht))).comp continuous_extendUnit,
    funext (timeChange_extendUnit_restrictUnit ht)⟩

/-- J1 convergence follows from that of the rescaled restrictions to `[0, t]` for arbitrarily
large times `t`. -/
theorem tendsto_of_frequently_tendsto_restrictUnit {ι : Type*} {l : Filter ι} {x : ι → Cadlag E}
    {y : Cadlag E}
    (h : ∃ᶠ t in atTop, Tendsto (fun i ↦ restrictUnit t (x i)) l (𝓝 (restrictUnit t y))) :
    Tendsto x l (𝓝 y) := by
  refine tendsto_of_frequently_tendsto_stop (h.mono fun t ht ↦ ?_)
  obtain ⟨c, hc, hct⟩ := exists_continuous_comp_restrictUnit_eq_stop (E := E) t
  simpa only [← hct, Function.comp_def] using (hc.tendsto _).comp ht

/-- **J1 convergence through restrictions.** Paths converge on the half-line exactly when their
rescaled restrictions to `[0, t]` converge, for every time `t > 0` at which the limit is
continuous. -/
theorem tendsto_iff_tendsto_restrictUnit {ι : Type*} {l : Filter ι} {x : ι → Cadlag E}
    {y : Cadlag E} :
    Tendsto x l (𝓝 y) ↔ ∀ t, 0 < t → ContinuousAt y t →
      Tendsto (fun i ↦ restrictUnit t (x i)) l (𝓝 (restrictUnit t y)) := by
  refine ⟨fun h t _ hy ↦ (continuousAt_restrictUnit hy).tendsto.comp h, fun h ↦ ?_⟩
  refine tendsto_of_frequently_tendsto_restrictUnit (frequently_atTop.2 fun T ↦ ?_)
  obtain ⟨t, hyt, hTt⟩ := y.dense_setOf_continuousAt.exists_gt T
  exact ⟨t, hTt.le, h t (pos_of_gt hTt) hyt⟩

end TauCeti.Cadlag
