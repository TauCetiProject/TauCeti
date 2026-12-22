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
`extendUnit` is not an embedding. Convergence on the half-line is convergence of all restrictions at
continuity times of the limit (`TauCeti.Cadlag.tendsto_iff_tendsto_restrictUnit`), which reduces
functional limit theorems on `[0,∞)` to the unit interval.

## Main declarations

* `TauCeti.Cadlag.restrictUnit`, `TauCeti.Cadlag.extendUnit`: the two maps.
* `TauCeti.Cadlag.continuousAt_restrictUnit`: continuity of the rescaled restriction.
* `TauCeti.Cadlag.continuous_extendUnit`: continuity of the extension.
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

end Defs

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

/-- The extension from the unit interval to the half-line is J1 continuous. -/
theorem continuous_extendUnit : Continuous (extendUnit (E := E)) := by
  refine continuous_iff_continuousAt.2 fun f ↦ ?_
  obtain ⟨r, hr, hfr⟩ := CadlagUnit.tendsto_iff_exists_orderIso.1 (tendsto_id (x := 𝓝 f))
  choose φ hφ hφ' using fun g ↦ (r g).exists_extend_unitInterval
  have hproj (g : CadlagUnit E) (t : ℝ≥0) :
      projIcc (0 : ℝ) 1 zero_le_one (φ g t) = r g (projIcc (0 : ℝ) 1 zero_le_one t) := by
    rcases le_total t 1 with ht | ht
    · obtain ⟨s, rfl⟩ := unitInterval.mem_range_toNNReal.2 ht
      simp [hφ]
    · have h1 : r g 1 = 1 := (r g).map_top
      have hp : projIcc (0 : ℝ) 1 zero_le_one t = 1 :=
        projIcc_of_right_le _ (by exact_mod_cast ht)
      rw [hφ' g t ht, hp, h1]
  refine tendsto_of_tendsto_orderIso (r := φ) (fun t ↦ ?_) fun T ↦ ?_
  · rcases le_total t 1 with ht | ht
    · obtain ⟨s, rfl⟩ := unitInterval.mem_range_toNNReal.2 ht
      simp only [hφ]
      refine (unitInterval.toNNReal_continuous.tendsto s).comp ?_
      rw [tendsto_iff_edist_tendsto_0]
      exact tendsto_nhds_bot_mono' hr fun g ↦
        le_iSup (fun s ↦ edist (r g s) s) s
    · simpa only [hφ' _ t ht] using tendsto_const_nhds
  · refine tendsto_nhds_bot_mono' hfr fun g ↦ iSup₂_le fun t _ ↦ ?_
    rw [extendUnit_apply, extendUnit_apply, hproj]
    exact le_iSup (fun s ↦ edist (id g (r g s)) (f s)) _

/-- J1 convergence follows from that of the rescaled restrictions to `[0, t]` for arbitrarily
large times `t`. -/
theorem tendsto_of_frequently_tendsto_restrictUnit {ι : Type*} {l : Filter ι} {x : ι → Cadlag E}
    {y : Cadlag E}
    (h : ∃ᶠ t in atTop, Tendsto (fun i ↦ restrictUnit t (x i)) l (𝓝 (restrictUnit t y))) :
    Tendsto x l (𝓝 y) := by
  refine tendsto_of_frequently_tendsto_stop
    ((h.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨ht, ht0⟩ ↦ ?_)
  simpa only [Function.comp_def, timeChange_extendUnit_restrictUnit ht0] using
    (((continuous_timeChange (OrderIso.mulLeft₀ t⁻¹ (inv_pos.2 ht0))).comp
      continuous_extendUnit).tendsto _).comp ht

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
