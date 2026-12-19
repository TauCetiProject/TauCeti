/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The flat shift

The flat shift `TauCeti.flatShift` is the smooth function `u ↦ u + expNegInvGlue u` of the real
line: it is the identity on `(-∞, 0]` and `u ↦ u + exp (-1/u)` on `(0, ∞)`. It is a smooth
diffeomorphism of `ℝ` (`TauCeti.flatShiftDiffeomorph`), since it is strictly increasing,
surjective and has derivative at least `1` everywhere. Its germ at a point `u` is the identity
germ exactly when `u < 0` (`TauCeti.flatShift_eventuallyEq_id_iff`): it agrees with the identity
on the open set `(-∞, 0)`, which accumulates at `0`, without agreeing with the identity on any
neighbourhood of `0`. In particular it is not analytic at `0`.

It is the standard example of a smooth local diffeomorphism with one-sided flat holonomy. As a
member of the pseudogroup of smooth local diffeomorphisms of `ℝ` it shows that this pseudogroup is
not quasi-analytic, in contrast with the pseudogroup of analytic local diffeomorphisms; as the
generator of the holonomy of a suspension foliation it gives a foliation whose holonomy groupoid
is not Hausdorff.

## Main declarations

* `TauCeti.flatShift`: the flat shift.
* `TauCeti.contDiff_flatShift`, `TauCeti.flatShift_strictMono`, `TauCeti.flatShift_surjective`:
  it is smooth, strictly increasing and surjective.
* `TauCeti.hasDerivAt_flatShift`, `TauCeti.one_le_deriv_flatShift`: its derivative is
  `1 + u⁻² expNegInvGlue u ≥ 1`.
* `TauCeti.flatShiftDiffeomorph`: the flat shift as a smooth diffeomorphism of `ℝ`.
* `TauCeti.flatShift_eventuallyEq_id_iff`: its germ at `u` is the identity germ iff `u < 0`.
* `TauCeti.not_analyticAt_flatShift_zero`: it is not analytic at `0`.

## References

* A. Connes, *A survey of foliations and operator algebras*, Proc. Sympos. Pure Math. 38,
  Part 1, Amer. Math. Soc., 1982, §6, for one-sided holonomy and non-Hausdorff holonomy groupoids.
* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), 219–327.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-- The flat shift: the identity on `(-∞, 0]` and `u ↦ u + exp (-1/u)` on `(0, ∞)`. -/
def flatShift (u : ℝ) : ℝ := u + expNegInvGlue u

theorem flatShift_def (u : ℝ) : flatShift u = u + expNegInvGlue u := (rfl)

@[simp]
theorem flatShift_of_nonpos {u : ℝ} (hu : u ≤ 0) : flatShift u = u := by
  simp [flatShift, expNegInvGlue.zero_of_nonpos hu]

theorem flatShift_of_pos {u : ℝ} (hu : 0 < u) : flatShift u = u + Real.exp (-u⁻¹) := by
  simp [flatShift, expNegInvGlue, hu.not_ge]

/-- The fixed points of the flat shift are the nonpositive reals. -/
@[simp]
theorem flatShift_eq_self_iff {u : ℝ} : flatShift u = u ↔ u ≤ 0 := by
  simp [flatShift]

theorem self_le_flatShift (u : ℝ) : u ≤ flatShift u :=
  le_add_of_nonneg_right (expNegInvGlue.nonneg u)

/-- The flat shift moves every positive real to the right. -/
theorem self_lt_flatShift {u : ℝ} (hu : 0 < u) : u < flatShift u :=
  lt_add_of_pos_right u (expNegInvGlue.pos_of_pos hu)

theorem contDiff_flatShift {n : ℕ∞} : ContDiff ℝ n flatShift :=
  contDiff_id.add expNegInvGlue.contDiff

theorem continuous_flatShift : Continuous flatShift :=
  contDiff_flatShift (n := 0).continuous

theorem flatShift_strictMono : StrictMono flatShift :=
  strictMono_id.add_monotone expNegInvGlue.monotone

theorem flatShift_surjective : Function.Surjective flatShift := by
  refine continuous_flatShift.surjective ?_ ?_
  · exact tendsto_atTop_mono self_le_flatShift tendsto_id
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot 0] with u hu
    simp [hu]

/-- The derivative of the flat shift. -/
theorem hasDerivAt_flatShift (u : ℝ) :
    HasDerivAt flatShift (1 + u⁻¹ ^ 2 * expNegInvGlue u) u :=
  (hasDerivAt_id u).add (expNegInvGlue.hasDerivAt u)

/-- The derivative of the flat shift is at least `1` everywhere. -/
theorem one_le_deriv_flatShift (u : ℝ) : 1 ≤ deriv flatShift u := by
  rw [(hasDerivAt_flatShift u).deriv]
  have := expNegInvGlue.nonneg u
  have : 0 ≤ u⁻¹ ^ 2 := sq_nonneg _
  nlinarith

/-- The flat shift as a homeomorphism of `ℝ`. -/
def flatShiftHomeomorph : ℝ ≃ₜ ℝ :=
  (flatShift_strictMono.orderIsoOfSurjective flatShift flatShift_surjective).toHomeomorph

@[simp]
theorem coe_flatShiftHomeomorph : ⇑flatShiftHomeomorph = flatShift := (rfl)

/-- The inverse of the flat shift is smooth, because the derivative of the flat shift never
vanishes. -/
theorem contDiff_flatShiftHomeomorph_symm {n : ℕ∞} :
    ContDiff ℝ n (flatShiftHomeomorph.symm : ℝ → ℝ) :=
  flatShiftHomeomorph.contDiff_symm_deriv (f' := deriv flatShift)
    (fun u ↦ (zero_lt_one.trans_le (one_le_deriv_flatShift u)).ne')
    (fun u ↦ (hasDerivAt_flatShift u).differentiableAt.hasDerivAt) contDiff_flatShift

/-- The flat shift as a smooth diffeomorphism of `ℝ`. -/
def flatShiftDiffeomorph : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv := flatShiftHomeomorph.toEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.2 contDiff_flatShift
  contMDiff_invFun := contMDiff_iff_contDiff.2 contDiff_flatShiftHomeomorph_symm

@[simp]
theorem coe_flatShiftDiffeomorph : ⇑flatShiftDiffeomorph = flatShift := (rfl)

@[simp]
theorem toHomeomorph_flatShiftDiffeomorph :
    flatShiftDiffeomorph.toHomeomorph = flatShiftHomeomorph := (rfl)

/-- **The germ of the flat shift.** The flat shift agrees with the identity near `u` exactly when
`u < 0`: it is the identity on `(-∞, 0)`, but every neighbourhood of `0` contains positive reals,
which it moves. -/
theorem flatShift_eventuallyEq_id_iff {u : ℝ} : flatShift =ᶠ[𝓝 u] id ↔ u < 0 := by
  refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · by_contra! hu
    -- Points `v > u ≥ 0` arbitrarily close to `u` are moved by the flat shift.
    obtain ⟨v, hv, huv⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi u))).exists
    exact (self_lt_flatShift (hu.trans_lt huv)).ne' hv
  · filter_upwards [Iio_mem_nhds hu] with v (hv : v < 0)
    simp [hv.le]

/-- The flat shift is not analytic at `0`, since `expNegInvGlue` is not. -/
theorem not_analyticAt_flatShift_zero : ¬ AnalyticAt ℝ flatShift 0 := fun h ↦ by
  have hsub : flatShift - id = expNegInvGlue := by
    ext u
    simp [flatShift_def]
  exact expNegInvGlue.not_analyticAt_zero (hsub ▸ h.sub analyticAt_id)

end TauCeti
