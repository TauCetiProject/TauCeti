/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral

/-!
# Upper semicontinuous subharmonic functions

Let `E` be a finite-dimensional real inner product space with its volume measure. This file
defines subharmonic functions with values in `[-∞, ∞)`, following Demailly: `u : E → EReal` is
subharmonic on `U` (`TauCeti.ESubharmonicOn`) when it is upper semicontinuous on `U`, never `⊤`
there, and satisfies the sub-mean-value inequality on every sphere whose closed ball lies in `U`.
The sphere of radius `r` about `x` is parametrized by the unit sphere through `θ ↦ x + r • θ` and
carries Mathlib's surface measure `volume.toSphere`, and the mean of `u` over it is the
extended-real integral `MeasureTheory.erealIntegral`: it is `-∞` as soon as the negative part of
`u` has infinite integral over the sphere. Being upper semicontinuous and never `⊤`, `u` is bounded
above on each such sphere (`UpperSemicontinuousOn.exists_forall_le_coe`), and its mean there is the
infimum of the means of the continuous functions lying above it
(`UpperSemicontinuous.erealIntegral_eq_iInf_integral`).

Unlike `TauCeti.SubharmonicOn`, which is defined by the sub-mean-value inequality on small balls
for continuous real-valued functions, the class here allows the value `-∞`; for instance the
constant `⊥` is subharmonic (`TauCeti.eSubharmonicOn_bot`). For continuous real-valued functions
the two notions agree on open sets (`TauCeti.eSubharmonicOn_coe_iff`). In one direction the
comparison principle `TauCeti.SubharmonicOn.le_of_le_sphere` against the harmonic extension of the
boundary values, together with the mean-value property of that extension, gives the inequality on
spheres; in the other, integrating the inequality on spheres in polar coordinates gives it on
balls.

## Main declarations

* `TauCeti.ESubharmonicOn`: upper semicontinuous functions `E → EReal`, never `⊤`, with the
  sub-mean-value inequality on spheres.
* `TauCeti.eSubharmonicOn_bot`: the constant `⊥` is subharmonic.
* `TauCeti.ESubharmonicOn.union_of_isOpen_of_disjoint`: subharmonicity on two disjoint open sets
  gives subharmonicity on their union.
* `TauCeti.SubharmonicOn.eSubharmonicOn`: a continuous subharmonic function is subharmonic in this
  sense.
* `TauCeti.ESubharmonicOn.subharmonicOn`: on an open set, a continuous real-valued function that is
  subharmonic in this sense is a `TauCeti.SubharmonicOn` function.
* `TauCeti.eSubharmonicOn_coe_iff`: the two notions agree for continuous real-valued functions on
  open sets.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4,
  Theorem-Definition 4.12.
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → EReal} {U V W : Set E}

/-- A function `u : E → EReal` is **subharmonic** on `U`, in the sense of functions with values in
`[-∞, ∞)`, if it is upper semicontinuous on `U`, never `⊤` there, and satisfies the sub-mean-value
inequality on spheres: for every closed ball `closedBall x r ⊆ U` with `0 < r`, the total surface
measure of the unit sphere times `u x` is at most the extended-real integral of `u` over the sphere
of radius `r` about `x`. -/
structure ESubharmonicOn (u : E → EReal) (U : Set E) : Prop where
  /-- A subharmonic function is upper semicontinuous. -/
  upperSemicontinuousOn : UpperSemicontinuousOn u U
  /-- A subharmonic function takes values in `[-∞, ∞)`. -/
  ne_top : ∀ x ∈ U, u x ≠ ⊤
  /-- The sub-mean-value inequality on spheres. -/
  mul_le_erealIntegral_toSphere : ∀ x r, 0 < r → closedBall x r ⊆ U →
    ((volume : Measure E).toSphere.real univ : EReal) * u x ≤
      erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E))

/-- A function subharmonic on a set is subharmonic on every subset. -/
theorem ESubharmonicOn.mono (hu : ESubharmonicOn u U) (hVU : V ⊆ U) : ESubharmonicOn u V :=
  ⟨hu.upperSemicontinuousOn.mono hVU, fun x hx ↦ hu.ne_top x (hVU hx),
    fun x r hr hxr ↦ hu.mul_le_erealIntegral_toSphere x r hr (hxr.trans hVU)⟩

/-- A function agreeing on `U` with a subharmonic function is subharmonic on `U`. -/
theorem ESubharmonicOn.congr {v : E → EReal} (hu : ESubharmonicOn u U) (h : EqOn u v U) :
    ESubharmonicOn v U := by
  refine ⟨fun x hx ↦ UpperSemicontinuousWithinAt.congr_of_eventuallyEq
    (hu.upperSemicontinuousOn x hx) hx (eventuallyEq_nhdsWithin_of_eqOn h),
    fun x hx ↦ h hx ▸ hu.ne_top x hx,
    fun x r hr hxr ↦ ?_⟩
  -- The sphere of radius `r` about `x` lies in `closedBall x r ⊆ U`, where `u = v`.
  have hφ (θ : sphere (0 : E) 1) : x + r • (θ : E) ∈ U :=
    hxr (by simp [norm_smul, abs_of_pos hr])
  rw [← h (hxr (mem_closedBall_self hr.le)), ← funext fun θ ↦ h (hφ θ)]
  exact hu.mul_le_erealIntegral_toSphere x r hr hxr

/-- A constant different from `⊤` is subharmonic. -/
theorem eSubharmonicOn_const {c : EReal} (hc : c ≠ ⊤) : ESubharmonicOn (fun _ : E ↦ c) U :=
  ⟨upperSemicontinuousOn_const, fun _ _ ↦ hc, fun _ _ _ _ ↦ (erealIntegral_const _).ge⟩

/-- The constant `⊥` is subharmonic. -/
theorem eSubharmonicOn_bot : ESubharmonicOn (fun _ : E ↦ (⊥ : EReal)) U :=
  eSubharmonicOn_const bot_ne_top

/-- A function subharmonic on each of two disjoint open sets is subharmonic on their union: a
closed ball in the union is connected, so it lies in one of the two sets. -/
theorem ESubharmonicOn.union_of_isOpen_of_disjoint (hV : ESubharmonicOn u V)
    (hW : ESubharmonicOn u W) (hVo : IsOpen V) (hWo : IsOpen W) (hVW : Disjoint V W) :
    ESubharmonicOn u (V ∪ W) := by
  -- Upper semicontinuity within an open set `S ∋ x` is upper semicontinuity at `x`.
  have husc {S : Set E} (hS : ESubharmonicOn u S) (hSo : IsOpen S) {x : E} (hx : x ∈ S) :
      UpperSemicontinuousWithinAt u (V ∪ W) x := by
    refine upperSemicontinuousWithinAt_iff.2 fun y hy ↦ nhdsWithin_le_nhds ?_
    rw [← hSo.nhdsWithin_eq hx]
    exact upperSemicontinuousWithinAt_iff.1 (hS.upperSemicontinuousOn x hx) y hy
  refine ⟨fun x hx ↦ hx.elim (husc hV hVo) (husc hW hWo),
    fun x hx ↦ hx.elim (hV.ne_top x) (hW.ne_top x), fun x r hr hxr ↦ ?_⟩
  rcases (convex_closedBall x r).isPreconnected.subset_or_subset hVo hWo hVW hxr with h | h
  · exact hV.mul_le_erealIntegral_toSphere x r hr h
  · exact hW.mul_le_erealIntegral_toSphere x r hr h

/-- **Continuous subharmonic functions are subharmonic on spheres.** A function `u : E → ℝ` that is
`TauCeti.SubharmonicOn` on `U` satisfies the sub-mean-value inequality on every sphere whose closed
ball lies in `U`: it lies below the harmonic extension of its values on the sphere, whose value at
the centre is its mean over the sphere. -/
theorem SubharmonicOn.eSubharmonicOn {u : E → ℝ} (hu : SubharmonicOn u U) :
    ESubharmonicOn (fun x ↦ (u x : EReal)) U := by
  refine ⟨(continuous_coe_real_ereal.comp_continuousOn hu.continuousOn).upperSemicontinuousOn,
    fun _ _ ↦ EReal.coe_ne_top _, fun x r hr hxr ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space the unit sphere is empty, and both sides vanish.
    simp [Measure.eq_zero_of_isEmpty]
  have huc : ContinuousOn u (closedBall x r) := hu.continuousOn.mono hxr
  obtain ⟨h, hh, hhc, hhu⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (huc.mono sphere_subset_closedBall)
  have hle : u x ≤ h x := (hu.mono (ball_subset_closedBall.trans hxr)).le_of_le_sphere huc hh hhc
    (fun y hy ↦ (hhu hy).ge) x (mem_closedBall_self hr.le)
  have hφs (θ : sphere (0 : E) 1) : x + r • (θ : E) ∈ sphere x r := by
    simp [norm_smul, abs_of_pos hr]
  rw [erealIntegral_coe (huc.integrable_toSphere_comp_add_smul hr.le),
    integral_congr_ae (ae_of_all _ fun θ ↦ (hhu (hφs θ)).symm),
    hh.integral_toSphere_eq_of_continuousOn hhc hr, smul_eq_mul, ← EReal.coe_mul]
  exact EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonneg_left hle measureReal_nonneg)

/-- **Subharmonic functions on spheres are subharmonic on balls.** On an open set, a continuous
real-valued function satisfying the sub-mean-value inequality on spheres satisfies it on every
small ball, so it is a `TauCeti.SubharmonicOn` function. -/
theorem ESubharmonicOn.subharmonicOn {u : E → ℝ} (hu : ESubharmonicOn (fun x ↦ (u x : EReal)) U)
    (hc : ContinuousOn u U) (hU : IsOpen U) : SubharmonicOn u U := by
  refine ⟨hc, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space `u` is constant on the ball, with value `u x`.
    rw [setAverage_congr_fun measurableSet_ball (g := fun _ ↦ u x)
      (ae_of_all _ fun y _ ↦ congrArg u (Subsingleton.elim y x)),
      setAverage_const (measure_ball_pos _ x hr.1).ne' measure_ball_lt_top.ne]
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hεU
  have huc : ContinuousOn (fun y ↦ u (y + x)) (closedBall (0 : E) r) :=
    (hc.mono hrU).comp (continuous_id.add continuous_const).continuousOn fun y hy ↦ by
      simpa [dist_eq_norm] using hy
  -- The inequality on the spheres of radius `s < r`, as an inequality of real integrals.
  have hsphere : ∀ s ∈ Ioo 0 r, (volume : Measure E).toSphere.real univ * u x ≤
      ∫ θ : sphere (0 : E) 1, u (s • (θ : E) + x) ∂(volume : Measure E).toSphere := by
    intro s hs
    have hsU : closedBall x s ⊆ U := (closedBall_subset_closedBall hs.2.le).trans hrU
    have h := hu.mul_le_erealIntegral_toSphere x s hs.1 hsU
    rw [erealIntegral_coe ((hc.mono hsU).integrable_toSphere_comp_add_smul hs.1.le),
      ← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    simpa [add_comm] using h
  have hpos : 0 < (volume : Measure E).real (ball x r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ x hr.1).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos, Measure.addHaar_real_ball_center,
    setIntegral_ball_eq_setIntegral_ball_zero_add]
  exact mul_le_setIntegral_ball_zero_of_forall_mul_le_integral_toSphere huc hsphere

/-- For continuous real-valued functions on an open set, subharmonicity in the sense of functions
with values in `[-∞, ∞)`, by the sub-mean-value inequality on spheres, agrees with
`TauCeti.SubharmonicOn`, by the sub-mean-value inequality on small balls. -/
theorem eSubharmonicOn_coe_iff {u : E → ℝ} (hc : ContinuousOn u U) (hU : IsOpen U) :
    ESubharmonicOn (fun x ↦ (u x : EReal)) U ↔ SubharmonicOn u U :=
  ⟨fun hu ↦ hu.subharmonicOn hc hU, SubharmonicOn.eSubharmonicOn⟩

end TauCeti
