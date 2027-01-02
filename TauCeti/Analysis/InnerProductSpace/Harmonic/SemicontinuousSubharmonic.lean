/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Superharmonic
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MinimumPrinciple
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.SuperMeanValue
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Instances.EReal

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

Subharmonicity is decided by small spheres: an upper semicontinuous function, never `⊤`, that
satisfies the sub-mean-value inequality on the spheres of arbitrarily small radius about each
interior point is subharmonic, and on open sets this characterizes subharmonicity. Such a function
lies below the harmonic functions that dominate it on the boundary sphere of a ball. This rests on
a strict maximum principle: if `u ≤ k` on a closed ball, with `k` harmonic and `u < k` on the
boundary sphere, then at a point of `{u = k}` highest in a fixed direction, `u = k` on every small
sphere about it, because where `u < k` on such a sphere the integral of `u` would be strictly
smaller than that of `k` (`UpperSemicontinuousAt.erealIntegral_lt_integral`). Those spheres
contain higher points of `{u = k}`, which is absurd.

The integration in polar coordinates above, applied to the continuous functions lying above `u` on
a closed ball, gives the sub-mean-value inequality on balls. For the extended-real integral it
follows because, on the compact closed ball, that integral is the infimum of the integrals of the
continuous majorants. Tested against continuous minorants of `-u`, it says that `-u` satisfies the
super-mean-value inequality of `TauCeti.IsSuperharmonicOn`, whose minimum principles then give the
maximum principles for `u`. Upper semicontinuity bounds the sphere means from above near the
centre, so they tend to the value there.

The means of a subharmonic function over the spheres about a point do not decrease as the radius
grows. If `g` is a continuous majorant of `u` on the outer sphere, the harmonic extension of `g`
lies above `u` in the ball by the comparison principle, so the integral of `u` over an inner sphere
is at most that of the harmonic extension, which by the mean-value property is the integral of
`g`; the integral of `u` over the outer sphere is the infimum of these.

The strong maximum principle needs a preconnected domain: on two disjoint nonempty open sets, the
function equal to `0` on one and to `-1` on the other is harmonic, attains its maximum and is not
constant.

## Main declarations

* `TauCeti.ESubharmonicOn`: upper semicontinuous functions `E → EReal`, never `⊤`, with the
  sub-mean-value inequality on spheres.
* `TauCeti.eSubharmonicOn_bot`: the constant `⊥` is subharmonic.
* `TauCeti.ESubharmonicOn.sup`: the maximum of two subharmonic functions is subharmonic.
* `TauCeti.ESubharmonicOn.union_of_isOpen_of_disjoint`: subharmonicity on two disjoint open sets
  gives subharmonicity on their union.
* `TauCeti.SubharmonicOn.eSubharmonicOn`: a continuous subharmonic function is subharmonic in this
  sense.
* `TauCeti.ESubharmonicOn.subharmonicOn`: on an open set, a continuous real-valued function that is
  subharmonic in this sense is a `TauCeti.SubharmonicOn` function.
* `TauCeti.eSubharmonicOn_coe_iff`: the two notions agree for continuous real-valued functions on
  open sets.
* `TauCeti.eqOn_sphere_of_mul_le_erealIntegral_toSphere`: the equality case of the
  sub-mean-value inequality against a harmonic majorant on a sphere.
* `UpperSemicontinuousOn.lt_of_lt_sphere_of_frequently_mul_le_erealIntegral_toSphere` and
  `UpperSemicontinuousOn.le_of_le_sphere_of_frequently_mul_le_erealIntegral_toSphere`: the strict
  maximum principle and the comparison principle on a ball, for an upper semicontinuous function
  with the sub-mean-value inequality on small spheres and a harmonic majorant;
  `TauCeti.ESubharmonicOn.le_of_le_sphere` is the comparison principle for a subharmonic function.
* `TauCeti.le_erealIntegral_toSphere_of_forall_harmonicOnNhd`: a lower bound for the values at the
  centre of the harmonic majorants of `u` on a sphere, times the surface measure of the unit sphere,
  bounds the integral of `u` over that sphere.
* `TauCeti.mul_le_erealIntegral_toSphere_of_forall_le_of_harmonicOnNhd`: an upper semicontinuous
  function, never `⊤` on a sphere, that lies at the centre below every harmonic function dominating
  it on the sphere satisfies the sub-mean-value inequality on that sphere.
* `UpperSemicontinuousOn.eSubharmonicOn_of_frequently_mul_le_erealIntegral_toSphere`: the
  sub-mean-value inequality on the spheres of arbitrarily small radius about each interior point
  suffices for subharmonicity, and
  `TauCeti.eSubharmonicOn_iff_frequently_mul_le_erealIntegral_toSphere` characterizes
  subharmonicity on open sets this way.
* `UpperSemicontinuousOn.eSubharmonicOn_of_frequently_forall_le` and
  `TauCeti.subharmonicOn_of_frequently_forall_le`: a function lying below its harmonic majorants on
  arbitrarily small spheres about each interior point is subharmonic, for upper semicontinuous
  functions with values in `[-∞, ∞)` and for continuous real-valued functions on open sets.
* `TauCeti.subharmonicOn_of_forall_le`: a continuous function on an open set that lies below its
  harmonic majorants on every sphere whose closed ball lies in the set is subharmonic.
* `TauCeti.ESubharmonicOn.mul_le_erealIntegral_ball`: the sub-mean-value inequality on every ball
  whose closure lies in `U`, for the extended-real integral over the ball.
* `TauCeti.ESubharmonicOn.tendsto_erealIntegral_toSphere`: the integrals of `u` over the spheres
  about `x` tend to the surface measure of the unit sphere times `u x` as the radius tends to `0`.
* `TauCeti.ESubharmonicOn.isSuperharmonicOn_neg`: if `u` is finite somewhere on each connected
  component of `U`, then `-u` is a `TauCeti.IsSuperharmonicOn` function.
* `TauCeti.ESubharmonicOn.isSuperharmonicOn_sub`: under the same condition, `f - u` is
  superharmonic for every harmonic function `f`.
* `TauCeti.ESubharmonicOn.eqOn_sub_of_ae_eq`: if `u = f - p` almost everywhere on an open set,
  with `f` harmonic and `p` superharmonic, then `u = f - p` everywhere there.
* `TauCeti.ESubharmonicOn.eqOn_const_of_isMaxOn` and `TauCeti.ESubharmonicOn.le_of_limsup_le`: the
  strong and weak maximum principles.
* `TauCeti.ESubharmonicOn.erealIntegral_toSphere_le_erealIntegral_toSphere` and
  `TauCeti.ESubharmonicOn.monotoneOn_erealIntegral_toSphere`: the means over the spheres about a
  point are nondecreasing in the radius.
* `IsOpen.isPreconnected_iff_forall_eSubharmonicOn_isMaxOn_eqOn_const`: the strong maximum
  principle holds on an open set exactly when it is preconnected.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4,
  Theorem-Definition 4.12 and the maximum principle 4.14; the local criterion is the
  implication e) ⇒ b) of 4.12. The monotonicity of the sphere means is part of
  Theorem 4.18.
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

/-- The pointwise maximum of two subharmonic functions is subharmonic. -/
theorem ESubharmonicOn.sup {v : E → EReal} (hu : ESubharmonicOn u U) (hv : ESubharmonicOn v U) :
    ESubharmonicOn (u ⊔ v) U := by
  refine ⟨hu.upperSemicontinuousOn.sup hv.upperSemicontinuousOn, fun x hx ↦
    (sup_lt_iff.2 ⟨(hu.ne_top x hx).lt_top, (hv.ne_top x hx).lt_top⟩).ne, fun x r hr hxr ↦ ?_⟩
  rcases le_total (u x) (v x) with h | h
  · rw [Pi.sup_apply, sup_eq_right.2 h]
    exact (hv.mul_le_erealIntegral_toSphere x r hr hxr).trans
      (erealIntegral_mono fun _ ↦ le_sup_right)
  · rw [Pi.sup_apply, sup_eq_left.2 h]
    exact (hu.mul_le_erealIntegral_toSphere x r hr hxr).trans
      (erealIntegral_mono fun _ ↦ le_sup_left)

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

/-- The sub-mean-value inequality on balls against continuous majorants: if `u` is subharmonic on
`U`, `closedBall x r ⊆ U` and `ψ` is continuous on the closed ball and lies above `u` there, then
every real lower bound `c` of `u x` satisfies `|B(x, r)| c ≤ ∫_{B(x, r)} ψ`. -/
private theorem ESubharmonicOn.mul_le_setIntegral_ball_of_le (hu : ESubharmonicOn u U)
    {x : E} {r : ℝ} (hr : 0 < r) (hxr : closedBall x r ⊆ U) {ψ : E → ℝ}
    (hψc : ContinuousOn ψ (closedBall x r)) (hψ : ∀ y ∈ closedBall x r, u y ≤ ψ y) {c : ℝ}
    (hc : (c : EReal) ≤ u x) :
    (volume : Measure E).real (ball x r) * c ≤ ∫ y in ball x r, ψ y := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space `ψ` is constant on the ball, with value `ψ x ≥ c`.
    rw [setIntegral_congr_fun measurableSet_ball fun y _ ↦ congrArg ψ (Subsingleton.elim y x),
      setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (EReal.coe_le_coe_iff.1 (hc.trans (hψ x (mem_closedBall_self hr.le)))) measureReal_nonneg
  -- The inequality on the spheres of radius `s < r`, as an inequality of real integrals.
  have hsphere : ∀ s ∈ Ioo 0 r, (volume : Measure E).toSphere.real univ * c ≤
      ∫ θ : sphere (0 : E) 1, ψ (s • (θ : E) + x) ∂(volume : Measure E).toSphere := by
    intro s hs
    have hsr : closedBall x s ⊆ closedBall x r := closedBall_subset_closedBall hs.2.le
    have hmem (θ : sphere (0 : E) 1) : x + s • (θ : E) ∈ closedBall x r :=
      hsr (by simp [dist_eq_norm, norm_smul_of_mem_sphere hs.1.le θ])
    have h := (mul_le_mul_of_nonneg_left hc (EReal.coe_nonneg.2 measureReal_nonneg)).trans
      ((hu.mul_le_erealIntegral_toSphere x s hs.1 (hsr.trans hxr)).trans
        (erealIntegral_mono fun θ ↦ hψ _ (hmem θ)))
    rw [erealIntegral_coe ((hψc.mono hsr).integrable_toSphere_comp_add_smul hs.1.le),
      ← EReal.coe_mul, EReal.coe_le_coe_iff] at h
    simpa [add_comm] using h
  have hψc' : ContinuousOn (fun y ↦ ψ (y + x)) (closedBall (0 : E) r) :=
    hψc.comp (continuous_id.add continuous_const).continuousOn fun y hy ↦ by
      simpa [dist_eq_norm] using hy
  rw [Measure.addHaar_real_ball_center, setIntegral_ball_eq_setIntegral_ball_zero_add]
  exact mul_le_setIntegral_ball_zero_of_forall_mul_le_integral_toSphere hψc' hsphere

/-- **Subharmonic functions on spheres are subharmonic on balls.** On an open set, a continuous
real-valued function satisfying the sub-mean-value inequality on spheres satisfies it on every
small ball, so it is a `TauCeti.SubharmonicOn` function. -/
theorem ESubharmonicOn.subharmonicOn {u : E → ℝ} (hu : ESubharmonicOn (fun x ↦ (u x : EReal)) U)
    (hc : ContinuousOn u U) (hU : IsOpen U) : SubharmonicOn u U := by
  refine ⟨hc, fun x hx ↦ ?_⟩
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hrU : closedBall x r ⊆ U := (closedBall_subset_closedBall hr.2.le).trans hεU
  have hpos : 0 < (volume : Measure E).real (ball x r) := measureReal_ball_pos _ x hr.1
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos]
  exact hu.mul_le_setIntegral_ball_of_le hr.1 hrU (hc.mono hrU) (fun _ _ ↦ le_rfl) le_rfl

/-- For continuous real-valued functions on an open set, subharmonicity in the sense of functions
with values in `[-∞, ∞)`, by the sub-mean-value inequality on spheres, agrees with
`TauCeti.SubharmonicOn`, by the sub-mean-value inequality on small balls. -/
theorem eSubharmonicOn_coe_iff {u : E → ℝ} (hc : ContinuousOn u U) (hU : IsOpen U) :
    ESubharmonicOn (fun x ↦ (u x : EReal)) U ↔ SubharmonicOn u U :=
  ⟨fun hu ↦ hu.subharmonicOn hc hU, SubharmonicOn.eSubharmonicOn⟩

/-! ### The local criterion on small spheres -/

/-- **The equality case of the sub-mean-value inequality on a sphere.** Let `u : E → EReal` be
upper semicontinuous on `sphere z ρ`, `0 < ρ`, and let `k` be harmonic on `ball z ρ` and continuous
on `closedBall z ρ`. If `u ≤ k` on the sphere, `k z ≤ u z`, and `u` satisfies the sub-mean-value
inequality on the sphere, then `u = k` on the sphere. -/
theorem eqOn_sphere_of_mul_le_erealIntegral_toSphere {z : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hu : UpperSemicontinuousOn u (sphere z ρ)) {k : E → ℝ} (hk : HarmonicOnNhd k (ball z ρ))
    (hkc : ContinuousOn k (closedBall z ρ)) (hle : ∀ y ∈ sphere z ρ, u y ≤ k y)
    (hz : (k z : EReal) ≤ u z)
    (hmean : ((volume : Measure E).toSphere.real univ : EReal) * u z ≤
      erealIntegral (volume : Measure E).toSphere fun θ ↦ u (z + ρ • (θ : E))) :
    EqOn u (fun y ↦ (k y : EReal)) (sphere z ρ) := by
  intro y hy
  refine (hle y hy).antisymm (le_of_not_gt fun hlt ↦ ?_)
  have hmem (θ : sphere (0 : E) 1) : z + ρ • (θ : E) ∈ sphere z ρ := by
    simp [norm_smul, abs_of_pos hρ]
  have hθ : ρ⁻¹ • (y - z) ∈ sphere (0 : E) 1 := by
    simp [norm_smul, abs_of_pos hρ, ← dist_eq_norm, mem_sphere.1 hy, hρ.ne']
  have hy' : z + ρ • (ρ⁻¹ • (y - z)) = y := by rw [smul_inv_smul₀ hρ.ne', add_sub_cancel]
  have hint := hkc.integrable_toSphere_comp_add_smul (μ := (volume : Measure E)) hρ.le
  have hfu : UpperSemicontinuous fun θ : sphere (0 : E) 1 ↦ u (z + ρ • (θ : E)) :=
    upperSemicontinuousOn_univ_iff.1 (hu.comp (by fun_prop) fun θ _ ↦ hmem θ)
  have hlt' := (hfu.upperSemicontinuousAt ⟨_, hθ⟩).erealIntegral_lt_integral
    (μ := (volume : Measure E).toSphere) (g := fun θ ↦ k (z + ρ • (θ : E)))
    (hkc.comp_continuous (by fun_prop) fun θ ↦ sphere_subset_closedBall (hmem θ)).continuousAt
    hint (ae_of_all _ fun θ ↦ hle _ (hmem θ)) (by simpa only [hy'] using hlt)
  rw [hk.integral_toSphere_eq_of_continuousOn hkc hρ, smul_eq_mul, EReal.coe_mul] at hlt'
  exact (hmean.trans_lt hlt').not_ge
    (mul_le_mul_of_nonneg_left hz (EReal.coe_nonneg.2 measureReal_nonneg))

/-- **The strict maximum principle on a ball, for the sub-mean-value inequality on small
spheres.** Let `u : E → EReal` be upper semicontinuous on `closedBall c r` and suppose that at every
point `y` of the open ball, `u` satisfies the sub-mean-value inequality on the spheres about `y` of
arbitrarily small radius. If `k` is harmonic on `ball c r`, continuous on `closedBall c r`, `u ≤ k`
on the closed ball and `u < k` on `sphere c r`, then `u < k` on the closed ball. -/
theorem _root_.UpperSemicontinuousOn.lt_of_lt_sphere_of_frequently_mul_le_erealIntegral_toSphere
    [Nontrivial E] {c : E} {r : ℝ} (hu : UpperSemicontinuousOn u (closedBall c r))
    (hmean : ∀ y ∈ ball c r, ∃ᶠ ρ : ℝ in 𝓝[>] 0,
      ((volume : Measure E).toSphere.real univ : EReal) * u y ≤
        erealIntegral (volume : Measure E).toSphere fun θ ↦ u (y + ρ • (θ : E)))
    {k : E → ℝ} (hk : HarmonicOnNhd k (ball c r)) (hkc : ContinuousOn k (closedBall c r))
    (hle : ∀ y ∈ closedBall c r, u y ≤ k y) (hlt : ∀ y ∈ sphere c r, u y < k y) :
    ∀ y ∈ closedBall c r, u y < k y := by
  by_contra! ⟨y, hy, hky⟩
  have hK₀ (z : E) : 0 ≤ u z - k z ↔ (k z : EReal) ≤ u z :=
    EReal.sub_nonneg (.inr (EReal.coe_ne_top _)) (.inr (EReal.coe_ne_bot _))
  -- Fix a unit vector `e`. Among the points of the compact set `K` where `u = k`, take a point
  -- `z₁` maximizing `⟪·, e⟫`; it is not on the sphere, where `u < k`.
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  have hK : IsCompact (closedBall c r ∩ (fun z ↦ u z - k z) ⁻¹' Ici 0) :=
    (hu.ereal_sub_coe hkc).isCompact_inter_preimage_Ici (isCompact_closedBall c r) 0
  obtain ⟨z₁, hz₁K, hz₁max⟩ := hK.exists_isMaxOn ⟨y, hy, (hK₀ y).2 hky⟩
    (f := fun z ↦ ⟪z, e⟫_ℝ) (continuous_id.inner continuous_const).continuousOn
  have hz₁ : (k z₁ : EReal) ≤ u z₁ := (hK₀ z₁).1 hz₁K.2
  have hz₁b : z₁ ∈ ball c r := mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hz₁K.1)
    fun hd ↦ (hlt z₁ (mem_sphere.2 hd)).not_ge hz₁)
  -- On a small sphere about `z₁`, inside the ball, with the sub-mean-value inequality, `u = k`,
  -- so the sphere lies in `K`.
  obtain ⟨ρ, hρmean, hρ⟩ := ((hmean z₁ hz₁b).and_eventually
    (Ioo_mem_nhdsGT (sub_pos.2 (mem_ball.1 hz₁b)))).exists
  have hρb : closedBall z₁ ρ ⊆ ball c r := closedBall_subset_ball' (by linarith [hρ.2])
  have hsph := eqOn_sphere_of_mul_le_erealIntegral_toSphere hρ.1
    (hu.mono (sphere_subset_closedBall.trans (hρb.trans ball_subset_closedBall)))
    (hk.mono (ball_subset_closedBall.trans hρb)) (hkc.mono (hρb.trans ball_subset_closedBall))
    (fun z hz ↦ hle z (ball_subset_closedBall (hρb (sphere_subset_closedBall hz)))) hz₁ hρmean
  -- But the point `z₁ + ρ • e` of that sphere is higher than `z₁` in the direction `e`.
  have hθs : z₁ + ρ • e ∈ sphere z₁ ρ := by simp [norm_smul, abs_of_pos hρ.1, he]
  have hhigh : ⟪z₁, e⟫_ℝ < ⟪z₁ + ρ • e, e⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    linarith [hρ.1]
  exact hhigh.not_ge (hz₁max ⟨ball_subset_closedBall (hρb (sphere_subset_closedBall hθs)),
    (hK₀ _).2 (hsph hθs).ge⟩)

/-- **The comparison principle on a ball, for the sub-mean-value inequality on small spheres.**
Let `u : E → EReal` be upper semicontinuous on `closedBall c r` and never `⊤` there, and suppose
that at every point `y` of the open ball, `u` satisfies the sub-mean-value inequality on the
spheres about `y` of arbitrarily small radius. Then `u` lies below every function harmonic on
`ball c r` and continuous on `closedBall c r` that dominates it on `sphere c r`. -/
theorem _root_.UpperSemicontinuousOn.le_of_le_sphere_of_frequently_mul_le_erealIntegral_toSphere
    [Nontrivial E] {c : E} {r : ℝ} (hu : UpperSemicontinuousOn u (closedBall c r))
    (htop : ∀ y ∈ closedBall c r, u y ≠ ⊤)
    (hmean : ∀ y ∈ ball c r, ∃ᶠ ρ : ℝ in 𝓝[>] 0,
      ((volume : Measure E).toSphere.real univ : EReal) * u y ≤
        erealIntegral (volume : Measure E).toSphere fun θ ↦ u (y + ρ • (θ : E)))
    {h : E → ℝ} (hh : HarmonicOnNhd h (ball c r)) (hhc : ContinuousOn h (closedBall c r))
    (hle : ∀ y ∈ sphere c r, u y ≤ h y) : ∀ y ∈ closedBall c r, u y ≤ h y := by
  intro y hy
  by_contra! hyu
  -- `u - h` attains a maximum `m` on the closed ball, positive since `h y < u y`.
  obtain ⟨z₀, hz₀, hmax⟩ :=
    (hu.ereal_sub_coe hhc).exists_isMaxOn ⟨y, hy⟩ (isCompact_closedBall c r)
  have hpos : 0 < u z₀ - h z₀ := (EReal.sub_pos.2 hyu).trans_le (hmax hy)
  set m := (u z₀ - h z₀).toReal
  have hm : u z₀ - h z₀ = m := (EReal.coe_toReal
    (by simpa [sub_eq_add_neg] using EReal.add_ne_top (htop z₀ hz₀) (by simp))
    (EReal.bot_lt_zero.trans hpos).ne').symm
  have hsub (z : E) : u z - h z ≤ m ↔ u z ≤ ((m + h z : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]
  have hz₀m : ((m + h z₀ : ℝ) : EReal) ≤ u z₀ := by
    rw [EReal.coe_add, ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]
    exact hm.ge
  -- So `u ≤ m + h` on the closed ball, with strict inequality on the sphere. By the strict
  -- maximum principle `u < m + h` on the closed ball, which fails at `z₀`.
  refine (hu.lt_of_lt_sphere_of_frequently_mul_le_erealIntegral_toSphere hmean
    (k := fun z ↦ m + h z) ((harmonicOnNhd_const m).add hh) (continuousOn_const.add hhc)
    (fun z hz ↦ (hsub z).1 (hm ▸ hmax hz)) (fun z hz ↦ (hle z hz).trans_lt ?_) z₀ hz₀).not_ge hz₀m
  exact EReal.coe_lt_coe_iff.2 (by linarith [EReal.coe_pos.1 (hm ▸ hpos)])

/-- A subharmonic function satisfies the sub-mean-value inequality on all small enough spheres
about a point of which its domain is a neighbourhood. -/
theorem ESubharmonicOn.eventually_mul_le_erealIntegral_toSphere (hu : ESubharmonicOn u U)
    {x : E} (hx : U ∈ 𝓝 x) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ((volume : Measure E).toSphere.real univ : EReal) * u x ≤
      erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E)) := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_closedBall_subset hx)]
    with r hr hrU
  exact hu.mul_le_erealIntegral_toSphere x r hr hrU

/-- **The comparison principle on a ball.** A function subharmonic on `ball c r`, upper
semicontinuous on `closedBall c r` and never `⊤` there, lies below every function harmonic on the
open ball and continuous on the closed ball that dominates it on the boundary sphere. -/
theorem ESubharmonicOn.le_of_le_sphere [Nontrivial E] {c : E} {r : ℝ}
    (hu : ESubharmonicOn u (ball c r)) (huc : UpperSemicontinuousOn u (closedBall c r))
    (htop : ∀ y ∈ closedBall c r, u y ≠ ⊤) {h : E → ℝ} (hh : HarmonicOnNhd h (ball c r))
    (hhc : ContinuousOn h (closedBall c r)) (hle : ∀ y ∈ sphere c r, u y ≤ h y) :
    ∀ y ∈ closedBall c r, u y ≤ h y :=
  huc.le_of_le_sphere_of_frequently_mul_le_erealIntegral_toSphere htop
    (fun _ hy ↦ (hu.eventually_mul_le_erealIntegral_toSphere
      (isOpen_ball.mem_nhds hy)).frequently) hh hhc hle

/-- **Lower bounds for sphere integrals through harmonic majorants.** Let `u : E → EReal` be upper
semicontinuous on `sphere x r`, `0 < r`, and never `⊤` there. If `a` is at most the total surface
measure of the unit sphere times `h x` for every function `h` harmonic on `ball x r`, continuous on
`closedBall x r` and dominating `u` on the sphere, then `a` is at most the integral of `u` over the
sphere of radius `r` about `x`. -/
theorem le_erealIntegral_toSphere_of_forall_harmonicOnNhd {x : E} {r : ℝ} (hr : 0 < r)
    (hu : UpperSemicontinuousOn u (sphere x r)) (htop : ∀ y ∈ sphere x r, u y ≠ ⊤) {a : EReal}
    (ha : ∀ h : E → ℝ, HarmonicOnNhd h (ball x r) → ContinuousOn h (closedBall x r) →
      (∀ y ∈ sphere x r, u y ≤ h y) →
        a ≤ (((volume : Measure E).toSphere.real univ * h x : ℝ) : EReal)) :
    a ≤ erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E)) := by
  have hmem (θ : sphere (0 : E) 1) : x + r • (θ : E) ∈ sphere x r := by
    simp [norm_smul, abs_of_pos hr]
  have hf : UpperSemicontinuous fun θ : sphere (0 : E) 1 ↦ u (x + r • (θ : E)) :=
    upperSemicontinuousOn_univ_iff.1 (hu.comp (by fun_prop) fun θ _ ↦ hmem θ)
  -- The integral over the sphere is the infimum of the integrals of the continuous majorants `g`.
  rw [hf.erealIntegral_eq_iInf_integral fun θ ↦ htop _ (hmem θ)]
  refine le_iInf₂ fun g hg ↦ ?_
  -- Let `h` be harmonic in the ball, with the values of `g` on the sphere.
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq isClosed_sphere g
  obtain ⟨h, hh, hhc, hhs⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
    (c := x) (r := r) (g := fun z ↦ G (r⁻¹ • (z - x))) (by fun_prop)
  have hhθ (θ : sphere (0 : E) 1) : h (x + r • (θ : E)) = g θ := by
    simp only [hhs (hmem θ), add_sub_cancel_left, inv_smul_smul₀ hr.ne', ← hG,
      ContinuousMap.restrict_apply]
  -- Then `h` dominates `u` on the sphere, and `σ h x` is the integral of `g`.
  refine (ha h hh hhc fun z hz ↦ ?_).trans_eq ?_
  · have hθ : r⁻¹ • (z - x) ∈ sphere (0 : E) 1 := by
      simp [norm_smul, abs_of_pos hr, ← dist_eq_norm, mem_sphere.1 hz, hr.ne']
    have hz : x + r • (r⁻¹ • (z - x)) = z := by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    have h₁ := hhθ ⟨_, hθ⟩
    have h₂ := hg ⟨_, hθ⟩
    simp only [hz] at h₁ h₂
    rwa [h₁]
  · rw [← smul_eq_mul, ← hh.integral_toSphere_eq_of_continuousOn hhc hr]
    simp_rw [hhθ]

/-- **The sub-mean-value inequality on a sphere from harmonic majorants.** Let `u : E → EReal` be
upper semicontinuous on `sphere x r`, `0 < r`, and never `⊤` there. If `u x ≤ h x` for every
function `h` harmonic on `ball x r` and continuous on `closedBall x r` that dominates `u` on the
sphere, then `u` satisfies the sub-mean-value inequality on the sphere of radius `r` about `x`. -/
theorem mul_le_erealIntegral_toSphere_of_forall_le_of_harmonicOnNhd {x : E} {r : ℝ} (hr : 0 < r)
    (hu : UpperSemicontinuousOn u (sphere x r)) (htop : ∀ y ∈ sphere x r, u y ≠ ⊤)
    (hcomp : ∀ h : E → ℝ, HarmonicOnNhd h (ball x r) → ContinuousOn h (closedBall x r) →
      (∀ y ∈ sphere x r, u y ≤ h y) → u x ≤ h x) :
    ((volume : Measure E).toSphere.real univ : EReal) * u x ≤
      erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E)) :=
  le_erealIntegral_toSphere_of_forall_harmonicOnNhd hr hu htop fun h hh hhc hle ↦ by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (hcomp h hh hhc hle) (EReal.coe_nonneg.2 measureReal_nonneg)

/-- **The local criterion for subharmonicity on spheres.** An upper semicontinuous function
`u : E → EReal`, never `⊤` on `U`, that satisfies at every interior point `x` of `U` the
sub-mean-value inequality on the spheres about `x` of arbitrarily small radius, is subharmonic on
`U`. -/
theorem _root_.UpperSemicontinuousOn.eSubharmonicOn_of_frequently_mul_le_erealIntegral_toSphere
    (hu : UpperSemicontinuousOn u U) (htop : ∀ x ∈ U, u x ≠ ⊤)
    (hmean : ∀ x ∈ interior U, ∃ᶠ r : ℝ in 𝓝[>] 0,
      ((volume : Measure E).toSphere.real univ : EReal) * u x ≤
        erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E))) :
    ESubharmonicOn u U := by
  refine ⟨hu, htop, fun x r hr hxr ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space the unit sphere is empty, and both sides vanish.
    simp [Measure.eq_zero_of_isEmpty]
  refine le_erealIntegral_toSphere_of_forall_harmonicOnNhd hr
    (hu.mono (sphere_subset_closedBall.trans hxr))
    (fun y hy ↦ htop y (hxr (sphere_subset_closedBall hy))) fun h hh hhc hle ↦ ?_
  -- A harmonic majorant `h` of `u` on the sphere dominates `u` at the centre.
  have hux : u x ≤ h x :=
    (hu.mono hxr).le_of_le_sphere_of_frequently_mul_le_erealIntegral_toSphere
      (fun y hy ↦ htop y (hxr hy))
      (fun y hy ↦ hmean y (interior_maximal (ball_subset_closedBall.trans hxr) isOpen_ball hy))
      hh hhc hle x (mem_closedBall_self hr.le)
  rw [EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left hux (EReal.coe_nonneg.2 measureReal_nonneg)

/-- On an open set, a function is subharmonic exactly when it is upper semicontinuous, never `⊤`,
and satisfies at every point the sub-mean-value inequality on the spheres of arbitrarily small
radius. -/
theorem eSubharmonicOn_iff_frequently_mul_le_erealIntegral_toSphere (hU : IsOpen U) :
    ESubharmonicOn u U ↔ UpperSemicontinuousOn u U ∧ (∀ x ∈ U, u x ≠ ⊤) ∧
      ∀ x ∈ U, ∃ᶠ r : ℝ in 𝓝[>] 0, ((volume : Measure E).toSphere.real univ : EReal) * u x ≤
        erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E)) :=
  ⟨fun hu ↦ ⟨hu.upperSemicontinuousOn, hu.ne_top, fun _ hx ↦
      (hu.eventually_mul_le_erealIntegral_toSphere (hU.mem_nhds hx)).frequently⟩,
    fun ⟨hu, htop, hmean⟩ ↦ hu.eSubharmonicOn_of_frequently_mul_le_erealIntegral_toSphere htop
      fun x hx ↦ hmean x (interior_subset hx)⟩

/-- **Subharmonicity from the comparison principle on small balls.** An upper semicontinuous
function `u : E → EReal`, never `⊤` on `U`, that at every interior point `x` of `U` and for
arbitrarily small `r > 0` lies at `x` below every function harmonic on `ball x r`, continuous on
`closedBall x r` and dominating it on `sphere x r`, is subharmonic on `U`. This is the converse of
`TauCeti.ESubharmonicOn.le_of_le_sphere`. -/
theorem _root_.UpperSemicontinuousOn.eSubharmonicOn_of_frequently_forall_le
    (hu : UpperSemicontinuousOn u U) (htop : ∀ x ∈ U, u x ≠ ⊤)
    (h : ∀ x ∈ interior U, ∃ᶠ r in 𝓝[>] (0 : ℝ), ∀ k : E → ℝ, HarmonicOnNhd k (ball x r) →
      ContinuousOn k (closedBall x r) → (∀ y ∈ sphere x r, u y ≤ k y) → u x ≤ k x) :
    ESubharmonicOn u U := by
  refine hu.eSubharmonicOn_of_frequently_mul_le_erealIntegral_toSphere htop fun x hx ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  refine ((h x hx).and_eventually (Ioo_mem_nhdsGT hε)).mono fun r ⟨hr, hrε⟩ ↦ ?_
  have hsU : sphere x r ⊆ U :=
    sphere_subset_closedBall.trans ((closedBall_subset_closedBall hrε.2.le).trans hεU)
  exact mul_le_erealIntegral_toSphere_of_forall_le_of_harmonicOnNhd hrε.1 (hu.mono hsU)
    (fun y hy ↦ htop y (hsU hy)) hr

/-- **Subharmonicity from the comparison principle on small balls**, for continuous real-valued
functions. A function continuous on an open set `U` that, at every `x ∈ U` and for arbitrarily small
`r > 0`, lies at `x` below every function harmonic on `ball x r`, continuous on `closedBall x r` and
dominating it on `sphere x r`, is subharmonic on `U`. This is the converse of
`TauCeti.SubharmonicOn.le_of_le_sphere`. Unlike the sub-mean-value inequality, the hypothesis
involves no averages, only comparison with harmonic functions. -/
theorem subharmonicOn_of_frequently_forall_le {u : E → ℝ} (hc : ContinuousOn u U) (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ᶠ r in 𝓝[>] (0 : ℝ), ∀ k : E → ℝ, HarmonicOnNhd k (ball x r) →
      ContinuousOn k (closedBall x r) → (∀ y ∈ sphere x r, u y ≤ k y) → u x ≤ k x) :
    SubharmonicOn u U := by
  have husc : UpperSemicontinuousOn (fun x ↦ (u x : EReal)) U :=
    (continuous_coe_real_ereal.comp_continuousOn hc).upperSemicontinuousOn
  refine (husc.eSubharmonicOn_of_frequently_forall_le (fun _ _ ↦ EReal.coe_ne_top _)
    fun x hx ↦ (h x (interior_subset hx)).mono fun r hr k hk hkc hle ↦ ?_).subharmonicOn hc hU
  exact EReal.coe_le_coe_iff.2 (hr k hk hkc fun y hy ↦ EReal.coe_le_coe_iff.1 (hle y hy))

/-- **Subharmonicity from the comparison principle on closed balls.** A function continuous on an
open set `U` that, for every closed ball `closedBall x r ⊆ U` with `0 < r`, lies at `x` below every
function harmonic on `ball x r`, continuous on `closedBall x r` and dominating it on `sphere x r`,
is subharmonic on `U`. This is the form of the definition of subharmonic functions by the
comparison principle, and the converse of `TauCeti.SubharmonicOn.le_of_le_sphere`. -/
theorem subharmonicOn_of_forall_le {u : E → ℝ} (hc : ContinuousOn u U) (hU : IsOpen U)
    (h : ∀ x r, 0 < r → closedBall x r ⊆ U → ∀ k : E → ℝ, HarmonicOnNhd k (ball x r) →
      ContinuousOn k (closedBall x r) → (∀ y ∈ sphere x r, u y ≤ k y) → u x ≤ k x) :
    SubharmonicOn u U := by
  refine subharmonicOn_of_frequently_forall_le hc hU fun x hx ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  exact h x r hr.1 ((closedBall_subset_closedBall hr.2.le).trans hεU)

section MeanValue

variable {x : E} {r : ℝ}

/-- At the centre of a closed ball in `U`, a value of `u` other than `⊥` is real. -/
private theorem ESubharmonicOn.coe_toReal_of_ne_bot (hu : ESubharmonicOn u U) (hr : 0 < r)
    (hxr : closedBall x r ⊆ U) (hx : u x ≠ ⊥) : ((u x).toReal : EReal) = u x :=
  EReal.coe_toReal (hu.ne_top x (hxr (mem_closedBall_self hr.le))) hx

/-- **The sub-mean-value inequality on balls.** If `u` is subharmonic on `U` and
`closedBall x r ⊆ U`, then the measure of the ball `B(x, r)` times `u x` is at most the
extended-real integral of `u` over the ball, which is `-∞` exactly when the negative part of `u`
has infinite integral there. -/
theorem ESubharmonicOn.mul_le_erealIntegral_ball (hu : ESubharmonicOn u U) (hr : 0 < r)
    (hxr : closedBall x r ⊆ U) :
    ((volume : Measure E).real (ball x r) : EReal) * u x ≤
      erealIntegral ((volume : Measure E).restrict (ball x r)) u := by
  have hpos : 0 < (volume : Measure E).real (ball x r) := measureReal_ball_pos _ x hr
  rcases eq_or_ne (u x) ⊥ with hx | hx
  · simp [hx, EReal.coe_mul_bot_of_pos hpos]
  have hc := (hu.coe_toReal_of_ne_bot hr hxr hx).symm
  -- The integral over the ball is that of the restriction of `u` to the compact closed ball,
  -- which is the infimum of the integrals of its continuous majorants.
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall x r)
  have := isFiniteMeasure_restrict.2 (measure_ball_lt_top (μ := (volume : Measure E))
    (x := x) (r := r)).ne
  let ν : Measure (closedBall x r) := ((volume : Measure E).restrict (ball x r)).comap Subtype.val
  have hres : ((volume : Measure E).restrict (ball x r)).restrict (closedBall x r) =
      (volume : Measure E).restrict (ball x r) := by
    rw [Measure.restrict_restrict measurableSet_closedBall,
      inter_eq_right.2 ball_subset_closedBall]
  have hK : erealIntegral ((volume : Measure E).restrict (ball x r)) u =
      erealIntegral ν fun y ↦ u y := by
    simp only [erealIntegral_def, ν, lintegral_subtype_comap measurableSet_closedBall
      (fun y ↦ (u y).toENNReal), lintegral_subtype_comap measurableSet_closedBall
      (fun y ↦ (-u y).toENNReal), hres]
  have husc : UpperSemicontinuous fun y : closedBall x r ↦ u y :=
    upperSemicontinuous_restrict_iff.2 (hu.upperSemicontinuousOn.mono hxr)
  rw [hK, husc.erealIntegral_eq_iInf_integral fun y ↦ hu.ne_top y (hxr y.property), hc,
    ← EReal.coe_mul]
  refine le_iInf₂ fun g hg ↦ EReal.coe_le_coe_iff.2 ?_
  obtain ⟨φ, hφ⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall g
  have hφg (y : closedBall x r) : φ y = g y := DFunLike.congr_fun hφ y
  rw [integral_congr_ae (ae_of_all _ fun y ↦ (hφg y).symm),
    integral_subtype_comap measurableSet_closedBall φ, hres]
  exact hu.mul_le_setIntegral_ball_of_le hr hxr φ.continuous.continuousOn
    (fun y hy ↦ (hφg ⟨y, hy⟩).symm ▸ hg ⟨y, hy⟩) hc.ge

/-- **The super-mean-value inequality for `-u`.** If `u` is subharmonic on `U` and
`closedBall x r ⊆ U`, then the ball mean `TauCeti.ballMean` of `-u` over `B(x, r)`, the supremum
of the averages of its continuous minorants, is at most `-u x`. -/
theorem ESubharmonicOn.ballMean_neg_le (hu : ESubharmonicOn u U) (hr : 0 < r)
    (hxr : closedBall x r ⊆ U) : ballMean (-u) x r ≤ -u x := by
  refine ballMean_le fun φ hφ ↦ ?_
  rcases eq_or_ne (u x) ⊥ with hx | hx
  · simp [hx]
  have hc := (hu.coe_toReal_of_ne_bot hr hxr hx).symm
  have hpos : 0 < (volume : Measure E).real (ball x r) := measureReal_ball_pos _ x hr
  have h := hu.mul_le_setIntegral_ball_of_le hr hxr (ψ := fun y ↦ -φ y)
    φ.continuous.neg.continuousOn (fun y hy ↦ EReal.le_neg_of_le_neg (hφ y hy)) hc.ge
  rw [integral_neg] at h
  rw [hc, ← EReal.coe_neg, EReal.coe_le_coe_iff, setAverage_eq, smul_eq_mul,
    inv_mul_le_iff₀ hpos]
  linarith

/-- At an interior point of `U`, the ball means of `-u` satisfy the super-mean-value inequality
for all sufficiently small positive radii. -/
private theorem ESubharmonicOn.eventually_ballMean_neg_le (hu : ESubharmonicOn u U)
    (hx : U ∈ 𝓝 x) : ∀ᶠ r in 𝓝[>] 0, ballMean (-u) x r ≤ -u x := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_closedBall_subset hx)]
    with r hr hsub
  exact hu.ballMean_neg_le hr hsub

/-- **Subharmonic and superharmonic functions.** If `u` is subharmonic on `U` and finite somewhere
on each connected component of `U`, then `-u` is superharmonic on `U` in the sense of
`TauCeti.IsSuperharmonicOn`, which tests the mean-value inequality on balls by continuous
minorants. -/
theorem ESubharmonicOn.isSuperharmonicOn_neg (hu : ESubharmonicOn u U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) : IsSuperharmonicOn (-u) U where
  lowerSemicontinuousOn := hu.upperSemicontinuousOn.ereal_neg
  ne_bot x hx := by simpa [EReal.neg_eq_bot_iff] using hu.ne_top x hx
  ballMean_le _ _ hr hsub := hu.ballMean_neg_le hr hsub
  exists_ne_top x hx := by
    obtain ⟨y, hy, hfin⟩ := hfin x hx
    exact ⟨y, hy, by simpa [EReal.neg_eq_top_iff] using hfin⟩

/-- **Harmonic minus subharmonic is superharmonic.** If `f` is harmonic near every point of an
open set `U`, and `u` is subharmonic on `U` and finite somewhere on each connected component of
`U`, then `f - u` is superharmonic on `U`. -/
theorem ESubharmonicOn.isSuperharmonicOn_sub {f : E → ℝ} (hu : ESubharmonicOn u U)
    (hf : HarmonicOnNhd f U) (hU : IsOpen U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) :
    IsSuperharmonicOn (fun x ↦ (f x : EReal) - u x) U :=
  (hf.isSuperharmonicOn.add (hu.isSuperharmonicOn_neg hfin) hU).congr fun _ _ ↦
    (sub_eq_add_neg _ _).symm

/-- **Harmonic minus superharmonic, almost everywhere and everywhere.** Let `u` be subharmonic on
an open set `U`, `f` harmonic near every point of `U` and `p` superharmonic on `U`. If
`u = f - p` almost everywhere on `U`, then `u = f - p` at every point of `U`, including the points
where `u = ⊥` and `p = ⊤`. Both `f - u` and `p` are superharmonic, and superharmonic functions
equal almost everywhere are equal (`TauCeti.IsSuperharmonicOn.eqOn_of_ae_eq`). This is how a
Riesz decomposition of `u` proved almost everywhere holds at every point. -/
theorem ESubharmonicOn.eqOn_sub_of_ae_eq {f : E → ℝ} {p : E → EReal} (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hf : HarmonicOnNhd f U) (hp : IsSuperharmonicOn p U)
    (hae : ∀ᵐ x, x ∈ U → u x = f x - p x) : EqOn u (fun x ↦ (f x : EReal) - p x) U := by
  -- For `a` real and `b ≠ ⊤`, `a - (a - b) = b`, also when `b = ⊥`.
  have hsub (a : ℝ) {b : EReal} (hb : b ≠ ⊤) : (a : EReal) - ((a : EReal) - b) = b := by
    induction b using EReal.rec with
    | bot => simp
    | coe t => norm_cast; ring
    | top => exact absurd rfl hb
  -- Almost everywhere on `U`, `p` is finite.
  have hae' : ∀ᵐ x ∂volume.restrict U, x ∈ U ∧ u x = f x - p x ∧ p x ≠ ⊤ :=
    (ae_restrict_mem hU.measurableSet).and
      (((ae_restrict_iff' hU.measurableSet).2 hae).and (hp.ae_ne_top hU))
  -- So `u` is finite somewhere on each connected component of `U`, an open nonempty set.
  have hfin (x : E) (hx : x ∈ U) : ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥ := by
    have hC : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
    have : (ae (volume.restrict (connectedComponentIn U x))).NeBot :=
      ae_restrict_neBot.2 (hC.measure_ne_zero volume ⟨x, mem_connectedComponentIn hx⟩)
    obtain ⟨y, hy, -, hyu, hyp⟩ := ((ae_restrict_mem hC.measurableSet).and
      (ae_restrict_of_ae_restrict_of_subset (connectedComponentIn_subset U x) hae')).exists
    refine ⟨y, hy, ?_⟩
    rw [hyu]
    generalize p y = b at hyp
    induction b using EReal.rec with
    | bot => simp
    | coe t => exact_mod_cast EReal.coe_ne_bot (f y - t)
    | top => exact absurd rfl hyp
  have heq := (hu.isSuperharmonicOn_sub hf hU hfin).eqOn_of_ae_eq hp hU
    (hae'.mono fun x ⟨_, hxu, hxp⟩ ↦ by dsimp only; rw [hxu]; exact hsub _ hxp)
  intro x hx
  dsimp only
  rw [← heq hx, hsub _ (hu.ne_top x hx)]

/-- **Strong maximum principle.** A subharmonic function attaining its maximum on a preconnected
open set is constant there. -/
theorem ESubharmonicOn.eqOn_const_of_isMaxOn (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hconn : IsPreconnected U) {a : E} (ha : a ∈ U) (hmax : IsMaxOn u U a) :
    EqOn u (Function.const E (u a)) U := by
  rcases eq_or_ne (u a) ⊥ with hbot | hbot
  · exact fun y hy ↦ by rw [Function.const_apply, hbot, ← le_bot_iff, ← hbot]; exact hmax hy
  have hs := hu.isSuperharmonicOn_neg fun x hx ↦
    ⟨a, hconn.subset_connectedComponentIn hx subset_rfl ha, hbot⟩
  have h := hs.eqOn_const_of_isMinOn hU hconn ha fun y hy ↦ EReal.neg_le_neg_iff.2 (hmax hy)
  exact fun y hy ↦ neg_injective (h hy)

/-- The strong maximum principle characterizes preconnected open sets: an open set is
preconnected exactly when every subharmonic function on it that attains its maximum is constant
there. -/
theorem _root_.IsOpen.isPreconnected_iff_forall_eSubharmonicOn_isMaxOn_eqOn_const
    (hU : IsOpen U) :
    IsPreconnected U ↔ ∀ u : E → EReal, ESubharmonicOn u U → ∀ a ∈ U,
      IsMaxOn u U a → EqOn u (Function.const E (u a)) U := by
  refine ⟨fun hconn u hu a ha hmax ↦ hu.eqOn_const_of_isMaxOn hU hconn ha hmax, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨V, W, hV, hW, ⟨a, haV⟩, ⟨b, hbW⟩, hVW, rfl⟩ := hU.not_isPreconnected_iff.1 hnot
  let f : E → ℝ := W.indicator fun _ ↦ -1
  have hu : ESubharmonicOn (fun x ↦ (f x : EReal)) (V ∪ W) :=
    (harmonicOnNhd_indicator_const hV hW hVW (-1)).subharmonicOn.eSubharmonicOn
  have hfa : f a = 0 := indicator_of_notMem (hVW.notMem_of_mem_left haV) _
  have hmax : IsMaxOn (fun x ↦ (f x : EReal)) (V ∪ W) a := fun x _ ↦
    EReal.coe_le_coe_iff.2 (hfa ▸ indicator_nonpos (fun _ _ ↦ neg_nonpos.2 zero_le_one) x)
  have hb := h _ hu a (.inl haV) hmax (.inr hbW)
  simp [f, hbW, hfa] at hb

/-- **Weak maximum principle.** On an open subset `U` of a nontrivial space, a subharmonic
function is bounded above by any common upper bound for its upper limits along `U` at the
frontier and, for an unbounded `U`, at infinity. -/
theorem ESubharmonicOn.le_of_limsup_le [Nontrivial E] (hu : ESubharmonicOn u U) (hU : IsOpen U)
    {c : EReal} (hbd : ∀ y ∈ frontier U, limsup u (𝓝[U] y) ≤ c)
    (hinf : ¬ Bornology.IsBounded U → limsup u (cocompact E ⊓ 𝓟 U) ≤ c) :
    ∀ x ∈ U, u x ≤ c := by
  have h := le_of_ballMean_le_of_le_liminf (μ := volume) hU hu.upperSemicontinuousOn.ereal_neg
    (fun x hx ↦ by simpa [EReal.neg_eq_bot_iff] using hu.ne_top x hx)
    (fun x hx ↦ (hu.eventually_ballMean_neg_le (hU.mem_nhds hx)).frequently) (c := -c)
    (fun y hy ↦ by rw [EReal.liminf_neg]; exact EReal.neg_le_neg_iff.2 (hbd y hy))
    fun hb ↦ by rw [EReal.liminf_neg]; exact EReal.neg_le_neg_iff.2 (hinf hb)
  exact fun x hx ↦ EReal.neg_le_neg_iff.1 (h x hx)

/-- **The sphere means tend to the value at the centre.** If `u` is subharmonic on a
neighbourhood of `x`, then the integral of `u` over the sphere of radius `r` about `x` tends, as
`r → 0⁺`, to the total surface measure of the unit sphere times `u x`, also when `u x = -∞`. -/
theorem ESubharmonicOn.tendsto_erealIntegral_toSphere (hu : ESubharmonicOn u U) (hx : U ∈ 𝓝 x) :
    Tendsto (fun r : ℝ ↦ erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E)))
      (𝓝[>] 0) (𝓝 (((volume : Measure E).toSphere.real univ : EReal) * u x)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space the unit sphere is empty, and every term vanishes.
    simp [Measure.eq_zero_of_isEmpty, erealIntegral_zero_measure]
  set σ : ℝ := (volume : Measure E).toSphere.real univ
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_closedBall_subset hx)]
      with r hr hsub
    exact ha.trans_le (hu.mul_le_erealIntegral_toSphere x r hr hsub)
  -- Choose a real `c > u x` with `σ c < b`, by continuity of multiplication by `σ > 0` at `u x`.
  have hσ : (σ : EReal) ≠ 0 := EReal.coe_ne_zero.2 (volume : Measure E).toSphere_real_univ_pos.ne'
  have hcont : ContinuousAt (fun t : EReal ↦ (σ : EReal) * t) (u x) :=
    (EReal.continuousAt_mul (p := ((σ : EReal), u x)) (.inl hσ) (.inl hσ)
      (.inl (EReal.coe_ne_bot σ)) (.inl (EReal.coe_ne_top σ))).comp (by fun_prop)
  obtain ⟨c', hxc', hc'⟩ := exists_Ico_subset_of_mem_nhds (hcont.preimage_mem_nhds
    (Iio_mem_nhds hb)) ⟨⊤, (hu.ne_top x (mem_of_mem_nhds hx)).lt_top⟩
  obtain ⟨c, hxc, hcc'⟩ := EReal.exists_between_coe_real hxc'
  have hcb : (σ : EReal) * c < b := hc' ⟨hxc.le, hcc'⟩
  have hev := hu.upperSemicontinuousOn x (mem_of_mem_nhds hx) c hxc
  rw [nhdsWithin_eq_nhds.2 hx] at hev
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_closedBall_subset hev)] with r hr hsub
  refine lt_of_le_of_lt ?_ hcb
  calc erealIntegral (volume : Measure E).toSphere (fun θ ↦ u (x + r • (θ : E)))
      ≤ erealIntegral (volume : Measure E).toSphere (fun _ ↦ (c : EReal)) :=
        erealIntegral_mono fun θ ↦ (hsub (by
          simp [dist_eq_norm, norm_smul_of_mem_sphere (le_of_lt hr) θ])).le
    _ = (σ : EReal) * c := erealIntegral_const _

end MeanValue

/-! ### Monotonicity of the sphere means -/

/-- **The sphere means do not decrease with the radius.** If `u` is subharmonic on `U` and
`closedBall x R ⊆ U`, then for `0 ≤ r ≤ R` the integral of `u` over the sphere of radius `r` about
`x` is at most its integral over the sphere of radius `R`. For `r = 0` the left side is the total
surface measure of the unit sphere times `u x`, and this is the sub-mean-value inequality. -/
theorem ESubharmonicOn.erealIntegral_toSphere_le_erealIntegral_toSphere
    (hu : ESubharmonicOn u U) {x : E} {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R)
    (hxR : closedBall x R ⊆ U) :
    erealIntegral (volume : Measure E).toSphere (fun θ ↦ u (x + r • (θ : E))) ≤
      erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + R • (θ : E)) := by
  rcases hrR.eq_or_lt with rfl | hrR
  · exact le_rfl
  have hR : 0 < R := hr.trans_lt hrR
  rcases hr.eq_or_lt with rfl | hr
  · simpa using hu.mul_le_erealIntegral_toSphere x R hR hxR
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space the unit sphere is empty, and both sides vanish.
    simp [Measure.eq_zero_of_isEmpty]
  refine le_erealIntegral_toSphere_of_forall_harmonicOnNhd hR
    (hu.upperSemicontinuousOn.mono (sphere_subset_closedBall.trans hxR))
    (fun y hy ↦ hu.ne_top y (hxR (sphere_subset_closedBall hy))) fun h hh hhc hle ↦ ?_
  -- A harmonic majorant `h` of `u` on the outer sphere lies above `u` on the closed ball by the
  -- comparison principle, and its integral over the inner sphere is `σ h x`.
  have huh : ∀ y ∈ closedBall x R, u y ≤ h y :=
    (hu.mono (ball_subset_closedBall.trans hxR)).le_of_le_sphere
      (hu.upperSemicontinuousOn.mono hxR) (fun y hy ↦ hu.ne_top y (hxR hy)) hh hhc hle
  have hrc : closedBall x r ⊆ closedBall x R := closedBall_subset_closedBall hrR.le
  calc erealIntegral (volume : Measure E).toSphere (fun θ ↦ u (x + r • (θ : E)))
      ≤ erealIntegral (volume : Measure E).toSphere fun θ ↦ (h (x + r • (θ : E)) : EReal) :=
        erealIntegral_mono fun θ ↦ huh _ (hrc (by simp [norm_smul, abs_of_pos hr]))
    _ = (((volume : Measure E).toSphere.real univ * h x : ℝ) : EReal) := by
        rw [erealIntegral_coe ((hhc.mono hrc).integrable_toSphere_comp_add_smul hr.le),
          (hh.mono (ball_subset_ball hrR.le)).integral_toSphere_eq_of_continuousOn
            (hhc.mono hrc) hr, smul_eq_mul]

/-- **The sphere means are nondecreasing in the radius.** If `u` is subharmonic on `U` and
`closedBall x R ⊆ U`, then the integral of `u` over the sphere of radius `r` about `x` is a
nondecreasing function of `r ∈ [0, R]`. -/
theorem ESubharmonicOn.monotoneOn_erealIntegral_toSphere (hu : ESubharmonicOn u U) {x : E}
    {R : ℝ} (hxR : closedBall x R ⊆ U) :
    MonotoneOn (fun r ↦ erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E)))
      (Icc 0 R) :=
  fun _ hr _ hr' hrr' ↦
    hu.erealIntegral_toSphere_le_erealIntegral_toSphere hr.1 hrr'
      ((closedBall_subset_closedBall hr'.2).trans hxR)

end TauCeti
