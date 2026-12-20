/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral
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

The integral of an upper semicontinuous `u` over a sphere is bounded below by every lower bound
for the values at the centre of the harmonic majorants of `u` on that sphere
(`TauCeti.le_erealIntegral_toSphere_of_forall_harmonicOnNhd`): by the mean-value property, those
values are the integrals of the continuous majorants of `u`, whose infimum is the integral of `u`.
With the comparison principle this gives the monotonicity of the sphere means of a subharmonic
function in the radius: a harmonic majorant of `u` on the sphere of radius `r` dominates `u` on the
whole closed ball, so the integral of `u` over each smaller sphere is at most the integral of the
majorant there, which by the mean-value property does not depend on the radius.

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
* `TauCeti.le_erealIntegral_toSphere_of_forall_harmonicOnNhd`: lower bounds for the integral of
  an upper semicontinuous function over a sphere from its harmonic majorants on the sphere.
* `TauCeti.eqOn_sphere_of_mul_le_erealIntegral_toSphere`: the equality case of the
  sub-mean-value inequality against a harmonic majorant on a sphere.
* `UpperSemicontinuousOn.lt_of_lt_sphere_of_frequently_mul_le_erealIntegral_toSphere` and
  `UpperSemicontinuousOn.le_of_le_sphere_of_frequently_mul_le_erealIntegral_toSphere`: the strict
  maximum principle and the comparison principle on a ball, for an upper semicontinuous function
  with the sub-mean-value inequality on small spheres and a harmonic majorant;
  `TauCeti.ESubharmonicOn.le_of_le_sphere` is the comparison principle for a subharmonic function.
* `UpperSemicontinuousOn.eSubharmonicOn_of_frequently_mul_le_erealIntegral_toSphere`: the
  sub-mean-value inequality on the spheres of arbitrarily small radius about each interior point
  suffices for subharmonicity, and
  `TauCeti.eSubharmonicOn_iff_frequently_mul_le_erealIntegral_toSphere` characterizes
  subharmonicity on open sets this way.
* `TauCeti.ESubharmonicOn.erealIntegral_toSphere_le` and
  `TauCeti.ESubharmonicOn.monotoneOn_erealIntegral_toSphere`: the sphere means of a subharmonic
  function are nondecreasing in the radius.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4,
  Theorem-Definition 4.12; the local criterion is its implication e) ⇒ b). The monotonicity of the
  sphere means is part of Theorem 4.18 there.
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

/-! ### Sphere integrals against harmonic majorants -/

/-- **Lower bounds for a sphere integral from harmonic majorants.** Let `u : E → EReal` be upper
semicontinuous on `sphere x r`, `0 < r`, and never `⊤` there. If `a` is at most the total surface
measure of the unit sphere times `h x` for every function `h` harmonic on `ball x r` and
continuous on `closedBall x r` that dominates `u` on the sphere, then `a` is at most the integral
of `u` over the sphere of radius `r` about `x`. The integral is the infimum of the integrals of the
continuous majorants of `u` on the sphere, and by the mean-value property each of these is the
total surface measure times the value at `x` of the harmonic extension of the majorant. -/
theorem le_erealIntegral_toSphere_of_forall_harmonicOnNhd {x : E} {r : ℝ} (hr : 0 < r)
    (hu : UpperSemicontinuousOn u (sphere x r)) (htop : ∀ y ∈ sphere x r, u y ≠ ⊤) {a : EReal}
    (ha : ∀ h : E → ℝ, HarmonicOnNhd h (ball x r) → ContinuousOn h (closedBall x r) →
      (∀ y ∈ sphere x r, u y ≤ h y) →
        a ≤ ((volume : Measure E).toSphere.real univ : EReal) * h x) :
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
  -- The function `h` dominates `u` on the sphere, and `σ h x` is the integral of `g`.
  refine (ha h hh hhc fun z hz ↦ ?_).trans_eq ?_
  · have hθ : r⁻¹ • (z - x) ∈ sphere (0 : E) 1 := by
      simp [norm_smul, abs_of_pos hr, ← dist_eq_norm, mem_sphere.1 hz, hr.ne']
    have hz : x + r • (r⁻¹ • (z - x)) = z := by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
    have h₁ := hhθ ⟨_, hθ⟩
    have h₂ := hg ⟨_, hθ⟩
    simp only [hz] at h₁ h₂
    rwa [h₁]
  · rw [← EReal.coe_mul, ← smul_eq_mul, ← hh.integral_toSphere_eq_of_continuousOn hhc hr]
    simp_rw [hhθ]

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
  -- By the comparison principle on the ball, `u x ≤ h x`.
  have hux : u x ≤ h x :=
    (hu.mono hxr).le_of_le_sphere_of_frequently_mul_le_erealIntegral_toSphere
      (fun y hy ↦ htop y (hxr hy))
      (fun y hy ↦ hmean y (interior_maximal (ball_subset_closedBall.trans hxr) isOpen_ball hy))
      hh hhc hle x (mem_closedBall_self hr.le)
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

/-! ### Monotonicity of the sphere means -/

/-- **The sphere means of a subharmonic function are nondecreasing in the radius.** If `u` is
subharmonic on `U` and `closedBall x r ⊆ U`, then for `0 ≤ s ≤ r` the integral of `u` over the
sphere of radius `s` about `x` is at most its integral over the sphere of radius `r`. For `s = 0`
the former is the total surface measure of the unit sphere times `u x`, and this is the
sub-mean-value inequality. -/
theorem ESubharmonicOn.erealIntegral_toSphere_le (hu : ESubharmonicOn u U) {x : E} {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) (hxr : closedBall x r ⊆ U) :
    erealIntegral (volume : Measure E).toSphere (fun θ ↦ u (x + s • (θ : E))) ≤
      erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space the unit sphere is empty, and both sides vanish.
    simp [Measure.eq_zero_of_isEmpty]
  rcases hsr.eq_or_lt with rfl | hsr
  · exact le_rfl
  have hr : 0 < r := hs.trans_lt hsr
  rcases hs.eq_or_lt with rfl | hs
  · -- At radius `0` this is the sub-mean-value inequality.
    simpa using hu.mul_le_erealIntegral_toSphere x r hr hxr
  refine le_erealIntegral_toSphere_of_forall_harmonicOnNhd hr
    (hu.upperSemicontinuousOn.mono (sphere_subset_closedBall.trans hxr))
    (fun y hy ↦ hu.ne_top y (hxr (sphere_subset_closedBall hy))) fun h hh hhc hle ↦ ?_
  -- A harmonic majorant `h` of `u` on the sphere of radius `r` dominates `u` on the closed ball,
  -- so the integral of `u` over the smaller sphere is at most that of `h`, which is `σ h x`.
  have hle' := (hu.mono (ball_subset_closedBall.trans hxr)).le_of_le_sphere
    (hu.upperSemicontinuousOn.mono hxr) (fun y hy ↦ hu.ne_top y (hxr hy)) hh hhc hle
  have hsub : closedBall x s ⊆ closedBall x r := closedBall_subset_closedBall hsr.le
  have hmem (θ : sphere (0 : E) 1) : x + s • (θ : E) ∈ closedBall x r :=
    hsub (sphere_subset_closedBall (by simp [norm_smul, abs_of_pos hs]))
  calc erealIntegral (volume : Measure E).toSphere (fun θ ↦ u (x + s • (θ : E)))
      ≤ erealIntegral (volume : Measure E).toSphere fun θ ↦ (h (x + s • (θ : E)) : EReal) :=
        erealIntegral_mono fun θ ↦ hle' _ (hmem θ)
    _ = ((volume : Measure E).toSphere.real univ : EReal) * h x := by
        rw [erealIntegral_coe ((hhc.mono hsub).integrable_toSphere_comp_add_smul hs.le),
          (hh.mono (ball_subset_ball hsr.le)).integral_toSphere_eq_of_continuousOn
            (hhc.mono hsub) hs, smul_eq_mul, EReal.coe_mul]

/-- **The sphere means of a subharmonic function are nondecreasing in the radius.** If `u` is
subharmonic on `U` and `closedBall x R ⊆ U`, then the integral of `u` over the sphere of radius
`r` about `x` is monotone in `r ∈ [0, R]`. -/
theorem ESubharmonicOn.monotoneOn_erealIntegral_toSphere (hu : ESubharmonicOn u U) {x : E}
    {R : ℝ} (hxR : closedBall x R ⊆ U) :
    MonotoneOn (fun r : ℝ ↦
      erealIntegral (volume : Measure E).toSphere fun θ ↦ u (x + r • (θ : E))) (Icc 0 R) :=
  fun _ hs _ hr hsr ↦
    hu.erealIntegral_toSphere_le hs.1 hsr ((closedBall_subset_closedBall hr.2).trans hxR)

end TauCeti
