/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Flow
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Reparam
import TauCeti.Geometry.Manifold.VectorField.Regularity
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Rescaling and splicing adapted pseudo-gradients

A field adapted to `f` can be changed locally, as long as it stays smooth, keeps decreasing `f` at
the regular points, and is not changed near the critical points. This file gives the two changes
used to modify an adapted pseudo-gradient near a regular level.

* **Normalizing.** Off the critical points an adapted pseudo-gradient can be multiplied by a
  positive smooth function so that `df(X) = -1` on a given closed set
  (`TauCeti.IsAdaptedPseudoGradient.exists_mvfderiv_eq_neg_one`).
* **Splicing.** Two fields adapted to `f` which agree near a level `f⁻¹(c)` can be spliced there:
  the field equal to one of them below the level and to the other above it is adapted
  (`TauCeti.IsAdaptedPseudoGradient.ite_lt`).

On a compact manifold a positive multiple of an adapted pseudo-gradient has the same orbits, run
with increasing changes of time, so it has the same stable and unstable sets.

The file then compares the flows of two fields `X` and `Y` adapted to the same function on a compact
manifold which agree on one side of a level. Since `f` decreases along the trajectories, a
trajectory that starts below the level stays below it. So if `X` and `Y` agree on `{f < c}`, then
their stable sets have the same points in `{f < c}`, and the points of `{f < c}` have the same
unstable sets. If they agree on `{c < f}`, the roles of stable and unstable sets are exchanged.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `smul_of_eventually_eq_one`: a positive multiple of an adapted pseudo-gradient, unchanged near the
  critical points, is adapted.
* `exists_mvfderiv_eq_neg_one`: normalization to unit speed on a closed set of regular points.
* `ite_lt`: splicing along a level.
* `stableSet_eq_of_eq_smul`, `unstableSet_eq_of_eq_smul`: a positive multiple of the field has the
  same stable and unstable sets.
* `flow_eq_of_eq_of_lt`: fields agreeing on `{f < c}` have the same forward flow there.
* `flow_eq_of_eq_of_gt`: fields agreeing on `{c < f}` have the same backward flow there.
* `mem_stableSet_iff_of_eq_of_lt`, `unstableSet_eq_of_eq_of_lt`: comparison of stable and unstable
  sets for fields agreeing on `{f < c}`.
* `mem_unstableSet_iff_of_eq_of_gt`, `stableSet_eq_of_eq_of_gt`: the same for fields agreeing on
  `{c < f}`.
* `mtangentConeAt_stableSet_eq_of_eq_of_lt`, `mtangentConeAt_unstableSet_eq_of_eq_of_gt`: so the
  tangent spaces of these sets agree there.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  the proof of Theorem 2.2.5 (changing a pseudo-gradient in a slab near a regular level).
* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §4 (altering
  gradient-like fields near a level).
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {f : M → ℝ} {X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {c : ℝ}

namespace IsAdaptedPseudoGradient

/-- **A positive multiple of an adapted pseudo-gradient is adapted**, if the factor is smooth and
equal to `1` near the critical points. -/
theorem smul_of_eventually_eq_one (hX : IsAdaptedPseudoGradient f X) {r : M → ℝ}
    (hr : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ r) (hpos : ∀ x, 0 < r x)
    (hone : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 → ∀ᶠ y in 𝓝 x, r y = 1) :
    IsAdaptedPseudoGradient f fun x ↦ r x • X x :=
  .of_eventuallyEq (hr.smul_section hX.contMDiff)
    (fun x hx ↦ by
      rw [map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (hpos x) (hX.mvfderiv_apply_lt_zero x hx))
    fun x hx ↦ ⟨X, hX, (hone x hx).mono fun y hy ↦ by rw [hy, one_smul]⟩

/-- **Splicing two adapted pseudo-gradients along a level.** Let `X` and `Y` be adapted to the same
function `f`, and suppose that they agree near the level `f⁻¹(c)`, on the points whose
value lies in a neighbourhood of `c`. Then the field equal to `Y` below the level `c` and to `X`
from the level `c` on is adapted to `f`. -/
theorem ite_lt (hY : IsAdaptedPseudoGradient f Y) (hX : IsAdaptedPseudoGradient f X)
    (hXY : ∀ᶠ u in 𝓝 c, ∀ x, f x = u → Y x = X x) :
    IsAdaptedPseudoGradient f fun x ↦ if f x < c then Y x else X x := by
  have hf : Continuous f := hX.mdifferentiable.continuous
  -- Near each point the spliced field is one of the two given fields.
  have hloc (x : M) : ∃ Z : (x : M) → TangentSpace 𝓘(ℝ, E) x, IsAdaptedPseudoGradient f Z ∧
      ∀ᶠ y in 𝓝 x, (if f y < c then Y y else X y) = Z y := by
    rcases lt_trichotomy (f x) c with h | h | h
    · exact ⟨Y, hY, (hf.continuousAt.eventually_lt continuousAt_const h).mono
        fun y hy ↦ ite_eq_left hy⟩
    · refine ⟨X, hX, (hf.continuousAt.eventually (h ▸ hXY)).mono fun y hy ↦ ?_⟩
      split_ifs
      exacts [hy y rfl, rfl]
    · exact ⟨X, hX, (continuousAt_const.eventually_lt hf.continuousAt h).mono
        fun y hy ↦ ite_eq_right hy.not_gt⟩
  refine .of_eventuallyEq (fun x ↦ ?_) (fun x hx ↦ ?_) fun x _ ↦ hloc x
  · obtain ⟨Z, hZ, h⟩ := hloc x
    exact (hZ.contMDiff x).congr_of_eventuallyEq (h.mono fun y hy ↦ by simp only [hy])
  · obtain ⟨Z, hZ, h⟩ := hloc x
    rw [h.self_of_nhds]
    exact hZ.mvfderiv_apply_lt_zero x hx

/-- **Normalizing an adapted pseudo-gradient away from the critical points.** Let `K` be a closed
set without critical points of the smooth function `f`, and `V` an open neighbourhood of `K`. Every
pseudo-gradient adapted to `f` has a multiple by a smooth positive function which is adapted to `f`,
decreases `f` at unit speed on `K`, and agrees with the given field outside `V`. -/
theorem exists_mvfderiv_eq_neg_one [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (hX : IsAdaptedPseudoGradient f X) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {K V : Set M}
    (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hreg : ∀ x ∈ K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) :
    ∃ r : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ r ∧ (∀ x, 0 < r x) ∧ (∀ x ∉ V, r x = 1) ∧
      IsAdaptedPseudoGradient f (fun x ↦ r x • X x) ∧
      ∀ x ∈ K, mvfderiv 𝓘(ℝ, E) f x (r x • X x) = -1 := by
  have hcrit : IsClosed (criticalPoints 𝓘(ℝ, E) f) := isClosed_criticalPoints (hf.of_le (by simp))
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, E)
    (hV.isClosed_compl.union hcrit) hK (disjoint_left.2 fun x hx hxK ↦ hx.elim (fun h ↦ h (hKV hxK))
      fun h ↦ hreg x hxK (mem_criticalPoints_iff_mfderiv_eq_zero.1 h))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  -- The factor is the inverse of the convex combination of `1` and `-df(X)` with weight `χ`.
  set d : M → ℝ := fun x ↦ 1 - χ x + χ x * -mvfderiv 𝓘(ℝ, E) f x (X x)
  have hd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ d :=
    (contMDiff_const.sub χ.contMDiff).add (χ.contMDiff.mul
      ((hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hX.contMDiff).neg)
  have hdpos (x : M) : 0 < d x := by
    have hle := hX.mvfderiv_apply_nonpos x
    rcases (hχ x).2.lt_or_eq with h | h
    · have := mul_nonneg (hχ x).1 (neg_nonneg.2 hle)
      simp only [d]
      linarith
    · have hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 := fun hx ↦ by
        have := (hχ0 x (Or.inr (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx))).self_of_nhds
        rw [this] at h
        exact zero_ne_one h
      simpa [d, h] using hX.mvfderiv_apply_lt_zero x hx
  refine ⟨fun x ↦ (d x)⁻¹, hd.inv₀ fun x ↦ (hdpos x).ne', fun x ↦ inv_pos.2 (hdpos x),
    fun x hx ↦ ?_, hX.smul_of_eventually_eq_one (hd.inv₀ fun x ↦ (hdpos x).ne')
      (fun x ↦ inv_pos.2 (hdpos x)) fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp [d, (hχ0 x (Or.inl hx)).self_of_nhds]
  · filter_upwards [hχ0 x (Or.inr (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx))] with y hy
    simp [d, hy]
  · have h1 := (hχ1 x hx).self_of_nhds
    have hlt := hX.mvfderiv_apply_lt_zero x (hreg x hx)
    rw [map_smul, smul_eq_mul]
    simp only [d, h1, sub_self, zero_add, one_mul]
    rw [inv_neg, neg_mul, inv_mul_cancel₀ hlt.ne]

section Flow

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
  (hX : IsAdaptedPseudoGradient f X) (hY : IsAdaptedPseudoGradient f Y) {x y : M}

/-- **The orbits of a positive multiple of the field are the same orbits, reparametrized.** If the
adapted pseudo-gradient `Y` is the product of `X` with a continuous positive function, then the
orbit of `y` for `Y` is its orbit for `X` run with an increasing change of time. -/
theorem exists_orderIso_flow_eq_of_eq_smul {r : M → ℝ} (hr : Continuous r) (hpos : ∀ z, 0 < r z)
    (hYX : ∀ z, Y z = r z • X z) (y : M) :
    ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ ∀ t, hY.flow t y = hX.flow (ψ t) y := by
  obtain ⟨C, hC⟩ := (isCompact_range hr).bddAbove
  have hγ := hX.isMIntegralCurve_flow y
  obtain ⟨ψ, hψ, hcurve⟩ := hγ.exists_orderIso_isMIntegralCurve_comp (hr.comp hγ.continuous)
    (fun _ ↦ hpos _) (fun _ ↦ hC (mem_range_self _)) fun _ ↦ hYX _
  exact ⟨ψ, hψ, fun t ↦ by simpa [hψ] using hY.flow_apply_eq_of_isMIntegralCurve hcurve t⟩

/-- **Rescaling does not change stable sets.** If the adapted pseudo-gradient `Y` is the product of
`X` with a continuous positive function, every point has the same stable set for both of them. -/
theorem stableSet_eq_of_eq_smul {r : M → ℝ} (hr : Continuous r) (hpos : ∀ z, 0 < r z)
    (hYX : ∀ z, Y z = r z • X z) (x : M) : hY.flow.stableSet x = hX.flow.stableSet x := by
  ext y
  obtain ⟨ψ, -, hψ⟩ := exists_orderIso_flow_eq_of_eq_smul hX hY hr hpos hYX y
  rw [Flow.mem_stableSet, Flow.mem_stableSet, tendsto_congr hψ]
  have h := tendsto_map'_iff (f := fun t ↦ hX.flow t y) (g := ψ) (x := atTop) (y := 𝓝 x)
  rw [ψ.map_atTop] at h
  exact h.symm

/-- **Rescaling does not change unstable sets.** If the adapted pseudo-gradient `Y` is the product
of `X` with a continuous positive function, every point has the same unstable set for both of
them. -/
theorem unstableSet_eq_of_eq_smul {r : M → ℝ} (hr : Continuous r) (hpos : ∀ z, 0 < r z)
    (hYX : ∀ z, Y z = r z • X z) (x : M) : hY.flow.unstableSet x = hX.flow.unstableSet x := by
  ext y
  obtain ⟨ψ, -, hψ⟩ := exists_orderIso_flow_eq_of_eq_smul hX hY hr hpos hYX y
  rw [Flow.mem_unstableSet, Flow.mem_unstableSet, tendsto_congr hψ]
  have h := tendsto_map'_iff (f := fun t ↦ hX.flow t y) (g := ψ) (x := atBot) (y := 𝓝 x)
  rw [ψ.map_atBot] at h
  exact h.symm

/-- **The forward flow below a level depends only on the field there.** If two pseudo-gradients
adapted to `f` agree on `{f < c}`, their flows agree at nonnegative times on `{f < c}`. -/
theorem flow_eq_of_eq_of_lt (hXY : ∀ z, f z < c → X z = Y z) (hy : f y < c) {t : ℝ} (ht : 0 ≤ t) :
    hX.flow t y = hY.flow t y := by
  have hf : Continuous f := hX.mdifferentiable.continuous
  -- The orbit of `X` stays below the level from a time slightly before `0` on.
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), f (hX.flow s y) < c := by
    refine ContinuousAt.eventually_lt ?_ continuousAt_const (by simpa using hy)
    exact (hf.comp (hX.flow.continuous continuous_id continuous_const)).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hlt (s : ℝ) (hs : -(ε / 2) < s) : f (hX.flow s y) < c :=
    (hX.antitone_flow y hs.le).trans_lt (hball _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_of_nonneg (by positivity)]
      linarith))
  have hcurve : IsMIntegralCurveOn (fun s ↦ hX.flow s y) Y (Ioi (-(ε / 2))) := fun s hs ↦ by
    have h := (hX.isMIntegralCurve_flow y).isMIntegralCurveOn (Ioi (-(ε / 2))) s hs
    rwa [hXY _ (hlt s hs)] at h
  simpa using hY.eqOn_flow_of_isMIntegralCurveOn_Ioi hcurve (b := 0) (by linarith) ht

/-- **Stable sets below a level depend only on the field there.** If two pseudo-gradients adapted
to `f` agree on `{f < c}`, the stable set of any point contains the same points of `{f < c}` for
both of them. -/
theorem mem_stableSet_iff_of_eq_of_lt (hXY : ∀ z, f z < c → X z = Y z) (hy : f y < c) :
    y ∈ hX.flow.stableSet x ↔ y ∈ hY.flow.stableSet x := by
  rw [Flow.mem_stableSet, Flow.mem_stableSet]
  exact tendsto_congr' ((eventually_ge_atTop 0).mono fun t ht ↦
    flow_eq_of_eq_of_lt hX hY hXY hy ht)

include hX hY in
/-- One inclusion of `stableSet_eq_of_eq_of_gt`. -/
private theorem stableSet_subset_of_eq_of_gt (hXY : ∀ z, c < f z → X z = Y z) (hx : c < f x) :
    hX.flow.stableSet x ⊆ hY.flow.stableSet x := by
  intro y hy
  have hf : Continuous f := hX.mdifferentiable.continuous
  -- The whole orbit of `y` stays above the level of its limit `x`.
  have hge (t : ℝ) : c < f (hX.flow t y) := hx.trans_le
    (Flow.le_of_mem_stableSet_of_antitone ((Flow.apply_mem_stableSet_iff _ t).2 hy)
      hf.continuousAt (hX.antitone_flow _))
  have hcurve : IsMIntegralCurve (fun s ↦ hX.flow s y) Y :=
    (isMIntegralCurve_congr_vectorField fun t ↦ hXY _ (hge t)).1 (hX.isMIntegralCurve_flow y)
  refine Flow.mem_stableSet.2 ((Flow.mem_stableSet.1 hy).congr fun t ↦ ?_)
  simpa using (hY.flow_apply_eq_of_isMIntegralCurve hcurve t).symm

/-- **Stable sets of points above a level depend only on the field above it.** If two
pseudo-gradients adapted to `f` agree on `{c < f}`, every point `x` with `c < f x` has the same
stable set for both of them. -/
theorem stableSet_eq_of_eq_of_gt (hXY : ∀ z, c < f z → X z = Y z) (hx : c < f x) :
    hX.flow.stableSet x = hY.flow.stableSet x :=
  (stableSet_subset_of_eq_of_gt hX hY hXY hx).antisymm
    (stableSet_subset_of_eq_of_gt hY hX (fun z hz ↦ (hXY z hz).symm) hx)

/-- **The backward flow above a level depends only on the field there.** If two pseudo-gradients
adapted to `f` agree on `{c < f}`, their flows agree at nonpositive times on `{c < f}`. -/
theorem flow_eq_of_eq_of_gt (hXY : ∀ z, c < f z → X z = Y z) (hy : c < f y) {t : ℝ} (ht : t ≤ 0) :
    hX.flow t y = hY.flow t y := by
  have hf : Continuous f := hX.mdifferentiable.continuous
  -- The orbit of `X` stays above the level up to a time slightly after `0`.
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), c < f (hX.flow s y) := by
    refine ContinuousAt.eventually_lt continuousAt_const ?_ (by simpa using hy)
    exact (hf.comp (hX.flow.continuous continuous_id continuous_const)).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hgt (s : ℝ) (hs : s < ε / 2) : c < f (hX.flow s y) :=
    (hball _ (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]
      linarith)).trans_le (hX.antitone_flow y hs.le)
  have hcurve : IsMIntegralCurveOn (fun s ↦ hX.flow s y) Y (Iio (ε / 2)) := fun s hs ↦ by
    have h := (hX.isMIntegralCurve_flow y).isMIntegralCurveOn (Iio (ε / 2)) s hs
    rwa [hXY _ (hgt s hs)] at h
  simpa using hY.eqOn_flow_of_isMIntegralCurveOn_Iio hcurve (a := 0) (by linarith) ht

/-- **Unstable sets above a level depend only on the field there.** If two pseudo-gradients adapted
to `f` agree on `{c < f}`, the unstable set of any point contains the same points of `{c < f}` for
both of them. -/
theorem mem_unstableSet_iff_of_eq_of_gt (hXY : ∀ z, c < f z → X z = Y z) (hy : c < f y) :
    y ∈ hX.flow.unstableSet x ↔ y ∈ hY.flow.unstableSet x := by
  rw [Flow.mem_unstableSet, Flow.mem_unstableSet]
  exact tendsto_congr' ((eventually_le_atBot 0).mono fun t ht ↦
    flow_eq_of_eq_of_gt hX hY hXY hy ht)

include hX hY in
/-- One inclusion of `unstableSet_eq_of_eq_of_lt`. -/
private theorem unstableSet_subset_of_eq_of_lt (hXY : ∀ z, f z < c → X z = Y z) (hx : f x < c) :
    hX.flow.unstableSet x ⊆ hY.flow.unstableSet x := by
  intro y hy
  have hf : Continuous f := hX.mdifferentiable.continuous
  -- The whole orbit of `y` stays below the level of its limit `x`.
  have hlt (t : ℝ) : f (hX.flow t y) < c := (Flow.le_of_mem_unstableSet_of_antitone
    ((Flow.apply_mem_unstableSet_iff _ t).2 hy) hf.continuousAt (hX.antitone_flow _)).trans_lt hx
  have hcurve : IsMIntegralCurve (fun s ↦ hX.flow s y) Y :=
    (isMIntegralCurve_congr_vectorField fun t ↦ hXY _ (hlt t)).1 (hX.isMIntegralCurve_flow y)
  refine Flow.mem_unstableSet.2 ((Flow.mem_unstableSet.1 hy).congr fun t ↦ ?_)
  simpa using (hY.flow_apply_eq_of_isMIntegralCurve hcurve t).symm

/-- **Unstable sets of points below a level depend only on the field below it.** If two
pseudo-gradients adapted to `f` agree on `{f < c}`, every point `x` with `f x < c` has the same
unstable set for both of them. -/
theorem unstableSet_eq_of_eq_of_lt (hXY : ∀ z, f z < c → X z = Y z) (hx : f x < c) :
    hX.flow.unstableSet x = hY.flow.unstableSet x :=
  (unstableSet_subset_of_eq_of_lt hX hY hXY hx).antisymm
    (unstableSet_subset_of_eq_of_lt hY hX (fun z hz ↦ (hXY z hz).symm) hx)

/-- If two pseudo-gradients adapted to `f` agree on `{c < f}`, the tangent cones of their unstable
sets agree at the points of `{c < f}`. -/
theorem mtangentConeAt_unstableSet_eq_of_eq_of_gt (hXY : ∀ z, c < f z → X z = Y z)
    (hy : c < f y) :
    mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet x) y =
      mtangentConeAt 𝓘(ℝ, E) (hY.flow.unstableSet x) y :=
  mtangentConeAt_congr <| eventuallyEqSet_iff.2 <|
    (continuousAt_const.eventually_lt hX.mdifferentiable.continuous.continuousAt hy).mono
      fun _ hz ↦ mem_unstableSet_iff_of_eq_of_gt hX hY hXY hz

/-- If two pseudo-gradients adapted to `f` agree on `{f < c}`, the tangent cones of their stable
sets agree at the points of `{f < c}`. -/
theorem mtangentConeAt_stableSet_eq_of_eq_of_lt (hXY : ∀ z, f z < c → X z = Y z) (hy : f y < c) :
    mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet x) y =
      mtangentConeAt 𝓘(ℝ, E) (hY.flow.stableSet x) y :=
  mtangentConeAt_congr <| eventuallyEqSet_iff.2 <|
    (hX.mdifferentiable.continuous.continuousAt.eventually_lt continuousAt_const hy).mono
      fun _ hz ↦ mem_stableSet_iff_of_eq_of_lt hX hY hXY hz

end Flow

end IsAdaptedPseudoGradient

end TauCeti
