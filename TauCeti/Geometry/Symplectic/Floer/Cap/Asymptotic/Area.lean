/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.FreeHomotopy
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace

/-!
# The area of a cap lifted along a convergent end

Let `u : ℝ × ℝ → M` be a smooth map of period one in its second coordinate into a compact
manifold, such as the end of a Floer cylinder, of a pair of pants or of a PSS plane read in end
coordinates. Its loops `t ↦ u (s, t)` along `s ∈ [0, ∞)` trace a free homotopy of loops `F` from
its loop `γ₀` at height `0` to its asymptotic loop `γ₁` (`TauCeti.asymptoticLoopHomotopy` of `u`
clamped at the height `0`), and caps of `γ₀` lift along `F` to caps of `γ₁`
(`TauCeti.Floer.RawCap.transportAlong`). For a free homotopy given by a smooth map of the square,
lifting changes the area of a cap by minus the integral of the closed two-form over the square
(`TauCeti.Floer.RawCap.area_transportAlong_of_forall_apply_eq`). This file proves the same for the
half-infinite cylinder, so that areas of cap classes of asymptotic orbits are integrals over the
ends of the maps that reach them.

**The hypothesis.** The loops converge in `C¹`, read through a smooth chart: a partial
diffeomorphism `Φ` from `M` to a finite-dimensional normed space `V`, whose source contains `u`
beyond some height, and a smooth loop `ξ` in its target, with `Φ ∘ u` converging to the stationary
cylinder `(s, t) ↦ ξ t` together with its derivative, uniformly in `t`. Then `γ₁ = Φ⁻¹ ∘ ξ`. This
is the form of the exponential convergence of a Floer solution at a nondegenerate orbit in a
symplectic chart
(`IsNondegenerate.exists_pos_eventually_norm_sub_add_norm_fderiv_sub_smulRight_le_exp`, in the
namespace `TauCeti.SmoothTwoForm`).
The convergence of the derivatives is what controls the area swept out between the loops of `u`
and `γ₁`, which `C⁰` convergence of loops of unbounded length does not.

**The results.** For a closed `C¹` two-form `φ`, if `γ₀` and `γ₁` have smooth based caps, then for
every raw cap `D` of `γ₀` the integrals of `φ` over `u` on `[0, T] × [0, 1]` converge as `T → ∞`,
to the area of `D` minus the area of the lifted cap
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`). If `u^* φ` is
integrable over the half-cylinder `[0, ∞) × [0, 1]`,

`area (transportAlong F D) = area D - ∫_{[0, ∞) × [0, 1]} u^* φ`

(`TauCeti.Floer.RawCap.area_transportAlong_eq_sub_setIntegral`), and the same holds for cap
classes (`TauCeti.Floer.SphericalCapClass.area_transportAlong_eq_sub_setIntegral`).

**The proof.** Beyond a height `T`, blend `u` towards the stationary cylinder through the chart,
`v = Φ⁻¹ ((1 - β) Φ ∘ u + β ξ)` with `β = smoothTransition (s - T)`, so that `v` agrees with `u` up
to the height `T` and is the stationary cylinder over `γ₁` beyond `T + 1`. Two continuous families
of cylinders with the same asymptotic loops, first blending with weights in `[0, 1]` and then
reparametrizing the height by the sigmoid, deform `F` into the smooth free homotopy
`(r, t) ↦ v ((T + 1) r, t)` without changing the lifted cap
(`TauCeti.Floer.RawCap.exists_transportAlong_eq_of_continuous`). So the area of the lifted cap is
the area of `D` minus the integrals of `φ` over `u` on `[0, T] × [0, 1]` and over `v` on the collar
`[T, T + 1] × [0, 1]`. On the collar the partial derivatives of `Φ ∘ v` along `s` are `O(ε)` and
those along `t` are bounded, when `Φ ∘ u` is `ε`-close to the stationary cylinder in `C¹`, while
`φ` read through `Φ⁻¹` is bounded near the range of `ξ`; so the integral over the collar tends to
`0` as `T → ∞`.

## Main results

* `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`: the integrals of
  `φ` over `u` up to the height `T` converge to the change of area of a raw cap lifted along `u`.
* `TauCeti.Floer.RawCap.area_transportAlong_eq_sub_setIntegral`,
  `TauCeti.Floer.SphericalCapClass.area_transportAlong_eq_sub_setIntegral`: for an integrable
  pullback, lifting a raw cap or a cap class along `u` subtracts the integral of `φ` over the
  half-cylinder from its area.
* `TauCeti.Floer.RawCap.exists_transportAlong_eq_of_continuous`: lifting caps along the free
  homotopy traced by a cylinder is invariant under deformation of the cylinder with fixed
  asymptotic loops.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524, Section 3, on capped orbits and the energy of cylinders.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the exponential convergence of Floer trajectories at their
  ends.
-/

public section

noncomputable section

namespace TauCeti.Floer

open Set Filter Function Real MeasureTheory
open scoped Topology _root_.Manifold ContDiff Interval Topology.Homotopy

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

section Family

variable {X : Type*} [TopologicalSpace X] {x y : X} {γ₀ : Path x x} {γ₁ : Path y y}

/-- **Deforming the cylinder of a free homotopy of loops.** Let `F` be the free homotopy of loops
traced by the member `w 0` of a continuous family of cylinders `w μ` whose loops converge to the
fixed loops `γ₀` and `γ₁`, locally uniformly in the member. Then transport of a raw cap along `F`
is transport along the free homotopy traced by `w 1`. -/
theorem RawCap.exists_transportAlong_eq_of_continuous (w : unitInterval → ℝ × ℝ → X)
    (hW : Continuous fun q : unitInterval × ℝ × ℝ ↦ w q.1 q.2)
    (hloop : ∀ μ s, w μ (s, 0) = w μ (s, 1))
    (H₀ : ∀ μ (t : unitInterval), Tendsto (fun q : unitInterval × ℝ × ℝ ↦ w q.1 q.2)
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₀ t)))
    (H₁ : ∀ μ (t : unitInterval), Tendsto (fun q : unitInterval × ℝ × ℝ ↦ w q.1 q.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)))
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 → F (r, t) = w 0 (Real.log (r / (1 - r)), t))
    (D : RawCap γ₀) :
    ∃ G : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1,
      (∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 → G (r, t) = w 1 (Real.log (r / (1 - r)), t)) ∧
        RawCap.transportAlong F D = RawCap.transportAlong G D := by
  have hmk (μ : unitInterval) {l : Filter (ℝ × ℝ)} :
      Tendsto (fun z : ℝ × ℝ ↦ (μ, z)) l (𝓝 μ ×ˢ l) :=
    tendsto_const_nhds.prodMk tendsto_id
  let G : unitInterval → ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap
      fun g ↦ g 0 = g 1 := fun μ ↦
    asymptoticLoopHomotopy (hW.comp (Continuous.prodMk_right μ)) (hloop μ)
      (fun t ↦ (H₀ μ t).comp (hmk μ)) (fun t ↦ (H₁ μ t).comp (hmk μ))
  refine ⟨G 1, fun r t hr ↦ asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr t, ?_⟩
  rw [eq_asymptoticLoopHomotopy _ _ _ _ hF]
  exact RawCap.transportAlong_eq_of_continuous G
    (continuous_asymptoticLoopHomotopy_family (x := fun _ ↦ x) (y := fun _ ↦ y)
      (γ₀ := fun _ ↦ γ₀) (γ₁ := fun _ ↦ γ₁) (fun μ ↦ hW.comp (Continuous.prodMk_right μ)) hloop
      (fun μ t ↦ (H₀ μ t).comp (hmk μ)) (fun μ t ↦ (H₁ μ t).comp (hmk μ)) hW
      (γ₀.continuous.comp continuous_snd) (γ₁.continuous.comp continuous_snd) H₀ H₁) D

end Family

namespace ConvergentEnd

/-- The cylinder `u` with its end beyond the height `T` blended, through the chart `Φ`, towards the
loop `ξ` with weight `l`. -/
private def blend (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (ξ : ℝ → V) (u : ℝ × ℝ → M) (T l : ℝ)
    (z : ℝ × ℝ) : M :=
  if z.1 ≤ T then u z else
    Φ.symm (Φ (u z) + (l * smoothTransition (z.1 - T)) • (ξ z.2 - Φ (u z)))

private theorem blend_of_le {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {ξ : ℝ → V} {u : ℝ × ℝ → M}
    {T l : ℝ} {z : ℝ × ℝ} (hz : z.1 ≤ T) : blend Φ ξ u T l z = u z := by
  simp [blend, hz]

/-- Beyond `T` the blended cylinder is read through `Φ` as the convex combination. -/
private theorem blend_eq_symm {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {ξ : ℝ → V} {u : ℝ × ℝ → M}
    {T l : ℝ} {z : ℝ × ℝ} (hu : u z ∈ Φ.source) :
    blend Φ ξ u T l z =
      Φ.symm (Φ (u z) + (l * smoothTransition (z.1 - T)) • (ξ z.2 - Φ (u z))) := by
  unfold blend
  split_ifs with h
  · rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_smul, add_zero]
    exact (Φ.left_inv hu).symm
  · rfl

/-- The point of the segment from `p` towards `ξ t` with parameter `c ∈ [0, 1]` lies in the closed
`δ`-thickening of the range of `ξ` if `p` is within `δ` of `ξ t`. -/
private theorem add_smul_sub_mem_cthickening {ξ : ℝ → V} {δ : ℝ} {p : V} {t : ℝ}
    (hp : ‖p - ξ t‖ ≤ δ)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) : p + c • (ξ t - p) ∈ Metric.cthickening δ (range ξ) := by
  refine Metric.mem_cthickening_of_dist_le _ (ξ t) _ _ (mem_range_self t) ?_
  have : p + c • (ξ t - p) - ξ t = (1 - c) • (p - ξ t) := by
    rw [sub_smul, one_smul, smul_sub, smul_sub]; abel
  rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg (p - ξ t)]

variable {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {ξ : ℝ → V} {u : ℝ × ℝ → M} {δ T : ℝ}

/-- The map read through `Φ` beyond the height `T - 1`. -/
private def blendCoord (Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (ξ : ℝ → V) (u : ℝ × ℝ → M) (T : ℝ)
    (q : ℝ × ℝ × ℝ) : V :=
  Φ (u q.2) + (q.1 * smoothTransition (q.2.1 - T)) • (ξ q.2.2 - Φ (u q.2))

private theorem blendCoord_mem_cthickening {q : ℝ × ℝ × ℝ} (hq : ‖Φ (u q.2) - ξ q.2.2‖ ≤ δ)
    (hl₀ : 0 ≤ q.1) (hl₁ : q.1 ≤ 1) :
    blendCoord Φ ξ u T q ∈ Metric.cthickening δ (range ξ) :=
  add_smul_sub_mem_cthickening hq (mul_nonneg hl₀ (smoothTransition.nonneg _))
    (by nlinarith [smoothTransition.nonneg (q.2.1 - T), smoothTransition.le_one (q.2.1 - T)])

private theorem blendCoord_mem_target (hδ : Metric.cthickening δ (range ξ) ⊆ Φ.target)
    {q : ℝ × ℝ × ℝ} (hq : ‖Φ (u q.2) - ξ q.2.2‖ ≤ δ) (hl₀ : 0 ≤ q.1) (hl₁ : q.1 ≤ 1) :
    blendCoord Φ ξ u T q ∈ Φ.target :=
  hδ (blendCoord_mem_cthickening hq hl₀ hl₁)

/-- The height `(1 - μ) min (max s 0) (T + 1) + μ (T + 1) σ(s)`, joining the clamp of `s` to
`[0, T + 1]` (at `μ = 0`) with its reparametrization by the sigmoid `σ` (at `μ = 1`). -/
private def sigmoidHeight (T : ℝ) (q : unitInterval × ℝ × ℝ) : ℝ :=
  (1 - (q.1 : ℝ)) * min (max q.2.1 0) (T + 1) + q.1 * ((T + 1) * Real.sigmoid q.2.1)

private theorem continuous_sigmoidHeight (T : ℝ) : Continuous (sigmoidHeight T) := by
  unfold sigmoidHeight
  fun_prop

/-- At `-∞` the height tends to `0`, locally uniformly in `μ`. -/
private theorem tendsto_sigmoidHeight_atBot (hT : 0 ≤ T) (μ : unitInterval) (t : ℝ) :
    Tendsto (sigmoidHeight T) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 0) := by
  have hμ : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ (q.1 : ℝ)) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 μ) :=
    (continuous_subtypeVal.tendsto μ).comp tendsto_fst
  have hs : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ q.2.1) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) atBot :=
    tendsto_fst.comp tendsto_snd
  have h := (tendsto_const_nhds (x := (0 : ℝ))).add (hμ.mul
    ((tendsto_const_nhds (x := T + 1)).mul (Real.tendsto_sigmoid_atBot.comp hs)))
  rw [mul_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hs.eventually_le_atBot 0] with q hq
  simp [sigmoidHeight, max_eq_right hq, min_eq_left (by linarith : (0 : ℝ) ≤ T + 1)]

/-- At `+∞` the height tends to `T + 1`, locally uniformly in `μ`. -/
private theorem tendsto_sigmoidHeight_atTop (μ : unitInterval) (t : ℝ) :
    Tendsto (sigmoidHeight T) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 (T + 1)) := by
  have hμ : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ (q.1 : ℝ)) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 μ) :=
    (continuous_subtypeVal.tendsto μ).comp tendsto_fst
  have hs : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ q.2.1) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) atTop :=
    tendsto_fst.comp tendsto_snd
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hμ).mul
    (tendsto_const_nhds (x := T + 1))).add
    (hμ.mul ((tendsto_const_nhds (x := T + 1)).mul (Real.tendsto_sigmoid_atTop.comp hs)))
  rw [show (1 - (μ : ℝ)) * (T + 1) + μ * ((T + 1) * 1) = T + 1 by ring] at h
  refine h.congr' ?_
  filter_upwards [hs.eventually_ge_atTop (max (T + 1) 0)] with q hq
  simp [sigmoidHeight, max_eq_left (le_of_max_le_right hq), min_eq_right (le_of_max_le_left hq)]

variable (hδ : Metric.cthickening δ (range ξ) ⊆ Φ.target)
  (hgood : ∀ s, T - 1 < s → ∀ t, u (s, t) ∈ Φ.source ∧ ‖Φ (u (s, t)) - ξ t‖ ≤ δ)
include hδ hgood

omit hδ in
/-- Beyond `T - 1` the blended cylinder is `Φ⁻¹` of its coordinate expression. -/
private theorem blend_eq_symm_blendCoord {l : ℝ} {z : ℝ × ℝ} (hz : T - 1 < z.1) :
    blend Φ ξ u T l z = Φ.symm (blendCoord Φ ξ u T (l, z)) :=
  blend_eq_symm (hgood z.1 hz z.2).1

/-- The blended cylinders are continuous jointly in the weight `l ∈ [0, 1]` and the point. -/
private theorem continuous_blend (hu : Continuous u) (hξ : Continuous ξ) :
    Continuous fun q : unitInterval × ℝ × ℝ ↦ blend Φ ξ u T q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q ↦ ?_
  by_cases hz : q.2.1 < T
  · -- Below `T` the blended cylinders are `u`.
    have h : (fun q : unitInterval × ℝ × ℝ ↦ blend Φ ξ u T q.1 q.2) =ᶠ[𝓝 q] fun q ↦ u q.2 := by
      filter_upwards [(continuous_fst.comp continuous_snd).isOpen_preimage _ isOpen_Iio |>.mem_nhds
        hz] with q' hq'
      exact blend_of_le (le_of_lt hq')
    exact (hu.comp continuous_snd).continuousAt.congr h.symm
  · -- Beyond `T - 1` they are `Φ⁻¹` of their coordinate expressions.
    have hq : T - 1 < q.2.1 := by linarith [not_lt.1 hz]
    have h : (fun q : unitInterval × ℝ × ℝ ↦ blend Φ ξ u T q.1 q.2) =ᶠ[𝓝 q]
        fun q ↦ Φ.symm (blendCoord Φ ξ u T ((q.1 : ℝ), q.2)) := by
      filter_upwards [(continuous_fst.comp continuous_snd).isOpen_preimage _ isOpen_Ioi |>.mem_nhds
        hq] with q' hq'
      exact blend_eq_symm_blendCoord hgood hq'
    have hsrc := (hgood _ hq q.2.2).1
    have hΦu : ContinuousAt (fun q : unitInterval × ℝ × ℝ ↦ Φ (u q.2)) q :=
      (Φ.contMDiffOn.continuousOn.continuousAt (Φ.open_source.mem_nhds hsrc)).comp
        (f := fun q : unitInterval × ℝ × ℝ ↦ u q.2) (hu.comp continuous_snd).continuousAt
    have hc : ContinuousAt (fun q : unitInterval × ℝ × ℝ ↦ blendCoord Φ ξ u T ((q.1 : ℝ), q.2))
        q := by
      unfold blendCoord
      exact hΦu.add (((continuous_subtypeVal.comp continuous_fst).continuousAt.mul
        (smoothTransition.continuous.comp ((continuous_fst.comp continuous_snd).sub
          continuous_const)).continuousAt).smul
        ((hξ.comp (continuous_snd.comp continuous_snd)).continuousAt.sub hΦu))
    have hmem : blendCoord Φ ξ u T ((q.1 : ℝ), q.2) ∈ Φ.target :=
      blendCoord_mem_target hδ (hgood _ hq q.2.2).2 (unitInterval.nonneg q.1)
        (unitInterval.le_one q.1)
    exact ((Φ.symm.contMDiffOn.continuousOn.continuousAt
      (Φ.open_target.mem_nhds hmem)).comp
      (f := fun q : unitInterval × ℝ × ℝ ↦ blendCoord Φ ξ u T ((q.1 : ℝ), q.2)) hc).congr h.symm

omit hδ in
/-- Beyond `T - 1` the cylinder read through `Φ` is smooth. -/
private theorem contDiffAt_comp (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) {z : ℝ × ℝ} (hz : T - 1 < z.1) :
    ContDiffAt ℝ ∞ (fun z ↦ Φ (u z)) z :=
  contMDiffAt_iff_contDiffAt.1
    ((Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hgood _ hz z.2).1)).comp z (hu z))

omit hδ in
/-- The coordinate expression of the blended cylinder is smooth beyond `T - 1`. -/
private theorem contDiffAt_blendCoord (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hξ : ContDiff ℝ ∞ ξ)
    (l : ℝ)
    {z : ℝ × ℝ} (hz : T - 1 < z.1) :
    ContDiffAt ℝ ∞ (fun z ↦ blendCoord Φ ξ u T (l, z)) z := by
  have hΦu := contDiffAt_comp hgood hu hz
  unfold blendCoord
  exact hΦu.add ((contDiffAt_const.mul (smoothTransition.contDiffAt.comp z
    (contDiffAt_fst.sub contDiffAt_const))).smul
    ((hξ.contDiffAt.comp z contDiffAt_snd).sub hΦu))

/-- The blended cylinder with a weight `l ∈ [0, 1]` is smooth. -/
private theorem contMDiff_blend (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hξ : ContDiff ℝ ∞ ξ) {l : ℝ}
    (hl₀ : 0 ≤ l) (hl₁ : l ≤ 1) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (blend Φ ξ u T l) := by
  intro z
  by_cases hz : z.1 < T
  · have h : blend Φ ξ u T l =ᶠ[𝓝 z] u := by
      filter_upwards [continuous_fst.isOpen_preimage _ isOpen_Iio |>.mem_nhds hz] with z' hz'
      exact blend_of_le (le_of_lt hz')
    exact (hu z).congr_of_eventuallyEq h
  · have hq : T - 1 < z.1 := by linarith [not_lt.1 hz]
    have h : blend Φ ξ u T l =ᶠ[𝓝 z] fun z ↦ Φ.symm (blendCoord Φ ξ u T (l, z)) := by
      filter_upwards [continuous_fst.isOpen_preimage _ isOpen_Ioi |>.mem_nhds hq] with z' hz'
      exact blend_eq_symm_blendCoord hgood hz'
    have hmem : blendCoord Φ ξ u T (l, z) ∈ Φ.target :=
      blendCoord_mem_target hδ (hgood _ hq z.2).2 hl₀ hl₁
    exact ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hmem)).comp z
      (contDiffAt_blendCoord hgood hu hξ l hq).contMDiffAt).congr_of_eventuallyEq h

omit hδ hgood in
/-- The partial derivatives of the coordinate expression of the fully blended cylinder: along `s`
it is `(1 - β) ∂ₛ(Φ ∘ u) + β' (ξ - Φ ∘ u)`, along `t` it is `(1 - β) ∂ₜ(Φ ∘ u) + β ξ'`, for the
transition `β = smoothTransition (s - T)`. -/
private theorem fderiv_blendCoord_apply {z : ℝ × ℝ} (hA : DifferentiableAt ℝ (fun z ↦ Φ (u z)) z)
    (hξ : DifferentiableAt ℝ ξ z.2) (v : ℝ × ℝ) :
    fderiv ℝ (fun z ↦ blendCoord Φ ξ u T (1, z)) z v =
      (1 - smoothTransition (z.1 - T)) • fderiv ℝ (fun z ↦ Φ (u z)) z v +
        (v.1 * deriv smoothTransition (z.1 - T)) • (ξ z.2 - Φ (u z)) +
          (smoothTransition (z.1 - T) * v.2) • deriv ξ z.2 := by
  have hb : HasFDerivAt (fun z : ℝ × ℝ ↦ smoothTransition (z.1 - T))
      (deriv smoothTransition (z.1 - T) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    have := (smoothTransition.contDiff (n := 1)).differentiable (by norm_num) (z.1 - T)
    exact this.hasDerivAt.comp_hasFDerivAt z ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const T)
  have hX : HasFDerivAt (fun z : ℝ × ℝ ↦ ξ z.2)
      ((fderiv ℝ ξ z.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    hξ.hasFDerivAt.comp z hasFDerivAt_snd
  have h : HasFDerivAt (fun z ↦ Φ (u z) + smoothTransition (z.1 - T) • (ξ z.2 - Φ (u z))) _ z :=
    hA.hasFDerivAt.add (hb.smul (hX.sub hA.hasFDerivAt))
  simp only [blendCoord, one_mul]
  rw [h.fderiv]
  have hξv : fderiv ℝ ξ z.2 v.2 = v.2 • deriv ξ z.2 := by
    rw [← fderiv_apply_one_eq_deriv, ← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
  simp [hξv]
  module

omit hδ hgood in
/-- Along `s`, the coordinate expression of the fully blended cylinder has derivative of norm at
most `(1 + L) ε` where `Φ ∘ u` is `ε`-close in `C¹` to the stationary cylinder over `ξ`. -/
private theorem norm_fderiv_blendCoord_fst_le {z : ℝ × ℝ}
    (hA : DifferentiableAt ℝ (fun z ↦ Φ (u z)) z) (hξ : DifferentiableAt ℝ ξ z.2) {L ε : ℝ}
    (hL : ∀ x, ‖deriv smoothTransition x‖ ≤ L) (h₀ : ‖Φ (u z) - ξ z.2‖ ≤ ε)
    (h₁ : ‖fderiv ℝ (fun z ↦ Φ (u z)) z -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ z.2)‖ ≤ ε) :
    ‖fderiv ℝ (fun z ↦ blendCoord Φ ξ u T (1, z)) z (1, 0)‖ ≤ (1 + L) * ε := by
  set D := fderiv ℝ (fun z ↦ Φ (u z)) z - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ z.2)
  have hb₀ : 0 ≤ 1 - smoothTransition (z.1 - T) := by
    linarith [smoothTransition.le_one (z.1 - T)]
  have hD : fderiv ℝ (fun z ↦ Φ (u z)) z (1, 0) = D (1, 0) := by simp [D]
  have hn : ‖D (1, 0)‖ ≤ ε := (D.le_opNorm _).trans (by simpa using h₁)
  rw [fderiv_blendCoord_apply hA hξ, hD]
  simp only [one_mul, mul_zero, zero_smul, add_zero]
  calc _ ≤ ‖(1 - smoothTransition (z.1 - T)) • D (1, 0)‖ +
        ‖deriv smoothTransition (z.1 - T) • (ξ z.2 - Φ (u z))‖ := norm_add_le _ _
    _ ≤ ε + L * ε := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb₀, norm_sub_rev]
      have hL' := hL (z.1 - T)
      nlinarith [norm_nonneg (D (1, 0)), norm_nonneg (deriv smoothTransition (z.1 - T)),
        norm_nonneg (Φ (u z) - ξ z.2), smoothTransition.nonneg (z.1 - T)]
    _ = (1 + L) * ε := by ring

omit hδ hgood in
/-- Along `t`, the coordinate expression of the fully blended cylinder has derivative of norm at
most `2 C + ε` where `Φ ∘ u` is `ε`-close in `C¹` to the stationary cylinder over `ξ` and `ξ'` is
bounded by `C`. -/
private theorem norm_fderiv_blendCoord_snd_le {z : ℝ × ℝ}
    (hA : DifferentiableAt ℝ (fun z ↦ Φ (u z)) z) (hξ : DifferentiableAt ℝ ξ z.2) {C ε : ℝ}
    (hC : ‖deriv ξ z.2‖ ≤ C)
    (h₁ : ‖fderiv ℝ (fun z ↦ Φ (u z)) z -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ z.2)‖ ≤ ε) :
    ‖fderiv ℝ (fun z ↦ blendCoord Φ ξ u T (1, z)) z (0, 1)‖ ≤ 2 * C + ε := by
  set D := fderiv ℝ (fun z ↦ Φ (u z)) z - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ z.2)
  set b := smoothTransition (z.1 - T)
  have hb₀ : 0 ≤ 1 - b := by linarith [smoothTransition.le_one (z.1 - T)]
  have hD : fderiv ℝ (fun z ↦ Φ (u z)) z (0, 1) = D (0, 1) + deriv ξ z.2 := by simp [D]
  have hn : ‖D (0, 1)‖ ≤ ε := (D.le_opNorm _).trans (by simpa using h₁)
  rw [fderiv_blendCoord_apply hA hξ, hD]
  simp only [zero_mul, zero_smul, add_zero, mul_one]
  calc _ ≤ ‖(1 - b) • (D (0, 1) + deriv ξ z.2)‖ + ‖b • deriv ξ z.2‖ := norm_add_le _ _
    _ ≤ (ε + C) + C := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb₀,
        Real.norm_of_nonneg (smoothTransition.nonneg _)]
      have h₃ : ‖D (0, 1) + deriv ξ z.2‖ ≤ ε + C := (norm_add_le _ _).trans (add_le_add hn hC)
      have h₄ : b * ‖deriv ξ z.2‖ ≤ C := by
        nlinarith [smoothTransition.le_one (z.1 - T), smoothTransition.nonneg (z.1 - T),
          norm_nonneg (deriv ξ z.2)]
      nlinarith [norm_nonneg (D (0, 1) + deriv ξ z.2), smoothTransition.nonneg (z.1 - T)]
    _ = 2 * C + ε := by ring

omit hδ hgood in
/-- With weight `0` the blended cylinder is the cylinder itself, if its part beyond `T` lies in the
source of `Φ`. -/
private theorem blend_zero (hsrc : ∀ z : ℝ × ℝ, T < z.1 → u z ∈ Φ.source) :
    blend Φ ξ u T 0 = u := by
  funext z
  by_cases hz : z.1 ≤ T
  · exact blend_of_le hz
  · rw [blend_eq_symm (hsrc z (not_le.1 hz)), zero_mul, zero_smul, add_zero]
    exact Φ.left_inv (hsrc z (not_le.1 hz))

omit hδ hgood in
/-- Beyond `T + 1` the fully blended cylinder is the stationary cylinder over `Φ⁻¹ ∘ ξ`. -/
private theorem blend_one_of_le {z : ℝ × ℝ} (hz : T + 1 ≤ z.1) :
    blend Φ ξ u T 1 z = Φ.symm (ξ z.2) := by
  have : ¬ z.1 ≤ T := by linarith
  simp only [blend, this, ↓reduceIte, one_mul,
    smoothTransition.one_of_one_le (by linarith : 1 ≤ z.1 - T), one_smul, add_sub_cancel]

omit hδ hgood in
/-- The blended cylinders of a `1`-periodic cylinder and loop are `1`-periodic. -/
private theorem blend_add_one (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hξp : Periodic ξ 1)
    (l : ℝ) (z : ℝ × ℝ) : blend Φ ξ u T l (z.1, z.2 + 1) = blend Φ ξ u T l z := by
  simp only [blend, hup, hξp z.2]

omit hδ hgood in
/-- **The blended family at `+∞`.** If the cylinder read through `Φ` converges to `ξ` uniformly in
the angle, the loops of the blended cylinders converge to `Φ⁻¹ ∘ ξ`, locally uniformly in the
weight. -/
private theorem tendsto_blend_atTop (hξ : Continuous ξ) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (htend : Tendsto (fun z : ℝ × ℝ ↦ Φ (u z) - ξ z.2) (atTop ×ˢ ⊤) (𝓝 0)) (μ : unitInterval)
    (t : ℝ) : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ blend Φ ξ u T q.1 (max q.2.1 0, q.2.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 (Φ.symm (ξ t))) := by
  have hs : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ q.2.1) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) atTop :=
    tendsto_fst.comp tendsto_snd
  have ht : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ q.2.2) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 t) :=
    tendsto_snd.comp tendsto_snd
  -- The coordinate expression is `ξ` plus a multiple of `Φ ∘ u - ξ` of weight at most one.
  have hA : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ Φ (u q.2) - ξ q.2.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 0) :=
    htend.comp (tendsto_snd.mono_right (prod_mono le_rfl le_top))
  have hc : Tendsto
      (fun q : unitInterval × ℝ × ℝ ↦ ξ q.2.2 + (1 - (q.1 : ℝ)) • (Φ (u q.2) - ξ q.2.2))
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 t)) (𝓝 (ξ t)) := by
    rw [← add_zero (ξ t)]
    refine (hξ.tendsto t).comp ht |>.add ?_
    refine squeeze_zero_norm (fun q ↦ ?_) (tendsto_norm_zero.comp hA)
    rw [norm_smul, Real.norm_of_nonneg (by linarith [unitInterval.le_one q.1])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [unitInterval.nonneg q.1])
  refine ((Φ.symm.contMDiffOn.continuousOn.continuousAt
    (Φ.open_target.mem_nhds (hξΦ t))).tendsto.comp hc).congr' ?_
  filter_upwards [hs.eventually_ge_atTop (max (T + 1) 0)] with q hq
  have h0 : max q.2.1 0 = q.2.1 := max_eq_left (le_of_max_le_right hq)
  have hq := le_of_max_le_left hq
  have hT : ¬ q.2.1 ≤ T := by linarith
  simp only [Function.comp_apply, blend, h0, hT, ↓reduceIte,
    smoothTransition.one_of_one_le (by linarith : 1 ≤ q.2.1 - T), mul_one]
  congr 1
  rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
  abel

omit hδ hgood in
/-- **The blended family at `-∞`.** For `T ≥ 0` the loops of the blended cylinders clamped at the
height `0` are eventually the loop of `u` at height `0`. -/
private theorem tendsto_blend_atBot (hu : Continuous u) (hT : 0 ≤ T) (μ : unitInterval) (t : ℝ) :
    Tendsto (fun q : unitInterval × ℝ × ℝ ↦ blend Φ ξ u T q.1 (max q.2.1 0, q.2.2))
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 (u (0, t))) := by
  have hs : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ q.2.1) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) atBot :=
    tendsto_fst.comp tendsto_snd
  have ht : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ q.2.2) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 t)) (𝓝 t) :=
    tendsto_snd.comp tendsto_snd
  refine ((hu.comp (continuous_const.prodMk continuous_id)).tendsto t |>.comp ht).congr' ?_
  filter_upwards [hs.eventually_le_atBot 0] with q hq
  simp [max_eq_right hq, blend_of_le (z := (0, q.2.2)) hT]

section Deformation

variable {x y : M} {γ₀ : Path x x} {γ₁ : Path y y}

omit hδ hgood in
/-- The fully blended cylinder does not change when its height is clamped at `T + 1`. -/
private theorem blend_one_min (a t : ℝ) :
    blend Φ ξ u T 1 (min a (T + 1), t) = blend Φ ξ u T 1 (a, t) := by
  rcases le_total a (T + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, blend_one_of_le (z := (T + 1, t)) le_rfl,
      blend_one_of_le (z := (a, t)) h]

/-- **Reparametrizing by the sigmoid.** A free homotopy of loops traced by the fully blended
cylinder `v`, clamped at the height `0`, transports raw caps as the smooth free homotopy
`(r, t) ↦ v((T + 1) r, t)`. -/
private theorem exists_transportAlong_eq_sigmoid (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1)
    (hT : 0 ≤ T)
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = blend Φ ξ u T 1 (max (Real.log (r / (1 - r))) 0, t))
    (hγ₀ : ∀ t : unitInterval, u (0, t) = γ₀ t) (hγ₁ : ∀ t : unitInterval, Φ.symm (ξ t) = γ₁ t)
    (D : RawCap γ₀) :
    ∃ G : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1,
      (∀ r t : unitInterval, G (r, t) = blend Φ ξ u T 1 ((T + 1) * r, t)) ∧
        RawCap.transportAlong F D = RawCap.transportAlong G D := by
  set v := blend Φ ξ u T 1
  have hvc : Continuous v := (contMDiff_blend hδ hgood hu hξ zero_le_one le_rfl).continuous
  have hv₀ (t : ℝ) : v (0, t) = u (0, t) := blend_of_le (z := (0, t)) hT
  have hv₁ (t : ℝ) : v (T + 1, t) = Φ.symm (ξ t) := blend_one_of_le (z := (T + 1, t)) le_rfl
  set a := sigmoidHeight T
  have hlim (t : ℝ) (l : Filter (unitInterval × ℝ × ℝ)) (c : ℝ)
      (hac : Tendsto a l (𝓝 c)) (ht : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ q.2.2) l (𝓝 t)) :
      Tendsto (fun q ↦ v (a q, q.2.2)) l (𝓝 (v (c, t))) :=
    (hvc.tendsto (c, t)).comp (hac.prodMk_nhds ht)
  obtain ⟨G, hG, e⟩ := RawCap.exists_transportAlong_eq_of_continuous (fun μ z ↦ v (a (μ, z), z.2))
    (hvc.comp ((continuous_sigmoidHeight T).prodMk (continuous_snd.comp continuous_snd)))
    (fun μ s ↦ by simpa [a, sigmoidHeight] using (blend_add_one hup hξp 1 (a (μ, (s, 0)), 0)).symm)
    (fun μ t ↦ by
      rw [← hγ₀, ← hv₀]
      exact hlim t _ 0 (tendsto_sigmoidHeight_atBot hT μ t) (tendsto_snd.comp tendsto_snd))
    (fun μ t ↦ by
      rw [← hγ₁, ← hv₁]
      exact hlim t _ (T + 1) (tendsto_sigmoidHeight_atTop μ t) (tendsto_snd.comp tendsto_snd))
    F (fun r t hr ↦ by
      simp only [hF r t hr, a, sigmoidHeight, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul,
        add_zero]
      exact (blend_one_min _ _).symm) D
  refine ⟨G, fun r t ↦ ?_, e⟩
  rcases eq_or_ne r 0 with rfl | hr₀
  · simp [← hγ₀, hv₀]
  rcases eq_or_ne r 1 with rfl | hr₁
  · simp [← hγ₁, hv₁]
  have hr : (r : ℝ) ∈ Ioo 0 1 :=
    ⟨unitInterval.pos_iff_ne_zero.2 hr₀, unitInterval.lt_one_iff_ne_one.2 hr₁⟩
  rw [hG r t hr]
  simp [a, sigmoidHeight, Real.sigmoid_log_div_one_sub hr.1 hr.2, mul_comm]

/-- **Deforming to the blended cylinder.** Transport of a raw cap along the free homotopy of loops
traced by `u` from its loop at height `0` to its asymptotic loop `Φ⁻¹ ∘ ξ` is transport along the
smooth free homotopy `(r, t) ↦ v((T + 1) r, t)` of the fully blended cylinder `v`. -/
private theorem exists_transportAlong_eq_blend (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1)
    (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (htend : Tendsto (fun z : ℝ × ℝ ↦ Φ (u z) - ξ z.2) (atTop ×ˢ ⊤) (𝓝 0)) (hT : 0 ≤ T)
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (hγ₀ : ∀ t : unitInterval, u (0, t) = γ₀ t) (hγ₁ : ∀ t : unitInterval, Φ.symm (ξ t) = γ₁ t)
    (D : RawCap γ₀) :
    ∃ G : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1,
      (∀ r t : unitInterval, G (r, t) = blend Φ ξ u T 1 ((T + 1) * r, t)) ∧
        RawCap.transportAlong F D = RawCap.transportAlong G D := by
  have hsrc (z : ℝ × ℝ) (hz : T < z.1) : u z ∈ Φ.source := (hgood z.1 (by linarith) z.2).1
  -- First deform the weight of the blending from `0` to `1`, keeping the clamp at `0`.
  obtain ⟨G₁, hG₁, e₁⟩ := RawCap.exists_transportAlong_eq_of_continuous
    (fun μ z ↦ blend Φ ξ u T μ (max z.1 0, z.2))
    ((continuous_blend hδ hgood hu.continuous hξ.continuous).comp (continuous_fst.prodMk
      (((continuous_fst.comp continuous_snd).max continuous_const).prodMk
        (continuous_snd.comp continuous_snd))))
    (fun μ s ↦ by simpa using (blend_add_one hup hξp (μ : ℝ) (max s 0, 0)).symm)
    (fun μ t ↦ by rw [← hγ₀]; exact tendsto_blend_atBot hu.continuous hT μ t)
    (fun μ t ↦ by rw [← hγ₁]; exact tendsto_blend_atTop hξ.continuous hξΦ htend μ t)
    F (fun r t hr ↦ by simp [hF r t hr, blend_zero hsrc]) D
  -- Then reparametrize the clamp by the sigmoid onto `[0, T + 1]`.
  obtain ⟨G, hG, e₂⟩ := exists_transportAlong_eq_sigmoid hδ hgood hu hup hξ hξp hT G₁
    (fun r t hr ↦ by simpa using hG₁ r t hr) hγ₀ hγ₁ D
  exact ⟨G, hG, e₁.trans e₂⟩

end Deformation

section Estimate

variable [IsManifold I 1 M] [FiniteDimensional ℝ V] {φ : RoughForm I M W 2}

omit hδ hgood in
variable (Φ φ) in
/-- The form `φ` read through `Φ⁻¹`, as a flat form on the model space `V`. -/
private def chartForm : V → V [⋀^Fin 2]→L[ℝ] W := mpullback 𝓘(ℝ, V) I Φ.symm φ

omit hδ hgood [FiniteDimensional ℝ V] in
/-- A continuous two-form read through `Φ⁻¹` is continuous on the target of `Φ`. -/
private theorem continuousOn_chartForm (hφ : IsSmoothForm I 0 φ) :
    ContinuousOn (chartForm Φ φ) Φ.target := fun p hp ↦
  (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (n := 0)
    ((hφ.contMDiff (Φ.symm p)).mpullback_form
      (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hp)) (by simp)).contMDiffWithinAt
    ).continuousWithinAt

omit hδ hgood [IsManifold I 1 M] [FiniteDimensional ℝ V] in
/-- The norm bound of `φ` read through `Φ⁻¹` on a pair of vectors. -/
private theorem norm_chartForm_apply_le (p a b : V) :
    ‖chartForm Φ φ p ![a, b]‖ ≤ ‖chartForm Φ φ p‖ * (‖a‖ * ‖b‖) := by
  simpa [Fin.prod_univ_two] using (chartForm Φ φ p).le_opNorm ![a, b]

omit hδ [IsManifold I 1 M] [FiniteDimensional ℝ V] in
/-- On the collar, the integrand of the integral of `φ` over the fully blended cylinder, read
through `Φ`, is bounded by `B (1 + L) ε (2 C + ε)`. -/
private theorem norm_chartForm_blendCoord_le (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hξ : ContDiff ℝ ∞ ξ) {B L C ε : ℝ}
    (hB : ∀ p ∈ Metric.cthickening δ (range ξ), ‖chartForm Φ φ p‖ ≤ B)
    (hL : ∀ x, ‖deriv smoothTransition x‖ ≤ L) (hC : ∀ t, ‖deriv ξ t‖ ≤ C)
    (hε : ∀ s, T ≤ s → ∀ t, ‖Φ (u (s, t)) - ξ t‖ ≤ ε ∧
      ‖fderiv ℝ (fun z ↦ Φ (u z)) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) {s : ℝ} (hs : T ≤ s)
    (t : ℝ) :
    ‖chartForm Φ φ (blendCoord Φ ξ u T (1, (s, t)))
        ![fderiv ℝ (fun z ↦ blendCoord Φ ξ u T (1, z)) (s, t) (1, 0),
          fderiv ℝ (fun z ↦ blendCoord Φ ξ u T (1, z)) (s, t) (0, 1)]‖ ≤
      B * ((1 + L) * ε * (2 * C + ε)) := by
  have hs₁ : T - 1 < s := by linarith
  obtain ⟨h₀, h₁⟩ := hε s hs t
  have hA := (contDiffAt_comp hgood hu (z := (s, t)) hs₁).differentiableAt (by simp)
  have hξd := (hξ.differentiable (by simp)) t
  have hgs := norm_fderiv_blendCoord_fst_le (T := T) hA hξd hL h₀ h₁
  have hgt := norm_fderiv_blendCoord_snd_le (T := T) hA hξd (hC t) h₁
  have hBp := hB _ (blendCoord_mem_cthickening (T := T) (q := (1, (s, t))) (hgood _ hs₁ _).2
    zero_le_one le_rfl)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans hBp
  have hε₀ : 0 ≤ (1 + L) * ε := (norm_nonneg _).trans hgs
  calc _ ≤ _ := norm_chartForm_apply_le _ _ _
    _ ≤ B * ((1 + L) * ε * (2 * C + ε)) := by gcongr

omit [IsManifold I 1 M] [FiniteDimensional ℝ V] in
/-- **The collar estimate.** If beyond `T` the cylinder read through `Φ` is `ε`-close in `C¹` to
the stationary cylinder over `ξ`, the integral of `φ` over the collar `[T, T + 1] × [0, 1]` of the
blended cylinder is `O(ε)`. -/
private theorem norm_rectangleIntegral_blend_le (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hξ : ContDiff ℝ ∞ ξ) {B L C ε : ℝ}
    (hB : ∀ p ∈ Metric.cthickening δ (range ξ), ‖chartForm Φ φ p‖ ≤ B)
    (hL : ∀ x, ‖deriv smoothTransition x‖ ≤ L) (hC : ∀ t, ‖deriv ξ t‖ ≤ C)
    (hε : ∀ s, T ≤ s → ∀ t, ‖Φ (u (s, t)) - ξ t‖ ≤ ε ∧
      ‖fderiv ℝ (fun z ↦ Φ (u z)) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) :
    ‖rectangleIntegral φ (blend Φ ξ u T 1) (T, 0) (T + 1, 1)‖ ≤
      B * ((1 + L) * ε * (2 * C + ε)) := by
  set g : ℝ × ℝ → V := fun z ↦ blendCoord Φ ξ u T (1, z)
  have hT : T ≤ T + 1 := by linarith
  have hmem (z : ℝ × ℝ) (hz : T - 1 < z.1) : g z ∈ Metric.cthickening δ (range ξ) :=
    blendCoord_mem_cthickening (hgood _ hz _).2 zero_le_one le_rfl
  have hIoo (z : ℝ × ℝ) (hz : z ∈ uIoo T (T + 1) ×ˢ uIoo (0 : ℝ) 1) : T - 1 < z.1 := by
    have := hz.1.1
    rw [min_eq_left hT] at this
    linarith
  -- On the collar the blended cylinder is `Φ⁻¹ ∘ g`.
  have heq : EqOn (blend Φ ξ u T 1) (Φ.symm ∘ g) ([[T, T + 1]] ×ˢ [[(0 : ℝ), 1]]) := by
    rintro z ⟨hz, -⟩
    rw [uIcc_of_le hT] at hz
    exact blend_eq_symm_blendCoord hgood (by linarith [hz.1])
  rw [rectangleIntegral_congr heq, ← rectangleIntegral_mpullback (I := 𝓘(ℝ, V)) φ
    (fun z hz ↦ Φ.symm.mdifferentiableAt (by simp) (hδ (hmem z (hIoo z hz))))
    (fun z hz ↦ (contDiffAt_blendCoord hgood hu hξ 1 (hIoo z hz)).contMDiffAt.mdifferentiableAt
      (by simp)), rectangleIntegral_eq]
  -- For maps into the model space `V` the manifold derivative is the Fréchet derivative, and
  -- `NormedSpace.fromTangentSpace` is the identity of `V`, by definition.
  simp only [mfderiv_eq_fderiv]
  change ‖∫ s in T..T + 1, ∫ t in (0 : ℝ)..1,
    chartForm Φ φ (g (s, t)) ![fderiv ℝ g (s, t) (1, 0), fderiv ℝ g (s, t) (0, 1)]‖ ≤ _
  have hK : ∀ s ∈ Ι T (T + 1), ∀ t ∈ Ι (0 : ℝ) 1,
      ‖chartForm Φ φ (g (s, t)) ![fderiv ℝ g (s, t) (1, 0), fderiv ℝ g (s, t) (0, 1)]‖ ≤
        B * ((1 + L) * ε * (2 * C + ε)) := fun s hs t _ ↦
    norm_chartForm_blendCoord_le hgood hu hξ hB hL hC hε
      (by rw [uIoc_of_le hT] at hs; exact hs.1.le) t
  calc _ ≤ B * ((1 + L) * ε * (2 * C + ε)) * |T + 1 - T| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦
          (intervalIntegral.norm_integral_le_of_norm_le_const (hK s hs)).trans (by simp)
    _ = B * ((1 + L) * ε * (2 * C + ε)) := by simp

end Estimate


section Area

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {φ : RoughForm I M W 2} {x y : M} {γ₀ : Path x x} {γ₁ : Path y y}

/-- **The area along the blended cylinder.** Transport of a raw cap along the smooth free homotopy
`(r, t) ↦ v((T + 1) r, t)` of the fully blended cylinder subtracts the integral of `φ` over `u` on
`[0, T] × [0, 1]` and over `v` on the collar `[T, T + 1] × [0, 1]` from its area. -/
private theorem area_transportAlong_eq_sub (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z)
    (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1) (hT : 0 ≤ T)
    (G : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hG : ∀ r t : unitInterval, G (r, t) = blend Φ ξ u T 1 ((T + 1) * r, t))
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₀) :
    RawCap.area φ h₁ (RawCap.transportAlong G D) = RawCap.area φ h₀ D -
      (rectangleIntegral φ u (0, 0) (T, 1) +
        rectangleIntegral φ (blend Φ ξ u T 1) (T, 0) (T + 1, 1)) := by
  set v := blend Φ ξ u T 1
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ v := contMDiff_blend hδ hgood hu hξ zero_le_one le_rfl
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  have hσ : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ ((T + 1) * z.1, z.2) := by fun_prop
  rw [RawCap.area_transportAlong_of_forall_apply_eq hφ hdφ G (hv.comp hσ.contMDiff)
    (fun z ↦ blend_add_one hup hξp 1 ((T + 1) * z.1, z.2)) (fun r t ↦ hG r t) h₀ h₁ D]
  congr 1
  -- Rescale the first coordinate, then split the rectangle at the height `T`.
  have hscale := rectangleIntegral_comp_prodMap hφ₀ (hv.of_le (by simp)) (a := (0, 0))
    (b := (1, 1)) (σ := fun r ↦ (T + 1) * r) (σ' := fun _ ↦ T + 1)
    (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul (T + 1)) continuousOn_const
  simp only [mul_zero, mul_one] at hscale
  rw [show (v ∘ fun z : ℝ × ℝ ↦ ((T + 1) * z.1, z.2)) = v ∘ Prod.map (fun r ↦ (T + 1) * r) id
      from rfl, hscale, ← rectangleIntegral_add_adjacent_fst hφ₀ (hv.of_le (by simp)) (0, 0)
      (T + 1, 1) T]
  congr 1
  refine rectangleIntegral_congr fun z hz ↦ blend_of_le ?_
  simpa [max_eq_right hT] using hz.1.2

end Area

end ConvergentEnd

namespace ConvergentEnd

variable {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {ξ : ℝ → V} {u : ℝ × ℝ → M} {x y : M}
  {γ₀ : Path x x} {γ₁ : Path y y}
  {F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1}

private theorem apply_sigmoid
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t)) (s : ℝ) (t : unitInterval) :
    F (unitInterval.sigmoid s, t) = u (max s 0, t) := by
  rw [hF _ t ⟨Real.sigmoid_pos s, Real.sigmoid_lt_one s⟩]
  -- The sigmoid into `[0, 1]` is the real sigmoid, by definition.
  have : (unitInterval.sigmoid s : ℝ) = Real.sigmoid s := rfl
  rw [this, Real.log_sigmoid_div_one_sub]

/-- The loop `γ₀` at which the free homotopy starts is the loop of `u` at height `0`. -/
private theorem apply_zero_eq [T2Space M]
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t)) (t : unitInterval) :
    u (0, t) = γ₀ t := by
  have h := (F.continuous.tendsto (0, t)).comp
    (unitInterval.tendsto_sigmoid_atBot.prodMk_nhds (tendsto_const_nhds (x := t)))
  rw [F.apply_zero] at h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [eventually_le_atBot 0] with s hs
  simp [apply_sigmoid hF, max_eq_right hs]

/-- The loop `γ₁` at which the free homotopy ends is the asymptotic loop `Φ⁻¹ ∘ ξ` of `u`. -/
private theorem apply_one_eq [T2Space M] (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ.source)
    (htend : Tendsto (fun z : ℝ × ℝ ↦ Φ (u z) - ξ z.2) (atTop ×ˢ ⊤) (𝓝 0))
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t)) (t : unitInterval) :
    Φ.symm (ξ t) = γ₁ t := by
  have h := (F.continuous.tendsto (1, t)).comp
    (unitInterval.tendsto_sigmoid_atTop.prodMk_nhds (tendsto_const_nhds (x := t)))
  rw [F.apply_one] at h
  -- Along the end, `u` is `Φ⁻¹` of `Φ ∘ u`, which tends to `ξ`.
  have hΦ : Tendsto (fun s ↦ Φ (u (s, t))) atTop (𝓝 (ξ t)) := by
    have := (htend.comp ((tendsto_id (x := atTop)).prodMk
      (tendsto_top (f := fun _ : ℝ ↦ (t : ℝ))))).add_const (ξ t)
    simpa [Function.comp_def] using this
  refine tendsto_nhds_unique (((Φ.symm.contMDiffOn.continuousOn.continuousAt
    (Φ.open_target.mem_nhds (hξΦ t))).tendsto.comp hΦ).congr' ?_) h
  filter_upwards [hsrc, eventually_ge_atTop 0] with s hs hs₀
  simp [apply_sigmoid hF, max_eq_left hs₀, Φ.left_inv (hs t)]

/-- A neighbourhood of the asymptotic loop in which the blending takes place: a closed thickening of
the range of `ξ` inside the target of `Φ`, and a height beyond which `u` stays in it. -/
private theorem exists_cthickening_subset_target (hξ : Continuous ξ) (hξp : Periodic ξ 1)
    (hξΦ : ∀ t, ξ t ∈ Φ.target) (hsrc : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ.source)
    (htend : Tendsto (fun z : ℝ × ℝ ↦ Φ (u z) - ξ z.2) (atTop ×ˢ ⊤) (𝓝 0)) :
    ∃ δ > 0, Metric.cthickening δ (range ξ) ⊆ Φ.target ∧
      ∃ s₀, ∀ s ≥ s₀, ∀ t, u (s, t) ∈ Φ.source ∧ ‖Φ (u (s, t)) - ξ t‖ ≤ δ := by
  obtain ⟨δ, hδ, hsub⟩ := (hξp.compact_of_continuous one_ne_zero hξ).exists_cthickening_subset_open
    Φ.open_target (range_subset_iff.2 hξΦ)
  refine ⟨δ, hδ, hsub, ?_⟩
  have hclose : ∀ᶠ s in atTop, ∀ t, ‖Φ (u (s, t)) - ξ t‖ ≤ δ :=
    mem_prod_top.1 ((tendsto_norm_zero.comp htend).eventually (ge_mem_nhds hδ))
  obtain ⟨s₀, hs₀⟩ := (hsrc.and hclose).exists_forall_of_atTop
  exact ⟨s₀, fun s hs t ↦ ⟨(hs₀ s hs).1 t, (hs₀ s hs).2 t⟩⟩

/-- `C⁰` convergence of the cylinder read through `Φ` to `ξ`, uniformly in the angle. -/
private theorem tendsto_sub_of_forall_eventually
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) :
    Tendsto (fun z : ℝ × ℝ ↦ Φ (u z) - ξ z.2) (atTop ×ˢ ⊤) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη ↦ mem_prod_top.2 ?_
  filter_upwards [hconv (η / 2) (by positivity)] with s hs t
  rw [dist_zero_right]
  linarith [hs t, norm_nonneg (fderiv ℝ (Φ ∘ u) (s, t) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t))]

/-- Bounds for the collar estimate: of `φ` read through `Φ⁻¹` near the range of `ξ`, of the
derivative of the transition function and of the derivative of `ξ`. -/
private theorem exists_collar_bounds [IsManifold I 1 M] [FiniteDimensional ℝ V]
    {φ : RoughForm I M W 2}
    (hφ : IsSmoothForm I 0 φ) (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1) {δ : ℝ}
    (hδ : Metric.cthickening δ (range ξ) ⊆ Φ.target) :
    ∃ B L C : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ 0 ≤ C ∧
      (∀ p ∈ Metric.cthickening δ (range ξ), ‖chartForm Φ φ p‖ ≤ B) ∧
        (∀ x, ‖deriv smoothTransition x‖ ≤ L) ∧ ∀ t, ‖deriv ξ t‖ ≤ C := by
  have hK := (hξp.compact_of_continuous one_ne_zero hξ.continuous).cthickening (r := δ)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((continuousOn_chartForm hφ).mono hδ)
  obtain ⟨L, hL⟩ := smoothTransition.exists_forall_norm_deriv_le
  have hξ'p : Periodic (deriv ξ) 1 := fun t ↦ by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · t) (funext hξp)
  obtain ⟨C, hC⟩ := (hξ'p.isBounded_of_continuous one_ne_zero
    (hξ.continuous_deriv (by simp))).exists_norm_le
  -- The bounds are nonnegative, being bounds of norms.
  refine ⟨B, L, C, (norm_nonneg _).trans (hB (ξ 0) (Metric.self_subset_cthickening _
    (mem_range_self 0))), (norm_nonneg _).trans (hL 0), (norm_nonneg _).trans
    (hC _ (mem_range_self 0)), hB, hL, fun t ↦ hC _ (mem_range_self t)⟩

omit [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] in
/-- The choice of `ε` in the collar estimate:
`B (1 + L) ε (2 C + ε) ≤ K ε ≤ K η / (2 (K + 1)) < η` for `K = B (1 + L) (2 C + 1)`. -/
private theorem collar_lt {B L C η ε : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hC : 0 ≤ C) (hη : 0 < η)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hε₂ : ε ≤ η / (2 * (B * (1 + L) * (2 * C + 1) + 1))) :
    B * ((1 + L) * ε * (2 * C + ε)) < η := by
  set K := B * (1 + L) * (2 * C + 1)
  have hK : 0 ≤ K := by positivity
  have h₁ : B * ((1 + L) * ε * (2 * C + ε)) ≤ K * ε := by
    have : (1 + L) * ε * (2 * C + ε) ≤ (1 + L) * ε * (2 * C + 1) := by gcongr
    calc _ ≤ B * ((1 + L) * ε * (2 * C + 1)) := by gcongr
      _ = K * ε := by ring
  calc _ ≤ K * ε := h₁
    _ ≤ K * (η / (2 * (K + 1))) := by gcongr
    _ < η := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- **The collars vanish in the limit.** If beyond some height the cylinder read through `Φ`
converges in `C¹` to the stationary cylinder over `ξ`, uniformly in the angle, the integral of a
continuous two-form over the collar `[T, T + 1] × [0, 1]` of the fully blended cylinder tends to
`0` as `T → ∞`. -/
private theorem tendsto_rectangleIntegral_blend [IsManifold I 1 M] [FiniteDimensional ℝ V]
    {φ : RoughForm I M W 2}
    (hφ : IsSmoothForm I 0 φ) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u) (hξ : ContDiff ℝ ∞ ξ)
    (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) :
    Tendsto (fun T ↦ rectangleIntegral φ (blend Φ ξ u T 1) (T, 0) (T + 1, 1)) atTop (𝓝 0) := by
  obtain ⟨δ, -, hδ, s₀, hs₀⟩ := exists_cthickening_subset_target hξ.continuous hξp hξΦ hsrc
    (tendsto_sub_of_forall_eventually hconv)
  obtain ⟨B, L, C, hB₀, hL₀, hC₀, hB, hL, hC⟩ := exists_collar_bounds hφ hξ hξp hδ
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  set ε := min 1 (η / (2 * (B * (1 + L) * (2 * C + 1) + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨s₁, hs₁⟩ := (hconv ε hε).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (max (s₀ + 1) s₁)] with T hT
  have hT₀ := le_of_max_le_left hT
  have hT₁ := le_of_max_le_right hT
  have hε' (s : ℝ) (hs : T ≤ s) (t : ℝ) : ‖Φ (u (s, t)) - ξ t‖ ≤ ε ∧
      ‖fderiv ℝ (fun z ↦ Φ (u z)) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
    have h := hs₁ s (hT₁.trans hs) t
    exact ⟨le_of_add_le_of_nonneg_left h (norm_nonneg _),
      le_of_add_le_of_nonneg_right h (norm_nonneg _)⟩
  have h := norm_rectangleIntegral_blend_le hδ
    (fun s hs t ↦ hs₀ s (by linarith) t) hu hξ hB hL hC hε'
  rw [dist_zero_right]
  exact h.trans_lt (collar_lt hB₀ hL₀ hC₀ hη hε.le (min_le_left _ _) (min_le_right _ _))

end ConvergentEnd


section Main

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [FiniteDimensional ℝ V] {φ : RoughForm I M W 2} {u : ℝ × ℝ → M}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {ξ : ℝ → V} {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y}

/-- **The area of a cap lifted along a convergent end.** Let `u` be a smooth map of the plane of
period one in its second coordinate, into a compact manifold, whose loops converge in `C¹` as
`s → ∞`, read through a chart `Φ` with values in a normed space `V`, to the loop `ξ` of `V`:
beyond some height `u` lies in the source of `Φ`, and `Φ ∘ u` converges to the stationary
cylinder `(s, t) ↦ ξ t` with its first derivative, uniformly in `t`. Let `F` be the free homotopy
of loops traced by `u` along `[0, ∞)`, from its loop `γ₀` at height `0` to its asymptotic loop
`γ₁ = Φ⁻¹ ∘ ξ`, and let `φ` be a closed `C¹` two-form. If both loops have smooth based caps, then
for every raw cap `D` of `γ₀` the integral of `φ` over `u` on `[0, T] × [0, 1]` converges as
`T → ∞`, to the area of `D` minus that of the cap lifted along `F`. -/
theorem RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1)
    (hξΦ : ∀ t, ξ t ∈ Φ.target) (hsrc : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₀) :
    Tendsto (fun T ↦ rectangleIntegral φ u (0, 0) (T, 1)) atTop
      (𝓝 (RawCap.area φ h₀ D - RawCap.area φ h₁ (RawCap.transportAlong F D))) := by
  have htend := ConvergentEnd.tendsto_sub_of_forall_eventually hconv
  obtain ⟨δ, -, hδ, s₀, hs₀⟩ := ConvergentEnd.exists_cthickening_subset_target hξ.continuous hξp
    hξΦ hsrc htend
  have hE := ConvergentEnd.tendsto_rectangleIntegral_blend (hφ.of_le (by norm_num)) hu hξ hξp hξΦ
    hsrc hconv
  have h := (tendsto_const_nhds (x := RawCap.area φ h₀ D -
    RawCap.area φ h₁ (RawCap.transportAlong F D))).sub hE
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (max (s₀ + 1) 0)] with T hT
  have hT₀ : 0 ≤ T := le_of_max_le_right hT
  have hgood (s : ℝ) (hs : T - 1 < s) (t : ℝ) :
      u (s, t) ∈ Φ.source ∧ ‖Φ (u (s, t)) - ξ t‖ ≤ δ :=
    hs₀ s (by linarith [le_of_max_le_left hT]) t
  obtain ⟨G, hG, e⟩ := ConvergentEnd.exists_transportAlong_eq_blend hδ hgood hu hup hξ hξp hξΦ
    htend hT₀ F hF (ConvergentEnd.apply_zero_eq hF)
    (ConvergentEnd.apply_one_eq hξΦ hsrc htend hF) D
  rw [e, ConvergentEnd.area_transportAlong_eq_sub hδ hgood hφ hdφ hu hup hξ hξp hT₀ G hG h₀ h₁ D]
  abel

/-- **The area of a cap lifted along a convergent end**, for an integrable pullback. Under the
hypotheses of `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong`, if
`u^* φ` is integrable over the half-cylinder `[0, ∞) × [0, 1]`, lifting a raw cap of the loop of
`u` at height `0` along `u` to its asymptotic loop subtracts the integral of `φ` over the
half-cylinder from its area. -/
theorem RawCap.area_transportAlong_eq_sub_setIntegral (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hξ : ContDiff ℝ ∞ ξ) (hξp : Periodic ξ 1)
    (hξΦ : ∀ t, ξ t ∈ Φ.target) (hsrc : ∀ᶠ s in atTop, ∀ t, u (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : IntegrableOn (fun z ↦ φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (Ici 0 ×ˢ Icc 0 1))
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (D : RawCap γ₀) :
    RawCap.area φ h₁ (RawCap.transportAlong F D) = RawCap.area φ h₀ D -
      ∫ z in Ici 0 ×ˢ Icc 0 1, φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  -- The rectangles `[0, T] × [0, 1]` exhaust the half-cylinder.
  have hU : ⋃ T : ℝ, Icc ((0 : ℝ), (0 : ℝ)) (T, 1) = Ici 0 ×ˢ Icc 0 1 := by
    ext ⟨s, t⟩
    simp only [mem_iUnion, mem_Icc, Prod.mk_le_mk, mem_prod, mem_Ici]
    exact ⟨fun ⟨_, ⟨hs, ht⟩, _, ht'⟩ ↦ ⟨hs, ht, ht'⟩,
      fun ⟨hs, ht, ht'⟩ ↦ ⟨s, ⟨hs, ht⟩, le_rfl, ht'⟩⟩
  have hlim := tendsto_setIntegral_of_monotone (μ := volume)
    (s := fun T : ℝ ↦ Icc ((0 : ℝ), (0 : ℝ)) (T, 1)) (fun _ ↦ measurableSet_Icc)
    (fun _ _ hab ↦ Icc_subset_Icc le_rfl ⟨hab, le_rfl⟩) (hU ▸ hint)
  rw [hU] at hlim
  have h := tendsto_nhds_unique (hlim.congr' ?_)
    (RawCap.tendsto_rectangleIntegral_area_sub_area_transportAlong hφ hdφ hu hup hξ hξp hξΦ hsrc
      hconv F hF h₀ h₁ D)
  · rw [h, sub_sub_cancel]
  · filter_upwards [eventually_ge_atTop 0] with T hT
    exact (hφ.of_le (by norm_num)).setIntegral_eq_rectangleIntegral (hu.of_le (by simp))
      (Prod.mk_le_mk.2 ⟨hT, zero_le_one⟩)

end Main

end TauCeti.Floer

namespace TauCeti.Floer.SphericalCapClass

open CategoryTheory AlgebraicTopology HomotopyGroup
open scoped _root_.Manifold Topology.Homotopy

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {u : ℝ × ℝ → M} {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
  {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y}

/-- **The area of a cap class lifted along a convergent end.** Under the hypotheses of
`TauCeti.Floer.RawCap.area_transportAlong_eq_sub_setIntegral`, lifting a cap class of the loop of
`u` at height `0` along `u` to its asymptotic loop subtracts the integral of `σ` over the
half-cylinder `[0, ∞) × [0, 1]` from its area. -/
theorem area_transportAlong_eq_sub_setIntegral
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hup : ∀ z : ℝ × ℝ, u (z.1, z.2 + 1) = u z) (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (hξp : Function.Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in Filter.atTop, ∀ t, u (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in Filter.atTop, ∀ t, ‖Φ (u (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ u) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : MeasureTheory.IntegrableOn (fun z ↦ σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) (Set.Ici 0 ×ˢ Set.Icc 0 1))
    (F : ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1)
    (hF : ∀ r t : unitInterval, (r : ℝ) ∈ Set.Ioo 0 1 →
      F (r, t) = u (max (Real.log (r / (1 - r))) 0, t))
    (hω₀ : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (h₀ : ∃ v, IsSmoothBasedCap I γ₀ v) (h₁ : ∃ v, IsSmoothBasedCap I γ₁ v)
    (q : SphericalCapClass ω c γ₀) :
    area hσ hdσ hω₁ h₁ (transportAlong F q) = area hσ hdσ hω₀ h₀ q -
      ∫ z in Set.Ici 0 ×ˢ Set.Icc 0 1, σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  induction q using induction_on with
  | h D => rw [transportAlong_mk, area_mk, area_mk,
      RawCap.area_transportAlong_eq_sub_setIntegral hσ hdσ hu hup hξ hξp hξΦ hsrc hconv hint F hF
        h₀ h₁ D]

end TauCeti.Floer.SphericalCapClass
