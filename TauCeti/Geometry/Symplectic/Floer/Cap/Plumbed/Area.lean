/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Reparametrization
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Area
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus

/-!
# The area of caps glued along the seamed four-holed sphere of a plumbed map

Composing two pair-of-pants products plumbs the output end of an inserted pair of pants `S'` into
an input end `q ∈ {0, 1}` of a receiving pair of pants `S` along a neck of length `L`, through the
plumbing map `ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`; the result is the
four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`. For a map `u` of `Σ_L` whose loops converge along
its four ends, `TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere.Basic` cuts `u` along the
middle circle `s_q = L/2` of the neck into a receiving half and an inserted half, two maps of the
pair of pants, and glues caps of the three input loops along the resulting seamed four-holed sphere.
This file computes the area of the glued cap class for a closed `C¹` two-form `σ`: for cap classes
`q₁`, `q₂`, `q₃` of the input loops it is `area q₁ + area q₂ + area q₃` plus the sum of the
integrals of `σ` over `u` on the following pieces, which together make up `Σ_L`: the two input
ends and the core of `S'`, read through `ψ`, the neck, read in the end chart of `q` on
`[0, L] × [0, 1]`, and the other input end, the core and, with the orientation of its reading
reversed, the output end of `S`
(`TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomLeft` for `q = 0`, the composition
`(x₁ x₂) x₃`, and `TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomRight` for `q = 1`,
the composition `x₁ (x₂ x₃)`). For a smooth two-form, this sum is identified with the integral
`∫_{Σ_L} u^* σ` over the whole plumbed sphere in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Area`. This is the area term of the
energy identity of a plumbed four-punctured sphere, the member of the associativity family near
either end, at cap classes of its four asymptotic orbits; as for one pair of pants
(`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom`), it relates the class of `u`
relative to these cap classes to its energy.

* **The halves along the neck.** The receiving half is `u` composed with a radial clamp about the
  center `c_q` of the end `q`. A radial clamp keeps the angle of the end, so read in the end chart
  of `q` it reparametrizes the height alone
  (`TauCeti.Floer.plumbedReceivingMap_endChart_self`): by the clamp height
  `TauCeti.ThricePuncturedSphere.Puncture.clampHeight`, a smooth function equal to the identity up
  to `L/2 - 1` and to `L/2` from `L/2` on. By the change
  of variables in the height (`TauCeti.rectangleIntegral_comp_prodMap_of_contMDiffOn`), the end
  `q` of the receiving half has the area of `u` on the half `[0, L/2] × [0, 1]` of the neck
  (`TauCeti.Floer.integrableOn_and_setIntegral_comp_endChart_plumbedReceivingMap`). The plumbing
  map carries the height `s` of the output end of `S'` to the height `s + L` of the end `q`, so the
  output end of the inserted half, read with its height reversed
  (`TauCeti.Floer.plumbedInsertedMap_endChart_inf`), has minus the area of `u` on the other half
  `[L/2, L] × [0, 1]`
  (`TauCeti.Floer.integrableOn_and_setIntegral_comp_endChart_inf_plumbedInsertedMap`).
* **The halves away from the neck.** The clamps move only points near the middle circle, so the
  other ends and the cores of the halves are those of `u` and of `u ∘ ψ`.
* **The glued cap.** Gluing caps along the seamed four-holed sphere of `u` is gluing them along the
  inserted half into a cap class of the neck loop and gluing that along the receiving half
  (`TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft`), and the area of each gluing is
  `TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom`. The two halves of the neck add
  up to the neck (`TauCeti.Floer.rectangleIntegral_neck_add`).

The hypotheses are those of `TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom` for
the four ends of `u`, a chart containing the loop of `u` along the middle circle of the neck, which
is the limit loop of the neck ends of both halves, smooth based caps of that loop and of the loops
of the halves at height `0`, and `ω` the integral of `σ` over spheres at every base point.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes and energies of pairs of pants relative to caps of their asymptotic orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over the four-punctured spheres between its two compositions.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory Real TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Topology _root_.Manifold Interval

namespace TauCeti.Floer

/-! ### The area of the two halves along the neck -/

section NeckArea

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 2}

variable {q : Puncture} {L : ℝ} {u : ℝ × ℝ → M}
  (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
include hu

omit [IsManifold I 1 M] in
/-- A map `C¹` on the plumbed sphere `Σ_L`, read in the end chart of `q`, is `C¹` on the
preimage of `Σ_L`. -/
theorem contMDiffOn_comp_endChart :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ endChart q)
      (endChart q ⁻¹' {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :=
  hu.comp (contDiff_endChart q 1).contMDiff.contMDiffOn fun _ hz ↦ hz

/-- **The area of the receiving half along the neck.** For a map `u` which is `C¹` on the plumbed
sphere `Σ_L`, the pullback of a continuous two-form `φ` by the end `q` of the receiving half, read
in the end chart over the half-cylinder `[0, ∞) × [0, 1]`, is integrable, and its integral is the
integral of `φ` over `u` read in the end chart on the half `[0, L/2] × [0, 1]` of the neck: the
clamp reparametrizes the heights in `[0, L/2]` and sends the heights beyond `L/2` to `L/2`, where
the half is constant in the height. -/
theorem integrableOn_and_setIntegral_comp_endChart_plumbedReceivingMap (hφ : IsSmoothForm I 0 φ)
    (hq : q ≠ inf) (hL : 2 < L) :
    IntegrableOn (fun z ↦ φ (plumbedReceivingMap q L u (endChart q z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1) ∧
    ∫ z in Ici 0 ×ˢ Icc 0 1, φ (plumbedReceivingMap q L u (endChart q z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (0, 1)] =
      rectangleIntegral φ (u ∘ endChart q) (0, 0) (L / 2, 1) := by
  have hcomp : plumbedReceivingMap q L u ∘ endChart q = (u ∘ endChart q) ∘
      Prod.map (q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1))) id :=
    funext fun z ↦ plumbedReceivingMap_endChart_self q L u z
  -- The clamp keeps the heights `s ≥ 0` in `[0, L/2]`, and is constant beyond `L/2`.
  have hgI (s : ℝ) (hs : 0 ≤ s) :
      q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1)) s ∈ [[0, L]] := by
    rw [uIcc_of_le (by linarith)]
    rcases le_total s (L / 2) with h | h
    · have := clampHeight_mem_uIcc (q := q) (h := L / 2) (b := q.endRadius (L / 2 - 1)) s
      rw [uIcc_of_ge h] at this
      exact ⟨hs.trans this.1, this.2.trans (by linarith)⟩
    · rw [clampHeight_eq_of_ge (by linarith) h]
      exact ⟨by linarith, by linarith⟩
  have key := integrableOn_Ici_prod_Icc_and_setIntegral_comp_prodMap hφ
    ((isOpen_plumbedSphere q L).preimage (contDiff_endChart q 0).continuous)
    (contMDiffOn_comp_endChart hu) (S := L / 2)
    (contDiff_clampHeight (b := q.endRadius (L / 2 - 1)) (q.endRadius_pos (L / 2))) (by linarith)
    hgI (fun z hz ↦ endChart_mem_plumbedSphere hq (by linarith)
      (by simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ L)] using hz.1) z.2)
    (fun s hs ↦ by
      have : q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1)) =ᶠ[𝓝 s]
          fun _ ↦ L / 2 :=
        (eventually_gt_nhds hs).mono fun x hx ↦ clampHeight_eq_of_ge (by linarith) hx.le
      rw [this.deriv_eq, deriv_const])
    (contMDiff_comp_endClampChart (contMDiffOn_plumbedReceivingMap hu hq (by linarith)) q)
    fun z hz ↦ by
      simp only [Function.comp_apply]
      rw [← plumbedReceivingMap_endChart_self q L u z, endClampChart_of_ne_inf_of_nonneg hq hz]
  rw [← hcomp, clampHeight_eq_self_of_le (by linarith) (by linarith),
    clampHeight_eq_of_ge (by linarith) le_rfl]
    at key
  exact key

/-- **The area of the inserted half along the neck.** For a map `u` which is `C¹` on the plumbed
sphere `Σ_L`, the pullback of a continuous two-form `φ` by the output end of the inserted half,
read with its height `s ≥ 0` growing towards the puncture as `(s, t) ↦ φ_∞(-s, t)` over the
half-cylinder `[0, ∞) × [0, 1]`, is integrable, and its integral is minus the integral of `φ` over
`u` read in the end chart of `q` on the half `[L/2, L] × [0, 1]` of the neck: the plumbing map
sends the height `s` of that reading to the height `L - s` of the end `q`, which the clamp
reparametrizes on `[L/2, L]` and sends to `L/2` below `L/2`. The sign is that of the reading, which
reverses the orientation. -/
theorem integrableOn_and_setIntegral_comp_endChart_inf_plumbedInsertedMap
    (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) (hL : 4 < L) :
    IntegrableOn (fun z ↦ φ (plumbedInsertedMap q L u (endChart inf (-z.1, z.2)))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I
          (fun z : ℝ × ℝ ↦ plumbedInsertedMap q L u (endChart inf (-z.1, z.2))) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I
          (fun z : ℝ × ℝ ↦ plumbedInsertedMap q L u (endChart inf (-z.1, z.2))) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1) ∧
    ∫ z in Ici 0 ×ˢ Icc 0 1, φ (plumbedInsertedMap q L u (endChart inf (-z.1, z.2)))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I
            (fun z : ℝ × ℝ ↦ plumbedInsertedMap q L u (endChart inf (-z.1, z.2))) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I
            (fun z : ℝ × ℝ ↦ plumbedInsertedMap q L u (endChart inf (-z.1, z.2))) z (0, 1)] =
      -rectangleIntegral φ (u ∘ endChart q) (L / 2, 0) (L, 1) := by
  have hcomp : (fun z : ℝ × ℝ ↦ plumbedInsertedMap q L u (endChart inf (-z.1, z.2))) =
      (u ∘ endChart q) ∘
        Prod.map (fun s ↦ q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L - s))
          id :=
    funext fun z ↦ plumbedInsertedMap_endChart_inf q L u z
  -- The heights `s ≥ 0` go to `[L/2, L]`, and to `L/2` beyond `L/2`.
  have hkI (s : ℝ) (hs : 0 ≤ s) :
      q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L - s) ∈ [[0, L]] := by
    rw [uIcc_of_le (by linarith)]
    rcases le_total s (L / 2) with h | h
    · have := clampHeight_mem_uIcc (q := q) (h := L / 2) (b := q.endRadius (L / 2 + 1)) (L - s)
      rw [uIcc_of_le (by linarith)] at this
      exact ⟨(by linarith : (0 : ℝ) ≤ L / 2).trans this.1, this.2.trans (by linarith)⟩
    · rw [clampHeight_eq_of_le (by linarith) (by linarith)]
      exact ⟨by linarith, by linarith⟩
  have hneg : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ (-z.1, z.2) := by fun_prop
  have key := integrableOn_Ici_prod_Icc_and_setIntegral_comp_prodMap hφ
    ((isOpen_plumbedSphere q L).preimage (contDiff_endChart q 0).continuous)
    (contMDiffOn_comp_endChart hu) (S := L / 2)
    (g := fun s ↦ q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L - s))
    ((contDiff_clampHeight (q.endRadius_pos _)).comp (contDiff_const.sub contDiff_id))
    (by linarith) hkI
    (fun z hz ↦ endChart_mem_plumbedSphere hq (by linarith)
      (by simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ L)] using hz.1) z.2)
    (fun s hs ↦ by
      have : (fun s ↦ q.clampHeight (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L - s))
          =ᶠ[𝓝 s] fun _ ↦ L / 2 :=
        (eventually_gt_nhds hs).mono fun x hx ↦ clampHeight_eq_of_le (by linarith) (by linarith)
      rw [this.deriv_eq, deriv_const])
    ((contMDiff_comp_endClampChart (contMDiffOn_plumbedInsertedMap hu hq hL) inf).comp
      hneg.contMDiff)
    fun z hz ↦ by
      simp only [Function.comp_apply]
      rw [← plumbedInsertedMap_endChart_inf q L u z,
        endClampChart_of_nonneg (q := inf) (z := (-z.1, z.2)) (by simpa using hz)]
  rw [← hcomp, sub_zero, sub_half, clampHeight_eq_self_of_ge (by linarith) (by linarith),
    clampHeight_eq_of_le (by linarith) le_rfl, rectangleIntegral_def,
    intervalIntegral.integral_symm] at key
  rw [rectangleIntegral_def]
  exact key

/-- For a map `u` which is `C¹` on the plumbed sphere `Σ_L`, the integrals of a continuous
two-form `φ` over `u` read in the end chart of `q` on the two halves `[0, L/2] × [0, 1]` and
`[L/2, L] × [0, 1]` of the neck add up to its integral over the neck `[0, L] × [0, 1]`. -/
theorem rectangleIntegral_neck_add (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) (hL : 4 < L) :
    rectangleIntegral φ (u ∘ endChart q) (0, 0) (L / 2, 1) +
        rectangleIntegral φ (u ∘ endChart q) (L / 2, 0) (L, 1) =
      rectangleIntegral φ (u ∘ endChart q) (0, 0) (L, 1) := by
  have hL0 : 0 < L := by linarith
  exact rectangleIntegral_add_adjacent_fst_of_contMDiffOn (a := (0, 0)) (b := (L, 1)) (c := L / 2)
    hφ ((isOpen_plumbedSphere q L).preimage (contDiff_endChart q 0).continuous)
    (contMDiffOn_comp_endChart hu) (fun z hz ↦ by
      rw [uIcc_of_le hL0.le] at hz
      exact endChart_mem_plumbedSphere hq hL0 hz.1 z.2)
    (by rw [uIcc_of_le hL0.le]; constructor <;> linarith)

end NeckArea


/-! ### The two halves away from the neck -/

section Away

variable {M : Type*} {q : Puncture} {L : ℝ} {u : ℝ × ℝ → M} {z : ℝ × ℝ}

/-- **Off the end `q` of the receiving pair of pants the receiving half is `u`**, also near every
point there. -/
theorem plumbedReceivingMap_eventuallyEq (hq : q ≠ inf) (hL : 2 < L)
    (hz : z ∈ thricePuncturedSphereReal) (h : (positiveEndCoord q z).1 ≤ 0) :
    plumbedReceivingMap q L u =ᶠ[𝓝 z] u := by
  have hc := ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q
  rw [fst_positiveEndCoord, endSign_eq_one hq, one_mul] at h
  have hO : q.endRadius (L / 2 - 1) < ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ := by
    rw [← q.cylindricalEndLift_endCoord hc, norm_cylindricalEndLift_sub_endCenter]
    exact (q.endRadius_lt_endRadius_iff).2 (by linarith)
  filter_upwards [(isOpen_lt continuous_const (by fun_prop :
    Continuous fun z : ℝ × ℝ ↦ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖)).mem_nhds hO]
    with y hy using plumbedReceivingMap_eq_of_le (le_of_lt hy)

/-- **Off the output end of the inserted pair of pants the inserted half is `u ∘ ψ`**, also near
every point there. -/
theorem plumbedInsertedMap_eventuallyEq (hq : q ≠ inf) (hL : 2 < L)
    (hz : z ∈ thricePuncturedSphereReal) (h : (positiveEndCoord inf z).1 ≤ 0) :
    plumbedInsertedMap q L u =ᶠ[𝓝 z] u ∘ realChart (q.plumbingMap L) := by
  have hc := ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) inf
  rw [fst_positiveEndCoord, endSign_inf, neg_one_mul] at h
  -- These points lie in the disc `‖w‖ ≤ 2`, which the plumbing map carries well inside the middle
  -- circle of the neck.
  have hw : ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 := by
    have := (inf.endRadius_le_endRadius_iff (x := (inf.endCoord _).re) (y := 0)).2 (by linarith)
    rw [← inf.cylindricalEndLift_endCoord hc, ← sub_zero (inf.cylindricalEndLift _),
      ← endCenter_inf, norm_cylindricalEndLift_sub_endCenter]
    simpa [endRadius_def] using this
  have hcont : Continuous fun z : ℝ × ℝ ↦
      ‖q.plumbingMap L (Complex.equivRealProdCLM.symm z) - q.endCenter‖ :=
    continuous_norm.comp (((q.contDiff_plumbingMap L (n := 0)).continuous.comp
      Complex.equivRealProdCLM.symm.continuous).sub continuous_const)
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds
    (norm_plumbingMap_sub_endCenter_lt hq hL hw)] with y hy
    using plumbedInsertedMap_eq_of_le (le_of_lt hy)

end Away

/-! ### The area of the glued cap classes -/

section Neck

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Puncture} {L : ℝ} {u : ℝ × ℝ → M}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)}

/-- The loop of a smooth map of the plumbed sphere along the middle circle of its neck is
smooth. -/
theorem contMDiff_neckLoop (hq : q ≠ inf) (hL : 0 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :
    ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) fun t ↦ u (endChart q (L / 2, t)) :=
  hu.comp_contMDiff ((contDiff_endChart q _).comp (contDiff_const.prodMk contDiff_id)).contMDiff
    fun t ↦ endChart_mem_plumbedSphere hq hL ⟨by linarith, by linarith⟩ t

/-- The neck loop of a smooth map, read through a chart containing it, is smooth. -/
private theorem contDiff_neckLoop (hq : q ≠ inf) (hL : 0 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hneck : ∀ t, u (endChart q (L / 2, t)) ∈ Φ.source) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t ↦ Φ (u (endChart q (L / 2, t))) :=
  contMDiff_iff_contDiff.1 (Φ.contMDiffOn.comp_contMDiff (contMDiff_neckLoop hq hL hu) hneck)

end Neck

section ReceivingHalf

variable {E H M V Vn : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Vn] [NormedSpace ℝ Vn] {σ : RoughForm I M ℝ 2} {q : Puncture} {L : ℝ}
  {u : ℝ × ℝ → M}

/-- **The receiving half along the neck, the output end and the core.** For a smooth map `u` of
`Σ_L`, along the end `q` the receiving half converges in `C¹` to the neck loop, through a chart
containing it, and its area there is that of `u` on the half `[0, L/2] × [0, 1]` of the neck. Along
the output end it converges in `C¹` and is integrable as `u` is, with the same area, and its area
over the core `S₀` is that of `u`. These are the facts about the receiving half shared by the two
plumbed spheres. -/
private theorem plumbedReceivingMap_neck_output_core (hσ : IsSmoothForm I 0 σ) (hq : q ≠ inf)
    (hL : 4 < L) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    {Φn : PartialDiffeomorph I 𝓘(ℝ, Vn) M Vn ((⊤ : ℕ∞) : WithTop ℕ∞)}
    (hneck : ∀ t, u (endChart q (L / 2, t)) ∈ Φn.source)
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : IntegrableOn (fun z ↦ σ (u (endChart inf (-z.1, z.2)))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1)) :
    (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t ↦ Φn (u (endChart q (L / 2, t)))) ∧
      Periodic (fun t ↦ Φn (u (endChart q (L / 2, t)))) 1 ∧
      (∀ᶠ s in atTop, ∀ t, plumbedReceivingMap q L u (endChart q (s, t)) ∈ Φn.source) ∧
      (∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
        ‖Φn (plumbedReceivingMap q L u (endChart q (s, t))) - Φn (u (endChart q (L / 2, t)))‖ +
        ‖fderiv ℝ (Φn ∘ plumbedReceivingMap q L u ∘ endChart q) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (deriv (fun t ↦ Φn (u (endChart q (L / 2, t)))) t)‖ ≤ ε) ∧
      IntegrableOn (fun z ↦ σ (plumbedReceivingMap q L u (endChart q z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1) ∧
      ∫ z in Ici 0 ×ˢ Icc 0 1, σ (plumbedReceivingMap q L u (endChart q z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (0, 1)] =
        rectangleIntegral σ (u ∘ endChart q) (0, 0) (L / 2, 1)) ∧
    ((∀ᶠ s in atTop, ∀ t, plumbedReceivingMap q L u (endChart inf (-s, t)) ∈ Φ.source) ∧
      (∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (plumbedReceivingMap q L u (endChart inf (-s, t))) - ξ t‖ +
        ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (plumbedReceivingMap q L u (endChart inf (-z.1, z.2))))
            (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) ∧
      IntegrableOn (fun z ↦ σ (plumbedReceivingMap q L u (endChart inf (-z.1, z.2)))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I
            (fun z : ℝ × ℝ ↦ plumbedReceivingMap q L u (endChart inf (-z.1, z.2))) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I
            (fun z : ℝ × ℝ ↦ plumbedReceivingMap q L u (endChart inf (-z.1, z.2))) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1) ∧
      ∫ z in Ici 0 ×ˢ Icc 0 1, σ (plumbedReceivingMap q L u (endChart inf (-z.1, z.2)))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I
              (fun z : ℝ × ℝ ↦ plumbedReceivingMap q L u (endChart inf (-z.1, z.2))) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I
              (fun z : ℝ × ℝ ↦ plumbedReceivingMap q L u (endChart inf (-z.1, z.2))) z (0, 1)] =
        ∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart inf (-z.1, z.2)))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (0, 1)]) ∧
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0, σ (plumbedReceivingMap q L u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u) z (0, 1)] =
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
        σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  have hξn := contDiff_neckLoop hq (by linarith) hu hneck
  obtain ⟨hsrcn, hconvn⟩ := ConvergentEnd.source_and_conv_of_forall_ge_eq (a := L / 2)
    (v := plumbedReceivingMap q L u ∘ endChart q) hneck
    (fun s t hs ↦ plumbedReceivingMap_endChart_of_le hs t) (hξn.differentiable (by simp))
  -- On the output end, at positive heights, the receiving half is `u`.
  have hEq : EqOn (fun z : ℝ × ℝ ↦ plumbedReceivingMap q L u (endChart inf (-z.1, z.2)))
      (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) {z | 0 < z.1} := fun z (hz : 0 < z.1) ↦
    plumbedReceivingMap_endChart_inf
      (le_min (by linarith) (by linarith) : -z.1 ≤ min 0 (L / 2 - 1))
  obtain ⟨hsrc', hconv'⟩ := ConvergentEnd.source_and_conv_of_eqOn hEq hsrc hconv
  have hE := integrableOn_Ici_prod_Icc_iff_and_setIntegral_eq_of_eventuallyEq σ fun z hz ↦
    hEq.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hz.1)
  exact ⟨⟨hξn, fun t ↦ by simp [endChart_add_one], hsrcn, hconvn,
    integrableOn_and_setIntegral_comp_endChart_plumbedReceivingMap (hu.of_le (by simp)) hσ hq
      (by linarith)⟩, ⟨hsrc', hconv', hE.1.2 hint, hE.2⟩,
    setIntegral_apply_mfderiv_congr σ (measurableSet_preimage_truncation 0)
      fun z hz ↦ plumbedReceivingMap_eventuallyEq hq (by linarith)
        (mem_preimage_truncation_iff.1 hz).1 ((mem_preimage_truncation_iff.1 hz).2 q)⟩

end ReceivingHalf

namespace SphericalCapClass

open CategoryTheory AlgebraicTopology HomotopyGroup

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  {L : ℝ} {u : ℝ × ℝ → M} {V₁ V₂ V₃ V Vn : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Vn] [NormedSpace ℝ Vn]
  {y₁ y₂ y₃ y : M} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂} {γ₃ : Path y₃ y₃} {γ : Path y y}

/-- **The area of the cap class of the neck loop glued along the inserted half.** Gluing cap classes
`q₁`, `q₂` of the limits `γ₁`, `γ₂` of the loops of `u ∘ ψ` along the inputs of the inserted pair of
pants along the seamed pair of pants of the inserted half gives a cap class of the neck loop of
area `area q₁ + area q₂ + ∫_{end 0'} (u ∘ ψ)^* σ + ∫_{end 1'} (u ∘ ψ)^* σ + ∫_{S₀'} (u ∘ ψ)^* σ`
plus the integral of `σ` over `u` read in the end chart of `q` on the outer half `[L/2, L] × [0, 1]`
of the neck. -/
private theorem area_pantsGlue_plumbedInsertedHom {q : Puncture} (hq : q ≠ inf) (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (q.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (realChart (q.plumbingMap L) (endChart zero (s, t))) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₁ (u (realChart (q.plumbingMap L) (endChart zero (s, t)))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ (u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hint₁ : IntegrableOn (fun z ↦ σ ((u ∘ realChart (q.plumbingMap L)) (endChart zero z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    {Φ₂ : PartialDiffeomorph I 𝓘(ℝ, V₂) M V₂ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₂ : ℝ → V₂}
    (hξ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₂) (hξp₂ : Periodic ξ₂ 1)
    (hξΦ₂ : ∀ t, ξ₂ t ∈ Φ₂.target)
    (hsrc₂ : ∀ᶠ s in atTop, ∀ t, u (realChart (q.plumbingMap L) (endChart one (s, t))) ∈ Φ₂.source)
    (hconv₂ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₂ (u (realChart (q.plumbingMap L) (endChart one (s, t)))) - ξ₂ t‖ +
      ‖fderiv ℝ (Φ₂ ∘ (u ∘ realChart (q.plumbingMap L)) ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₂ t)‖ ≤ ε)
    (hint₂ : IntegrableOn (fun z ↦ σ ((u ∘ realChart (q.plumbingMap L)) (endChart one z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    {Φn : PartialDiffeomorph I 𝓘(ℝ, Vn) M Vn ((⊤ : ℕ∞) : WithTop ℕ∞)}
    (hneck : ∀ t, u (endChart q (L / 2, t)) ∈ Φn.source)
    (hω : ∀ x a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hn : ∃ v, IsSmoothBasedCap I (plumbedNeckLoop hu.continuousOn hq (by linarith)) v)
    (hI₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn hq hL) (q := .zero)
        (by decide)).collaredTrans
      (pairOfPantsInputLoop (continuousOn_plumbedInsertedMap hu.continuousOn hq hL) (q := .one)
        (by decide))) v)
    (hI₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn hq hL) (q := .zero) (by decide)) v)
    (hI₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn hq hL) (q := .one) (by decide)) v)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂) :
    area hσ hdσ (hω _) hn (pantsGlue (plumbedInsertedHom hu.continuousOn hq hL hγ₁ hγ₂)
        (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₁) q₁)
        (transport (plumbedInsertedSeam hu.continuousOn hq hL (by decide) hγ₂) q₂)) =
      area hσ hdσ (hω y₁) hc₁ q₁ + area hσ hdσ (hω y₂) hc₂ q₂ +
        (∫ z in Ici 0 ×ˢ Icc 0 1, σ ((u ∘ realChart (q.plumbingMap L)) (endChart zero z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (0, 1)]) +
        (∫ z in Ici 0 ×ˢ Icc 0 1, σ ((u ∘ realChart (q.plumbingMap L)) (endChart one z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (0, 1)]) +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          σ ((u ∘ realChart (q.plumbingMap L)) z)
            ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
              mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)]) +
        rectangleIntegral σ (u ∘ endChart q) (L / 2, 0) (L, 1) := by
  have hL0 : 0 < L := by linarith
  have hI := contMDiffOn_plumbedInsertedMap hu hq hL
  have hξn := contDiff_neckLoop hq hL0 hu hneck
  have hξpn : Periodic (fun t ↦ Φn (u (endChart q (L / 2, t)))) 1 := fun t ↦ by
    simp [endChart_add_one]
  -- The inputs of the inserted half are those of `u ∘ ψ`, and its output is the neck.
  have hEq₀ : EqOn (plumbedInsertedMap q L u ∘ endChart zero)
      ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) {z | 0 < z.1} := fun z hz ↦
    plumbedInsertedMap_endChart_of_nonneg hq (by linarith) (by decide) (le_of_lt hz)
  have hEq₁ : EqOn (plumbedInsertedMap q L u ∘ endChart one)
      ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) {z | 0 < z.1} := fun z hz ↦
    plumbedInsertedMap_endChart_of_nonneg hq (by linarith) (by decide) (le_of_lt hz)
  obtain ⟨hsrc₁', hconv₁'⟩ := ConvergentEnd.source_and_conv_of_eqOn hEq₀ hsrc₁ hconv₁
  obtain ⟨hsrc₂', hconv₂'⟩ := ConvergentEnd.source_and_conv_of_eqOn hEq₁ hsrc₂ hconv₂
  obtain ⟨hsrcn, hconvn⟩ := ConvergentEnd.source_and_conv_of_forall_ge_eq (a := L / 2)
    (v := fun z : ℝ × ℝ ↦ plumbedInsertedMap q L u (endChart inf (-z.1, z.2))) hneck
    (fun s t _ ↦ plumbedInsertedMap_endChart_of_le (s := -s) (by linarith) t)
    (hξn.differentiable (by simp))
  obtain ⟨hintn, hneckArea⟩ := integrableOn_and_setIntegral_comp_endChart_inf_plumbedInsertedMap
    (hu.of_le (m := 1) (by simp)) (hσ.of_le (by norm_num)) hq hL
  have hpos : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hE₀ := integrableOn_Ici_prod_Icc_iff_and_setIntegral_eq_of_eventuallyEq σ fun z hz ↦
    hEq₀.eventuallyEq_of_mem (hpos.mem_nhds hz.1)
  have hE₁ := integrableOn_Ici_prod_Icc_iff_and_setIntegral_eq_of_eventuallyEq σ fun z hz ↦
    hEq₁.eventuallyEq_of_mem (hpos.mem_nhds hz.1)
  have hA := area_pantsGlue_pairOfPantsHom hI
    (fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₁ t))
    (fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₂ t))
    (tendsto_plumbedInsertedMap_endChart_inf hu.continuousOn hq hL0)
    hξ₁ hξp₁ hξΦ₁ hsrc₁' hconv₁' (hE₀.1.2 hint₁) hξ₂ hξp₂ hξΦ₂ hsrc₂' hconv₂' (hE₁.1.2 hint₂)
    hξn hξpn (fun t ↦ Φn.map_source (hneck t)) hsrcn hconvn hintn (hω _) (hω _) (hω _) (hω _)
    hc₁ hc₂ hI₀₁ hI₀ hI₁ hn q₁ q₂
  rw [plumbedInsertedHom_def]
  refine hA.trans ?_
  simp only [Function.comp_apply] at hE₀ hE₁
  rw [hE₀.2, hE₁.2, hneckArea,
    setIntegral_apply_mfderiv_congr σ (measurableSet_preimage_truncation 0)
      fun z hz ↦ plumbedInsertedMap_eventuallyEq hq (by linarith)
        (mem_preimage_truncation_iff.1 hz).1 ((mem_preimage_truncation_iff.1 hz).2 inf)]
  simp only [Function.comp_apply]
  ring

/-- **The area of the cap class glued along the seamed four-holed sphere of a map of the sphere
plumbed at the input `0`.** Let `u` be a smooth map of the plumbed sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`,
`ψ` plumbing the output of an inserted pair of pants into the input `0` of a receiving one along a
neck of length `L > 4`, into a compact manifold, whose loops along the inputs `0` and `1` of the
inserted pair of pants (read through `ψ`) converge to `γ₁` and `γ₂`, and along the input `1` and
the output of the receiving pair of pants to `γ₃` and `γ`, each in `C¹` through a chart. Let `σ` be
a closed `C¹` two-form whose pullbacks by these four ends are integrable over the half-cylinders
`[0, ∞) × [0, 1]`, and `ω` the homomorphism of its integrals over spheres. Suppose that the loop of
`u` along the middle circle of the neck lies in the source of a chart. Glue cap classes `q₁`,
`q₂`, `q₃` of `γ₁`, `γ₂`, `γ₃` along the seamed four-holed sphere of `u`
(`TauCeti.Floer.plumbedSphereHomLeft`) into a cap class of `γ`. Its area is

`area q₁ + area q₂ + area q₃ + ∫_{end 0'} (u ∘ ψ)^* σ + ∫_{end 1'} (u ∘ ψ)^* σ + ∫_{S₀'} (u ∘ ψ)^* σ
  + ∫_{neck} u^* σ + ∫_{end 1} u^* σ + ∫_{S₀} u^* σ - ∫_{end ∞} u^* σ`,

where `S₀'` and `S₀` are the cores `TauCeti.ThricePuncturedSphere.truncation 0` of the inserted and
the receiving pair of pants, the ends are read in their end charts, the output end with the height
`s ≥ 0` growing towards the puncture, and the neck is read in the end chart of `0` on
`[0, L] × [0, 1]`. These are the integrals of `u^* σ` over the pieces of `Σ_L`, the last with the
orientation of its reading reversed. -/
theorem area_glue₃_plumbedSphereHomLeft (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (zero.plumbingMap L) (endChart zero (s, t))) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₁ (u (realChart (zero.plumbingMap L) (endChart zero (s, t)))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ (u ∘ realChart (zero.plumbingMap L)) ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hint₁ : IntegrableOn (fun z ↦ σ ((u ∘ realChart (zero.plumbingMap L)) (endChart zero z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (zero.plumbingMap L)) ∘ endChart zero) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (zero.plumbingMap L)) ∘ endChart zero) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    {Φ₂ : PartialDiffeomorph I 𝓘(ℝ, V₂) M V₂ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₂ : ℝ → V₂}
    (hξ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₂) (hξp₂ : Periodic ξ₂ 1)
    (hξΦ₂ : ∀ t, ξ₂ t ∈ Φ₂.target)
    (hsrc₂ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (zero.plumbingMap L) (endChart one (s, t))) ∈ Φ₂.source)
    (hconv₂ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₂ (u (realChart (zero.plumbingMap L) (endChart one (s, t)))) - ξ₂ t‖ +
      ‖fderiv ℝ (Φ₂ ∘ (u ∘ realChart (zero.plumbingMap L)) ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₂ t)‖ ≤ ε)
    (hint₂ : IntegrableOn (fun z ↦ σ ((u ∘ realChart (zero.plumbingMap L)) (endChart one z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (zero.plumbingMap L)) ∘ endChart one) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (zero.plumbingMap L)) ∘ endChart one) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    {Φ₃ : PartialDiffeomorph I 𝓘(ℝ, V₃) M V₃ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₃ : ℝ → V₃}
    (hξ₃ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₃) (hξp₃ : Periodic ξ₃ 1)
    (hξΦ₃ : ∀ t, ξ₃ t ∈ Φ₃.target)
    (hsrc₃ : ∀ᶠ s in atTop, ∀ t, u (endChart one (s, t)) ∈ Φ₃.source)
    (hconv₃ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₃ (u (endChart one (s, t))) - ξ₃ t‖ +
      ‖fderiv ℝ (Φ₃ ∘ u ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₃ t)‖ ≤ ε)
    (hint₃ : IntegrableOn (fun z ↦ σ (u (endChart one z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart one) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart one) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1))
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : IntegrableOn (fun z ↦ σ (u (endChart inf (-z.1, z.2)))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    {Φn : PartialDiffeomorph I 𝓘(ℝ, Vn) M Vn ((⊤ : ℕ∞) : WithTop ℕ∞)}
    (hneck : ∀ t, u (endChart zero (L / 2, t)) ∈ Φn.source)
    (hω : ∀ x a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (hn : ∃ v, IsSmoothBasedCap I (plumbedNeckLoop hu.continuousOn (q := zero) (by decide)
      (by linarith)) v)
    (hI₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .zero)
        (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .one)
        (by decide))) v)
    (hI₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .zero)
        (by decide)) v)
    (hI₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := zero) (by decide) hL) (q := .one)
        (by decide)) v)
    (hR₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .one) (by decide))) v)
    (hR₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .zero) (by decide)) v)
    (hR₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := zero) (by decide) (by linarith))
        (q := .one) (by decide)) v)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    area hσ hdσ (hω y) h (glue₃ (plumbedSphereHomLeft hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
        (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₁).trans
          (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) q₁)
        (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂).trans
          (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) q₂)
        (transport (plumbedReceivingSeam hu.continuousOn (by decide) hL (by decide) (by decide)
          hγ₃ hγ) q₃)) =
      area hσ hdσ (hω y₁) hc₁ q₁ + area hσ hdσ (hω y₂) hc₂ q₂ + area hσ hdσ (hω y₃) hc₃ q₃ +
        (∫ z in Ici 0 ×ˢ Icc 0 1, σ ((u ∘ realChart (zero.plumbingMap L)) (endChart zero z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (zero.plumbingMap L)) ∘ endChart zero) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (zero.plumbingMap L)) ∘ endChart zero) z
              (0, 1)]) +
        (∫ z in Ici 0 ×ˢ Icc 0 1, σ ((u ∘ realChart (zero.plumbingMap L)) (endChart one z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (zero.plumbingMap L)) ∘ endChart one) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (zero.plumbingMap L)) ∘ endChart one) z
              (0, 1)]) +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          σ ((u ∘ realChart (zero.plumbingMap L)) z)
            ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (zero.plumbingMap L)) z (1, 0),
              mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (zero.plumbingMap L)) z (0, 1)]) +
        rectangleIntegral σ (u ∘ endChart zero) (0, 0) (L, 1) +
        (∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart one z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart one) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart one) z (0, 1)]) +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) -
        ∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart inf (-z.1, z.2)))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (0, 1)] := by
  have hL0 : 0 < L := by linarith
  have hu₁ := hu.of_le (m := 1) (by simp)
  have hσ₀ : IsSmoothForm I 0 σ := hσ.of_le (by norm_num)
  -- The receiving half: its input `0` is the neck, its input `1` and output are those of `u`.
  obtain ⟨⟨hξn, hξpn, hsrc₀, hconv₀, hint₀, hneckArea⟩, ⟨hsrc', hconv', hint', hout⟩, hcore⟩ :=
    plumbedReceivingMap_neck_output_core hσ₀ (q := zero) (by decide) hL hu hneck hsrc hconv hint
  have hEq₁ : EqOn (plumbedReceivingMap zero L u ∘ endChart one) (u ∘ endChart one)
      {z | 0 < z.1} := fun z hz ↦ plumbedReceivingMap_endChart_of_ne (by decide) (by linarith)
    (by decide) (by decide) (le_of_lt hz)
  obtain ⟨hsrc₃', hconv₃'⟩ := ConvergentEnd.source_and_conv_of_eqOn hEq₁ hsrc₃ hconv₃
  have hE₁ := integrableOn_Ici_prod_Icc_iff_and_setIntegral_eq_of_eventuallyEq σ fun z hz ↦
    hEq₁.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hz.1)
  have hA := area_pantsGlue_pairOfPantsHom
    (contMDiffOn_plumbedReceivingMap hu (by decide) (by linarith))
    (tendsto_plumbedReceivingMap_endChart_self hu.continuousOn (by decide) hL0)
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith) (by decide)
      (by decide) (hγ₃ t))
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t))
    hξn hξpn (fun t ↦ Φn.map_source (hneck t)) hsrc₀ hconv₀ hint₀ hξ₃ hξp₃ hξΦ₃ hsrc₃' hconv₃'
    (hE₁.1.2 hint₃) hξ hξp hξΦ hsrc' hconv' hint' (hω _) (hω _) (hω _) (hω _) hn hc₃
    hR₀₁ hR₀ hR₁ h
    (pantsGlue (plumbedInsertedHom hu.continuousOn (by decide) hL hγ₁ hγ₂)
      (transport (plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₁) q₁)
      (transport (plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂) q₂)) q₃
  rw [glue₃_plumbedSphereHomLeft, plumbedReceivingHomLeft_def]
  refine hA.trans ?_
  rw [area_pantsGlue_plumbedInsertedHom (by decide) hL hu hγ₁ hγ₂ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hint₁
    hξ₂ hξp₂ hξΦ₂ hsrc₂ hconv₂ hint₂ hneck hω hc₁ hc₂ hn hI₀₁ hI₀ hI₁ q₁ q₂]
  simp only [Function.comp_apply] at hE₁
  rw [hE₁.2, hout, hneckArea, hcore, ← rectangleIntegral_neck_add hu₁ hσ₀ (by decide) hL]
  ring

/-- **The area of the cap class glued along the seamed four-holed sphere of a map of the sphere
plumbed at the input `1`.** This is
`TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomLeft` for the composition
`x₁ (x₂ x₃)`: `ψ` plumbs the output of the inserted pair of pants into the input `1` of the
receiving one, the loops of `u` along the input `0` and the output of the receiving pair
of pants converge to `γ₁` and `γ`, and those of `u ∘ ψ` along the inputs `0` and `1` of the
inserted pair of pants to `γ₂` and `γ₃`. Gluing cap classes `q₁`, `q₂`, `q₃` of `γ₁`, `γ₂`, `γ₃`
along the seamed four-holed sphere of `u` (`TauCeti.Floer.plumbedSphereHomRight`) gives a cap class
of `γ` of area

`area q₁ + area q₂ + area q₃ + ∫_{end 0} u^* σ + ∫_{end 0'} (u ∘ ψ)^* σ + ∫_{end 1'} (u ∘ ψ)^* σ
  + ∫_{S₀'} (u ∘ ψ)^* σ + ∫_{neck} u^* σ + ∫_{S₀} u^* σ - ∫_{end ∞} u^* σ`,

with the neck read in the end chart of `1` on `[0, L] × [0, 1]`. -/
theorem area_glue₃_plumbedSphereHomRight (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hγ₁ : ∀ t : unitInterval, Tendsto (u ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hγ₂ : ∀ t : unitInterval, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hγ₃ : ∀ t : unitInterval, Tendsto (u ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hγ : ∀ t : unitInterval, Tendsto (u ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    {Φ₁ : PartialDiffeomorph I 𝓘(ℝ, V₁) M V₁ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₁ : ℝ → V₁}
    (hξ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₁) (hξp₁ : Periodic ξ₁ 1)
    (hξΦ₁ : ∀ t, ξ₁ t ∈ Φ₁.target)
    (hsrc₁ : ∀ᶠ s in atTop, ∀ t, u (endChart zero (s, t)) ∈ Φ₁.source)
    (hconv₁ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₁ (u (endChart zero (s, t))) - ξ₁ t‖ +
      ‖fderiv ℝ (Φ₁ ∘ u ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₁ t)‖ ≤ ε)
    (hint₁ : IntegrableOn (fun z ↦ σ (u (endChart zero z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1))
    {Φ₂ : PartialDiffeomorph I 𝓘(ℝ, V₂) M V₂ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₂ : ℝ → V₂}
    (hξ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₂) (hξp₂ : Periodic ξ₂ 1)
    (hξΦ₂ : ∀ t, ξ₂ t ∈ Φ₂.target)
    (hsrc₂ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (one.plumbingMap L) (endChart zero (s, t))) ∈ Φ₂.source)
    (hconv₂ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₂ (u (realChart (one.plumbingMap L) (endChart zero (s, t)))) - ξ₂ t‖ +
      ‖fderiv ℝ (Φ₂ ∘ (u ∘ realChart (one.plumbingMap L)) ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₂ t)‖ ≤ ε)
    (hint₂ : IntegrableOn (fun z ↦ σ ((u ∘ realChart (one.plumbingMap L)) (endChart zero z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (one.plumbingMap L)) ∘ endChart zero) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (one.plumbingMap L)) ∘ endChart zero) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    {Φ₃ : PartialDiffeomorph I 𝓘(ℝ, V₃) M V₃ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₃ : ℝ → V₃}
    (hξ₃ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₃) (hξp₃ : Periodic ξ₃ 1)
    (hξΦ₃ : ∀ t, ξ₃ t ∈ Φ₃.target)
    (hsrc₃ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (one.plumbingMap L) (endChart one (s, t))) ∈ Φ₃.source)
    (hconv₃ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₃ (u (realChart (one.plumbingMap L) (endChart one (s, t)))) - ξ₃ t‖ +
      ‖fderiv ℝ (Φ₃ ∘ (u ∘ realChart (one.plumbingMap L)) ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₃ t)‖ ≤ ε)
    (hint₃ : IntegrableOn (fun z ↦ σ ((u ∘ realChart (one.plumbingMap L)) (endChart one z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (one.plumbingMap L)) ∘ endChart one) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (one.plumbingMap L)) ∘ endChart one) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    (hint : IntegrableOn (fun z ↦ σ (u (endChart inf (-z.1, z.2)))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1))
    {Φn : PartialDiffeomorph I 𝓘(ℝ, Vn) M Vn ((⊤ : ℕ∞) : WithTop ℕ∞)}
    (hneck : ∀ t, u (endChart one (L / 2, t)) ∈ Φn.source)
    (hω : ∀ x a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hc₁ : ∃ v, IsSmoothBasedCap I γ₁ v) (hc₂ : ∃ v, IsSmoothBasedCap I γ₂ v)
    (hc₃ : ∃ v, IsSmoothBasedCap I γ₃ v) (h : ∃ v, IsSmoothBasedCap I γ v)
    (hn : ∃ v, IsSmoothBasedCap I (plumbedNeckLoop hu.continuousOn (q := one) (by decide)
      (by linarith)) v)
    (hI₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .zero)
        (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .one)
        (by decide))) v)
    (hI₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .zero)
        (by decide)) v)
    (hI₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedInsertedMap hu.continuousOn (q := one) (by decide) hL) (q := .one)
        (by decide)) v)
    (hR₀₁ : ∃ v, IsSmoothBasedCap I ((pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .zero) (by decide)).collaredTrans (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .one) (by decide))) v)
    (hR₀ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .zero) (by decide)) v)
    (hR₁ : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop
      (continuousOn_plumbedReceivingMap hu.continuousOn (q := one) (by decide) (by linarith))
        (q := .one) (by decide)) v)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    area hσ hdσ (hω y) h (glue₃ (plumbedSphereHomRight hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
        (transport (plumbedReceivingSeam hu.continuousOn (by decide) hL (by decide) (by decide)
          hγ₁ hγ) q₁)
        (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂).trans
          (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) q₂)
        (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₃).trans
          (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) q₃)) =
      area hσ hdσ (hω y₁) hc₁ q₁ + area hσ hdσ (hω y₂) hc₂ q₂ + area hσ hdσ (hω y₃) hc₃ q₃ +
        (∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart zero z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z (0, 1)]) +
        (∫ z in Ici 0 ×ˢ Icc 0 1, σ ((u ∘ realChart (one.plumbingMap L)) (endChart zero z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (one.plumbingMap L)) ∘ endChart zero) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (one.plumbingMap L)) ∘ endChart zero) z
              (0, 1)]) +
        (∫ z in Ici 0 ×ˢ Icc 0 1, σ ((u ∘ realChart (one.plumbingMap L)) (endChart one z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (one.plumbingMap L)) ∘ endChart one) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (one.plumbingMap L)) ∘ endChart one) z
              (0, 1)]) +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          σ ((u ∘ realChart (one.plumbingMap L)) z)
            ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (one.plumbingMap L)) z (1, 0),
              mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (one.plumbingMap L)) z (0, 1)]) +
        rectangleIntegral σ (u ∘ endChart one) (0, 0) (L, 1) +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          σ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) -
        ∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart inf (-z.1, z.2)))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (0, 1)] := by
  have hL0 : 0 < L := by linarith
  have hu₁ := hu.of_le (m := 1) (by simp)
  have hσ₀ : IsSmoothForm I 0 σ := hσ.of_le (by norm_num)
  -- The receiving half: its input `1` is the neck, its input `0` and output are those of `u`.
  obtain ⟨⟨hξn, hξpn, hsrcn, hconvn, hintn, hneckArea⟩, ⟨hsrc', hconv', hint', hout⟩, hcore⟩ :=
    plumbedReceivingMap_neck_output_core hσ₀ (q := one) (by decide) hL hu hneck hsrc hconv hint
  have hEq₀ : EqOn (plumbedReceivingMap one L u ∘ endChart zero) (u ∘ endChart zero)
      {z | 0 < z.1} := fun z hz ↦ plumbedReceivingMap_endChart_of_ne (by decide) (by linarith)
    (by decide) (by decide) (le_of_lt hz)
  obtain ⟨hsrc₁', hconv₁'⟩ := ConvergentEnd.source_and_conv_of_eqOn hEq₀ hsrc₁ hconv₁
  have hE₀ := integrableOn_Ici_prod_Icc_iff_and_setIntegral_eq_of_eventuallyEq σ fun z hz ↦
    hEq₀.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hz.1)
  have hA := area_pantsGlue_pairOfPantsHom
    (contMDiffOn_plumbedReceivingMap hu (by decide) (by linarith))
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith) (by decide)
      (by decide) (hγ₁ t))
    (tendsto_plumbedReceivingMap_endChart_self hu.continuousOn (by decide) hL0)
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t))
    hξ₁ hξp₁ hξΦ₁ hsrc₁' hconv₁' (hE₀.1.2 hint₁) hξn hξpn (fun t ↦ Φn.map_source (hneck t))
    hsrcn hconvn hintn hξ hξp hξΦ hsrc' hconv' hint' (hω _) (hω _) (hω _) (hω _) hc₁ hn
    hR₀₁ hR₀ hR₁ h q₁
    (pantsGlue (plumbedInsertedHom hu.continuousOn (by decide) hL hγ₂ hγ₃)
      (transport (plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂) q₂)
      (transport (plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₃) q₃))
  rw [glue₃_plumbedSphereHomRight, plumbedReceivingHomRight_def]
  refine hA.trans ?_
  rw [area_pantsGlue_plumbedInsertedHom (by decide) hL hu hγ₂ hγ₃ hξ₂ hξp₂ hξΦ₂ hsrc₂ hconv₂ hint₂
    hξ₃ hξp₃ hξΦ₃ hsrc₃ hconv₃ hint₃ hneck hω hc₂ hc₃ hn hI₀₁ hI₀ hI₁ q₂ q₃]
  simp only [Function.comp_apply] at hE₀
  rw [hE₀.2, hout, hneckArea, hcore, ← rectangleIntegral_neck_add hu₁ hσ₀ (by decide) hL]
  ring

end SphericalCapClass

end TauCeti.Floer
