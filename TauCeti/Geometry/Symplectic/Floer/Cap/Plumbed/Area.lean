/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Reparametrization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Truncation

/-!
# The area of caps glued along the seamed four-holed sphere of a plumbed map

Composing two pair-of-pants products plumbs the output end of an inserted pair of pants `S'` into
an input end `q ∈ {0, 1}` of a receiving pair of pants `S` along a neck of length `L`, through the
plumbing map `ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`; the result is the
four-punctured sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`. For a map `u` of `Σ_L` whose loops converge along
its four ends, `TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere` cuts `u` along the middle
circle `s_q = L/2` of the neck into a receiving half and an inserted half, two maps of the pair of
pants, and glues caps of the three input loops along the resulting seamed four-holed sphere. This
file computes the area of the glued cap class for a closed `C¹` two-form `σ`: for cap classes
`q₁`, `q₂`, `q₃` of the input loops it is

`area q₁ + area q₂ + area q₃ + ∫_{Σ_L} u^* σ`,

with `∫_{Σ_L} u^* σ` written as the sum of the integrals over the pieces of `Σ_L`: the two input
ends and the core of `S'`, read through `ψ`, the neck, read in the end chart of `q` on
`[0, L] × [0, 1]`, and the other input end, the core and, with the orientation of its reading
reversed, the output end of `S`
(`TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomLeft` for `q = 0`, the composition
`(x₁ x₂) x₃`, and `TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomRight` for `q = 1`,
the composition `x₁ (x₂ x₃)`). This is the area term of the energy identity of a plumbed
four-punctured sphere, the member of the associativity family near either end, at cap classes of
its four asymptotic orbits; as for one pair of pants
(`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom`), it relates the class of `u`
relative to these cap classes to its energy.

* **The halves along the neck.** The receiving half is `u` composed with a radial clamp about the
  center `c_q` of the end `q`. A radial clamp keeps the angle of the end, so read in the end chart
  of `q` it reparametrizes the height alone
  (`TauCeti.ThricePuncturedSphere.Puncture.radialClamp_cylindricalEndLift_of_endRadius_eq`): by a
  smooth function equal to the identity up to `L/2 - 1` and to `L/2` from `L/2` on. By the change
  of variables in the height (`TauCeti.rectangleIntegral_comp_prodMap_of_contMDiffOn`), the end
  `q` of the receiving half has the area of `u` on the half `[0, L/2] × [0, 1]` of the neck
  (`TauCeti.Floer.integrableOn_and_setIntegral_comp_endChart_plumbedReceivingMap`). The plumbing
  map carries the height `s` of the output end of `S'` to the height `s + L` of the end `q`, so the
  output end of the inserted half, read with its height reversed, has minus the area of `u` on the
  other half `[L/2, L] × [0, 1]`
  (`TauCeti.Floer.integrableOn_and_setIntegral_comp_endChart_inf_plumbedInsertedMap`).
* **The halves away from the neck.** The clamps move only points near the middle circle, so the
  other ends and the cores of the halves are those of `u` and of `u ∘ ψ`.
* **The glued cap.** Gluing caps along the seamed four-holed sphere of `u` is gluing them along the
  inserted half into a cap class of the neck loop and gluing that along the receiving half
  (`TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft`), and the area of each gluing is
  `TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom`. The two halves of the neck add
  up to the neck.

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

/-! ### The radial clamps of the two halves, in the height of the end -/

section Height

variable {q : Puncture} {a b L : ℝ}

/-- The height of the circle of the end `q` onto which the radial clamp `radialClamp c_q a b`
moves the circle at the height `s`. -/
private def clampHeight (q : Puncture) (a b s : ℝ) : ℝ :=
  -Real.log (smoothLowerTruncation a b (q.endRadius s) / ‖q.endScale‖) / (2 * π)

/-- For a positive level `a` the clamped radius is positive. -/
private theorem smoothLowerTruncation_endRadius_pos (ha : 0 < a) (s : ℝ) :
    0 < smoothLowerTruncation a b (q.endRadius s) :=
  (lt_min ha (q.endRadius_pos s)).trans_le (smoothLowerTruncation_mem_uIcc a b _).1

private theorem endRadius_clampHeight (ha : 0 < a) (s : ℝ) :
    q.endRadius (clampHeight q a b s) = smoothLowerTruncation a b (q.endRadius s) :=
  endRadius_neg_log_div q (smoothLowerTruncation_endRadius_pos ha s)

/-- The clamp height is the height `y` whose circle has the clamped radius. -/
private theorem clampHeight_eq (ha : 0 < a) {s y : ℝ}
    (hy : smoothLowerTruncation a b (q.endRadius s) = q.endRadius y) : clampHeight q a b s = y :=
  q.strictAnti_endRadius.injective ((endRadius_clampHeight ha s).trans hy)

/-- The clamp onto the circle at the height `h` moves the height `s` between `h` and `s`. -/
private theorem clampHeight_mem_uIcc {h : ℝ} (s : ℝ) :
    clampHeight q (q.endRadius h) b s ∈ [[h, s]] := by
  have hx := endRadius_clampHeight (q := q) (b := b) (q.endRadius_pos h) s
  have hT := smoothLowerTruncation_mem_uIcc (q.endRadius h) b (q.endRadius s)
  rw [← hx, mem_uIcc, endRadius_le_endRadius_iff, endRadius_le_endRadius_iff,
    endRadius_le_endRadius_iff, endRadius_le_endRadius_iff] at hT
  rw [mem_uIcc]
  tauto

private theorem contDiff_clampHeight (ha : 0 < a) {n : ℕ∞} : ContDiff ℝ n (clampHeight q a b) := by
  have hr : ContDiff ℝ n (q.endRadius) := by
    simp only [funext (endRadius_def q)]
    fun_prop
  exact ((((contDiff_smoothLowerTruncation a b).comp hr).div_const _).log fun s ↦
    (div_pos (smoothLowerTruncation_endRadius_pos ha s)
      (norm_pos_iff.2 q.endScale_ne_zero)).ne').neg.div_const _

/-- The clamp of the receiving half fixes the heights up to `L/2 - 1`. -/
private theorem clampHeight_receiving_of_le {s : ℝ} (hs : s ≤ L / 2 - 1) :
    clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1)) s = s :=
  clampHeight_eq (q.endRadius_pos _) (smoothLowerTruncation_of_right_le
    ((q.endRadius_lt_endRadius_iff).2 (by linarith)) ((q.endRadius_le_endRadius_iff).2 hs))

/-- The clamp of the receiving half moves the heights from `L/2` on to `L/2`. -/
private theorem clampHeight_receiving_of_ge {s : ℝ} (hs : L / 2 ≤ s) :
    clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1)) s = L / 2 :=
  clampHeight_eq (q.endRadius_pos _) (smoothLowerTruncation_of_le_left
    ((q.endRadius_le_endRadius_iff).2 (by linarith)) ((q.endRadius_le_endRadius_iff).2 hs))

/-- The clamp of the inserted half fixes the heights from `L/2 + 1` on. -/
private theorem clampHeight_inserted_of_ge {s : ℝ} (hs : L / 2 + 1 ≤ s) :
    clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) s = s := by
  have hba := (q.endRadius_lt_endRadius_iff (x := L / 2 + 1) (y := L / 2)).2 (by linarith)
  refine clampHeight_eq (q.endRadius_pos _) (smoothLowerTruncation_of_one_le_div ?_)
  rw [one_le_div_of_neg (sub_neg.2 hba)]
  linarith [(q.endRadius_le_endRadius_iff (x := s) (y := L / 2 + 1)).2 hs]

/-- The clamp of the inserted half moves the heights up to `L/2` to `L/2`. -/
private theorem clampHeight_inserted_of_le {s : ℝ} (hs : s ≤ L / 2) :
    clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) s = L / 2 := by
  have hba := (q.endRadius_lt_endRadius_iff (x := L / 2 + 1) (y := L / 2)).2 (by linarith)
  refine clampHeight_eq (q.endRadius_pos _) (smoothLowerTruncation_of_div_nonpos ?_)
  exact div_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.2 ((q.endRadius_le_endRadius_iff).2 hs)) (sub_nonpos.2 hba.le)

end Height

/-! ### The two halves along the neck -/

section Neck

variable {M : Type*} {q : Puncture} {L : ℝ}

/-- **The receiving half along the neck.** Read in the end chart of `q`, the receiving half is `u`
with the height reparametrized by the clamp. -/
private theorem plumbedReceivingMap_endChart (q : Puncture) (L : ℝ) (u : ℝ × ℝ → M) (z : ℝ × ℝ) :
    plumbedReceivingMap q L u (endChart q z) =
      u (endChart q (clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1)) z.1, z.2)) := by
  rw [plumbedReceivingMap_apply, TauCeti.Complex.realChart_apply, equivRealProdCLM_symm_endChart,
    radialClamp_cylindricalEndLift_of_endRadius_eq (endRadius_clampHeight (q.endRadius_pos _) _),
    endChart_mk]
  simp [Complex.equivRealProdCLM_symm_apply]

/-- **The inserted half along the neck.** Read in the end chart of the output end with its height
reversed, the inserted half is `u` read in the end chart of `q`, with the height `s` sent to
`L - s` and then reparametrized by the clamp. -/
private theorem plumbedInsertedMap_endChart_inf (q : Puncture) (L : ℝ) (u : ℝ × ℝ → M)
    (z : ℝ × ℝ) :
    plumbedInsertedMap q L u (endChart inf (-z.1, z.2)) =
      u (endChart q
        (clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L - z.1), z.2)) := by
  rw [plumbedInsertedMap_apply, TauCeti.Complex.realChart_apply, Function.comp_apply,
    equivRealProdCLM_symm_endChart, ← cylindricalEndLift_add_ofReal,
    radialClamp_cylindricalEndLift_of_endRadius_eq (endRadius_clampHeight (q.endRadius_pos _) _),
    endChart_mk]
  simp [Complex.equivRealProdCLM_symm_apply, neg_add_eq_sub]


end Neck


/-! ### The area of the two halves along the neck -/

section NeckArea

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 2}

/-- **The area of a half-cylinder reparametrized in the height by a function constant at large
heights.** Let `w` be `C¹` on an open set containing `[[c, d]] × ℝ`, and `g` a `C¹` function sending
`[0, ∞)` into `[[c, d]]` whose derivative vanishes beyond the height `S ≥ 0`. If
`(s, t) ↦ w (g s, t)` agrees on `s ≥ 0` with a `C¹` map of the plane, the pullback of `φ` by it is
integrable over `[0, ∞) × [0, 1]`, with the integral of `φ` over `w` on the rectangle between the
heights `g 0` and `g S`. -/
private theorem integrableOn_and_setIntegral_comp_prodMap (hφ : IsSmoothForm I 0 φ)
    {w : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 w U)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {c d S : ℝ} (hS : 0 ≤ S)
    (hgI : ∀ s, 0 ≤ s → g s ∈ [[c, d]]) (hcd : [[c, d]] ×ˢ univ ⊆ U)
    (hderiv : ∀ s, S < s → deriv g s = 0) {W : ℝ × ℝ → M}
    (hW : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 W) (hWeq : ∀ z : ℝ × ℝ, 0 ≤ z.1 → w (g z.1, z.2) = W z) :
    IntegrableOn (fun z ↦ φ ((w ∘ Prod.map g id) z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1) ∧
    ∫ z in Ici 0 ×ˢ Icc 0 1, φ ((w ∘ Prod.map g id) z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (0, 1)] =
      rectangleIntegral φ w (g 0, 0) (g S, 1) := by
  have hmem (s : ℝ) (hs : 0 ≤ s) (t : ℝ) : (g s, t) ∈ U := hcd ⟨hgI s hs, mem_univ t⟩
  -- The area density at height `s ≥ 0` is `g' s` times that of `w` at height `g s`.
  have hdens (z : ℝ × ℝ) (hz : 0 ≤ z.1) :
      φ ((w ∘ Prod.map g id) z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (0, 1)] =
        deriv g z.1 • φ (w (g z.1, z.2)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (g z.1, z.2) (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (g z.1, z.2) (0, 1)] := by
    obtain ⟨s, t⟩ := z
    have h := mpullback_comp_prodMap_apply φ (hg.differentiable one_ne_zero s).hasDerivAt
      (hasDerivAt_id t)
      ((hw.contMDiffAt (hU.mem_nhds (hmem s hz t))).mdifferentiableAt one_ne_zero)
    rw [mul_one] at h
    exact (mpullback_apply_pair _ _ _ _ _).symm.trans
      (h.trans (congrArg (deriv g s • ·) (mpullback_apply_pair w φ (g s, t) (1, 0) (0, 1))))
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ deriv g z.1 • φ (w (g z.1, z.2))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (g z.1, z.2) (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I w (g z.1, z.2) (0, 1)]) (Ici 0 ×ˢ univ) :=
    ((hg.continuous_deriv le_rfl).comp continuous_fst).continuousOn.smul
      ((hφ.continuousOn_apply_mfderiv hU hw (1, 0) (0, 1)).comp
        (by fun_prop : Continuous fun z : ℝ × ℝ ↦ (g z.1, z.2)).continuousOn
        fun z hz ↦ hmem z.1 hz.1 z.2)
  -- Beyond the height `S` the density vanishes.
  have hzero : ∀ z ∈ Ici 0 ×ˢ Icc 0 1 \ Icc 0 S ×ˢ Icc 0 1,
      φ ((w ∘ Prod.map g id) z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ Prod.map g id) z (0, 1)] = 0 := by
    rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, hn⟩
    rw [hdens _ hs, hderiv s (lt_of_not_ge fun h ↦ hn ⟨⟨hs, h⟩, ht⟩), zero_smul]
  have hmeas : MeasurableSet (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    measurableSet_Ici.prod measurableSet_Icc
  refine ⟨(((hcont.mono (prod_mono Icc_subset_Ici_self (subset_univ _))).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).congr_fun (fun z hz ↦ (hdens z hz.1.1).symm)
    (measurableSet_Icc.prod measurableSet_Icc)).of_forall_sdiff_eq_zero hmeas hzero, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas
    (prod_mono Icc_subset_Ici_self le_rfl) hzero, Icc_prod_Icc]
  refine (hφ.setIntegral_eq_rectangleIntegral_of_eqOn hW (Prod.mk_le_mk.2 ⟨hS, zero_le_one⟩)
    fun z hz ↦ hWeq z hz.1.1).trans ?_
  exact rectangleIntegral_comp_prodMap_of_contMDiffOn (u := w) (a := (0, 0)) (b := (S, 1)) hφ hU hw
    (fun s _ ↦ (hg.differentiable one_ne_zero s).hasDerivAt)
    (hg.continuous_deriv le_rfl).continuousOn
    (fun s hs ↦ hgI s (show s ∈ Icc 0 S by simpa [uIcc_of_le hS] using hs).1)
    fun z hz ↦ hcd ⟨hz.1, mem_univ _⟩

variable {q : Puncture} {L : ℝ} {u : ℝ × ℝ → M}
  (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
    Complex.equivRealProdCLM.symm z ≠ 1) ∧ Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
include hu

omit [IsManifold I 1 M] in
/-- The map read in the end chart of `q` is `C¹` on the preimage of the plumbed sphere. -/
private theorem contMDiffOn_comp_endChart :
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
    (hq : q ≠ inf) (hL : 4 < L) :
    IntegrableOn (fun z ↦ φ (plumbedReceivingMap q L u (endChart q z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (0, 1)])
      (Ici 0 ×ˢ Icc 0 1) ∧
    ∫ z in Ici 0 ×ˢ Icc 0 1, φ (plumbedReceivingMap q L u (endChart q z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap q L u ∘ endChart q) z (0, 1)] =
      rectangleIntegral φ (u ∘ endChart q) (0, 0) (L / 2, 1) := by
  have hcomp : plumbedReceivingMap q L u ∘ endChart q = (u ∘ endChart q) ∘
      Prod.map (clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1))) id :=
    funext fun z ↦ plumbedReceivingMap_endChart q L u z
  -- The clamp keeps the heights `s ≥ 0` in `[0, L/2]`, and is constant beyond `L/2`.
  have hgI (s : ℝ) (hs : 0 ≤ s) :
      clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1)) s ∈ [[0, L]] := by
    rw [uIcc_of_le (by linarith)]
    rcases le_total s (L / 2) with h | h
    · have := clampHeight_mem_uIcc (q := q) (h := L / 2) (b := q.endRadius (L / 2 - 1)) s
      rw [uIcc_of_ge h] at this
      exact ⟨hs.trans this.1, this.2.trans (by linarith)⟩
    · rw [clampHeight_receiving_of_ge h]
      exact ⟨by linarith, by linarith⟩
  have key := integrableOn_and_setIntegral_comp_prodMap hφ
    ((isOpen_plumbedSphere q L).preimage (contDiff_endChart q 0).continuous)
    (contMDiffOn_comp_endChart hu) (S := L / 2)
    (contDiff_clampHeight (b := q.endRadius (L / 2 - 1)) (q.endRadius_pos (L / 2))) (by linarith)
    hgI (fun z hz ↦ endChart_mem_plumbedSphere hq (by linarith)
      (by simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ L)] using hz.1) z.2)
    (fun s hs ↦ by
      have : clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 - 1)) =ᶠ[𝓝 s]
          fun _ ↦ L / 2 :=
        (eventually_gt_nhds hs).mono fun x hx ↦ clampHeight_receiving_of_ge hx.le
      rw [this.deriv_eq, deriv_const])
    (contMDiff_comp_endClampChart (contMDiffOn_plumbedReceivingMap hu hq (by linarith)) q)
    fun z hz ↦ by
      simp only [Function.comp_apply]
      rw [← plumbedReceivingMap_endChart q L u z, endClampChart_of_ne_inf_of_nonneg hq hz]
  rw [← hcomp, clampHeight_receiving_of_le (by linarith), clampHeight_receiving_of_ge le_rfl]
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
        Prod.map (fun s ↦ clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L - s))
          id :=
    funext fun z ↦ plumbedInsertedMap_endChart_inf q L u z
  -- The heights `s ≥ 0` go to `[L/2, L]`, and to `L/2` beyond `L/2`.
  have hkI (s : ℝ) (hs : 0 ≤ s) :
      clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L - s) ∈ [[0, L]] := by
    rw [uIcc_of_le (by linarith)]
    rcases le_total s (L / 2) with h | h
    · have := clampHeight_mem_uIcc (q := q) (h := L / 2) (b := q.endRadius (L / 2 + 1)) (L - s)
      rw [uIcc_of_le (by linarith)] at this
      exact ⟨(by linarith : (0 : ℝ) ≤ L / 2).trans this.1, this.2.trans (by linarith)⟩
    · rw [clampHeight_inserted_of_le (by linarith)]
      exact ⟨by linarith, by linarith⟩
  have hneg : ContDiff ℝ 1 fun z : ℝ × ℝ ↦ (-z.1, z.2) := by fun_prop
  have key := integrableOn_and_setIntegral_comp_prodMap hφ
    ((isOpen_plumbedSphere q L).preimage (contDiff_endChart q 0).continuous)
    (contMDiffOn_comp_endChart hu) (S := L / 2)
    (g := fun s ↦ clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L - s))
    ((contDiff_clampHeight (q.endRadius_pos _)).comp (contDiff_const.sub contDiff_id))
    (by linarith) hkI
    (fun z hz ↦ endChart_mem_plumbedSphere hq (by linarith)
      (by simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ L)] using hz.1) z.2)
    (fun s hs ↦ by
      have : (fun s ↦ clampHeight q (q.endRadius (L / 2)) (q.endRadius (L / 2 + 1)) (L - s))
          =ᶠ[𝓝 s] fun _ ↦ L / 2 :=
        (eventually_gt_nhds hs).mono fun x hx ↦ clampHeight_inserted_of_le (by linarith)
      rw [this.deriv_eq, deriv_const])
    ((contMDiff_comp_endClampChart (contMDiffOn_plumbedInsertedMap hu hq hL) inf).comp
      hneg.contMDiff)
    fun z hz ↦ by
      simp only [Function.comp_apply]
      rw [← plumbedInsertedMap_endChart_inf q L u z,
        endClampChart_of_nonneg (q := inf) (z := (-z.1, z.2)) (by simpa using hz)]
  rw [← hcomp, sub_zero, sub_half, clampHeight_inserted_of_ge (by linarith),
    clampHeight_inserted_of_le le_rfl, rectangleIntegral_def, intervalIntegral.integral_symm] at key
  rw [rectangleIntegral_def]
  exact key

/-- The two halves `[0, L/2]` and `[L/2, L]` of the neck add up to the neck. -/
private theorem rectangleIntegral_neck_add (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) (hL : 4 < L) :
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

variable {M : Type*} {q : Puncture} {L : ℝ} {u : ℝ × ℝ → M}

/-- On the part `s ≥ 0` of another input end `r` the receiving half is `u`. -/
private theorem plumbedReceivingMap_endChart_of_ne (hq : q ≠ inf) (hL : 2 < L) {r : Puncture}
    (hr : r ≠ inf) (hrq : r ≠ q) {z : ℝ × ℝ} (hz : 0 ≤ z.1) :
    plumbedReceivingMap q L u (endChart r z) = u (endChart r z) := by
  rw [plumbedReceivingMap_eq_of_le (u := u)]
  rw [equivRealProdCLM_symm_endChart]
  have h₁ := endRadius_le_half hr (x := (Complex.equivRealProdCLM.symm z).re) (by simpa using hz)
  have h₂ := endRadius_le_half hq (x := L / 2 - 1) (by linarith)
  have := one_sub_norm_sub_endCenter_le hr hq hrq.symm
    (r.cylindricalEndLift (Complex.equivRealProdCLM.symm z))
  linarith [norm_cylindricalEndLift_sub_endCenter r (Complex.equivRealProdCLM.symm z)]

/-- On the part `s ≥ 0` of the output end, read as `(s, t) ↦ φ_∞(-s, t)`, the receiving half is
`u`. -/
private theorem plumbedReceivingMap_endChart_inf (hq : q ≠ inf) (hL : 2 < L) {z : ℝ × ℝ}
    (hz : 0 ≤ z.1) :
    plumbedReceivingMap q L u (endChart inf (-z.1, z.2)) = u (endChart inf (-z.1, z.2)) := by
  rw [plumbedReceivingMap_eq_of_le (u := u)]
  rw [equivRealProdCLM_symm_endChart]
  have hd := two_mul_exp_le_norm_cylindricalEndLift_inf (R := 0)
    (z := Complex.equivRealProdCLM.symm (-z.1, z.2)) (by simpa using hz)
  have h₂ := endRadius_le_half hq (x := L / 2 - 1) (by linarith)
  have h₃ := norm_sub_norm_le (inf.cylindricalEndLift (Complex.equivRealProdCLM.symm (-z.1, z.2)))
    q.endCenter
  have h₄ : ‖q.endCenter‖ ≤ 1 := by cases q <;> norm_num
  simp only [mul_zero, Real.exp_zero, mul_one] at hd
  linarith


/-- Near the core `S₀` of the receiving pair of pants the receiving half is `u`. -/
private theorem eqOn_plumbedReceivingMap (hq : q ≠ inf) (hL : 4 < L) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ Complex.equivRealProdCLM.symm ⁻¹' truncation 0 ⊆ O ∧
      EqOn (plumbedReceivingMap q L u) u O := by
  refine ⟨{z | q.endRadius (L / 2 - 1) < ‖Complex.equivRealProdCLM.symm z - q.endCenter‖},
    isOpen_lt continuous_const (by fun_prop), fun z hz ↦ ?_,
    fun z hz ↦ plumbedReceivingMap_eq_of_le (le_of_lt hz)⟩
  obtain ⟨h₀, h₁, hR⟩ := mem_truncation.1 hz
  have hc := ne_endCenter ⟨h₀, h₁⟩ q
  have hre := hR q
  rw [endSign_eq_one hq, one_mul] at hre
  rw [mem_ofPred_eq, ← q.cylindricalEndLift_endCoord hc, norm_cylindricalEndLift_sub_endCenter]
  exact (q.endRadius_lt_endRadius_iff).2 (by linarith)

/-- Near the core `S₀` of the inserted pair of pants the inserted half is `u ∘ ψ`. -/
private theorem eqOn_plumbedInsertedMap (hq : q ≠ inf) (hL : 4 < L) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ Complex.equivRealProdCLM.symm ⁻¹' truncation 0 ⊆ O ∧
      EqOn (plumbedInsertedMap q L u) (u ∘ realChart (q.plumbingMap L)) O := by
  refine ⟨{z | ‖q.plumbingMap L (Complex.equivRealProdCLM.symm z) - q.endCenter‖ <
      q.endRadius (L / 2 + 1)},
    isOpen_lt ((continuous_norm.comp ((q.contDiff_plumbingMap L (n := 0)).continuous.comp
      Complex.equivRealProdCLM.symm.continuous |>.sub continuous_const))) continuous_const,
    fun z hz ↦ ?_, fun z hz ↦ plumbedInsertedMap_eq_of_le (le_of_lt hz)⟩
  obtain ⟨h₀, h₁, hR⟩ := mem_truncation.1 hz
  have hc := ne_endCenter ⟨h₀, h₁⟩ inf
  have hre := hR inf
  rw [endSign_inf, neg_one_mul] at hre
  -- The core lies in the disc `‖w‖ ≤ 2`, which the plumbing map carries well inside the middle
  -- circle of the neck.
  have hw : ‖Complex.equivRealProdCLM.symm z‖ ≤ 2 := by
    have := (inf.endRadius_le_endRadius_iff (x := (inf.endCoord _).re) (y := 0)).2
      (by linarith)
    rw [← inf.cylindricalEndLift_endCoord hc, ← sub_zero (inf.cylindricalEndLift _),
      ← endCenter_inf, norm_cylindricalEndLift_sub_endCenter]
    simpa [endRadius_def] using this
  rw [mem_ofPred_eq, plumbingMap_apply, add_sub_cancel_left, norm_mul,
    norm_plumbingFactor_of_ne_inf hq, endRadius_of_ne_inf hq]
  have : Real.exp (-(2 * π * L)) < Real.exp (-(2 * π * (L / 2 + 1))) :=
    Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  nlinarith [Real.exp_pos (-(2 * π * L)), norm_nonneg (Complex.equivRealProdCLM.symm z)]

end Away

/-! ### Areas of maps which agree on open sets -/

section Congr

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 2} {v w : ℝ × ℝ → M}

/-- Two maps which agree on an open set have the same area density there. -/
private theorem apply_mfderiv_congr {O : Set (ℝ × ℝ)} (hO : IsOpen O) (h : EqOn v w O)
    {z : ℝ × ℝ} (hz : z ∈ O) :
    φ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)] =
      φ (w z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)] := by
  have he : mpullback 𝓘(ℝ, ℝ × ℝ) I v φ z = mpullback 𝓘(ℝ, ℝ × ℝ) I w φ z :=
    (Filter.eventuallyEq_of_mem (hO.mem_nhds hz) h).mpullback_eq φ
  replace he := congrFun (congrArg DFunLike.coe he) ![(1, 0), (0, 1)]
  exact (mpullback_apply_pair _ _ _ _ _).symm.trans (he.trans (mpullback_apply_pair _ _ _ _ _))

/-- Two maps which agree on an open set containing a measurable set have the same area over it. -/
private theorem setIntegral_congr_of_eqOn {O S : Set (ℝ × ℝ)} (hO : IsOpen O) (h : EqOn v w O)
    (hS : MeasurableSet S) (hSO : S ⊆ O) :
    ∫ z in S, φ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)] =
      ∫ z in S, φ (w z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)] :=
  setIntegral_congr_fun hS fun _ hz ↦ apply_mfderiv_congr hO h (hSO hz)

/-- Two maps which agree on the half-plane `s > 0` have the same area density over the
half-cylinder `[0, ∞) × [0, 1]`, up to its null boundary: one is integrable there exactly when the
other is, and their integrals agree. -/
private theorem integrableOn_iff_and_setIntegral_eq_of_eqOn (h : EqOn v w {z | 0 < z.1}) :
    (IntegrableOn (fun z ↦ φ (v z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1) ↔
      IntegrableOn (fun z ↦ φ (w z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1)) ∧
    ∫ z in Ici 0 ×ˢ Icc 0 1, φ (v z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)] =
      ∫ z in Ici 0 ×ˢ Icc 0 1, φ (w z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)] := by
  have hO : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  have hae : (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] Ici 0 ×ˢ Icc 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioi_ae_eq_Ici Ioo_ae_eq_Icc
  have hm : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1) := measurableSet_Ioi.prod measurableSet_Ioo
  have heq : EqOn (fun z ↦ φ (v z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)])
      (fun z ↦ φ (w z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)])
      (Ioi 0 ×ˢ Ioo 0 1) := fun z hz ↦ apply_mfderiv_congr hO h (show 0 < z.1 from hz.1)
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_congr_set_ae hae, ← integrableOn_congr_set_ae hae]
    exact ⟨fun hv ↦ hv.congr_fun heq hm, fun hw ↦ hw.congr_fun heq.symm hm⟩
  · rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae, setIntegral_congr_fun hm heq]

end Congr


/-! ### Convergence of the ends of the two halves -/

section Convergence

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {n : WithTop ℕ∞}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V n} {ξ : ℝ → V} {v w : ℝ × ℝ → M}

/-- The convergence of the loops of an end in `C¹` through a chart only depends on the end at
positive heights. -/
private theorem source_and_conv_of_eqOn (h : EqOn v w {z | 0 < z.1})
    (hsrc : ∀ᶠ s in atTop, ∀ t, w (s, t) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (w (s, t)) - ξ t‖ +
      ‖fderiv ℝ (Φ ∘ w) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε) :
    (∀ᶠ s in atTop, ∀ t, v (s, t) ∈ Φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (v (s, t)) - ξ t‖ +
        ‖fderiv ℝ (Φ ∘ v) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε := by
  have hO : IsOpen {z : ℝ × ℝ | 0 < z.1} := isOpen_lt continuous_const continuous_fst
  refine ⟨(hsrc.and (eventually_gt_atTop 0)).mono fun s hs t ↦ ?_, fun ε hε ↦
    ((hconv ε hε).and (eventually_gt_atTop 0)).mono fun s hs t ↦ ?_⟩
  · rw [h (show 0 < (s, t).1 from hs.2)]
    exact hs.1 t
  · have he : Φ ∘ v =ᶠ[𝓝 (s, t)] Φ ∘ w :=
      Filter.eventuallyEq_of_mem (hO.mem_nhds (show 0 < (s, t).1 from hs.2))
        fun z hz ↦ congrArg Φ (h hz)
    rw [h (show 0 < (s, t).1 from hs.2), he.fderiv_eq]
    exact hs.1 t

/-- **An end which is eventually constant in the height converges in `C¹`**: if beyond the height
`L/2` the end is the loop `ℓ`, which lies in the source of the chart `Φ` and is differentiable read
through it, then its loops converge to `ℓ` in `C¹` through `Φ`. -/
private theorem source_and_conv_of_eq {L : ℝ} {ℓ : ℝ → M} (hℓ : ∀ t, ℓ t ∈ Φ.source)
    (hv : ∀ s t, L / 2 ≤ s → v (s, t) = ℓ t) (hd : Differentiable ℝ fun t ↦ Φ (ℓ t)) :
    (∀ᶠ s in atTop, ∀ t, v (s, t) ∈ Φ.source) ∧
      ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (v (s, t)) - Φ (ℓ t)‖ +
        ‖fderiv ℝ (Φ ∘ v) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (deriv (fun t ↦ Φ (ℓ t)) t)‖ ≤ ε := by
  refine ⟨(eventually_ge_atTop (L / 2)).mono fun s hs t ↦ by rw [hv s t hs]; exact hℓ t,
    fun ε hε ↦ (eventually_gt_atTop (L / 2)).mono fun s hs t ↦ ?_⟩
  -- Beyond `L/2` the end read through `Φ` is the loop read through `Φ`, constant in the height.
  have he : Φ ∘ v =ᶠ[𝓝 (s, t)] fun z ↦ Φ (ℓ z.2) :=
    Filter.eventuallyEq_of_mem ((continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show (s, t).1 ∈ Ioi (L / 2) from hs)) fun z hz ↦ by simp [hv z.1 z.2 (le_of_lt hz)]
  have hD : HasFDerivAt (fun z : ℝ × ℝ ↦ Φ (ℓ z.2))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (fun t ↦ Φ (ℓ t)) t)) (s, t) := by
    have h₁ : HasFDerivAt (fun t ↦ Φ (ℓ t))
        ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (fun t ↦ Φ (ℓ t)) t)) t := (hd t).hasDerivAt.hasFDerivAt
    have h₂ : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      hasFDerivAt_snd
    refine (h₁.comp (s, t) h₂).congr_fderiv ?_
    ext <;> simp
  rw [hv s t hs.le, sub_self, norm_zero, he.fderiv_eq, hD.fderiv, sub_self, norm_zero, add_zero]
  exact hε.le

end Convergence


/-! ### The area of the glued cap classes -/

section Neck

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {q : Puncture} {L : ℝ} {u : ℝ × ℝ → M}
  {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)}

/-- The neck loop of a smooth map, read through a chart containing it, is smooth. -/
private theorem contDiff_neckLoop (hq : q ≠ inf) (hL : 0 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hneck : ∀ t, u (endChart q (L / 2, t)) ∈ Φ.source) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t ↦ Φ (u (endChart q (L / 2, t))) := by
  have h₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun t : ℝ ↦ endChart q (L / 2, t) :=
    ((contDiff_endChart q _).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  have h₂ := hu.comp_contMDiff h₁ fun t ↦
    endChart_mem_plumbedSphere hq hL ⟨by linarith, by linarith⟩ t
  exact contMDiff_iff_contDiff.1 (Φ.contMDiffOn.comp_contMDiff h₂ hneck)

end Neck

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
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] [FiniteDimensional ℝ V₃]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Vn] [NormedSpace ℝ Vn] [FiniteDimensional ℝ Vn]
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
    plumbedInsertedMap_endChart hq (by linarith) (by decide) (le_of_lt hz)
  have hEq₁ : EqOn (plumbedInsertedMap q L u ∘ endChart one)
      ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) {z | 0 < z.1} := fun z hz ↦
    plumbedInsertedMap_endChart hq (by linarith) (by decide) (le_of_lt hz)
  obtain ⟨hsrc₁', hconv₁'⟩ := source_and_conv_of_eqOn hEq₀ hsrc₁ hconv₁
  obtain ⟨hsrc₂', hconv₂'⟩ := source_and_conv_of_eqOn hEq₁ hsrc₂ hconv₂
  obtain ⟨hsrcn, hconvn⟩ := source_and_conv_of_eq (L := L)
    (v := fun z : ℝ × ℝ ↦ plumbedInsertedMap q L u (endChart inf (-z.1, z.2))) hneck
    (fun s t _ ↦ plumbedInsertedMap_endChart_of_le (s := -s) (by linarith) t)
    (hξn.differentiable (by simp))
  obtain ⟨hintn, hneckArea⟩ := integrableOn_and_setIntegral_comp_endChart_inf_plumbedInsertedMap
    (hu.of_le (m := 1) (by simp)) (hσ.of_le (by norm_num)) hq hL
  have hE₀ := integrableOn_iff_and_setIntegral_eq_of_eqOn (φ := σ) hEq₀
  have hE₁ := integrableOn_iff_and_setIntegral_eq_of_eqOn (φ := σ) hEq₁
  obtain ⟨O, hO, hSO, hEO⟩ := eqOn_plumbedInsertedMap (u := u) hq hL
  have hA := area_pantsGlue_pairOfPantsHom hI
    (fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₁ t))
    (fun t ↦ tendsto_plumbedInsertedMap_endChart hq (by linarith) (by decide) (hγ₂ t))
    (tendsto_plumbedInsertedMap_endChart_inf hu.continuousOn hq hL0)
    hξ₁ hξp₁ hξΦ₁ hsrc₁' hconv₁' (hE₀.1.2 hint₁) hξ₂ hξp₂ hξΦ₂ hsrc₂' hconv₂' (hE₁.1.2 hint₂)
    hξn hξpn (fun t ↦ Φn.map_source (hneck t)) hsrcn hconvn hintn (hω _) (hω _) (hω _) (hω _)
    hc₁ hc₂ hI₀₁ hI₀ hI₁ hn q₁ q₂
  simp only [plumbedInsertedHom_def]
  erw [hA]
  have e₀ : (∫ z in Ici 0 ×ˢ Icc 0 1, σ (plumbedInsertedMap q L u (endChart zero z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap q L u ∘ endChart zero) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap q L u ∘ endChart zero) z (0, 1)]) =
      ∫ z in Ici 0 ×ˢ Icc 0 1, σ ((u ∘ realChart (q.plumbingMap L)) (endChart zero z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z
            (0, 1)] := hE₀.2
  have e₁ : (∫ z in Ici 0 ×ˢ Icc 0 1, σ (plumbedInsertedMap q L u (endChart one z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap q L u ∘ endChart one) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedInsertedMap q L u ∘ endChart one) z (0, 1)]) =
      ∫ z in Ici 0 ×ˢ Icc 0 1, σ ((u ∘ realChart (q.plumbingMap L)) (endChart one z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z
            (0, 1)] := hE₁.2
  rw [e₀, e₁, hneckArea, setIntegral_congr_of_eqOn hO hEO (measurableSet_preimage_truncation 0) hSO]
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
  have hξn := contDiff_neckLoop (q := zero) (by decide) hL0 hu hneck
  have hξpn : Periodic (fun t ↦ Φn (u (endChart zero (L / 2, t)))) 1 := fun t ↦ by
    simp [endChart_add_one]
  -- The receiving half: its input `0` is the neck, its input `1` and output are those of `u`.
  obtain ⟨hsrc₀, hconv₀⟩ := source_and_conv_of_eq (L := L)
    (v := plumbedReceivingMap zero L u ∘ endChart zero) hneck
    (fun s t hs ↦ plumbedReceivingMap_endChart_of_le hs t) (hξn.differentiable (by simp))
  have hEq₁ : EqOn (plumbedReceivingMap zero L u ∘ endChart one) (u ∘ endChart one)
      {z | 0 < z.1} := fun z hz ↦ plumbedReceivingMap_endChart_of_ne (by decide) (by linarith)
    (by decide) (by decide) (le_of_lt hz)
  have hEq : EqOn (fun z : ℝ × ℝ ↦ plumbedReceivingMap zero L u (endChart inf (-z.1, z.2)))
      (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) {z | 0 < z.1} := fun z hz ↦
    plumbedReceivingMap_endChart_inf (by decide) (by linarith) (le_of_lt hz)
  obtain ⟨hsrc₃', hconv₃'⟩ := source_and_conv_of_eqOn hEq₁ hsrc₃ hconv₃
  obtain ⟨hsrc', hconv'⟩ := source_and_conv_of_eqOn hEq hsrc hconv
  obtain ⟨hint₀, hneckArea⟩ := integrableOn_and_setIntegral_comp_endChart_plumbedReceivingMap hu₁
    hσ₀ (q := zero) (by decide) hL
  have hE₁ := integrableOn_iff_and_setIntegral_eq_of_eqOn (φ := σ) hEq₁
  have hE := integrableOn_iff_and_setIntegral_eq_of_eqOn (φ := σ) hEq
  obtain ⟨O, hO, hSO, hEO⟩ := eqOn_plumbedReceivingMap (u := u) (q := zero) (by decide) hL
  have hA := area_pantsGlue_pairOfPantsHom
    (contMDiffOn_plumbedReceivingMap hu (by decide) (by linarith))
    (tendsto_plumbedReceivingMap_endChart_self hu.continuousOn (by decide) hL0)
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith) (by decide)
      (by decide) (hγ₃ t))
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t))
    hξn hξpn (fun t ↦ Φn.map_source (hneck t)) hsrc₀ hconv₀ hint₀ hξ₃ hξp₃ hξΦ₃ hsrc₃' hconv₃'
    (hE₁.1.2 hint₃) hξ hξp hξΦ hsrc' hconv' (hE.1.2 hint) (hω _) (hω _) (hω _) (hω _) hn hc₃
    hR₀₁ hR₀ hR₁ h
    (pantsGlue (plumbedInsertedHom hu.continuousOn (by decide) hL hγ₁ hγ₂)
      (transport (plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₁) q₁)
      (transport (plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂) q₂)) q₃
  rw [glue₃_plumbedSphereHomLeft, plumbedReceivingHomLeft_def]
  refine hA.trans ?_
  rw [area_pantsGlue_plumbedInsertedHom (by decide) hL hu hγ₁ hγ₂ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hint₁
    hξ₂ hξp₂ hξΦ₂ hsrc₂ hconv₂ hint₂ hneck hω hc₁ hc₂ hn hI₀₁ hI₀ hI₁ q₁ q₂]
  have e₁ : (∫ z in Ici 0 ×ˢ Icc 0 1, σ (plumbedReceivingMap zero L u (endChart one z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap zero L u ∘ endChart one) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap zero L u ∘ endChart one) z (0, 1)]) =
      ∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart one z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart one) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart one) z (0, 1)] := hE₁.2
  rw [e₁, hE.2, hneckArea,
    setIntegral_congr_of_eqOn hO hEO (measurableSet_preimage_truncation 0) hSO,
    ← rectangleIntegral_neck_add hu₁ hσ₀ (by decide) hL]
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
  have hξn := contDiff_neckLoop (q := one) (by decide) hL0 hu hneck
  have hξpn : Periodic (fun t ↦ Φn (u (endChart one (L / 2, t)))) 1 := fun t ↦ by
    simp [endChart_add_one]
  -- The receiving half: its input `1` is the neck, its input `0` and output are those of `u`.
  obtain ⟨hsrcn, hconvn⟩ := source_and_conv_of_eq (L := L)
    (v := plumbedReceivingMap one L u ∘ endChart one) hneck
    (fun s t hs ↦ plumbedReceivingMap_endChart_of_le hs t) (hξn.differentiable (by simp))
  have hEq₀ : EqOn (plumbedReceivingMap one L u ∘ endChart zero) (u ∘ endChart zero)
      {z | 0 < z.1} := fun z hz ↦ plumbedReceivingMap_endChart_of_ne (by decide) (by linarith)
    (by decide) (by decide) (le_of_lt hz)
  have hEq : EqOn (fun z : ℝ × ℝ ↦ plumbedReceivingMap one L u (endChart inf (-z.1, z.2)))
      (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) {z | 0 < z.1} := fun z hz ↦
    plumbedReceivingMap_endChart_inf (by decide) (by linarith) (le_of_lt hz)
  obtain ⟨hsrc₁', hconv₁'⟩ := source_and_conv_of_eqOn hEq₀ hsrc₁ hconv₁
  obtain ⟨hsrc', hconv'⟩ := source_and_conv_of_eqOn hEq hsrc hconv
  obtain ⟨hintn, hneckArea⟩ := integrableOn_and_setIntegral_comp_endChart_plumbedReceivingMap hu₁
    hσ₀ (q := one) (by decide) hL
  have hE₀ := integrableOn_iff_and_setIntegral_eq_of_eqOn (φ := σ) hEq₀
  have hE := integrableOn_iff_and_setIntegral_eq_of_eqOn (φ := σ) hEq
  obtain ⟨O, hO, hSO, hEO⟩ := eqOn_plumbedReceivingMap (u := u) (q := one) (by decide) hL
  have hA := area_pantsGlue_pairOfPantsHom
    (contMDiffOn_plumbedReceivingMap hu (by decide) (by linarith))
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_of_ne (by decide) (by linarith) (by decide)
      (by decide) (hγ₁ t))
    (tendsto_plumbedReceivingMap_endChart_self hu.continuousOn (by decide) hL0)
    (fun t ↦ tendsto_plumbedReceivingMap_endChart_inf (hγ t))
    hξ₁ hξp₁ hξΦ₁ hsrc₁' hconv₁' (hE₀.1.2 hint₁) hξn hξpn (fun t ↦ Φn.map_source (hneck t))
    hsrcn hconvn hintn hξ hξp hξΦ hsrc' hconv' (hE.1.2 hint) (hω _) (hω _) (hω _) (hω _) hc₁ hn
    hR₀₁ hR₀ hR₁ h q₁
    (pantsGlue (plumbedInsertedHom hu.continuousOn (by decide) hL hγ₂ hγ₃)
      (transport (plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂) q₂)
      (transport (plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₃) q₃))
  rw [glue₃_plumbedSphereHomRight, plumbedReceivingHomRight_def]
  refine hA.trans ?_
  rw [area_pantsGlue_plumbedInsertedHom (by decide) hL hu hγ₂ hγ₃ hξ₂ hξp₂ hξΦ₂ hsrc₂ hconv₂ hint₂
    hξ₃ hξp₃ hξΦ₃ hsrc₃ hconv₃ hint₃ hneck hω hc₂ hc₃ hn hI₀₁ hI₀ hI₁ q₂ q₃]
  have e₀ : (∫ z in Ici 0 ×ˢ Icc 0 1, σ (plumbedReceivingMap one L u (endChart zero z))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap one L u ∘ endChart zero) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (plumbedReceivingMap one L u ∘ endChart zero) z (0, 1)]) =
      ∫ z in Ici 0 ×ˢ Icc 0 1, σ (u (endChart zero z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart zero) z (0, 1)] := hE₀.2
  rw [e₀, hE.2, hneckArea,
    setIntegral_congr_of_eqOn hO hEO (measurableSet_preimage_truncation 0) hSO,
    ← rectangleIntegral_neck_add hu₁ hσ₀ (by decide) hL]
  ring

end SphericalCapClass

end TauCeti.Floer
