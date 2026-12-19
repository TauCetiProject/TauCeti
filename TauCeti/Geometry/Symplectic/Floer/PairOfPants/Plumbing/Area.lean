/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Area
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.GluedDisc
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Reparametrization
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Clamp
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Truncation

/-!
# The area of a plumbed four-punctured sphere through the cap classes of its ends

Plumb the output end of a pair of pants `S'` into the input end `q ≠ ∞` of a pair of pants `S`
along a neck of length `L > 4`, through the plumbing map
`ψ = TauCeti.ThricePuncturedSphere.Puncture.plumbingMap q L`. The result is the four-punctured
sphere `Σ_L = ℂ ∖ {0, 1, ψ(1)}`, the domain of the broken compositions `(x₁ x₂) x₃` (for `q = 0`)
and `x₁ (x₂ x₃)` (for `q = 1`) of the pair-of-pants product, and of the members `τ ≤ 0` and `τ ≥ 1`
of the associativity family between them. The counts of these compositions are indexed by cap
classes of the four asymptotic orbits, through the class of a solution `u` relative to cap classes
`κ₁`, `κ₂`, `κ₃` of the inputs and `κ` of the output: the difference between `κ` and the cap class
`(κ₁, κ₂, κ₃)_u` glued from the inputs along the seamed four-holed sphere of `u`
(`TauCeti.Floer.SphericalCapClass.glue₃`, along `TauCeti.Floer.plumbedSphereHomLeft` or
`TauCeti.Floer.plumbedSphereHomRight`). This file computes the area of `(κ₁, κ₂, κ₃)_u` through the
symplectic area of `u`, the area term of the energy identity of `Σ_L` at these cap classes
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.CapClass`), as
`TauCeti.Floer.SphericalCapClass.area_pantsGlue_pairOfPantsHom_eq_add_setIntegral` does for one
pair of pants.

* **The area of the plumbed sphere through its pieces.** `Σ_L` is the part of `S` inside the middle
  circle of the neck together with the image under `ψ` of the part of `S'` outside it
  (`TauCeti.ThricePuncturedSphere.Puncture.plumbedSphere_eq_union`). Each part is a core, an
  annulus of the neck and two ends, and the two annuli together are the neck. So the integral of
  `u^* ω` over `Σ_L` is the sum of its integrals over the four ends, read in their end charts, the
  two cores and the neck, which are the pieces in which
  `TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomLeft` and
  `TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomRight` compute the area of the
  glued cap class. The end and annulus computations for one pair of pants apply to `u` composed
  with the clamps of `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Clamp`, which agree
  with `u` and with `u ∘ ψ` near the points where they look.
* **The area of the glued cap class.** Hence the glued cap class has the areas of `κ₁`, `κ₂`, `κ₃`
  plus `∫_{Σ_L} u^* ω`, as soon as `u^* ω` is integrable over `Σ_L`
  (`TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomLeft_eq_add_setIntegral`,
  `TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomRight_eq_add_setIntegral`).

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes and energies of pairs of pants relative to caps of their asymptotic orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product and the energy estimates
  over the four-punctured spheres between its two compositions.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped Topology


namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {q : Puncture} {L : ℝ}

/-! ### The area of the plumbed sphere through its pieces -/

section Pieces

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 2}

/-- **An input end through a map agreeing with a differentiable one.** Let `v` be differentiable
on the pair of pants `S`, and let `w` agree with `v` near every point of `S` at positive height
on the input end `p`. If `w^* φ` is integrable over the part of `S` beyond the height `0` on `p`,
then the pullback of `φ` by `w` read in the end chart of `p` is integrable over `[0, ∞) × [0, 1]`,
with the same integral. -/
private theorem integrableOn_and_setIntegral_eq_comp_endChart_of_eventuallyEq {v w : ℝ × ℝ → M}
    (hv : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I v thricePuncturedSphereReal) {p : Puncture}
    (hp : p ≠ inf)
    (h : ∀ z ∈ thricePuncturedSphereReal, 0 < (positiveEndCoord p z).1 → v =ᶠ[𝓝 z] w)
    (hw : IntegrableOn (fun z ↦ φ (w z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)])
      (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord p z).1})) :
    IntegrableOn (fun z ↦ φ (w (endChart p z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ endChart p) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ endChart p) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1) ∧
      ∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord p z).1},
          φ (w z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)] =
        ∫ z in Ici 0 ×ˢ Icc 0 1, φ (w (endChart p z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ endChart p) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (w ∘ endChart p) z (0, 1)] := by
  have hm : MeasurableSet (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord p z).1}) :=
    isOpen_thricePuncturedSphereReal.measurableSet.inter
      (measurableSet_lt measurable_const (measurable_positiveEndCoord p).fst)
  have hvw (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord p z).1}) :
      φ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)] =
        φ (w z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)] :=
    apply_mfderiv_congr_of_eventuallyEq φ (h z hz.1 hz.2)
  -- Off the boundary circle the readings of `v` and `w` agree near every point.
  have hE := integrableOn_Ici_prod_Icc_iff_and_setIntegral_eq_of_eventuallyEq φ
    (v := v ∘ endChart p) (w := w ∘ endChart p) fun z hz ↦ by
      have hmem := endChart_mem_thricePuncturedSphereReal_of_nonneg hp (le_of_lt hz.1) z.2
      have hpos : 0 < (positiveEndCoord p (endChart p (z.1, z.2))).1 := by
        rw [fst_positiveEndCoord_endChart, endSign_eq_one hp, one_mul]
        exact hz.1
      exact (h _ hmem hpos).comp_tendsto ((contDiff_endChart p 0).continuous.tendsto z)
  simp only [Function.comp_apply] at hE
  refine ⟨hE.1.1 ((integrableOn_comp_endChart_iff hv hp).2 (hw.congr_fun (fun z hz ↦
    (hvw z hz).symm) hm)), ?_⟩
  rw [← hE.2, setIntegral_comp_endChart hv hp]
  exact (setIntegral_congr_fun hm hvw).symm

/-- **The output end through a map agreeing with a differentiable one.** Let `v` be differentiable
on the pair of pants `S`, and let `w` agree with `v` near every point of `S` at positive height
on the output end. If `w^* φ` is integrable over the part of `S` beyond the height `0` on the
output end, then the pullback of `φ` by `(s, t) ↦ w (φ_∞ (-s, t))` is integrable over
`[0, ∞) × [0, 1]`, and its integral is minus that of `w^* φ`. -/
private theorem integrableOn_and_setIntegral_eq_comp_endChart_inf_of_eventuallyEq
    {v w : ℝ × ℝ → M} (hv : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I v thricePuncturedSphereReal)
    (h : ∀ z ∈ thricePuncturedSphereReal, 0 < (positiveEndCoord inf z).1 → v =ᶠ[𝓝 z] w)
    (hw : IntegrableOn (fun z ↦ φ (w z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)])
      (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1})) :
    IntegrableOn (fun z ↦ φ (w (endChart inf (-z.1, z.2)))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ w (endChart inf (-z.1, z.2))) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ w (endChart inf (-z.1, z.2))) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1) ∧
      ∫ z in thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1},
          φ (w z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)] =
        -∫ z in Ici 0 ×ˢ Icc 0 1, φ (w (endChart inf (-z.1, z.2)))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ w (endChart inf (-z.1, z.2))) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ w (endChart inf (-z.1, z.2))) z (0, 1)] := by
  have hm : MeasurableSet (thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1}) :=
    isOpen_thricePuncturedSphereReal.measurableSet.inter
      (measurableSet_lt measurable_const (measurable_positiveEndCoord inf).fst)
  have hvw (z : ℝ × ℝ)
      (hz : z ∈ thricePuncturedSphereReal ∩ {z | 0 < (positiveEndCoord inf z).1}) :
      φ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)] =
        φ (w z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I w z (0, 1)] :=
    apply_mfderiv_congr_of_eventuallyEq φ (h z hz.1 hz.2)
  have hc : Continuous fun z : ℝ × ℝ ↦ endChart inf (-z.1, z.2) :=
    (contDiff_endChart inf 0).continuous.comp (by fun_prop)
  -- Off the boundary circle the readings of `v` and `w` agree near every point.
  have hE := integrableOn_Ici_prod_Icc_iff_and_setIntegral_eq_of_eventuallyEq φ
    (v := fun z : ℝ × ℝ ↦ v (endChart inf (-z.1, z.2)))
    (w := fun z : ℝ × ℝ ↦ w (endChart inf (-z.1, z.2))) fun z hz ↦ by
      have hmem : endChart inf (-z.1, z.2) ∈ thricePuncturedSphereReal :=
        endChart_mem_thricePuncturedSphereReal (by
          rw [endSign_inf, neg_one_mul, neg_neg]; exact le_of_lt hz.1)
      have hpos : 0 < (positiveEndCoord inf (endChart inf (-z.1, z.2))).1 := by
        rw [fst_positiveEndCoord_endChart, endSign_inf, neg_one_mul, neg_neg]
        exact hz.1
      exact (h _ hmem hpos).comp_tendsto (hc.tendsto z)
  refine ⟨hE.1.1 ((integrableOn_comp_endChart_inf_iff hv).2 (hw.congr_fun (fun z hz ↦
    (hvw z hz).symm) hm)), ?_⟩
  rw [← hE.2, setIntegral_comp_endChart_inf hv, neg_neg]
  exact (setIntegral_congr_fun hm hvw).symm

/-- **The annulus of the receiving end along the neck.** For a map `u` which is `C¹` on the plumbed
sphere `Σ_L`, the integral of `u^* φ` over the points of the truncation `S_{L/2}` of the receiving
pair of pants beyond the height `0` on the end `q` is the integral of `φ` over `u` read in the end
chart of `q` on the half `[0, L/2] × [0, 1]` of the neck. -/
private theorem setIntegral_annulus_eq_rectangleIntegral [IsManifold I 1 M]
    (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation (L / 2) ∩
        {z | 0 < (positiveEndCoord q z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      rectangleIntegral φ (u ∘ endChart q) (0, 0) (L / 2, 1) := by
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  have h := rectangleIntegral_comp_endChart hφ (contMDiffOn_comp_plumbedInnerClamp hq hL hu) q
    le_rfl hL2
  simp only [endSign_eq_one hq, one_mul, one_smul] at h
  -- The inner clamp does not change `u` up to the middle of the neck.
  rw [setIntegral_apply_mfderiv_congr φ ((measurableSet_preimage_truncation _).inter
      (measurableSet_lt measurable_const (measurable_positiveEndCoord q).fst)) fun z hz ↦
      (comp_plumbedInnerClamp_eventuallyEq hq hL u (mem_preimage_truncation_iff.1 hz.1).1
        ((mem_preimage_truncation_iff.1 hz.1).2 q)).symm, ← h]
  refine rectangleIntegral_congr fun z hz ↦ ?_
  rw [uIcc_of_le hL2] at hz
  have hzq : (positiveEndCoord q (endChart q (z.1, z.2))).1 ≤ L / 2 := by
    rw [fst_positiveEndCoord_endChart, endSign_eq_one hq, one_mul]
    exact hz.1.2
  exact (comp_plumbedInnerClamp_eventuallyEq hq hL u
    (endChart_mem_thricePuncturedSphereReal_of_nonneg hq hz.1.1 z.2) hzq).eq_of_nhds

/-- **The annulus of the inserted end along the neck.** For a map `u` which is `C¹` on the plumbed
sphere `Σ_L`, the integral of `(u ∘ ψ)^* φ` over the points of the truncation `S_{L/2}` of the
inserted pair of pants beyond the height `0` on its end at `∞` is the integral of `φ` over `u`
read in the end chart of `q` on the other half `[L/2, L] × [0, 1]` of the neck: the plumbing map
carries the height `s` of the end at `∞` to the height `s + L` of the end `q`. -/
private theorem setIntegral_annulus_inf_eq_rectangleIntegral [IsManifold I 1 M]
    (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation (L / 2) ∩
        {z | 0 < (positiveEndCoord inf z).1},
        φ ((u ∘ realChart (q.plumbingMap L)) z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)] =
      rectangleIntegral φ (u ∘ endChart q) (L / 2, 0) (L, 1) := by
  have hL0 : 0 < L := by linarith
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  have h := rectangleIntegral_comp_endChart hφ (contMDiffOn_comp_plumbedOuterClamp hq hL hu) inf
    le_rfl hL2
  simp only [endSign_inf, neg_one_mul, neg_zero, neg_one_smul] at h
  -- The outer clamp does not change `u ∘ ψ` up to the middle of the neck.
  rw [setIntegral_apply_mfderiv_congr φ ((measurableSet_preimage_truncation _).inter
      (measurableSet_lt measurable_const (measurable_positiveEndCoord inf).fst)) fun z hz ↦
      (comp_plumbedOuterClamp_eventuallyEq hq hL u (mem_preimage_truncation_iff.1 hz.1).1
        ((mem_preimage_truncation_iff.1 hz.1).2 inf)).symm, ← neg_neg (∫ _ in _, _), ← h]
  have hcongr : rectangleIntegral φ ((u ∘ plumbedOuterClamp q L) ∘ endChart inf) (0, 0)
      (-(L / 2), 1) = rectangleIntegral φ ((u ∘ endChart q) ∘ Prod.map (· + L) id) (0, 0)
      (-(L / 2), 1) := by
    refine rectangleIntegral_congr fun z hz ↦ ?_
    rw [uIcc_of_ge (by linarith : -(L / 2) ≤ 0)] at hz
    have hzi : (positiveEndCoord inf (endChart inf (z.1, z.2))).1 ≤ L / 2 := by
      rw [fst_positiveEndCoord_endChart, endSign_inf]
      linarith [hz.1.1]
    have hmem : endChart inf (z.1, z.2) ∈ thricePuncturedSphereReal :=
      endChart_mem_thricePuncturedSphereReal (by rw [endSign_inf]; linarith [hz.1.2])
    -- Read through `ψ`, the end at `∞` of the inserted pair of pants is the end `q` shifted by
    -- the neck length.
    have hshift : endChart q (Prod.map (· + L) id z) = realChart (q.plumbingMap L)
        (endChart inf z) := by
      rw [← endChart_add_eq_realChart_plumbingMap]
      congr 1
      ext <;> simp
    simp only [Function.comp_apply, hshift]
    exact (comp_plumbedOuterClamp_eventuallyEq hq hL u hmem hzi).eq_of_nhds
  rw [hcongr, rectangleIntegral_comp_prodMap_of_contMDiffOn hφ
    ((isOpen_plumbedSphere q L).preimage (contDiff_endChart q 0).continuous)
    (hu.comp (contDiff_endChart q 1).contMDiff.contMDiffOn fun _ hz ↦ hz) (σ := fun s ↦ s + L)
    (σ' := fun _ ↦ 1)
    (c := L / 2) (d := L) (fun s _ ↦ (hasDerivAt_id' s).add_const L) continuousOn_const
    (fun s hs ↦ by
      rw [uIcc_of_ge (by linarith : -(L / 2) ≤ 0)] at hs
      rw [uIcc_of_le (by linarith : L / 2 ≤ L)]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun z hz ↦ by
      rw [uIcc_of_le (by linarith : L / 2 ≤ L)] at hz
      exact endChart_mem_plumbedSphere hq hL0 ⟨by linarith [hz.1.1], hz.1.2⟩ z.2)]
  have : -(L / 2) + L = L / 2 := by ring
  simp only [zero_add, this]
  rw [rectangleIntegral_symm_fst, neg_neg]

/-- **The receiving part of the plumbed sphere.** For a map `u` which is `C¹` on the plumbed
sphere `Σ_L`, with `u^* φ` integrable over the part of the receiving pair of pants `S` inside the
middle circle `s_q = L/2` of the neck, the readings of `u` in the end charts of the other input `r`
and of the output have integrable pullbacks over `[0, ∞) × [0, 1]`, and the integral of `u^* φ`
over that part is the sum of the integrals over the core, over the half `[0, L/2] × [0, 1]` of the
neck read in the end chart of `q`, and over the ends `r` and, with its reading reversed, `∞`. -/
private theorem integrableOn_ends_and_setIntegral_receivingPart_eq [IsManifold I 1 M]
    (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf)
    (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ φ (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      (thricePuncturedSphereReal ∩ {z | (positiveEndCoord q z).1 ≤ L / 2})) :
    (IntegrableOn (fun z ↦ φ (u (endChart r z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart r) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart r) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1) ∧
      IntegrableOn (fun z ↦ φ (u (endChart inf (-z.1, z.2)))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1)) ∧
    ∫ z in thricePuncturedSphereReal ∩ {z | (positiveEndCoord q z).1 ≤ L / 2},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) +
        rectangleIntegral φ (u ∘ endChart q) (0, 0) (L / 2, 1) +
        (∫ z in Ici 0 ×ˢ Icc 0 1, φ (u (endChart r z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart r) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart r) z (0, 1)]) -
        ∫ z in Ici 0 ×ˢ Icc 0 1, φ (u (endChart inf (-z.1, z.2)))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (0, 1)] := by
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  -- Away from the middle of the neck, the inner clamp does not change `u`.
  have hv := (contMDiffOn_comp_plumbedInnerClamp hq hL hu).mdifferentiableOn one_ne_zero
  have hinner {p : Puncture} (hpq : p ≠ q) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hp : 0 < (positiveEndCoord p z).1) : u ∘ plumbedInnerClamp q L =ᶠ[𝓝 z] u :=
    comp_plumbedInnerClamp_eventuallyEq hq hL u hz
      ((fst_positiveEndCoord_nonpos_of_ne hpq hp).trans hL2)
  have hsub {p : Puncture} (hpq : p ≠ q) : thricePuncturedSphereReal ∩
      {z | 0 < (positiveEndCoord p z).1} ⊆
      thricePuncturedSphereReal ∩ {z | (positiveEndCoord q z).1 ≤ L / 2} :=
    fun z hz ↦ ⟨hz.1, (fst_positiveEndCoord_nonpos_of_ne hpq hz.2).trans hL2⟩
  obtain ⟨hIr, hEr⟩ := integrableOn_and_setIntegral_eq_comp_endChart_of_eventuallyEq hv hr
    (hinner hrq) (hA.mono_set (hsub hrq))
  obtain ⟨hIi, hEi⟩ := integrableOn_and_setIntegral_eq_comp_endChart_inf_of_eventuallyEq hv
    (hinner hq.symm) (hA.mono_set (hsub hq.symm))
  refine ⟨⟨hIr, hIi⟩, ?_⟩
  rw [setIntegral_inter_fst_positiveEndCoord_le hrq hq.symm hr hL2 hA, hEr, hEi,
    setIntegral_annulus_eq_rectangleIntegral hφ hq hL hu, sub_eq_add_neg]

/-- **The inserted part of the plumbed sphere.** For a map `u` which is `C¹` on the plumbed
sphere `Σ_L`, with `(u ∘ ψ)^* φ` integrable over the part of the inserted pair of pants `S'` inside
the middle circle `s_∞ = L/2` of the neck, the readings of `u ∘ ψ` in the end charts of the inputs
of `S'` have integrable pullbacks over `[0, ∞) × [0, 1]`, and the integral of `(u ∘ ψ)^* φ` over
that part is the sum of the integrals over the core, over the half `[L/2, L] × [0, 1]` of the neck
read in the end chart of `q`, and over the two inputs. -/
private theorem integrableOn_ends_and_setIntegral_insertedPart_eq [IsManifold I 1 M]
    (hφ : IsSmoothForm I 0 φ) (hq : q ≠ inf) (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ φ ((u ∘ realChart (q.plumbingMap L)) z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)])
      (thricePuncturedSphereReal ∩ {z | (positiveEndCoord inf z).1 ≤ L / 2})) :
    (IntegrableOn (fun z ↦ φ ((u ∘ realChart (q.plumbingMap L)) (endChart zero z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1) ∧
      IntegrableOn (fun z ↦ φ ((u ∘ realChart (q.plumbingMap L)) (endChart one z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1)) ∧
    ∫ z in thricePuncturedSphereReal ∩ {z | (positiveEndCoord inf z).1 ≤ L / 2},
        φ ((u ∘ realChart (q.plumbingMap L)) z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)] =
      (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
        φ ((u ∘ realChart (q.plumbingMap L)) z)
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)]) +
        rectangleIntegral φ (u ∘ endChart q) (L / 2, 0) (L, 1) +
        (∫ z in Ici 0 ×ˢ Icc 0 1, φ ((u ∘ realChart (q.plumbingMap L)) (endChart zero z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z
              (0, 1)]) +
        ∫ z in Ici 0 ×ˢ Icc 0 1, φ ((u ∘ realChart (q.plumbingMap L)) (endChart one z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z
              (0, 1)] := by
  have hL2 : (0 : ℝ) ≤ L / 2 := by linarith
  -- Away from the middle of the neck, the outer clamp does not change `u ∘ ψ`.
  have hv := (contMDiffOn_comp_plumbedOuterClamp hq hL hu).mdifferentiableOn one_ne_zero
  have houter {p : Puncture} (hp : p ≠ inf) (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal)
      (hpz : 0 < (positiveEndCoord p z).1) :
      u ∘ plumbedOuterClamp q L =ᶠ[𝓝 z] u ∘ realChart (q.plumbingMap L) :=
    comp_plumbedOuterClamp_eventuallyEq hq hL u hz
      ((fst_positiveEndCoord_nonpos_of_ne hp hpz).trans hL2)
  have hsub {p : Puncture} (hp : p ≠ inf) : thricePuncturedSphereReal ∩
      {z | 0 < (positiveEndCoord p z).1} ⊆
      thricePuncturedSphereReal ∩ {z | (positiveEndCoord inf z).1 ≤ L / 2} :=
    fun z hz ↦ ⟨hz.1, (fst_positiveEndCoord_nonpos_of_ne hp hz.2).trans hL2⟩
  obtain ⟨hI₀, hE₀⟩ := integrableOn_and_setIntegral_eq_comp_endChart_of_eventuallyEq hv
    (by decide : zero ≠ inf) (houter (by decide)) (hA.mono_set (hsub (by decide)))
  obtain ⟨hI₁, hE₁⟩ := integrableOn_and_setIntegral_eq_comp_endChart_of_eventuallyEq hv
    (by decide : one ≠ inf) (houter (by decide)) (hA.mono_set (hsub (by decide)))
  refine ⟨⟨hI₀, hI₁⟩, ?_⟩
  rw [setIntegral_inter_fst_positiveEndCoord_le (p := inf) (by decide : zero ≠ inf)
      (by decide : one ≠ inf) (by decide) hL2 hA, hE₀, hE₁,
    setIntegral_annulus_inf_eq_rectangleIntegral hφ hq hL hu]

end Pieces

/-- **The area of a plumbed sphere through its pieces.** Plumb the output end of a pair of pants
`S'` into the input end `q ≠ ∞` of a pair of pants `S` along a neck of length `L > 4`, and let `u`
be a map of the plumbed sphere `Σ_L`, `C¹` there, with `u^* ω` integrable for a smooth two-form
`ω`. Then the readings of `u ∘ ψ` in the end charts of the inputs of `S'`, and of `u` in those of
the other input `r` and of the output of `S`, have integrable pullbacks over `[0, ∞) × [0, 1]`,
and the area of `u` is the sum of the areas of these four ends, the last with its orientation
reversed, of the cores of `S'` and `S`, and of the neck, read in the end chart of `q` on
`[0, L] × [0, 1]`. -/
private theorem integrableOn_and_setIntegral_plumbedSphere_eq_add [IsManifold I (⊤ : ℕ∞) M]
    (ω : SmoothTwoForm I M) (hq : q ≠ inf) {r : Puncture} (hrq : r ≠ q) (hr : r ≠ inf)
    (hL : 4 < L) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
      Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1}) :
    (IntegrableOn (fun z ↦ ω.val ((u ∘ realChart (q.plumbingMap L)) (endChart zero z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1) ∧
      IntegrableOn (fun z ↦ ω.val ((u ∘ realChart (q.plumbingMap L)) (endChart one z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1) ∧
      IntegrableOn (fun z ↦ ω.val (u (endChart r z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart r) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart r) z (0, 1)]) (Ici 0 ×ˢ Icc 0 1) ∧
      IntegrableOn (fun z ↦ ω.val (u (endChart inf (-z.1, z.2)))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (0, 1)])
        (Ici 0 ×ˢ Icc 0 1)) ∧
    ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ q.plumbingMap L 1},
        ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      (∫ z in Ici 0 ×ˢ Icc 0 1, ω.val ((u ∘ realChart (q.plumbingMap L)) (endChart zero z))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart zero) z (0, 1)]) +
        (∫ z in Ici 0 ×ˢ Icc 0 1, ω.val ((u ∘ realChart (q.plumbingMap L)) (endChart one z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I ((u ∘ realChart (q.plumbingMap L)) ∘ endChart one) z
              (0, 1)]) +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          ω.val ((u ∘ realChart (q.plumbingMap L)) z)
            ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (1, 0),
              mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ realChart (q.plumbingMap L)) z (0, 1)]) +
        rectangleIntegral ω.val (u ∘ endChart q) (0, 0) (L, 1) +
        (∫ z in Ici 0 ×ˢ Icc 0 1, ω.val (u (endChart r z))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart r) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ endChart r) z (0, 1)]) +
        (∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation 0,
          ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) -
        ∫ z in Ici 0 ×ˢ Icc 0 1, ω.val (u (endChart inf (-z.1, z.2)))
          ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (1, 0),
            mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ u (endChart inf (-z.1, z.2))) z (0, 1)] := by
  have hL0 : 0 < L := by linarith
  have hφ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  obtain ⟨hcv, hAv, himm, hψB⟩ := setIntegral_image_plumbingMap ω hq hL0 hu hA
  -- The plumbed sphere is the part of `S` inside the middle circle of the neck and the image
  -- under `ψ` of the part of `S'` outside it, which meet in a null set.
  have hU := plumbedSphere_eq_union (L := L) hq hL0
  have hd := aedisjoint_inter_image_plumbingMap (L := L) hq
  simp only [← thricePuncturedSphereReal_def, ← fst_positiveEndCoord] at hU hd
  have hAS : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      (thricePuncturedSphereReal ∩ {z | (positiveEndCoord q z).1 ≤ L / 2}) :=
    hA.mono_set (hU ▸ subset_union_left)
  obtain ⟨⟨hIr, hIi⟩, hR⟩ := integrableOn_ends_and_setIntegral_receivingPart_eq hφ hq hrq hr hL hu
    hAS
  obtain ⟨⟨hI₀, hI₁⟩, hS⟩ := integrableOn_ends_and_setIntegral_insertedPart_eq hφ hq hL hu hAv
  refine ⟨⟨hI₀, hI₁, hIr, hIi⟩, ?_⟩
  -- The two halves of the neck add up to the neck.
  have hneck := rectangleIntegral_add_adjacent_fst_of_contMDiffOn (a := (0, 0)) (b := (L, 1))
    (c := L / 2) hφ ((isOpen_plumbedSphere q L).preimage (contDiff_endChart q 0).continuous)
    (hu.comp (contDiff_endChart q 1).contMDiff.contMDiffOn fun _ hz ↦ hz) (fun z hz ↦ by
      rw [uIcc_of_le hL0.le] at hz
      exact endChart_mem_plumbedSphere hq hL0 hz.1 z.2)
    (by rw [uIcc_of_le hL0.le]; constructor <;> linarith)
  rw [hU, setIntegral_union₀ hd himm.nullMeasurableSet hAS (hA.mono_set hψB), hcv, hR, hS,
    ← hneck]
  ring

namespace SphericalCapClass

open CategoryTheory AlgebraicTopology HomotopyGroup

-- `ω` names the two-form here, so the `ContDiff` scope, whose notation includes `ω`, is not
-- opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {hσ : IsSmoothForm I 1 ω.val} {hdσ : mextDeriv ω.val = 0}
  {a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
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

/-- **The area of the cap class glued along the seamed four-holed sphere of a map of the sphere
plumbed at the input `0`, through the area of the map.** Under the hypotheses of
`TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomLeft` for the two-form `ω`, with the
integrability of the four ends replaced by that of `u^* ω` over the plumbed sphere `Σ_L`, gluing
cap classes `κ₁`, `κ₂`, `κ₃` of `γ₁`, `γ₂`, `γ₃` along the seamed four-holed sphere of `u` gives
a cap class of `γ` of area `area κ₁ + area κ₂ + area κ₃ + ∫_{Σ_L} u^* ω`. -/
theorem area_glue₃_plumbedSphereHomLeft_eq_add_setIntegral (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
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
    {Φ₂ : PartialDiffeomorph I 𝓘(ℝ, V₂) M V₂ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₂ : ℝ → V₂}
    (hξ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₂) (hξp₂ : Periodic ξ₂ 1)
    (hξΦ₂ : ∀ t, ξ₂ t ∈ Φ₂.target)
    (hsrc₂ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (zero.plumbingMap L) (endChart one (s, t))) ∈ Φ₂.source)
    (hconv₂ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₂ (u (realChart (zero.plumbingMap L) (endChart one (s, t)))) - ξ₂ t‖ +
      ‖fderiv ℝ (Φ₂ ∘ (u ∘ realChart (zero.plumbingMap L)) ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₂ t)‖ ≤ ε)
    {Φ₃ : PartialDiffeomorph I 𝓘(ℝ, V₃) M V₃ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₃ : ℝ → V₃}
    (hξ₃ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₃) (hξp₃ : Periodic ξ₃ 1)
    (hξΦ₃ : ∀ t, ξ₃ t ∈ Φ₃.target)
    (hsrc₃ : ∀ᶠ s in atTop, ∀ t, u (endChart one (s, t)) ∈ Φ₃.source)
    (hconv₃ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ₃ (u (endChart one (s, t))) - ξ₃ t‖ +
      ‖fderiv ℝ (Φ₃ ∘ u ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₃ t)‖ ≤ ε)
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    {Φn : PartialDiffeomorph I 𝓘(ℝ, Vn) M Vn ((⊤ : ℕ∞) : WithTop ℕ∞)}
    (hneck : ∀ t, u (endChart zero (L / 2, t)) ∈ Φn.source)
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b)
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
    (κ₁ : SphericalCapClass a c γ₁) (κ₂ : SphericalCapClass a c γ₂)
    (κ₃ : SphericalCapClass a c γ₃) :
    area hσ hdσ (ha y) h (glue₃ (plumbedSphereHomLeft hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
        (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₁).trans
          (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₁)
        (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂).trans
          (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₂)
        (transport (plumbedReceivingSeam hu.continuousOn (by decide) hL (by decide) (by decide)
          hγ₃ hγ) κ₃)) =
      area hσ hdσ (ha y₁) hc₁ κ₁ + area hσ hdσ (ha y₂) hc₂ κ₂ + area hσ hdσ (ha y₃) hc₃ κ₃ +
        ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
          Complex.equivRealProdCLM.symm z ≠ 1) ∧
          Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1},
          ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  obtain ⟨⟨hJ₀, hJ₁, hJr, hJi⟩, hdec⟩ := integrableOn_and_setIntegral_plumbedSphere_eq_add ω
    (q := zero) (by decide) (r := one) (by decide) (by decide) hL (hu.of_le (by simp)) hA
  rw [area_glue₃_plumbedSphereHomLeft hL hu hγ₁ hγ₂ hγ₃ hγ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hJ₀ hξ₂ hξp₂
    hξΦ₂ hsrc₂ hconv₂ hJ₁ hξ₃ hξp₃ hξΦ₃ hsrc₃ hconv₃ hJr hξ hξp hξΦ hsrc hconv hJi hneck ha hc₁ hc₂
    hc₃ h hn hI₀₁ hI₀ hI₁ hR₀₁ hR₀ hR₁ κ₁ κ₂ κ₃, hdec]
  ring

/-- **The area of the cap class glued along the seamed four-holed sphere of a map of the sphere
plumbed at the input `1`, through the area of the map.** This is
`TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomLeft_eq_add_setIntegral` for the
composition `x₁ (x₂ x₃)`, under the hypotheses of
`TauCeti.Floer.SphericalCapClass.area_glue₃_plumbedSphereHomRight` with the integrability of the
four ends replaced by that of `u^* ω` over the plumbed sphere `Σ_L`. -/
theorem area_glue₃_plumbedSphereHomRight_eq_add_setIntegral (hL : 4 < L)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) u
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧ Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hA : IntegrableOn (fun z ↦ ω.val (u z)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)])
      {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
        Complex.equivRealProdCLM.symm z ≠ 1) ∧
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
    {Φ₂ : PartialDiffeomorph I 𝓘(ℝ, V₂) M V₂ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₂ : ℝ → V₂}
    (hξ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₂) (hξp₂ : Periodic ξ₂ 1)
    (hξΦ₂ : ∀ t, ξ₂ t ∈ Φ₂.target)
    (hsrc₂ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (one.plumbingMap L) (endChart zero (s, t))) ∈ Φ₂.source)
    (hconv₂ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₂ (u (realChart (one.plumbingMap L) (endChart zero (s, t)))) - ξ₂ t‖ +
      ‖fderiv ℝ (Φ₂ ∘ (u ∘ realChart (one.plumbingMap L)) ∘ endChart zero) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₂ t)‖ ≤ ε)
    {Φ₃ : PartialDiffeomorph I 𝓘(ℝ, V₃) M V₃ ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ₃ : ℝ → V₃}
    (hξ₃ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ₃) (hξp₃ : Periodic ξ₃ 1)
    (hξΦ₃ : ∀ t, ξ₃ t ∈ Φ₃.target)
    (hsrc₃ : ∀ᶠ s in atTop, ∀ t,
      u (realChart (one.plumbingMap L) (endChart one (s, t))) ∈ Φ₃.source)
    (hconv₃ : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t,
      ‖Φ₃ (u (realChart (one.plumbingMap L) (endChart one (s, t)))) - ξ₃ t‖ +
      ‖fderiv ℝ (Φ₃ ∘ (u ∘ realChart (one.plumbingMap L)) ∘ endChart one) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ₃ t)‖ ≤ ε)
    {Φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ((⊤ : ℕ∞) : WithTop ℕ∞)} {ξ : ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (hξp : Periodic ξ 1) (hξΦ : ∀ t, ξ t ∈ Φ.target)
    (hsrc : ∀ᶠ s in atTop, ∀ t, u (endChart inf (-s, t)) ∈ Φ.source)
    (hconv : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t, ‖Φ (u (endChart inf (-s, t))) - ξ t‖ +
      ‖fderiv ℝ (fun z : ℝ × ℝ ↦ Φ (u (endChart inf (-z.1, z.2)))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv ξ t)‖ ≤ ε)
    {Φn : PartialDiffeomorph I 𝓘(ℝ, Vn) M Vn ((⊤ : ℕ∞) : WithTop ℕ∞)}
    (hneck : ∀ t, u (endChart one (L / 2, t)) ∈ Φn.source)
    (ha : ∀ x b, a (hurewiczIntHom M x 1 b) = sphereIntegralHom x hσ hdσ b)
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
    (κ₁ : SphericalCapClass a c γ₁) (κ₂ : SphericalCapClass a c γ₂)
    (κ₃ : SphericalCapClass a c γ₃) :
    area hσ hdσ (ha y) h (glue₃ (plumbedSphereHomRight hL hu.continuousOn hγ₁ hγ₂ hγ₃ hγ)
        (transport (plumbedReceivingSeam hu.continuousOn (by decide) hL (by decide) (by decide)
          hγ₁ hγ) κ₁)
        (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₂).trans
          (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₂)
        (transport ((plumbedInsertedSeam hu.continuousOn (by decide) hL (by decide) hγ₃).trans
          (plumbedNeckSeam hu.continuousOn (by decide) hL hγ)) κ₃)) =
      area hσ hdσ (ha y₁) hc₁ κ₁ + area hσ hdσ (ha y₂) hc₂ κ₂ + area hσ hdσ (ha y₃) hc₃ κ₃ +
        ∫ z in {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
          Complex.equivRealProdCLM.symm z ≠ 1) ∧
          Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1},
          ω.val (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] := by
  obtain ⟨⟨hJ₀, hJ₁, hJr, hJi⟩, hdec⟩ := integrableOn_and_setIntegral_plumbedSphere_eq_add ω
    (q := one) (by decide) (r := zero) (by decide) (by decide) hL (hu.of_le (by simp)) hA
  rw [area_glue₃_plumbedSphereHomRight hL hu hγ₁ hγ₂ hγ₃ hγ hξ₁ hξp₁ hξΦ₁ hsrc₁ hconv₁ hJr hξ₂
    hξp₂ hξΦ₂ hsrc₂ hconv₂ hJ₀ hξ₃ hξp₃ hξΦ₃ hsrc₃ hconv₃ hJ₁ hξ hξp hξΦ hsrc hconv hJi hneck ha hc₁
    hc₂ hc₃ h hn hI₀₁ hI₀ hI₁ hR₀₁ hR₀ hR₁ κ₁ κ₂ κ₃, hdec]
  ring

end SphericalCapClass

end TauCeti.Floer
