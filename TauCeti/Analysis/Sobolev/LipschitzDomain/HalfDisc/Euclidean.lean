/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.Complex
public import TauCeti.Analysis.Sobolev.LipschitzDomain.HalfDisc.FlatTrace
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley

/-!
# The Euclidean half-disc

The half-disc `TauCeti.halfDisc r` lives in `WithLp 2 (ℝ × ℝ)` with normal coordinate `x.fst`.
PDE on the plane is usually posed on `EuclideanSpace ℝ (Fin 2)`, where this file defines the
half-disc `TauCeti.euclideanHalfDisc r = ball 0 r ∩ {x | 0 < x 1}` with normal coordinate `x 1`.

## Main declarations

* `TauCeti.euclideanHalfDisc`: the Euclidean half-disc, with its membership, boundedness,
  monotonicity and convexity lemmas.
* `TauCeti.euclideanHalfDiscChart`: an affine isometry `WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] ℝ²` fixing the
  origin, sending the normal coordinate `x.fst` to `x 1` and the tangential coordinate `x.snd` to
  `x 0`, and pulling `euclideanHalfDisc r` back
  to `halfDisc r` (`TauCeti.halfDisc_eq_preimage_euclideanHalfDisc`).
* `TauCeti.W1p.eq_zero_on_flat_of_mem_w1p0Submodule_of_continuousOn`: a `W^{1,p}_0` function on
  `euclideanHalfDisc R` with a representative continuous on the closed half-disc of radius
  `r ≤ R` vanishes on its flat segment.
* `TauCeti.exists_contDiffOn_ball_eqOn_of_contDiffOn_closure_euclideanHalfDisc`: a function `Cⁿ`
  on the closed half-disc agrees near the origin with a function `Cⁿ` on a ball (Seeley).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace TauCeti

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### The domain -/

/-- The open half-disc of radius `R` in `ℝ²` with normal coordinate `x 1`. -/
def euclideanHalfDisc (R : ℝ) : Opens E₂ :=
  ⟨ball 0 R ∩ {x | 0 < x 1},
    isOpen_ball.inter (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)⟩

/-- The underlying set is the open ball intersected with the positive normal half-space. -/
@[simp]
theorem coe_euclideanHalfDisc (R : ℝ) :
    (euclideanHalfDisc R : Set E₂) = ball 0 R ∩ {x | 0 < x 1} := by
  rw [euclideanHalfDisc, Opens.coe_mk]

/-- Membership consists of the radius bound and positive second coordinate. -/
@[simp]
theorem mem_euclideanHalfDisc {R : ℝ} {x : E₂} :
    x ∈ euclideanHalfDisc R ↔ x ∈ ball 0 R ∧ 0 < x 1 := Iff.rfl

/-- The Euclidean half-disc is contained in the ball of the same radius. -/
theorem euclideanHalfDisc_subset_ball (R : ℝ) : (euclideanHalfDisc R : Set E₂) ⊆ ball 0 R :=
  fun _ hx ↦ (mem_euclideanHalfDisc.1 hx).1

/-- The closure of the Euclidean half-disc lies in the closed ball of the same radius. -/
theorem closure_euclideanHalfDisc_subset_closedBall (R : ℝ) :
    closure (euclideanHalfDisc R : Set E₂) ⊆ closedBall 0 R :=
  closure_minimal ((euclideanHalfDisc_subset_ball R).trans ball_subset_closedBall)
    isClosed_closedBall

/-- Every Euclidean half-disc is bounded. -/
theorem isBounded_euclideanHalfDisc (R : ℝ) :
    Bornology.IsBounded (euclideanHalfDisc R : Set E₂) :=
  isBounded_ball.subset (euclideanHalfDisc_subset_ball R)

/-- Increasing the radius enlarges the Euclidean half-disc. -/
theorem euclideanHalfDisc_mono : Monotone euclideanHalfDisc := fun _ _ h _ hx ↦
  mem_euclideanHalfDisc.2 ⟨ball_subset_ball h (mem_euclideanHalfDisc.1 hx).1,
    (mem_euclideanHalfDisc.1 hx).2⟩

/-- Intersecting a Euclidean half-disc with a smaller concentric ball restricts the radius. -/
theorem euclideanHalfDisc_inf_ball {R ρ : ℝ} (h : ρ ≤ R) :
    euclideanHalfDisc R ⊓ (⟨ball 0 ρ, isOpen_ball⟩ : Opens E₂) = euclideanHalfDisc ρ := by
  ext x
  simp only [Opens.coe_inf, Opens.coe_mk, coe_euclideanHalfDisc, mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h' ↦ ⟨h'.2, h'.1.2⟩, fun h' ↦ ⟨⟨ball_subset_ball h h'.1, h'.2⟩, h'.1⟩⟩

/-- The Euclidean half-disc is convex. -/
theorem convex_euclideanHalfDisc (R : ℝ) : Convex ℝ (euclideanHalfDisc R : Set E₂) := by
  rw [coe_euclideanHalfDisc]
  exact (convex_ball 0 R).inter
    (convex_halfSpace_gt (EuclideanSpace.proj (1 : Fin 2)).isLinear 0)

/-! ### The chart to the product half-disc -/

/-- The affine isometry from `WithLp 2 (ℝ × ℝ)` to `ℝ²` through the complex plane: the inverse of
`TauCeti.halfDiscChart 0` followed by the coordinates `z ↦ (re z, im z)`. -/
def euclideanHalfDiscChart : WithLp 2 (ℝ × ℝ) ≃ᵃⁱ[ℝ] E₂ :=
  (halfDiscChart (0 : ℂ)).symm.trans Complex.orthonormalBasisOneI.repr.toAffineIsometryEquiv

/-- The chart sends the normal coordinate `x.fst` of `halfDisc` to the coordinate `x 1`. -/
@[simp]
theorem euclideanHalfDiscChart_apply_one (x : WithLp 2 (ℝ × ℝ)) :
    euclideanHalfDiscChart x 1 = x.fst := by
  rw [euclideanHalfDiscChart, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  simp [Complex.orthonormalBasisOneI_repr_apply]

/-- The chart sends the tangential coordinate `x.snd` of `halfDisc` to the coordinate `x 0`. -/
@[simp]
theorem euclideanHalfDiscChart_apply_zero (x : WithLp 2 (ℝ × ℝ)) :
    euclideanHalfDiscChart x 0 = x.snd := by
  rw [euclideanHalfDiscChart, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  simp [Complex.orthonormalBasisOneI_repr_apply]

/-- The chart preserves the norm. -/
@[simp]
theorem norm_euclideanHalfDiscChart (x : WithLp 2 (ℝ × ℝ)) :
    ‖euclideanHalfDiscChart x‖ = ‖x‖ := by
  rw [euclideanHalfDiscChart, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    LinearIsometryEquiv.coe_toAffineIsometryEquiv, LinearIsometryEquiv.norm_map]
  simpa using norm_halfDiscChart_symm_sub 0 x

/-- The chart fixes the origin. -/
@[simp]
theorem euclideanHalfDiscChart_zero : euclideanHalfDiscChart 0 = 0 :=
  norm_eq_zero.1 (by rw [norm_euclideanHalfDiscChart, norm_zero])

/-- The chart pulls the Euclidean half-disc back to the product half-disc. -/
theorem halfDisc_eq_preimage_euclideanHalfDisc (r : ℝ) :
    (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) =
      euclideanHalfDiscChart ⁻¹' (euclideanHalfDisc r : Set E₂) := by
  ext x
  simp only [SetLike.mem_coe, mem_preimage, mem_halfDisc, mem_euclideanHalfDisc,
    mem_ball_zero_iff, euclideanHalfDiscChart_apply_one, norm_euclideanHalfDiscChart]

/-! ### Vanishing on the flat segment -/

/-- **A `W^{1,p}_0` function vanishes on the flat segment.** For `p < ∞`, if `w ∈ W^{1,p}_0` of
the Euclidean
half-disc of radius `R` agrees almost everywhere on the smaller half-disc of radius `r ≤ R` with a
function `f` continuous on its closure, then `f` vanishes on the flat segment of radius `r`. -/
theorem W1p.eq_zero_on_flat_of_mem_w1p0Submodule_of_continuousOn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {R r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) {w : W1p volume (euclideanHalfDisc R) p}
    (hw : w ∈ w1p0Submodule volume (euclideanHalfDisc R) p) {f : E₂ → ℝ}
    (hf : ContinuousOn f (closure (euclideanHalfDisc r : Set E₂)))
    (hwf : W1p.value w =ᵐ[volume.restrict (euclideanHalfDisc r)] f)
    {x : E₂} (hx : x ∈ closedBall 0 r) (hx0 : x 1 = 0) : f x = 0 := by
  let e := euclideanHalfDiscChart
  let w' := W1p.compAffineIsometryEquivL e (halfDisc_eq_preimage_euclideanHalfDisc R) w
  have hw' : w' ∈ w1p0Submodule volume (halfDisc R) p :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule e (halfDisc_eq_preimage_euclideanHalfDisc R) hw
  let u := W1p.restrictL (halfDisc_mono hrR) w'
  have hu : u ∈ W1p.halfDiscFlatTraceZeroSubmodule hp r :=
    W1p.restrictL_mem_halfDiscFlatTraceZeroSubmodule hp hrR
      (W1p.w1p0Submodule_le_halfDiscFlatTraceZeroSubmodule hp R hw')
  have hmp : MeasurePreserving e (volume.restrict (halfDisc r))
      (volume.restrict (euclideanHalfDisc r)) := by
    rw [halfDisc_eq_preimage_euclideanHalfDisc r]
    exact e.measurePreserving.restrict_preimage (euclideanHalfDisc r).isOpen.measurableSet
  have hue : W1p.value u =ᵐ[volume.restrict (halfDisc r)] f ∘ e := by
    refine (W1p.value_restrictL_ae (halfDisc_mono hrR) w').trans ?_
    have hval := W1p.value_compAffineIsometryEquivL_ae e
      (halfDisc_eq_preimage_euclideanHalfDisc R) w
    have hrest : (W1p.value w' : _ → ℝ) =ᵐ[volume.restrict (halfDisc r)]
        (W1p.value w : _ → ℝ) ∘ e :=
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (halfDisc_mono hrR)) hval
    exact hrest.trans (hmp.quasiMeasurePreserving.ae_eq_comp hwf)
  have he : MapsTo e (halfDisc r : Set (WithLp 2 (ℝ × ℝ))) (euclideanHalfDisc r) :=
    fun _ h ↦ by rwa [halfDisc_eq_preimage_euclideanHalfDisc r] at h
  have hfe : ContinuousOn (f ∘ e) (closure (halfDisc r : Set (WithLp 2 (ℝ × ℝ)))) :=
    hf.comp e.continuous.continuousOn (he.closure e.continuous)
  have hflat := (W1p.mem_halfDiscFlatTraceZeroSubmodule_iff_of_continuousOn hp hr hfe hue).1 hu
  have hy : e.symm x ∈ halfDiscFlatSegment r := by
    have hn := norm_euclideanHalfDiscChart (e.symm x)
    have hi := euclideanHalfDiscChart_apply_one (e.symm x)
    simp only [e, AffineIsometryEquiv.apply_symm_apply] at hn hi
    exact mem_halfDiscFlatSegment.2 ⟨hn ▸ mem_closedBall_zero_iff.1 hx, hi ▸ hx0⟩
  simpa only [Function.comp_apply, e.apply_symm_apply] using hflat (e.symm x) hy

/-! ### Extension across the flat side -/

/-- **Seeley extension across the flat side.** A function `Cⁿ` on the closed Euclidean half-disc
of radius `r > 0` agrees, on the closed upper half of some smaller ball, with a function `Cⁿ` on
that ball. -/
theorem exists_contDiffOn_ball_eqOn_of_contDiffOn_closure_euclideanHalfDisc {n : ℕ∞} {r : ℝ}
    (hr : 0 < r) {f : E₂ → ℝ} (hf : ContDiffOn ℝ n f (closure (euclideanHalfDisc r : Set E₂))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < r ∧ ∃ F : E₂ → ℝ, ContDiffOn ℝ n F (ball 0 ρ) ∧
      EqOn F f (ball 0 ρ ∩ {x : E₂ | 0 ≤ x 1}) := by
  let e := Complex.orthonormalBasisOneI.repr
  let U := ball (0 : ℂ) r
  have him (z : ℂ) : e z 1 = z.im := by simp [e, Complex.orthonormalBasisOneI_repr_apply]
  have hpre : e ⁻¹' (euclideanHalfDisc r : Set E₂) = interior (U ∩ {z : ℂ | 0 ≤ z.im}) := by
    ext z
    rw [interior_inter_setOf_im_nonneg isOpen_ball]
    simp [him, e]
  have hm : MapsTo e (interior (U ∩ {z : ℂ | 0 ≤ z.im})) (euclideanHalfDisc r) :=
    fun _ h ↦ by rwa [← hpre] at h
  have hmaps : MapsTo e (U ∩ {z : ℂ | 0 ≤ z.im}) (closure (euclideanHalfDisc r : Set E₂)) :=
    (hm.closure e.continuous).mono_left (subset_closure_interior_inter_setOf_im_nonneg isOpen_ball)
  let c : ℂ ≃L[ℝ] ℝ × ℝ :=
    Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  let d : (ℝ × ℝ) ≃L[ℝ] E₂ := c.symm.trans e.toContinuousLinearEquiv
  have hnormal (q : ℝ × ℝ) : d q 1 = q.1 := by
    simp only [d, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, him]
    obtain ⟨z, rfl⟩ := c.surjective q
    simp [c]
  let S : Set (ℝ × ℝ) := d ⁻¹' ball 0 r
  have hS : S ∈ 𝓝 (0 : ℝ × ℝ) := (isOpen_ball.preimage d.continuous).mem_nhds (by simp [hr])
  have hfS : ContDiffOn ℝ n (f ∘ d) (S ∩ HalfSpaceExtension.upperHalfSpace ℝ) := by
    apply hf.comp d.contDiff.contDiffOn
    intro q hq
    have hqBall : c.symm q ∈ U := by
      simpa only [U, S, mem_preimage, mem_ball_zero_iff, d, ContinuousLinearEquiv.trans_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map] using hq.1
    have hqNormal : 0 ≤ (c.symm q).im := by
      have h := HalfSpaceExtension.mem_upperHalfSpace.1 hq.2
      rw [← hnormal q] at h
      simpa only [d, ContinuousLinearEquiv.trans_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, him] using h
    simpa only [d, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hmaps ⟨hqBall, hqNormal⟩
  obtain ⟨g, δ, hδ, _, hg, hgf⟩ := HalfSpaceExtension.exists_contDiff_eqOn_upperHalfSpace hfS hS
  have hd : d.symm ⁻¹' ball 0 δ ∈ 𝓝 (0 : E₂) :=
    (isOpen_ball.preimage d.symm.continuous).mem_nhds (by simp [hδ])
  obtain ⟨η, hη, hηδ⟩ := nhds_basis_ball.mem_iff.1 hd
  let ρ := min η (r / 2)
  have hρ : 0 < ρ := lt_min hη (by positivity)
  have hρr : ρ < r := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨ρ, hρ, hρr, g ∘ d.symm, (hg.comp d.symm.contDiff).contDiffOn, fun y hy ↦ ?_⟩
  have hn : (d.symm y).1 = y 1 := (hnormal (d.symm y)).symm.trans (by simp)
  simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using
    hgf ⟨hηδ (ball_subset_ball (min_le_left _ _) hy.1),
      HalfSpaceExtension.mem_upperHalfSpace.2 (hn.symm ▸ hy.2)⟩

end TauCeti
