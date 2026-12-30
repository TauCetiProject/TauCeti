/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.TotallyReal.FlatChart
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Hofer
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Boundary.MeanValue
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue

/-!
# ε-regularity up to a curved totally real boundary

Let `J` be a `C²` field of endomorphisms with `J² = -1` on an open subset `Ω` of a
finite-dimensional real normed space, let `L` be a closed subset which is a maximal totally real
submanifold near each of its points in a compact set `K ⊆ Ω`, in the sense that it has a flat chart
there (`TauCeti.IsTotallyRealFlatChart`), and let `u` be a solution of `∂ₜu = J(u) ∂ₛu` on the part
of a disc `B_r(z)` in the closed upper half-plane, with values in `K` and with the real axis mapped
into `L`. There are `δ, C > 0`, depending only on `J`, `L` and `K`, such that energy
`E = ∫ ‖∂ₛu‖² < δ` implies

`r² ‖∂ₛu(z)‖² ≤ C E`

(`TauCeti.exists_pos_exists_pos_forall_sq_mul_norm_fderivWithin_one_sq_le_mul_setIntegral`). The
centre `z` is any point of the closed upper half-plane, so the estimate holds uniformly up to the
real axis. When `L` is a linear subspace this is the flat mean-value inequality
`exists_pos_forall_pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball`.

**Proof.** If `u` maps the half-disc into a small neighbourhood of a point of `L ∩ K`, the flat
inequality applies in a flat chart. If it maps the half-disc into a small neighbourhood of a point
of `K \ L`, the disc does not meet the real axis, and the interior inequality applies. By
compactness of `K` this proves the estimate, with uniform constants, for all `u` of oscillation less
than some `η` on the half-disc. In general the half-disc need not have small image. Hofer's lemma
gives a point `x` near `z` and a radius `ε` with `r ‖∂ₛu(z)‖ ≤ 4 ε ‖∂ₛu(x)‖` such that
`‖∂ₛu‖ ≤ 2 ‖∂ₛu(x)‖` within distance `ε` of `x`. On the disc about `x` of radius
`min(ε, κ / ‖∂ₛu(x)‖)`, with `κ` a small multiple of `η`, the oscillation is less than `η`. The
estimate there gives the claim if the minimum is `ε`, and `κ² ≤ C E` otherwise, which small energy
excludes.

## Main results

* `TauCeti.exists_pos_exists_pos_forall_sq_mul_norm_fderivWithin_one_sq_le_mul_setIntegral`: the
  estimate.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.3 (the mean-value inequality at a totally real
  boundary) and Section 4.6 (Hofer's lemma).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {J : W → W →L[ℝ] W} {L S S' K Ω : Set W}

/-- The solutions covered by the estimate: `u` is a `C³` solution of the Cauchy–Riemann equation of
finite energy on the part of `B_r(z)` in the closed upper half-plane, with values in `S` and with
the points of the real axis sent into `L`. -/
private structure HalfDiscCurve (J : W → W →L[ℝ] W) (L S : Set W) (u : ℂ → W) (z : ℂ) (r : ℝ) :
    Prop where
  im_nonneg : 0 ≤ z.im
  contDiffOn : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ ball z r)
  apply_I : ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ ball z r,
    fderivWithin ℝ u {z | 0 ≤ z.im} y I = J (u y) (fderivWithin ℝ u {z | 0 ≤ z.im} y 1)
  mem_of_im_eq_zero : ∀ y ∈ ball z r, y.im = 0 → u y ∈ L
  mapsTo : MapsTo u ({z | 0 ≤ z.im} ∩ ball z r) S
  integrableOn : IntegrableOn (fun y ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2)
    ({z | 0 ≤ z.im} ∩ ball z r)

/-- The energy of `u` on the part of `B_r(z)` in the closed upper half-plane. -/
private noncomputable def halfDiscEnergy (u : ℂ → W) (z : ℂ) (r : ℝ) : ℝ :=
  ∫ y in {z : ℂ | 0 ≤ z.im} ∩ ball z r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2

/-- The estimate, for curves with values in `S`: small energy on `B_r(z)` bounds `r² ‖∂ₛu(z)‖²` by a
multiple of the energy. -/
private def HasSmallEnergyBound (J : W → W →L[ℝ] W) (L S : Set W) : Prop :=
  ∃ δ > 0, ∃ C > 0, ∀ ⦃u : ℂ → W⦄ ⦃z : ℂ⦄ ⦃r : ℝ⦄, 0 ≤ r → HalfDiscCurve J L S u z r →
    halfDiscEnergy u z r < δ →
    r ^ 2 * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 ≤ C * halfDiscEnergy u z r

/-- The energy is nonnegative. -/
private theorem halfDiscEnergy_nonneg (u : ℂ → W) (z : ℂ) (r : ℝ) : 0 ≤ halfDiscEnergy u z r :=
  integral_nonneg fun _ ↦ sq_nonneg _

namespace HalfDiscCurve

variable {u : ℂ → W} {z z' : ℂ} {r r' : ℝ}

/-- Restriction to a smaller disc. -/
private theorem mono (h : HalfDiscCurve J L S u z r) (hz' : 0 ≤ z'.im)
    (hsub : ball z' r' ⊆ ball z r) (hS' : MapsTo u ({z | 0 ≤ z.im} ∩ ball z' r') S') :
    HalfDiscCurve J L S' u z' r' where
  im_nonneg := hz'
  contDiffOn := h.contDiffOn.mono (inter_subset_inter_right _ hsub)
  apply_I y hy := h.apply_I y ⟨hy.1, hsub hy.2⟩
  mem_of_im_eq_zero y hy := h.mem_of_im_eq_zero y (hsub hy)
  mapsTo := hS'
  integrableOn := h.integrableOn.mono_set (inter_subset_inter_right _ hsub)

/-- The energy on a smaller disc is smaller. -/
private theorem energy_mono (h : HalfDiscCurve J L S u z r) (hsub : ball z' r' ⊆ ball z r) :
    halfDiscEnergy u z' r' ≤ halfDiscEnergy u z r :=
  setIntegral_mono_set h.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ hy ↦ ⟨hy.1, hsub hy.2⟩)

/-- The derivative `∂ₛu` is continuous up to the real axis. -/
private theorem continuousOn_fderivWithin_one (h : HalfDiscCurve J L S u z r) :
    ContinuousOn (fun y ↦ fderivWithin ℝ u {z | 0 ≤ z.im} y 1) ({z | 0 ≤ z.im} ∩ ball z r) :=
  (h.contDiffOn.continuousOn_fderivWithin_of_inter (uniqueDiffOn_setOfPred_le_im _) isOpen_ball
    (by norm_num)).clm_apply continuousOn_const

/-- The curve is differentiable up to the real axis. -/
private theorem differentiableWithinAt (h : HalfDiscCurve J L S u z r) {y : ℂ}
    (hy : y ∈ {z : ℂ | 0 ≤ z.im} ∩ ball z r) :
    DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} y :=
  ((h.contDiffOn.differentiableOn (by norm_num)) y hy).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hy.2))

end HalfDiscCurve

/-- It suffices to prove the estimate on every smaller concentric disc, up to whose boundary the
curve is regular. -/
private theorem hasSmallEnergyBound_of_forall_lt {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (h : ∀ ⦃u : ℂ → W⦄ ⦃z : ℂ⦄ ⦃r r' : ℝ⦄, 0 ≤ r' → r' < r → HalfDiscCurve J L S u z r →
      halfDiscEnergy u z r' < δ →
      r' ^ 2 * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 ≤ C * halfDiscEnergy u z r') :
    HasSmallEnergyBound J L S := by
  refine ⟨δ, hδ, C, hC, fun u z r hr hu hE ↦ ?_⟩
  rcases hr.eq_or_lt with rfl | hr
  · simpa using mul_nonneg hC.le (halfDiscEnergy_nonneg u z 0)
  refine le_of_tendsto (f := fun t : ℝ ↦ t ^ 2 * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
    (x := 𝓝[<] r) (((continuous_pow 2).mul continuous_const).tendsto r |>.mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  have hle := hu.energy_mono (ball_subset_ball ht.2.le)
  exact (h ht.1.le ht.2 hu (hle.trans_lt hE)).trans (mul_le_mul_of_nonneg_left hle hC.le)

/-- The estimate passes to smaller sets of values. -/
private theorem HasSmallEnergyBound.mono (h : HasSmallEnergyBound J L S) (hS : S' ⊆ S) :
    HasSmallEnergyBound J L S' := by
  obtain ⟨δ, hδ, C, hC, h⟩ := h
  exact ⟨δ, hδ, C, hC, fun u z r hr hu ↦ h hr (hu.mono hu.im_nonneg subset_rfl
    (hu.mapsTo.mono_right hS))⟩

/-- **A curve read in a flat chart.** Let `u` have values in the part of the target of a flat chart
`e` which `e⁻¹` maps into `Q`, and let `a` and `b` bound the derivatives of `e⁻¹` and of `e` there.
Then `v = e⁻¹ ∘ u` solves the Cauchy–Riemann equation for the pulled-back structure, and `∂ₛu` and
`∂ₛv` bound each other. -/
private theorem IsTotallyRealFlatChart.symm_comp_halfDiscCurve
    {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W} (he : IsTotallyRealFlatChart 2 J L e)
    {Q : Set (WithLp 2 (V × V))} (hQs : Q ⊆ e.source) {a b : ℝ}
    (ha : ∀ y ∈ e '' Q, ‖fderiv ℝ e.symm y‖ ≤ a) (hb : ∀ q ∈ Q, ‖fderiv ℝ e q‖ ≤ b)
    {u : ℂ → W} {z : ℂ} {r : ℝ} (hu : HalfDiscCurve J L (e.target ∩ e.symm ⁻¹' Q) u z r) :
    ContDiffOn ℝ 3 (fun y ↦ e.symm (u y)) ({z | 0 ≤ z.im} ∩ ball z r) ∧
      ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ ball z r,
        fderivWithin ℝ (fun y ↦ e.symm (u y)) {z | 0 ≤ z.im} y I =
          e.pullbackEnd J (e.symm (u y))
            (fderivWithin ℝ (fun y ↦ e.symm (u y)) {z | 0 ≤ z.im} y 1) ∧
        ‖fderivWithin ℝ (fun y ↦ e.symm (u y)) {z | 0 ≤ z.im} y 1‖ ^ 2 ≤
          a ^ 2 * ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 ∧
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 ≤
          b ^ 2 * ‖fderivWithin ℝ (fun y ↦ e.symm (u y)) {z | 0 ≤ z.im} y 1‖ ^ 2 := by
  refine ⟨(he.contDiffOn_symm.of_le (by norm_num)).comp hu.contDiffOn
    fun y hy ↦ (hu.mapsTo hy).1, fun y hy ↦ ?_⟩
  obtain ⟨hut, huQ⟩ := hu.mapsTo hy
  have hus := uniqueDiffOn_setOfPred_le_im 0 y hy.1
  have hDe := he.differentiableAt (hQs huQ)
  have hDs := he.differentiableAt_symm hut
  have hDv : fderivWithin ℝ (fun y ↦ e.symm (u y)) {z | 0 ≤ z.im} y =
      (fderiv ℝ e.symm (u y)).comp (fderivWithin ℝ u {z | 0 ≤ z.im} y) :=
    fderiv_comp_fderivWithin y hDs (hu.differentiableWithinAt hy) hus
  refine ⟨e.fderivWithin_symm_comp_apply_eq_pullbackEnd hut (hu.differentiableWithinAt hy) hus hDe
    hDs (hu.apply_I y hy), ?_, ?_⟩
  · rw [hDv, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ e.symm (u y)).le_of_opNorm_le
      (ha _ ⟨_, huQ, e.right_inv hut⟩) _) 2
  · rw [hDv, ContinuousLinearMap.comp_apply, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa only [e.fderiv_apply_fderiv_symm_apply hut hDe hDs] using
      (fderiv ℝ e (e.symm (u y))).le_of_opNorm_le (hb _ huQ)
        (fderiv ℝ e.symm (u y) (fderivWithin ℝ u {z | 0 ≤ z.im} y 1))

/-- A flat chart and its inverse have bounded derivatives on a compact neighbourhood. -/
private theorem IsTotallyRealFlatChart.exists_compact_mem_nhds_bounds [FiniteDimensional ℝ V]
    {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W} (he : IsTotallyRealFlatChart 2 J L e) {p : W}
    (hp : p ∈ e.target) :
    ∃ Q ∈ 𝓝 (e.symm p), Q ⊆ e.source ∧ IsCompact Q ∧ ∃ a,
      (∀ y ∈ e '' Q, ‖fderiv ℝ e.symm y‖ ≤ a) ∧ ∃ b, ∀ q ∈ Q, ‖fderiv ℝ e q‖ ≤ b := by
  obtain ⟨Q, hQp, hQs, hQ⟩ := local_compact_nhds (e.open_source.mem_nhds (e.map_target hp))
  obtain ⟨b, hb⟩ := hQ.exists_bound_of_continuousOn
    ((he.contDiffOn.continuousOn_fderiv_of_isOpen e.open_source (by norm_num)).mono hQs)
  have hQ' := hQ.image_of_continuousOn (e.continuousOn.mono hQs)
  obtain ⟨a, ha⟩ := hQ'.exists_bound_of_continuousOn
    ((he.contDiffOn_symm.continuousOn_fderiv_of_isOpen e.open_target (by norm_num)).mono
      (image_subset_iff.2 fun q hq ↦ e.map_source (hQs hq)))
  exact ⟨Q, hQp, hQs, hQ, a, ha, b, hb⟩

/-- Near a point of `L` the estimate follows from the flat mean-value inequality, applied in a flat
chart. -/
private theorem IsTotallyRealFlatChart.exists_mem_nhds_hasSmallEnergyBound
    [FiniteDimensional ℝ V] {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W}
    (he : IsTotallyRealFlatChart 2 J L e) (hJ : ContDiffOn ℝ 2 J e.target)
    (hsq : ∀ y ∈ e.target, ∀ w, J y (J y w) = -w) {p : W} (hp : p ∈ e.target) :
    ∃ N ∈ 𝓝 p, HasSmallEnergyBound J L N := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  obtain ⟨Q, hQp, hQs, hQ, a, ha, b, hb⟩ := he.exists_compact_mem_nhds_bounds hp
  obtain ⟨δ, hδ, hflat⟩ :=
    exists_pos_forall_pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball
      (L := zeroSectionL2 V) e.open_source
      (e.contDiffOn_pullbackEnd he.contDiffOn he.contDiffOn_symm hJ (by norm_num)) hQ hQs
      (fun q hq ↦ e.pullbackEnd_apply_pullbackEnd_apply (hQs hq) (he.differentiableAt (hQs hq))
        (he.differentiableAt_symm (e.map_source (hQs hq))) (hsq _ (e.map_source (hQs hq))))
      (zeroSectionL2 V).isClosed_of_finiteDimensional
      (fun q ⟨hq0, hq⟩ v hv w hw ↦
        he.pullbackEnd_apply_of_snd_eq_zero q hq (mem_zeroSectionL2.1 hq0) w ▸
          Submodule.inner_right_of_mem_orthogonal hv
            (AlmostComplexStructure.productL2_mem_orthogonal_zeroSectionL2 hw))
  refine ⟨e.target ∩ e.symm ⁻¹' Q, inter_mem (e.open_target.mem_nhds hp)
    ((e.continuousAt_symm hp).preimage_mem_nhds hQp),
    hasSmallEnergyBound_of_forall_lt (δ := δ / (a ^ 2 + 1)) (C := 16 * a ^ 2 * b ^ 2 + 1)
      (by positivity) (by positivity) fun u z r r' hr' hrr' hu hE ↦ ?_⟩
  have hsub : ball z r' ⊆ ball z r := ball_subset_ball hrr'.le
  obtain ⟨hv, hvD⟩ := he.symm_comp_halfDiscCurve hQs ha hb hu
  set v : ℂ → WithLp 2 (V × V) := fun y ↦ e.symm (u y)
  have hvu : ∫ y in H ∩ ball z r', ‖fderivWithin ℝ v H y 1‖ ^ 2 ≤
      a ^ 2 * halfDiscEnergy u z r' := by
    rw [halfDiscEnergy, ← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hu.integrableOn.mono_set (inter_subset_inter_right _ hsub)).const_mul _)
      ((ae_restrict_iff' ((measurableSet_le measurable_const continuous_im.measurable).inter
        measurableSet_ball)).2 (Eventually.of_forall fun y hy ↦ (hvD y ⟨hy.1, hsub hy.2⟩).2.1))
  have hzr : z ∈ H ∩ ball z r := ⟨hu.im_nonneg, mem_ball_self (hr'.trans_lt hrr')⟩
  have hflat' := hflat (u := v) (x₀ := z) (z := z) (r := r') (ρ := r') hu.im_nonneg hu.im_nonneg hr'
    subset_rfl (hv.mono (inter_subset_inter_right _ hsub))
    (((hv.continuousOn_fderivWithin_of_inter (uniqueDiffOn_setOfPred_le_im _) isOpen_ball
      (by norm_num)).clm_apply continuousOn_const).mono
        (inter_subset_inter_right _ (closedBall_subset_ball hrr')))
    (fun y hy ↦ (hvD y ⟨hy.1, hsub hy.2⟩).1)
    (fun y hy hy0 ↦ mem_zeroSectionL2.2 ((he.mem_iff
      (hu.mapsTo ⟨hy0.ge, hsub hy⟩).1).1
      (hu.mem_of_im_eq_zero y (hsub hy) hy0)))
    (fun y hy ↦ (hu.mapsTo ⟨hy.1, hsub hy.2⟩).2) (hvu.trans_lt ?_)
  · have hz := (hvD z hzr).2.2
    have hE0 := halfDiscEnergy_nonneg u z r'
    calc r' ^ 2 * ‖fderivWithin ℝ u H z 1‖ ^ 2
        ≤ r' ^ 2 * (b ^ 2 * ‖fderivWithin ℝ v H z 1‖ ^ 2) := by gcongr
      _ = b ^ 2 * (1 * r' ^ 2 * ‖fderivWithin ℝ v H z 1‖ ^ 2) := by ring
      _ ≤ b ^ 2 * (Real.pi * r' ^ 2 * ‖fderivWithin ℝ v H z 1‖ ^ 2) := by
        gcongr
        linarith [Real.pi_gt_three]
      _ ≤ b ^ 2 * (16 * (a ^ 2 * halfDiscEnergy u z r')) := by grw [hflat', hvu]
      _ ≤ (16 * a ^ 2 * b ^ 2 + 1) * halfDiscEnergy u z r' := by linarith
  · rw [lt_div_iff₀ (by positivity)] at hE
    linarith [halfDiscEnergy_nonneg u z r']

/-- For curves with values in a set disjoint from `L`, every disc covered by the estimate lies
above the real axis, and the estimate is the interior mean-value inequality. -/
private theorem hasSmallEnergyBound_of_disjoint [FiniteDimensional ℝ W] (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 2 J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ K, ∀ w, J y (J y w) = -w) (hKL : Disjoint S L) (hSK : S ⊆ K) :
    HasSmallEnergyBound J L S := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  obtain ⟨δ, hδ, A, hA, hint⟩ :=
    exists_pos_exists_pos_forall_pi_mul_sq_mul_norm_fderiv_one_sq_le_mul_setIntegral_ball
      hΩ hJ hK hKΩ hsq
  refine hasSmallEnergyBound_of_forall_lt hδ hA fun u z r r' hr' hrr' hu hE ↦ ?_
  -- No point of the disc lies on or below the axis: otherwise `re z` lies in the disc.
  have him {y : ℂ} (hy : y ∈ ball z r) : 0 < y.im := by
    by_contra! hy0
    have hx : (z.re : ℂ) ∈ ball z r := by
      rw [mem_ball, dist_comm, dist_of_re_eq (by simp), Real.dist_eq, ofReal_im, sub_zero,
        abs_of_nonneg hu.im_nonneg]
      have := abs_im_le_norm (y - z)
      rw [mem_ball, dist_eq_norm] at hy
      rw [sub_im, abs_le] at this
      linarith
    exact disjoint_left.1 hKL (hu.mapsTo ⟨by simp, hx⟩) (hu.mem_of_im_eq_zero _ hx (by simp))
  have hbH : ball z r ⊆ H := fun y hy ↦ (him hy).le
  have hD {y : ℂ} (hy : y ∈ ball z r) : fderivWithin ℝ u H y = fderiv ℝ u y :=
    fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hy) hbH)
  have hsub : ball z r' ⊆ ball z r := ball_subset_ball hrr'.le
  have hcd : ContDiffOn ℝ 3 u (ball z r) := inter_eq_right.2 hbH ▸ hu.contDiffOn
  have hEeq : halfDiscEnergy u z r' = ∫ y in ball z r', ‖fderiv ℝ u y 1‖ ^ 2 := by
    rw [halfDiscEnergy, inter_eq_right.2 (hsub.trans hbH)]
    exact setIntegral_congr_fun measurableSet_ball fun y hy ↦
      congr(‖$(hD (hsub hy)) 1‖ ^ 2)
  rw [hEeq] at hE ⊢
  rw [hD (mem_ball_self (hr'.trans_lt hrr'))]
  have := hint hr' (hcd.mono hsub) (((hcd.continuousOn_fderiv_of_isOpen isOpen_ball
      (by norm_num)).clm_apply continuousOn_const).mono (closedBall_subset_ball hrr'))
    (fun y hy ↦ hD (hsub hy) ▸ hu.apply_I y ⟨hbH (hsub hy), hsub hy⟩)
    (fun y hy ↦ hSK (hu.mapsTo ⟨hbH (hsub hy), hsub hy⟩)) hE
  refine le_trans ?_ this
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])

/-- The estimate for curves in a compact set of small oscillation on the disc, with uniform
constants. -/
private theorem exists_hasSmallEnergyBound_of_mapsTo_ball [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ 2 J Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
    (hchart : ∀ p ∈ L ∩ K, ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      p ∈ e.target ∧ IsTotallyRealFlatChart 2 J L e) :
    ∃ η > 0, ∃ δ > 0, ∃ C > 0, ∀ ⦃u : ℂ → W⦄ ⦃z : ℂ⦄ ⦃r : ℝ⦄, 0 ≤ r →
      HalfDiscCurve J L K u z r → u z ∈ K →
      MapsTo u ({z | 0 ≤ z.im} ∩ ball z r) (ball (u z) η) → halfDiscEnergy u z r < δ →
      r ^ 2 * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 ≤ C * halfDiscEnergy u z r := by
  -- Every point `p` of `K` has a neighbourhood in which the estimate holds.
  have hloc (p : W) (hp : p ∈ K) : ∃ N ∈ 𝓝 p, HasSmallEnergyBound J L (N ∩ K) := by
    by_cases hpL : p ∈ L
    · obtain ⟨e, hpe, he⟩ := hchart p ⟨hpL, hp⟩
      have he' := he.restrTarget hΩ rfl
      obtain ⟨N, hN, h⟩ := he'.exists_mem_nhds_hasSmallEnergyBound
        (hJ.mono fun y hy ↦ (show y ∈ e.target ∧ y ∈ Ω by simpa using hy).2)
        (fun y hy ↦ hsq y (show y ∈ e.target ∧ y ∈ Ω by simpa using hy).2)
        (p := p) (by simpa using ⟨hpe, hKΩ hp⟩)
      exact ⟨N, hN, h.mono inter_subset_left⟩
    · exact ⟨Lᶜ, hL.isOpen_compl.mem_nhds hpL, hasSmallEnergyBound_of_disjoint hΩ hJ hK hKΩ
        (fun y hy ↦ hsq y (hKΩ hy)) (disjoint_compl_left.mono_left inter_subset_left)
        inter_subset_right⟩
  refine hK.induction_on (p := fun S ↦ ∃ η > 0, ∃ δ > 0, ∃ C > 0, ∀ ⦃u : ℂ → W⦄ ⦃z : ℂ⦄ ⦃r : ℝ⦄,
    0 ≤ r → HalfDiscCurve J L K u z r → u z ∈ S →
    MapsTo u ({z | 0 ≤ z.im} ∩ ball z r) (ball (u z) η) → halfDiscEnergy u z r < δ →
    r ^ 2 * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 ≤ C * halfDiscEnergy u z r)
    ⟨1, one_pos, 1, one_pos, 1, one_pos, by simp⟩ ?_ ?_ fun p hp ↦ ?_
  · rintro S T hST ⟨η, hη, δ, hδ, C, hC, h⟩
    exact ⟨η, hη, δ, hδ, C, hC, fun u z r hr hu huz ↦ h hr hu (hST huz)⟩
  · rintro S T ⟨η₁, hη₁, δ₁, hδ₁, C₁, hC₁, h₁⟩ ⟨η₂, hη₂, δ₂, hδ₂, C₂, -, h₂⟩
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, min δ₁ δ₂, lt_min hδ₁ hδ₂, max C₁ C₂, lt_max_of_lt_left hC₁,
      fun u z r hr hu huz hosc hE ↦ ?_⟩
    have hE0 := halfDiscEnergy_nonneg u z r
    rcases huz with huz | huz
    · exact (h₁ hr hu huz (hosc.mono_right (ball_subset_ball (min_le_left _ _)))
        (hE.trans_le (min_le_left _ _))).trans (by gcongr; exact le_max_left _ _)
    · exact (h₂ hr hu huz (hosc.mono_right (ball_subset_ball (min_le_right _ _)))
        (hE.trans_le (min_le_right _ _))).trans (by gcongr; exact le_max_right _ _)
  · obtain ⟨N, hN, δ, hδ, C, hC, h⟩ := hloc p hp
    obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨ball p (ε / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p (half_pos hε)), ε / 2,
      half_pos hε, δ, hδ, C, hC, fun u z r hr hu huz hosc ↦ h hr (hu.mono hu.im_nonneg subset_rfl
        fun y hy ↦ ⟨hεN ?_, hu.mapsTo hy⟩)⟩
    have h₁ := mem_ball.1 (hosc hy)
    have h₂ := mem_ball.1 huz
    rw [mem_ball]
    linarith [dist_triangle (u y) (u z) p]

/-- On a half-disc of radius `r` where `‖∂ₛu‖ ≤ 2 m`, with `r m` small, the oscillation of the curve
is small. -/
private theorem HalfDiscCurve.mapsTo_ball {u : ℂ → W} {z : ℂ} {r M m η : ℝ}
    (hu : HalfDiscCurve J L S u z r) (hM0 : 0 ≤ M) (hM : ∀ y ∈ S, ‖J y‖ ≤ M) (hη : 0 < η)
    (hm0 : 0 ≤ m) (hrm : r * m ≤ η / (4 * (1 + M)))
    (hm : ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ ball z r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ≤ 2 * m) :
    MapsTo u ({z | 0 ≤ z.im} ∩ ball z r) (ball (u z) η) := by
  intro y hy
  have hr : 0 < r := dist_nonneg.trans_lt hy.2
  have hconv : Convex ℝ ({z : ℂ | 0 ≤ z.im} ∩ ball z r) :=
    (convex_halfSpace_im_ge 0).inter (convex_ball z r)
  have hd : ‖u y - u z‖ ≤ (1 + M) * (2 * m) * ‖y - z‖ := by
    refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun w ↦ fderivWithin ℝ u {z | 0 ≤ z.im} w)
      (fun w hw ↦ (hu.differentiableWithinAt hw).hasFDerivWithinAt.mono inter_subset_left)
      (fun w hw ↦ (fderivWithin ℝ u {z | 0 ≤ z.im} w).norm_le_of_apply_I_eq (hu.apply_I w hw)
        (hM _ (hu.mapsTo hw)) (hm w hw)) ⟨hu.im_nonneg, mem_ball_self hr⟩ hy
  have hyr : ‖y - z‖ * m ≤ r * m :=
    mul_le_mul_of_nonneg_right
      (by simpa only [mem_ball, dist_eq_norm] using (mem_ball.1 hy.2).le) hm0
  rw [le_div_iff₀ (by positivity)] at hrm
  rw [mem_ball, dist_eq_norm]
  nlinarith

/-- **Hofer's lemma on a half-disc.** For a curve on `B_r(z)` there are a point `x` of the closed
upper half-plane and a disc `B_ε(x)` inside `B_r(z)` with `r ‖∂ₛu(z)‖ ≤ 4 ε ‖∂ₛu(x)‖`, on which
`‖∂ₛu‖ ≤ 2 ‖∂ₛu(x)‖`. -/
private theorem HalfDiscCurve.exists_dominating_point {u : ℂ → W} {z : ℂ} {r : ℝ}
    (hu : HalfDiscCurve J L S u z r) (hr : 0 < r) :
    ∃ ε > 0, ∃ x : ℂ, 0 ≤ x.im ∧ ball x ε ⊆ ball z r ∧
      r * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ≤
        4 * (ε * ‖fderivWithin ℝ u {z | 0 ≤ z.im} x 1‖) ∧
      ∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x ε, ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ≤
        2 * ‖fderivWithin ℝ u {z | 0 ≤ z.im} x 1‖ := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  have : CompleteSpace H := (isClosed_le continuous_const continuous_im).completeSpace_coe
  obtain ⟨ε, hε, ⟨x, hxH⟩, hεr, hxz, hle, hdom⟩ := hofer_of_continuousOn_closedBall (X := H)
    ⟨z, hu.im_nonneg⟩ (ε := r / 4) (by positivity) (ϕ := fun y ↦ ‖fderivWithin ℝ u H y 1‖)
    (hu.continuousOn_fderivWithin_one.norm.comp continuous_subtypeVal.continuousOn fun y hy ↦
      ⟨y.property, by
        rw [mem_closedBall, Subtype.dist_eq] at hy
        rw [mem_ball]
        linarith⟩) fun _ _ ↦ norm_nonneg _
  simp only [Subtype.dist_eq, Subtype.forall] at hxz hle hdom
  exact ⟨ε, hε, x, hxH, ball_subset_ball' (by linarith), by linarith, fun y hy ↦
    hdom y hy.1 (by rw [dist_comm]; exact (mem_ball.1 hy.2).le)⟩

/-- **ε-regularity up to a curved totally real boundary.** Let `J` be a `C²` field of endomorphisms
with `J² = -1` on an open subset `Ω` of a finite-dimensional real normed space, `K ⊆ Ω` compact, and
`L` a closed set with a flat chart at each point of `L ∩ K`. There are an energy threshold `δ > 0`
and a constant `C > 0` such that every `C³` solution `u` of `∂ₜu = J(u) ∂ₛu` on
`{0 ≤ im y} ∩ B_r(z)`, with derivatives within the closed upper half-plane, mapping the real axis
into `L` and the half-disc into `K`, and of energy `∫ ‖∂ₛu‖² < δ`, satisfies
`r² ‖∂ₛu(z)‖² ≤ C ∫ ‖∂ₛu‖²`. The centre `z` is any point of the closed upper half-plane. -/
theorem exists_pos_exists_pos_forall_sq_mul_norm_fderivWithin_one_sq_le_mul_setIntegral
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ 2 J Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
    (hchart : ∀ p ∈ L ∩ K, ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      p ∈ e.target ∧ IsTotallyRealFlatChart 2 J L e) :
    ∃ δ > 0, ∃ C > 0, ∀ ⦃u : ℂ → W⦄ ⦃z : ℂ⦄ ⦃r : ℝ⦄, 0 ≤ z.im → 0 ≤ r →
      ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ ball z r) →
      (∀ y ∈ {z : ℂ | 0 ≤ z.im} ∩ ball z r,
        fderivWithin ℝ u {z | 0 ≤ z.im} y I = J (u y) (fderivWithin ℝ u {z | 0 ≤ z.im} y 1)) →
      (∀ y ∈ ball z r, y.im = 0 → u y ∈ L) →
      MapsTo u ({z | 0 ≤ z.im} ∩ ball z r) K →
      IntegrableOn (fun y ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2)
        ({z | 0 ≤ z.im} ∩ ball z r) →
      ∫ y in {z : ℂ | 0 ≤ z.im} ∩ ball z r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 < δ →
      r ^ 2 * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 ≤
        C * ∫ y in {z : ℂ | 0 ≤ z.im} ∩ ball z r, ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 := by
  suffices h : HasSmallEnergyBound J L K by
    obtain ⟨δ, hδ, C, hC, h⟩ := h
    exact ⟨δ, hδ, C, hC, fun u z r hz hr hu hCR huL huK hint ↦ h hr ⟨hz, hu, hCR, huL, huK, hint⟩⟩
  obtain ⟨η, hη, δ, hδ, C, hC, hosc⟩ :=
    exists_hasSmallEnergyBound_of_mapsTo_ball hΩ hJ hK hKΩ hsq hL hchart
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKΩ)
  set M := max M₀ 0
  have hM (y : W) (hy : y ∈ K) : ‖J y‖ ≤ M := (hM₀ y hy).trans (le_max_left _ _)
  have hM0 : 0 ≤ M := le_max_right _ _
  set κ := η / (4 * (1 + M))
  have : 0 < κ := by positivity
  refine ⟨min δ (κ ^ 2 / C), by positivity, 16 * C, by positivity, fun u z r hr hu hE ↦ ?_⟩
  set H : Set ℂ := {z | 0 ≤ z.im}
  rcases hr.eq_or_lt with rfl | hr
  · simpa using mul_nonneg (by positivity : 0 ≤ 16 * C) (halfDiscEnergy_nonneg u z 0)
  obtain ⟨ε, hε, x, hxH, hεr, hle, hdom⟩ := hu.exists_dominating_point hr
  set m := ‖fderivWithin ℝ u H x 1‖
  have hE0 := halfDiscEnergy_nonneg u z r
  -- It remains to bound `ε² ‖∂ₛu(x)‖²`.
  suffices hx : ε ^ 2 * m ^ 2 ≤ C * halfDiscEnergy u z r by
    have := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, mul_pow, mul_pow] at this
    linarith
  rcases (show 0 ≤ m from norm_nonneg _).eq_or_lt with hm | hm
  · rw [← hm]
    simpa using mul_nonneg hC.le hE0
  set ρ := min ε (κ / m)
  have hρ : 0 < ρ := by positivity
  have hsub : ball x ρ ⊆ ball z r := (ball_subset_ball (min_le_left _ _)).trans hεr
  have hu' : HalfDiscCurve J L K u x ρ :=
    hu.mono hxH hsub fun y hy ↦ hu.mapsTo ⟨hy.1, hsub hy.2⟩
  have hρE := hu.energy_mono hsub
  have hρm : ρ * m ≤ κ := (le_div_iff₀ hm).1 (min_le_right _ _)
  -- On the disc of radius `ρ` about `x` the oscillation of `u` is small, and the estimate applies.
  have hest := hosc hρ.le hu' (hu'.mapsTo ⟨hxH, mem_ball_self hρ⟩)
    (hu'.mapsTo_ball hM0 hM hη hm.le hρm fun w hw ↦ hdom w
      ⟨hw.1, ball_subset_ball (min_le_left _ _) hw.2⟩)
    (hρE.trans_lt (hE.trans_le (min_le_left _ _)))
  rcases min_choice ε (κ / m) with h | h
  · rw [← h]
    exact hest.trans (mul_le_mul_of_nonneg_left hρE hC.le)
  · -- The second alternative would force the energy to be at least `κ² / C`.
    have hκE : ρ * m = κ := by rw [show ρ = κ / m from h, div_mul_cancel₀ _ hm.ne']
    rw [← mul_pow, hκE] at hest
    have := hE.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hC] at this
    nlinarith

end TauCeti
