/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Periodization
import TauCeti.Analysis.Sobolev.Cylinder.Morrey
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.Bochner.PeriodicStrip

/-!
# Periodization on the cylinder and weak annihilators on the plane

Sections over the cylinder `ℝ × S¹` are maps `ℝ × ℝ → V` of period one in `t`, and their `L²`
theory lives on the strip `ℝ × [0, 1]` (`TauCeti.StripSobolev.stripMeasure`). Local elliptic
regularity, on the other hand, is stated on open subsets of the plane, for locally `Lᵖ` functions
annihilating an operator on compactly supported test maps. This file passes between the two.

* **Periodization.** For a compactly supported map `ξ`, the sum `∑ₙ ξ (s, t + n)` over `n ∈ ℤ`
  is locally finite (`TauCeti.exists_finset_eventually_eq_zero_add_intCast`) and `C^k` when `ξ`
  is (`TauCeti.contDiff_tsum_add_intCast`). It is a test section of the cylinder when `ξ` is `C²`
  (`TauCeti.CylinderSobolev.tsum_add_intCast_mem_testSection`); its derivative and its jet are the
  sums of the translates of the derivative and of the jet of `ξ`
  (`TauCeti.fderiv_tsum_add_intCast_apply`, `TauCeti.CylinderSobolev.jet_tsum_add_intCast`).
* **Periodic extension.** An `Lᵖ` function on the strip agrees almost everywhere for `stripMeasure`
  with a strongly measurable function of period one in `t`
  (`TauCeti.CylinderSobolev.exists_stronglyMeasurable_periodic_ae_eq`). Every function which has
  period one in `t` almost everywhere on the plane and is `Lᵖ` on the strip is locally `Lᵖ` on the
  plane (`TauCeti.CylinderSobolev.memLpLoc_univ_of_periodic`), since a unit ball of the plane sees
  at most two periods. The integral over the plane of a compactly supported continuous function
  times a locally integrable function which has period one in `t` almost everywhere unfolds onto the
  strip (`TauCeti.CylinderSobolev.integral_smul_eq_integral_tsum_smul`).
* **Weak annihilators.** Let `M` be a continuous coefficient field of period one in `t`. If a
  locally integrable function `g`, of period one in `t` almost everywhere, satisfies
  `∫ ⟪g, M (jet ξ)⟫ = 0` over the strip for every test section `ξ`, then
  `∫ ⟪g z, M z (jet ξ z)⟫ = 0` over the whole plane for every compactly supported `C²` map `ξ`
  (`TauCeti.CylinderSobolev.integral_inner_jet_eq_zero_of_forall_testSection`). In particular, when
  `M` is essentially bounded on the strip, so that `x ↦ M x` is a bounded operator
  `TauCeti.jetOperator 2 stripMeasure M` on `L²` jets, this applies to the periodic extension `g` of
  any `η ∈ L²(ℝ × [0, 1], W)` orthogonal to `M x` for every `x ∈ W^{1,2}(ℝ × S¹, V)`
  (`TauCeti.CylinderSobolev.integral_inner_jet_eq_zero_of_forall_inner_jetOperator_eq_zero`). The
  integral unfolds onto the strip, where it becomes the pairing of `η` with `M` applied to the jet
  of the periodization of `ξ` (`TauCeti.integral_eq_setIntegral_tsum_add_zsmul`).

For the linearized Floer operator along a Floer cylinder this says that a cokernel element of the
Sobolev realization is a weak cokernel element on the plane, the form taken by elliptic regularity
and unique continuation.
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti.CylinderSobolev
open StripSobolev (jet jet_apply stripMeasure stripMeasure_eq_restrict_univ_prod_Ico jetLp
  jetLp_mem_jetClosure coeFn_jetLp integrable_inner_apply_jet)
open scoped ENNReal NNReal InnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]

section Periodization

variable {ξ : ℝ × ℝ → V}

/-- **The periodization in `t` of a compactly supported `C²` map is a test section of the
cylinder**: it has period one in `t` and vanishes for `|s|` large. -/
theorem tsum_add_intCast_mem_testSection (hξ : ContDiff ℝ 2 ξ) (hc : HasCompactSupport ξ) :
    (fun z : ℝ × ℝ ↦ ∑' n : ℤ, ξ (z.1, z.2 + n)) ∈ testSection V := by
  obtain ⟨R, hR⟩ := (hc.isCompact.image continuous_fst).isBounded.subset_closedBall 0
  refine mem_testSection_iff.2 ⟨contDiff_tsum_add_intCast hξ hc, fun s t ↦ ?_, R + 1,
    fun s t hs ↦ ?_⟩
  · exact periodic_tsum_add_intCast ξ s t
  · -- Every translate vanishes off the projection of the support of `ξ` to the `s`-axis.
    refine (tsum_congr fun n : ℤ ↦ image_eq_zero_of_notMem_tsupport fun h ↦ ?_).trans tsum_zero
    have hsR := hR ⟨_, h, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hsR
    linarith

/-- A translate that vanishes near `z` has vanishing jet at `z`. -/
private lemma jet_add_intCast_eq_zero {S : Finset ℤ} {z : ℝ × ℝ}
    (hS : ∀ᶠ w in 𝓝 z, ∀ n ∉ S, ξ (w.1, w.2 + n) = 0) {n : ℤ} (hn : n ∉ S) :
    jet ξ (z.1, z.2 + n) = 0 := by
  have h1 : ξ (z.1, z.2 + n) = 0 := (hS.mono fun w hw ↦ hw n hn).self_of_nhds
  simp [jet_apply, h1, fderiv_add_intCast_eq_zero hS hn]

/-- **The jet of the periodization is the sum of the translates of the jet.** For a compactly
supported `C¹` map `ξ`, the jet of `z ↦ ∑ₙ ξ (z.1, z.2 + n)` at `z` is `∑ₙ jet ξ (z.1, z.2 + n)`. -/
theorem jet_tsum_add_intCast (hξ : ContDiff ℝ 1 ξ) (hc : HasCompactSupport ξ) (z : ℝ × ℝ) :
    jet (fun w : ℝ × ℝ ↦ ∑' n : ℤ, ξ (w.1, w.2 + n)) z = ∑' n : ℤ, jet ξ (z.1, z.2 + n) := by
  obtain ⟨S, hS⟩ := exists_finset_eventually_eq_zero_add_intCast hc z
  -- Only the translates indexed by `S` contribute near `z`.
  have hd (v : ℝ × ℝ) : fderiv ℝ (fun w : ℝ × ℝ ↦ ∑' n : ℤ, ξ (w.1, w.2 + n)) z v =
      ∑ n ∈ S, fderiv ℝ ξ (z.1, z.2 + n) v := by
    rw [fderiv_tsum_add_intCast_apply (hξ.differentiable one_ne_zero) hc,
      tsum_eq_sum fun n hn ↦ by rw [fderiv_add_intCast_eq_zero hS hn, zero_apply]]
  rw [tsum_eq_sum fun n hn ↦ jet_add_intCast_eq_zero hS hn, jet_apply, hd, hd,
    tsum_eq_sum hS.self_of_nhds]
  simp only [jet_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, and_self]

end Periodization

section PeriodicExtension

/-- **Periodic functions are locally `Lᵖ` on the plane.** A function which has period one
in `t` almost everywhere and is `Lᵖ` on the strip is locally `Lᵖ` on `ℝ × ℝ`, for every exponent
`0 ≤ p ≤ ∞`. -/
theorem memLpLoc_univ_of_periodic {f : ℝ × ℝ → W}
    (hper : ∀ᵐ z : ℝ × ℝ, f (z.1, z.2 + 1) = f z) {p : ℝ≥0∞} (h : MemLp f p stripMeasure) :
    MemLpLoc p univ f := by
  have hball (z : ℝ × ℝ) : MemLp f p (volume.restrict (Metric.ball z 1)) := by
    rcases eq_or_ne p 0 with rfl | hp0
    · obtain ⟨g, hg, -, hgf⟩ :=
        exists_stronglyMeasurable_periodic_ae_eq_of_periodic h.aestronglyMeasurable hper
      have hf : AEStronglyMeasurable f volume := ⟨g, hg, hgf.symm⟩
      have : IsFiniteMeasure (volume.restrict (Metric.ball z 1)) :=
        isFiniteMeasure_restrict.2 Metric.isBounded_ball.measure_lt_top.ne
      exact (memLp_exponent_zero hf.restrict).2 (measure_lt_top _ _)
    · refine (memLp_iff_eLpNorm_of_ne_zero hp0).2
        ((eLpNorm_restrict_ball_le_two_rpow_mul_of_periodic hper p z).trans_lt
          (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by simp)) ?_))
      exact (memLp_iff_eLpNorm_of_ne_zero hp0).1 h
  refine memLpLoc_iff.2 fun K _ hK ↦ ?_
  -- Cover `K` by finitely many unit balls, on each of which `f` sees at most two periods.
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : K ↦ Metric.ball (z : ℝ × ℝ) 1)
    (fun _ ↦ Metric.isOpen_ball) fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self one_pos⟩
  refine MemLp.restrict_of_subset_iUnion (t := fun i : (t : Set K) ↦ Metric.ball (i : ℝ × ℝ) 1)
    (fun z hz ↦ ?_) fun i ↦ hball i
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
  exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩

/-- **Unfolding onto the strip.** For a compactly supported continuous function `φ` and a locally
integrable function `g` which has period one in `t` almost everywhere, the integral of `φ • g` over
the plane is the integral over the strip of the periodization of `φ` times `g`. -/
theorem integral_smul_eq_integral_tsum_smul {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {g : ℝ × ℝ → V} (hg : LocallyIntegrable g)
    (hgper : ∀ᵐ z : ℝ × ℝ, g (z.1, z.2 + 1) = g z) :
    ∫ z, φ z • g z = ∫ z, (∑' n : ℤ, φ (z.1, z.2 + n)) • g z ∂stripMeasure := by
  -- Pass to a representative of `g` of period one in `t`.
  wlog hper : ∀ s t, g (s, t + 1) = g (s, t) generalizing g
  · obtain ⟨g', -, hper', he⟩ := exists_stronglyMeasurable_periodic_ae_eq_of_periodic
      hg.aestronglyMeasurable.restrict hgper
    refine (integral_congr_ae (he.mono fun z hz ↦ ?_)).trans
      ((this (hg.congr he.symm) (.of_forall fun z ↦ hper' z.1 z.2) hper').trans
        (integral_congr_ae ((ae_restrict_of_ae he).mono fun z hz ↦ ?_))) <;> simp only [hz]
  have hunf := integral_eq_setIntegral_tsum_add_zsmul (μ := (volume : Measure ℝ)) one_pos
    (by rw [← Measure.volume_eq_prod]; exact hg.integrable_smul_left_of_hasCompactSupport hφ hφc)
    0
  rw [← Measure.volume_eq_prod, zero_add] at hunf
  rw [hunf, ← stripMeasure_eq_restrict_univ_prod_Ico]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  obtain ⟨S, hS⟩ := exists_finset_eventually_eq_zero_add_intCast hφc z
  have hS' : ∀ n ∉ S, φ (z.1, z.2 + n) = 0 := fun n hn ↦ hS.self_of_nhds n hn
  simp only [zsmul_eq_mul, Function.apply_add_int_mul_of_periodic hper]
  simp only [mul_one]
  rw [tsum_eq_sum (s := S) fun n hn ↦ by rw [hS' n hn, zero_smul],
    tsum_eq_sum (s := S) hS', Finset.sum_smul]

end PeriodicExtension

section Annihilator

variable [InnerProductSpace ℝ W]

/-- **Annihilators of a periodic first-order operator on test sections are weak annihilators on the
plane.** Let `M` be a continuous coefficient field of period one in `t`, and let `g` be a locally
integrable function which has period one in `t` almost everywhere, with `∫ ⟪g, M (jet ξ)⟫ = 0` over
the strip for every test section `ξ` of the cylinder. Then `∫ ⟪g z, M z (jet ξ z)⟫ = 0` over the
whole plane for every compactly supported `C²` map `ξ`. -/
theorem integral_inner_jet_eq_zero_of_forall_testSection
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hMc : Continuous M)
    (hMper : ∀ s t, M (s, t + 1) = M (s, t)) {g : ℝ × ℝ → W} (hg : LocallyIntegrable g)
    (hgper : ∀ᵐ z : ℝ × ℝ, g (z.1, z.2 + 1) = g z)
    (h : ∀ ξ ∈ testSection V, ∫ z, ⟪g z, M z (jet ξ z)⟫_ℝ ∂stripMeasure = 0)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 2 ξ) (hξc : HasCompactSupport ξ) :
    ∫ z, ⟪g z, M z (jet ξ z)⟫_ℝ = 0 := by
  -- Pass to a representative of `g` of period one in `t`.
  wlog hper : ∀ s t, g (s, t + 1) = g (s, t) generalizing g
  · obtain ⟨g', -, hper', he⟩ := exists_stronglyMeasurable_periodic_ae_eq_of_periodic
      hg.aestronglyMeasurable.restrict hgper
    refine (integral_congr_ae (he.mono fun z hz ↦ ?_)).trans
      (this (hg.congr he.symm) (.of_forall fun z ↦ hper' z.1 z.2) (fun P hP ↦
        (integral_congr_ae ((ae_restrict_of_ae he).mono fun z hz ↦ ?_)).trans (h P hP)) hper') <;>
      simp only [hz]
  set F : ℝ × ℝ → ℝ := fun z ↦ ⟪g z, M z (jet ξ z)⟫_ℝ
  have hξ1 : ContDiff ℝ 1 ξ := hξ.of_le one_le_two
  have hFint : Integrable F := integrable_inner_apply_jet hMc hg hξ1 hξc
  -- The periodization of `ξ` is a test section, so `g` annihilates `M` applied to its jet.
  set P : ℝ × ℝ → V := fun z ↦ ∑' n : ℤ, ξ (z.1, z.2 + n)
  have hP : P ∈ testSection V := tsum_add_intCast_mem_testSection hξ hξc
  -- Pointwise on the plane, `⟪g, M (jet P)⟫` is the sum of the translates of `F`.
  have hsum (z : ℝ × ℝ) : ⟪g z, M z (jet P z)⟫_ℝ = ∑' n : ℤ, F (z.1, z.2 + n • (1 : ℝ)) := by
    obtain ⟨S, hS⟩ := exists_finset_eventually_eq_zero_add_intCast hξc z
    have hsumm : Summable fun n : ℤ ↦ jet ξ (z.1, z.2 + n) :=
      summable_of_ne_finset_zero fun n hn ↦ jet_add_intCast_eq_zero hS hn
    rw [jet_tsum_add_intCast hξ1 hξc z, ← innerSL_apply_apply (𝕜 := ℝ),
      ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.map_tsum _ hsumm]
    refine tsum_congr fun n ↦ ?_
    simp only [F, zsmul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Function.apply_add_int_mul_of_periodic hper, Function.apply_add_int_mul_of_periodic hMper]
    simp only [mul_one]
  -- Unfold the integral over the plane onto the band `ℝ × [0, 1)`.
  have hunf := integral_eq_setIntegral_tsum_add_zsmul (μ := (volume : Measure ℝ)) one_pos
    (by rwa [← Measure.volume_eq_prod]) 0
  rw [← Measure.volume_eq_prod, zero_add] at hunf
  simp only [hunf, ← hsum]
  rw [← stripMeasure_eq_restrict_univ_prod_Ico]
  exact h P hP

/-- **`L²` annihilators of a periodic first-order operator are weak annihilators on the plane.** Let
`M` be a continuous coefficient field of period one in `t`, essentially bounded on the strip, and
let `η ∈ L²(ℝ × [0, 1], W)` be orthogonal to `M x` for every `x` in the Sobolev space
`W^{1,2}(ℝ × S¹, V)`. If `g` is a function which has period one in `t` almost everywhere on the
plane and agrees with `η` almost everywhere on the strip, then `∫ ⟪g z, M z (jet ξ z)⟫ = 0` over the
whole plane for every compactly supported `C²` map `ξ`. -/
theorem integral_inner_jet_eq_zero_of_forall_inner_jetOperator_eq_zero
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ stripMeasure) (hMc : Continuous M)
    (hMper : ∀ s t, M (s, t + 1) = M (s, t)) {η : Lp W 2 stripMeasure}
    (hη : ∀ x ∈ H1 V, ⟪η, jetOperator 2 stripMeasure M x⟫_ℝ = 0) {g : ℝ × ℝ → W}
    (hgper : ∀ᵐ z : ℝ × ℝ, g (z.1, z.2 + 1) = g z) (hgη : g =ᵐ[stripMeasure] η) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 2 ξ) (hξc : HasCompactSupport ξ) :
    ∫ z, ⟪g z, M z (jet ξ z)⟫_ℝ = 0 := by
  have hgloc := memLpLoc_univ_of_periodic hgper ((Lp.memLp η).ae_eq hgη.symm)
  refine integral_inner_jet_eq_zero_of_forall_testSection hMc hMper (locallyIntegrableOn_univ.1
    (hgloc.locallyIntegrableOn one_le_two isOpen_univ.isLocallyClosed)) hgper (fun P hP ↦ ?_) hξ
    hξc
  have h0 := hη _ (jetLp_mem_jetClosure ⟨P, hP⟩)
  rw [MeasureTheory.L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hgη, coeFn_jetOperator hM (jetLp 2 (testSection V) ⟨P, hP⟩),
    coeFn_jetLp 2 (S := testSection V) ⟨P, hP⟩] with z hgz hMz hjz
  rw [hgz, hMz, hjz]

end Annihilator

end TauCeti.CylinderSobolev
