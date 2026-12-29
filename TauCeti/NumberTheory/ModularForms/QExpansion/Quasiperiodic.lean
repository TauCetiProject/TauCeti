/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
import TauCeti.NumberTheory.ModularForms.QExpansion.Gauge
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.InjOn
import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate
import TauCeti.Topology.Instances.Real.Periodic
import Mathlib.Analysis.Complex.AbsMax

/-!
# Limits and the maximum principle for scalar quasiperiodic maps

Bounded holomorphic scalar functions with a nonzero real translation and arbitrary complex
multipliers have finite limits at infinity. A periodic holomorphic function bounded by the norm
of its cusp limit is constant.
-/

namespace TauCeti.UpperHalfPlane

open _root_.Complex Filter Function _root_.UpperHalfPlane
open scoped Manifold

public noncomputable section

/-- A bounded holomorphic scalar with a nontrivial unit phase under a positive
translation tends to zero at the cusp. -/
private theorem tendsto_zero_of_quasiperiodic_phase
    {h beta : ℝ} (hh : 0 < h) (hbeta0 : 0 < beta) (hbeta1 : beta < 1)
    {f : UpperHalfPlane → ℂ}
    (htrans : ∀ z, f (h +ᵥ z) =
      Complex.exp (-(2 * Real.pi * beta) * Complex.I) * f z)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    Tendsto f atImInfty (nhds 0) := by
  let d : UpperHalfPlane → ℂ := fun z => Function.Periodic.qParam (h / beta) z
  let g := exponentGauge h (-(beta : ℂ)) f
  have hdg (z : UpperHalfPlane) : d z * f z = g z := by
    simp only [d, g, Function.Periodic.qParam, exponentGauge_apply]
    congr 2
    push_cast
    field_simp
  have hghol : MDiff g := mdifferentiable_exponentGauge hfhol
  have hgper : Function.Periodic (g ∘ ofComplex) h := by
    apply (periodic_exponentGauge_comp_ofComplex_iff hh.ne').2
    intro z
    convert htrans z using 1
    congr 2
    ring
  have hdtendsto : Tendsto d atImInfty (nhds 0) :=
    UpperHalfPlane.qParam_tendsto_atImInfty (div_pos hh hbeta0)
  have hgzero : IsZeroAtImInfty g := by
    rw [IsZeroAtImInfty, ZeroAtFilter]
    exact (hdtendsto.zero_mul_isBoundedUnder_le hfbdd.isBoundedUnder_le).congr hdg
  have han :=
    UpperHalfPlane.analyticAt_cuspFunction_zero hh hgper hghol hgzero.isBoundedAtImInfty
  refine tendsto_zero_of_laurentQExpansion_exponentGauge_coeff_eq_zero
    (r := -beta) hh ?_ ?_ fun n hn => ?_
  · simpa only [g, Complex.ofReal_neg] using hgper
  · simpa only [g, Complex.ofReal_neg] using han.meromorphicAt
  have hnle : n ≤ 0 := by
    have hnlt_real : (n : ℝ) < 1 := by
      linarith
    have hnlt : n < 1 := by exact_mod_cast hnlt_real
    omega
  rcases hnle.lt_or_eq with hnneg | rfl
  · have horder := han.meromorphicOrderAt_nonneg
    rw [← WithTop.coe_zero] at horder
    apply laurentQExpansion_coeff_eq_zero_of_lt_neg (k := 0)
      (by simpa only [g, Complex.ofReal_neg, Nat.cast_zero, neg_zero] using horder)
    simpa using hnneg
  · rw [laurentQExpansion_coeff_zero_of_analyticAt
      (by simpa only [g, Complex.ofReal_neg] using han)]
    simpa only [g, Complex.ofReal_neg] using hgzero.cuspFunction_apply_zero hh

/-- A holomorphic scalar function, bounded at the cusp, with a nonzero real translation
period and a multiplier of norm one has a finite limit at infinity. -/
private theorem exists_tendsto_of_unit_modulus_quasiperiodic
    {h : ℝ} (hh₀ : h ≠ 0) {u : ℂ} (hu : ‖u‖ = 1)
    {f : UpperHalfPlane → ℂ}
    (htrans : ∀ z, f (h +ᵥ z) = u * f z)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    ∃ L : ℂ, Filter.Tendsto f atImInfty (nhds L) := by
  wlog hh : 0 < h generalizing h u
  · have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    refine this (h := -h) (u := u⁻¹) (neg_ne_zero.mpr hh₀) (by rw [norm_inv, hu, inv_one])
      (fun z ↦ ?_) (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hh) hh₀))
    have hz := htrans (-h +ᵥ z)
    rw [vadd_vadd, add_neg_cancel, zero_vadd] at hz
    rw [hz, inv_mul_cancel_left₀ hu0]
  obtain ⟨beta, ⟨⟨hbeta0, hbeta1⟩, hbeta⟩, -⟩ :=
    Complex.existsUnique_mem_Ico_exp_two_pi_I_mul_ofReal_eq (z := u⁻¹)
      (by rw [norm_inv, hu, inv_one])
  have hbetau : Complex.exp (-(2 * Real.pi * beta) * Complex.I) = u := by
    rw [neg_mul, Complex.exp_neg,
      show (2 * Real.pi * beta : ℂ) * Complex.I = 2 * Real.pi * Complex.I * beta by ring,
      hbeta, inv_inv]
  rcases hbeta0.eq_or_lt with rfl | hbetapos
  · have hu1 : u = 1 := by
      simpa using hbetau.symm
    have hftrans : ∀ z, f (h +ᵥ z) = f z := by
      intro z
      simpa [hu1] using htrans z
    have hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) h :=
      UpperHalfPlane.periodic_comp_ofComplex hftrans
    exact ⟨_, TauCeti.UpperHalfPlane.tendsto_valueAtInfty hh hfper
      (UpperHalfPlane.analyticAt_cuspFunction_zero hh hfper hfhol hfbdd)⟩
  · refine ⟨0, tendsto_zero_of_quasiperiodic_phase hh hbetapos hbeta1 ?_
      hfhol hfbdd⟩
    intro z
    simpa only [hbetau] using htrans z

/-- A bounded holomorphic scalar function with a nonzero real translation and an arbitrary
complex multiplier has a finite cusp limit. -/
theorem exists_tendsto_of_quasiperiodic {h : ℝ} (hh : h ≠ 0) {u : ℂ}
    {f : UpperHalfPlane → ℂ} (htrans : ∀ z, f (h +ᵥ z) = u * f z)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    ∃ L : ℂ, Tendsto f atImInfty (nhds L) := by
  by_cases hu : ‖u‖ = 1
  · exact exists_tendsto_of_unit_modulus_quasiperiodic hh hu htrans hfhol hfbdd
  refine ⟨0, tendsto_const_nhds.congr' ?_⟩
  obtain ⟨C, A, hbdd⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hfbdd
  filter_upwards [(UpperHalfPlane.atImInfty_mem {z : UpperHalfPlane | A ≤ z.im}).2
    ⟨A, fun _ hz ↦ hz⟩] with z hz
  let g : ℝ → ℂ := fun t ↦ f (t +ᵥ z)
  have hmul (t : ℝ) : g (t + h) = u * g t := by
    simpa only [g, add_comm t h, ← vadd_vadd] using htrans (t +ᵥ z)
  have hg : Bornology.IsBounded (Set.range g) := by
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hbdd (t +ᵥ z) (by simpa using hz)
  have hzero : g = 0 := by
    by_contra hne
    exact Function.not_isBounded_range_of_forall_add_eq_mul hmul hu hne hg
  simpa [g] using congrFun hzero 0 |>.symm

/-- A holomorphic scalar function with a nonzero real period, a finite cusp limit, and norm
bounded everywhere by the norm of that limit is constant. -/
theorem eq_of_periodic_norm_le_cusp_limit {h : ℝ} (hh₀ : h ≠ 0) {φ : UpperHalfPlane → ℂ}
    (hper₀ : Function.Periodic (φ ∘ UpperHalfPlane.ofComplex) h) (hhol : MDiff φ)
    {L : ℂ} (hlim : Filter.Tendsto φ atImInfty (nhds L)) (hmax : ∀ z, ‖φ z‖ ≤ ‖L‖) :
    ∀ z, φ z = L := by
  wlog hh : 0 < h generalizing h
  · exact this (neg_ne_zero.mpr hh₀) (by simpa using hper₀.neg)
      (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hh) hh₀))
  have hper := hper₀
  have hbdd : IsBoundedAtImInfty φ := by
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    exact ⟨‖L‖, 0, fun z _ ↦ hmax z⟩
  let Φ := UpperHalfPlane.cuspFunction h φ
  have hΦdiff : DifferentiableOn ℂ Φ (Metric.ball 0 1) :=
    UpperHalfPlane.differentiableOn_cuspFunction_ball hh hper hhol hbdd
  have hΦeq (τ : UpperHalfPlane) : Φ (Function.Periodic.qParam h τ) = φ τ :=
    UpperHalfPlane.eq_cuspFunction τ hh.ne' hper
  have hanalytic := UpperHalfPlane.analyticAt_cuspFunction_zero hh hper hhol hbdd
  have hΦ0 : Φ 0 = L := (UpperHalfPlane.cuspFunction_apply_zero hh hanalytic hper).trans
    (tendsto_nhds_unique (TauCeti.UpperHalfPlane.tendsto_valueAtInfty hh hper hanalytic) hlim)
  have hΦmax : IsMaxOn (fun q : ℂ => ‖Φ q‖) (Metric.ball 0 1) 0 := by
    refine isMaxOn_iff.2 fun q hq ↦ ?_
    by_cases hq0 : q = 0
    · rw [hq0]
    · obtain ⟨τ, rfl⟩ := (TauCeti.UpperHalfPlane.exists_qParam_eq_iff hh).2
        ⟨hq0, by simpa only [Metric.mem_ball, dist_zero_right] using hq⟩
      rw [hΦeq τ, hΦ0]
      exact hmax τ
  have hΦconst := Complex.eq_const_of_exists_max hΦdiff (by simp) hΦmax
  intro z
  have hqmem : Function.Periodic.qParam h (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      Function.Periodic.norm_qParam_lt_one hh z.im_pos
  rw [← hΦeq z, hΦconst hqmem, hΦ0, Function.const_apply]


end

end TauCeti.UpperHalfPlane
