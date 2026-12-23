/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.BigO
public import Mathlib.NumberTheory.ModularForms.Petersson
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.InjOn
import TauCeti.Analysis.Complex.UpperHalfPlane.Cusp.Coordinate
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

/-- Undoing a phase with exponent less than one in a periodic holomorphic function that
vanishes at the cusp still gives a function tending to zero. -/
private theorem tendsto_zero_of_eq_exp_mul_of_isZeroAtImInfty
    {h beta : Real} (hh : 0 < h) (hbeta : beta < 1)
    {f g : UpperHalfPlane -> Complex}
    (hrel : forall z, f z =
      Complex.exp ((2 * Real.pi * beta / h : Real) *
        (-Complex.I * (z : Complex))) * g z)
    (hgper : Periodic (g.comp UpperHalfPlane.ofComplex) h)
    (hghol : MDiff g)
    (hgzero : IsZeroAtImInfty g) :
    Tendsto f atImInfty (nhds 0) := by
  let a : UpperHalfPlane -> Complex := fun z =>
    Complex.exp ((2 * Real.pi * beta / h : Real) *
      (-Complex.I * (z : Complex)))
  let ebeta : UpperHalfPlane -> Real := fun z =>
    Real.exp ((2 * Real.pi * beta / h) * z.im)
  have hanorm (z : UpperHalfPlane) : norm (a z) = ebeta z := by
    simp [a, ebeta, Complex.norm_exp, mul_re]
  have ha : a =O[atImInfty] ebeta := by
    apply Asymptotics.IsBigO.of_norm_le
    intro z
    rw [hanorm]
  have hg := hgzero.exp_decay_atImInfty hh hgper hghol hgzero.isBoundedAtImInfty
  have hfg := ha.mul hg
  have hf : f =O[atImInfty] fun z =>
      Real.exp (-(2 * Real.pi * (1 - beta) / h) * z.im) := by
    refine (hfg.congr_left fun z => ?_).congr_right fun z => ?_
    · exact (hrel z).symm
    · simp only [ebeta, ← Real.exp_add]
      congr 1
      ring
  have hc : 0 < 2 * Real.pi * (1 - beta) / h :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (sub_pos.mpr hbeta)) hh
  exact UpperHalfPlane.IsZeroAtImInfty.of_exp_decay ⟨_, hc, hf⟩

/-- A bounded holomorphic scalar with a nontrivial unit phase under a positive
translation tends to zero at the cusp. -/
theorem tendsto_zero_of_quasiperiodic_phase
    {h beta : Real} (hh : 0 < h) (hbeta0 : 0 < beta) (hbeta1 : beta < 1)
    {f : UpperHalfPlane -> Complex}
    (htrans : forall z, f (h +ᵥ z) =
      Complex.exp (-(2 * Real.pi * beta) * Complex.I) * f z)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    Tendsto f atImInfty (nhds 0) := by
  let d : UpperHalfPlane -> Complex := fun z =>
    Complex.exp ((2 * Real.pi * beta / h : Real) *
      (Complex.I * (z : Complex)))
  let g : UpperHalfPlane -> Complex := fun z => d z * f z
  have hdhol : MDiff d := by
    exact Complex.differentiable_exp.mdifferentiable.comp
      (mdifferentiable_const.mul (mdifferentiable_const.mul mdifferentiable_coe))
  have hghol : MDiff g := hdhol.mul hfhol
  have hgtrans : forall z, g (h +ᵥ z) = g z := by
    intro z
    simp only [g, d, htrans z, UpperHalfPlane.coe_vadd]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hh.ne']
    ring
  have hgper : Periodic (g ∘ UpperHalfPlane.ofComplex) h :=
    UpperHalfPlane.periodic_comp_ofComplex hgtrans
  have hdtendsto : Tendsto d atImInfty (nhds 0) := by
    have hc : 0 < 2 * Real.pi * beta / h :=
      div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hbeta0) hh
    have hnorm : (fun z => norm (d z)) = fun z : UpperHalfPlane =>
        Real.exp (-(2 * Real.pi * beta / h) * z.im) := by
      funext z
      simp [d, Complex.norm_exp, mul_re]
    exact UpperHalfPlane.IsZeroAtImInfty.of_exp_decay
      ⟨_, hc, Asymptotics.IsBigO.of_norm_le fun z ↦ (congrFun hnorm z).le⟩
  have hgzero : IsZeroAtImInfty g := by
    exact hdtendsto.zero_mul_isBoundedUnder_le hfbdd.isBoundedUnder_le
  refine tendsto_zero_of_eq_exp_mul_of_isZeroAtImInfty hh hbeta1 (g := g) ?_ hgper hghol
    hgzero
  intro z
  simp only [g, d, ← mul_assoc, ← Complex.exp_add]
  have he : (2 * Real.pi * beta / h : Real) * -Complex.I * (z : Complex) +
      (2 * Real.pi * beta / h : Real) * Complex.I * (z : Complex) = 0 := by ring
  rw [he, Complex.exp_zero, one_mul]
/-- Bounded quasiperiodicity with an expanding multiplier forces zero near the cusp. -/
private theorem eventually_zero_of_quasiperiodic_norm_gt_one {h : ℝ} {u : ℂ} (hu : 1 < ‖u‖)
    {f : UpperHalfPlane → ℂ} (htrans : ∀ z, f (h +ᵥ z) = u * f z)
    (hfbdd : IsBoundedAtImInfty f) : ∀ᶠ z in atImInfty, f z = 0 := by
  obtain ⟨C, A, hbdd⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hfbdd
  have hp : ∀ n : ℕ, ∀ z, f ((n : ℝ) * h +ᵥ z) = u ^ n * f z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Nat.cast_succ, add_mul, one_mul, add_comm, ← vadd_vadd, htrans, ih, pow_succ]
      ring
  change {z | f z = 0} ∈ atImInfty
  rw [UpperHalfPlane.atImInfty_mem]
  refine ⟨A, fun z hz => ?_⟩
  by_contra hzero
  have hnorm : 0 < ‖f z‖ := norm_pos_iff.mpr hzero
  have hbound (n : ℕ) : ‖u‖ ^ n * ‖f z‖ ≤ C := by
    have hc := hbdd ((n : ℝ) * h +ᵥ z) (by simpa using hz)
    simpa only [hp, norm_mul, norm_pow] using hc
  have ht : Tendsto (fun n : ℕ => ‖u‖ ^ n * ‖f z‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hu).atTop_mul_const hnorm
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_atTop C)).exists
  exact (not_lt_of_ge (hbound n)) hn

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
complex multiplier has a finite cusp limit. A multiplier whose norm is not one forces zero
near the cusp. -/
theorem exists_tendsto_of_quasiperiodic {h : ℝ} (hh : h ≠ 0) {u : ℂ}
    {f : UpperHalfPlane → ℂ} (htrans : ∀ z, f (h +ᵥ z) = u * f z)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    ∃ L : ℂ, Tendsto f atImInfty (nhds L) := by
  by_cases hu : ‖u‖ = 1
  · exact exists_tendsto_of_unit_modulus_quasiperiodic hh hu htrans hfhol hfbdd
  refine ⟨0, ?_⟩
  by_cases hu0 : u = 0
  · have hzero (z : UpperHalfPlane) : f z = 0 := by
      have hz := htrans (-h +ᵥ z)
      simpa [hu0, vadd_vadd] using hz
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun z => (hzero z).symm)
  have hevent : ∀ᶠ z in atImInfty, f z = 0 := by
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hgtinv : 1 < ‖u⁻¹‖ := by
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hu0)).mpr hlt
      apply eventually_zero_of_quasiperiodic_norm_gt_one (h := -h) hgtinv _ hfbdd
      intro z
      have hz := htrans (-h +ᵥ z)
      rw [vadd_vadd, add_neg_cancel, zero_vadd] at hz
      rw [hz, inv_mul_cancel_left₀ hu0]
    · exact eventually_zero_of_quasiperiodic_norm_gt_one hgt htrans hfbdd
  exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hevent)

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
