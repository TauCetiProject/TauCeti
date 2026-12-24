/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Analysis.Meromorphic.Basic
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Finite principal parts of modular Wronskians

At any real period, a periodic component with a meromorphic cusp germ
has normalized derivative iterates with meromorphic cusp germs. The normalized and Serre
determinants agree, so the modular Wronskian also has a finite principal part. Weight-only
slashing gives the same conclusion at every cusp from the transported component hypotheses.

The component germs here are ordinary periodic germs. Shifted or logarithmic expansions
require their own transport hypotheses. No independence or nonvanishing is needed.

## References

* T. Gannon, The theory of vector-valued modular forms for the modular group,
  arXiv:1310.4458v1, p. 7, equation (15) and Lemma 2.2(a).
-/

public noncomputable section

open UpperHalfPlane Derivative Filter Topology Function
open scoped Manifold MatrixGroups ModularForm

namespace TauCeti

/-- The normalized derivative of a periodic function is its cusp Euler derivative,
scaled by the inverse width. At nondifferentiability points both derivatives take value zero. -/
theorem normalizedDerivOfComplex_eq_cuspFunction_deriv {h : ℝ} (hh : h ≠ 0) {f : ℍ → ℂ}
    (hp : Periodic (f ∘ ofComplex) h) (τ : ℍ) :
    normalizedDerivOfComplex f τ = (h : ℂ)⁻¹ *
      Function.Periodic.qParam h τ * deriv (cuspFunction h f) (Function.Periodic.qParam h τ) := by
  have he : (cuspFunction h f ∘ Function.Periodic.qParam h) = f ∘ ofComplex := by
    ext z
    exact Function.Periodic.eq_cuspFunction hh hp z
  have hq := TauCeti.Periodic.hasDerivAt_qParam h (τ : ℂ)
  by_cases hf : DifferentiableAt ℂ (f ∘ ofComplex) (τ : ℂ)
  · have hc := Function.Periodic.differentiableAt_cuspFunction hh hp hf
    have hd := (hc.hasDerivAt.comp (τ : ℂ) hq).deriv
    change deriv (cuspFunction h f ∘ Function.Periodic.qParam h) (τ : ℂ) = _ at hd
    rw [he] at hd
    rw [normalizedDerivOfComplex, hd]
    field_simp [Complex.two_pi_I_ne_zero, hh]
    simp only [cuspFunction]
    ring
  · have hc : ¬ DifferentiableAt ℂ (cuspFunction h f)
        (Function.Periodic.qParam h τ) := by
      intro hc
      apply hf
      rw [← he]
      exact hc.comp (τ : ℂ) hq.differentiableAt
    rw [normalizedDerivOfComplex, deriv_zero_of_not_differentiableAt hf,
      deriv_zero_of_not_differentiableAt hc]
    simp

/-- The normalized derivative preserves the period of any function. -/
theorem periodic_normalizedDerivOfComplex_comp_ofComplex {h : ℝ} {f : ℍ → ℂ}
    (hp : Periodic (f ∘ ofComplex) h) :
    Periodic (normalizedDerivOfComplex f ∘ ofComplex) h := by
  by_cases hh : h = 0
  · subst h
    exact fun z ↦ by simp
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  rw [normalizedDerivOfComplex_eq_cuspFunction_deriv hh hp,
    normalizedDerivOfComplex_eq_cuspFunction_deriv hh hp]
  have hq : Function.Periodic.qParam h ((h +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam h τ := by
    simpa [UpperHalfPlane.coe_vadd, add_comm] using
      (TauCeti.Periodic.periodic_qParam h) (τ : ℂ)
  rw [hq]

/-- The normalized derivative preserves meromorphy of an ordinary periodic cusp germ. -/
theorem meromorphicAt_cuspFunction_normalizedDerivOfComplex {h : ℝ} {f : ℍ → ℂ}
    (hp : Periodic (f ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h f) 0) :
    MeromorphicAt (cuspFunction h (normalizedDerivOfComplex f)) 0 := by
  by_cases hh : 0 < h
  swap
  · exact (MeromorphicAt.const _ _).congr
      ((TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_const_of_nonpos
        (le_of_not_gt hh) (normalizedDerivOfComplex f)).filter_mono nhdsWithin_le_nhds).symm
  have hd : MeromorphicAt (fun q : ℂ ↦ (h : ℂ)⁻¹ * q *
      deriv (cuspFunction h f) q) 0 :=
    ((MeromorphicAt.const (h : ℂ)⁻¹ 0).mul analyticAt_id.meromorphicAt).mul hm.deriv
  apply hd.congr
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hqn
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh
    (mem_ball_zero_iff.mp hqn) hq0
  simp only [cuspFunction]
  rw [Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0]
  simp only [Function.comp_apply]
  rw [normalizedDerivOfComplex_eq_cuspFunction_deriv hh.ne' hp,
    ofComplex_apply_of_im_pos him, Function.Periodic.qParam_right_inv hh.ne' hq0]
  rfl

/-- Every normalized derivative iterate preserves meromorphy of an ordinary periodic cusp germ. -/
theorem meromorphicAt_cuspFunction_iterate_normalizedDerivOfComplex {h : ℝ} {f : ℍ → ℂ}
    (hp : Periodic (f ∘ ofComplex) h)
    (hm : MeromorphicAt (cuspFunction h f) 0) (j : ℕ) :
    MeromorphicAt (cuspFunction h (normalizedDerivOfComplex^[j] f)) 0 := by
  induction j generalizing f with
  | zero => simpa using hm
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (periodic_normalizedDerivOfComplex_comp_ofComplex hp)
      (meromorphicAt_cuspFunction_normalizedDerivOfComplex hp hm)

open scoped BigOperators
open Matrix

/-- A modular Wronskian has a finite principal part when its periodic components do. -/
theorem meromorphicAt_cuspFunction_modularWronskian {s : ℕ} {h : ℝ}
    {F : Fin s → ℍ → ℂ}
    (hp : ∀ i, Periodic (F i ∘ ofComplex) h)
    (hm : ∀ i, MeromorphicAt (cuspFunction h (F i)) 0) (k : ℤ) :
    MeromorphicAt (cuspFunction h (modularWronskian k F)) 0 := by
  by_cases hh : 0 < h
  swap
  · exact (MeromorphicAt.const _ _).congr
      ((TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_const_of_nonpos
        (le_of_not_gt hh) (modularWronskian k F)).filter_mono nhdsWithin_le_nhds).symm
  classical
  have hjet (i j : Fin s) : MeromorphicAt
      (cuspFunction h (normalizedDerivOfComplex^[(j : ℕ)] (F i))) 0 :=
    meromorphicAt_cuspFunction_iterate_normalizedDerivOfComplex (hp i) (hm i) j
  have hdet : MeromorphicAt (fun q : ℂ ↦
      (of fun i j : Fin s ↦ cuspFunction h
        (normalizedDerivOfComplex^[(j : ℕ)] (F i)) q).det) 0 := by
    simp only [Matrix.det_apply']
    apply MeromorphicAt.fun_sum
    intro σ _
    exact (MeromorphicAt.const _ _).mul
      (MeromorphicAt.fun_prod fun i _ ↦ hjet (σ i) i)
  have ha : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ∀ i, AnalyticAt ℂ (cuspFunction h (F i)) q :=
    Filter.eventually_all.mpr (fun i ↦ (hm i).eventually_analyticAt)
  apply hdet.congr
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one), ha] with q hq hqn hqa
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh
    (mem_ball_zero_iff.mp hqn) hq0
  simp only [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq0,
    Function.comp_apply]
  rw [TauCeti.modularWronskian_eq_det_iterate_normalizedDerivOfComplex]
  intro i
  have he : cuspFunction h (F i) ∘ Function.Periodic.qParam h = F i ∘ ofComplex := by
    ext z
    exact Function.Periodic.eq_cuspFunction hh.ne' (hp i) z
  rw [ofComplex_apply_of_im_pos him, ← he]
  have hqA : AnalyticAt ℂ (Function.Periodic.qParam h)
      (Function.Periodic.invQParam h q) := by
    exact ((analyticAt_const.mul analyticAt_id).div analyticAt_const
      (by exact_mod_cast hh.ne')).cexp
  apply AnalyticAt.comp
  · simpa [Function.Periodic.qParam_right_inv hh.ne' hq0] using hqa i
  · exact hqA


/-- The weight-only slash of a modular Wronskian is the Wronskian of the slashed components. -/
theorem modularWronskian_slash_eq {s : ℕ} {F : Fin s → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i)) (k : ℤ) (γ : SL(2, ℤ)) :
    modularWronskian k F ∣[s * (k + s - 1)] γ =
      modularWronskian k (fun i ↦ F i ∣[k] γ) := by
  have hw : ∀ n : ℕ, ∑ j : Fin n, (k + 2 * ((j : ℕ) : ℤ)) = n * (k + n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      push_cast
      ring
  ext τ
  have hcol : (of fun i j : Fin s ↦ serreIter k j (F i ∣[k] γ) τ) =
      of fun i j : Fin s ↦ denom γ τ ^ (-(k + 2 * j)) *
        serreIter k j (F i) (γ • τ) := by
    ext i j
    simp only [of_apply]
    rw [← serreIter_slash (hF i), ModularForm.SL_slash_apply]
    exact mul_comm _ _
  have hdet := Matrix.det_mul_row (fun j : Fin s ↦ denom γ τ ^ (-(k + 2 * j)))
    (of fun i j : Fin s ↦ serreIter k j (F i) (γ • τ))
  simp only [of_apply] at hdet
  rw [ModularForm.SL_slash_apply, modularWronskian_apply, modularWronskian_apply, hcol, hdet,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (denom_ne_zero γ τ).isUnit _,
    Finset.sum_neg_distrib, hw]
  ring

end TauCeti
