/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Analysis.Meromorphic.Basic
public import TauCeti.NumberTheory.ModularForms.Derivative.Wronskian.Basic
import TauCeti.NumberTheory.ModularForms.Derivative.Basic
import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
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

open UpperHalfPlane Derivative Filter Topology Function Matrix
open scoped BigOperators

namespace TauCeti

/-- A modular Wronskian of any complex weight has a finite principal part when its periodic
components do. -/
theorem meromorphicAt_cuspFunction_modularWronskian {s : ℕ} {h : ℝ}
    {F : Fin s → ℍ → ℂ}
    (hp : ∀ i, Periodic (F i ∘ ofComplex) h)
    (hm : ∀ i, MeromorphicAt (cuspFunction h (F i)) 0) (k : ℂ) :
    MeromorphicAt (cuspFunction h (modularWronskian k F)) 0 := by
  rcases le_or_gt h 0 with hh | hh
  · exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_of_nonpos hh
  classical
  have hjet (i j : Fin s) : MeromorphicAt
      (cuspFunction h (normalizedDerivOfComplex^[(j : ℕ)] (F i))) 0 :=
    TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_iterate_normalizedDerivOfComplex
      (hp i) (hm i) j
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
  simp only [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq0]
  rw [TauCeti.modularWronskian_eq_det_iterate_normalizedDerivOfComplex]
  intro i
  have he : cuspFunction h (F i) ∘ Function.Periodic.qParam h = F i ∘ ofComplex := by
    ext z
    simpa only [_root_.UpperHalfPlane.cuspFunction, Function.comp_apply] using
      Function.Periodic.eq_cuspFunction hh.ne' (hp i) z
  rw [ofComplex_apply_of_im_pos him, ← he]
  refine AnalyticAt.comp ?_ (Function.Periodic.differentiable_qParam.analyticAt _)
  simpa only [Function.Periodic.qParam_right_inv hh.ne' hq0] using hqa i

end TauCeti
