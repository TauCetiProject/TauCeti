/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Rescale
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv
import TauCeti.Analysis.Contour.Argument.Principle

/-!
# Exponential factors at a puncture

For a meromorphic function `f`, the factor `exp (f z)` is meromorphic exactly when the
principal part of `f` vanishes. In particular no power of the local coordinate regularizes
`exp (1 / z)` at zero.

For a change of frame by this factor, the ratio at `q z` and `z` can still be meromorphic.
This happens precisely when every negative Laurent exponent of `f` with nonzero coefficient
satisfies `q ^ n = 1`. For an infinite-order dilation this rules out every pole.
-/

public section

open Filter Topology TauCeti

/-- The exponential of a meromorphic function is meromorphic precisely when its
singularity is removable. The value assigned at the centre plays no role. -/
theorem MeromorphicAt.cexp_iff {f : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt f a) :
    MeromorphicAt (fun z ↦ Complex.exp (f z)) a ↔ 0 ≤ meromorphicOrderAt f a := by
  constructor
  · intro he
    have hlog : _root_.logDeriv (fun z ↦ Complex.exp (f z)) =ᶠ[𝓝[≠] a] deriv f := by
      filter_upwards [hf.eventually_analyticAt] with z hz
      exact logDeriv_cexp hz.differentiableAt
    have h := Contour.neg_one_le_meromorphicOrderAt_logDeriv he
    rw [meromorphicOrderAt_congr hlog] at h
    by_contra! hneg
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hneg)
    rw [← hn] at hneg
    have hn' : n < 0 := by exact_mod_cast hneg
    rw [meromorphicOrderAt_deriv_eq_sub_one (by exact_mod_cast hn'.ne) hn.symm] at h
    have : -1 ≤ n - 1 := by exact WithTop.coe_le_coe.mp h
    omega
  · intro h
    obtain ⟨g, hg, he⟩ := hf.meromorphicOrderAt_nonneg_iff.mp h
    exact (analyticAt_cexp.comp hg).meromorphicAt.congr (he.fun_comp Complex.exp).symm

/-- The exponential of a simple reciprocal has an essential singularity at zero. -/
theorem Complex.not_meromorphicAt_exp_one_div :
    ¬ MeromorphicAt (fun z : ℂ ↦ Complex.exp (1 / z)) 0 := by
  have h := (analyticAt_id.meromorphicAt.inv.cexp_iff (a := (0 : ℂ)))
  rw [meromorphicOrderAt_inv, meromorphicOrderAt_id] at h
  simpa only [one_div, Pi.inv_def, id_eq] using mt h.mp
    (not_le.mpr (WithTop.coe_lt_coe.mpr (show (-1 : ℤ) < 0 by decide)))

namespace TauCeti.meromorphicGerms

/-- The exponential shift ratio is meromorphic exactly when the additive difference
has no pole. -/
theorem meromorphicAt_cexp_rescale_div_iff_order (q : ℂˣ) {f : ℂ → ℂ}
    (hf : MeromorphicAt f 0) :
    MeromorphicAt (fun z ↦ Complex.exp (f (q * z)) / Complex.exp (f z)) 0 ↔
      0 ≤ order (rescale q (mk f hf) - mk f hf) := by
  have hq : MeromorphicAt (fun z ↦ f (q * z)) 0 :=
    MeromorphicAt.comp_analyticAt (f := f) (g := fun z : ℂ ↦ (q : ℂ) * z)
      (by simpa using hf) (by fun_prop)
  have he : mk _ (hq.sub hf) = rescale q (mk f hf) - mk f hf := by
    rw [rescale_mk]
    exact mk_sub hq hf
  simp only [← Complex.exp_sub]
  refine (hq.sub hf).cexp_iff.trans ?_
  rw [← order_mk _ (hq.sub hf), he]

/-- The shift ratio `exp (f (q * z)) / exp (f z)` is meromorphic at zero precisely when
every negative exponent `n` with nonzero Laurent coefficient in `f` satisfies `q ^ n = 1`. -/
theorem meromorphicAt_cexp_rescale_div_iff (q : ℂˣ) {f : ℂ → ℂ} (hf : MeromorphicAt f 0) :
    MeromorphicAt (fun z ↦ Complex.exp (f (q * z)) / Complex.exp (f z)) 0 ↔
      ∀ n : ℤ, n < 0 → (laurentSeries 0 (mk f hf)).coeff n ≠ 0 → q ^ n = 1 := by
  rw [meromorphicAt_cexp_rescale_div_iff_order q hf, order_rescale_sub_nonneg_iff]

/-- At infinite order, a meromorphic exponential shift ratio forces the exponential
factor itself to be meromorphic. -/
theorem meromorphicAt_cexp_rescale_div_iff_of_not_isOfFinOrder {q : ℂˣ}
    (hq : ¬ IsOfFinOrder q) {f : ℂ → ℂ} (hf : MeromorphicAt f 0) :
    MeromorphicAt (fun z ↦ Complex.exp (f (q * z)) / Complex.exp (f z)) 0 ↔
      MeromorphicAt (fun z ↦ Complex.exp (f z)) 0 := by
  rw [meromorphicAt_cexp_rescale_div_iff_order q hf,
    order_rescale_sub_nonneg_iff_of_not_isOfFinOrder hq, order_mk, hf.cexp_iff]

end TauCeti.meromorphicGerms
