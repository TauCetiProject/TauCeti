/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.WeakDeriv.AddHaar
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# The Leibniz rule on the line with an operator-valued factor

Let `F` and `G` be real normed spaces, `G` complete, and let `Φ : ℝ → F →L[ℝ] G` be `C¹` on an
open set `Ω ⊆ ℝ`. If `u : ℝ → F` has the weak derivative `u'` on `Ω`, then `t ↦ Φ t (u t)` has
the weak derivative

`t ↦ Φ t (u' t) + Φ' t (u t)`

on `Ω`, for any additive Haar measure on `ℝ`
(`TauCeti.HasWeakLineDerivOn.contDiffOn_clm_apply_deriv`). No finite-dimensionality is assumed:
`F` and `G` may be infinite-dimensional Hilbert spaces, as for the changes of trivialization of
the operator `∂ₛ + A(s)` over a common domain. The rule in arbitrary dimension of the domain, for
finite-dimensional `F` and `G`, is `TauCeti.HasWeakLineDerivOn.contDiffOn_clm_apply_of_ne_zero`;
its proof expands `Φ` in a basis of `F →L[ℝ] G`, which is not available here.

## Proof

The rule is local (`TauCeti.hasWeakLineDerivOn_iff_locally`), so it suffices to prove it on an
open interval `(a, b)` whose closure lies in `Ω`. There `u` has a continuous representative `v`
on `[a, b]`, which is absolutely continuous with derivative `u'` almost everywhere
(`TauCeti.HasWeakLineDerivOn.absolutelyContinuousOnInterval`,
`TauCeti.HasWeakLineDerivOn.ae_hasDerivAt`). The product `w t = Φ t (v t)` is then absolutely
continuous, as the image of the absolutely continuous pair `(Φ, v)` under the smooth evaluation
map, and has the derivative `g = Φ' v + Φ u'` almost everywhere. The difference of `w` and the
primitive of `g` is absolutely continuous with derivative zero almost everywhere, hence constant
(`AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero`, which holds in every normed
space). So `Φ u` is almost everywhere a constant plus the primitive of `g`, which has the weak
derivative `g` (`TauCeti.hasWeakLineDerivOn_intervalIntegral_left`).

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2011, Corollary 8.10 (the product rule in `W^{1,p}(I)`).
-/

public section

open MeasureTheory Set Filter TopologicalSpace

namespace TauCeti

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [CompleteSpace G] {u u' : ℝ → F} {Φ : ℝ → F →L[ℝ] G}

/-- The fundamental theorem of calculus for `Φ v`, for an absolutely continuous curve `v` with
derivative `v'` almost everywhere and a factor `Φ` that is `C¹` near `[a, b]`: on `[a, b]`, the
curve `Φ v` is a constant plus the primitive of `Φ' v + Φ v'`. -/
private theorem exists_forall_clm_apply_eq_add_intervalIntegral {Ω : Set ℝ} (hΩ : IsOpen Ω)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Ω) (hΦ : ContDiffOn ℝ 1 Φ Ω) {v v' : ℝ → F}
    (hvac : AbsolutelyContinuousOnInterval v a b)
    (hvd : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt v (v' t) t)
    (hgI : IntervalIntegrable (fun t ↦ deriv Φ t (v t) + Φ t (v' t)) volume a b) :
    ∃ C, ∀ t ∈ Icc a b, Φ t (v t) = C + ∫ s in a..t, (deriv Φ s (v s) + Φ s (v' s)) := by
  -- `Φ v` is absolutely continuous on `[a, b]`, as the image of the pair `(Φ, v)`.
  have hwac : AbsolutelyContinuousOnInterval (fun t ↦ Φ t (v t)) a b := by
    have hΦac : AbsolutelyContinuousOnInterval Φ a b :=
      ContDiffOn.absolutelyContinuousOnInterval (hΦ.mono (uIcc_of_le hab.le ▸ hsub))
    exact (hΦac.prodMk hvac).comp_of_contDiffAt (φ := fun q : (F →L[ℝ] G) × F ↦ q.1 q.2)
      fun _ _ ↦ (contDiff_fst.clm_apply contDiff_snd).contDiffAt
  -- `Φ v` minus the primitive has derivative zero almost everywhere, so it is constant.
  have hP0 : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt
      (fun t ↦ Φ t (v t) - ∫ s in a..t, (deriv Φ s (v s) + Φ s (v' s))) 0 t := by
    filter_upwards [hvd, hgI.ae_hasDerivAt_integral, volume.ae_ne a, volume.ae_ne b]
      with t hvt hit hta htb ht
    rw [uIcc_of_le hab.le] at ht
    have htI : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩
    have hΦt : HasDerivAt Φ (deriv Φ t) t :=
      ((hΦ.differentiableOn one_ne_zero t (hsub ht)).differentiableAt
        (hΩ.mem_nhds (hsub ht))).hasDerivAt
    exact ((hΦt.clm_apply (hvt (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self htI))).sub
      (hit (uIcc_of_le hab.le ▸ ht) a left_mem_uIcc)).congr_deriv (sub_self _)
  obtain ⟨C, hC⟩ := (hwac.sub (hgI.absolutelyContinuousOnInterval_intervalIntegral'
    left_mem_uIcc)).const_of_ae_hasDerivAt_zero hP0
  refine ⟨C, fun t ht ↦ ?_⟩
  have hCt := hC t (uIcc_of_le hab.le ▸ ht)
  rw [Pi.sub_apply, sub_eq_iff_eq_add] at hCt
  rw [hCt, add_comm]

/-- The Leibniz rule with a `C¹` operator-valued factor on a bounded open interval whose closure
lies in the open set on which the factor is `C¹`. -/
private theorem HasWeakLineDerivOn.contDiffOn_clm_apply_deriv_Ioo {Ω : Set ℝ} (hΩ : IsOpen Ω)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Ω)
    (h : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u u' 1)
    (hu' : IntegrableOn u' (Ioo a b)) (hΦ : ContDiffOn ℝ 1 Φ Ω) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ Φ t (u t))
      (fun t ↦ Φ t (u' t) + deriv Φ t (u t)) 1 := by
  have := h.completeSpace
  obtain ⟨v, hv, hae⟩ := h.exists_continuousOn_ae_eq hu'
  have hΦc : ContinuousOn Φ (Icc a b) := hΦ.continuousOn.mono hsub
  -- The candidate derivative `g = Φ' v + Φ u'` of `Φ v` is integrable on `(a, b)`.
  set g : ℝ → G := fun t ↦ deriv Φ t (v t) + Φ t (u' t) with hg
  have hgi : IntegrableOn g (Ioo a b) := by
    refine Integrable.add ((((hΦ.continuousOn_deriv_of_isOpen hΩ le_rfl).mono hsub).clm_apply
      hv).integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦc
    exact (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).integrable_of_bilin_of_bdd_left C
      ((hΦc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht ↦
        hC t (Ioo_subset_Icc_self ht))) hu'
  obtain ⟨C, hC⟩ := exists_forall_clm_apply_eq_add_intervalIntegral hΩ hab hsub hΦ
    (h.absolutelyContinuousOnInterval hu' hv hae hab.le)
    (h.ae_hasDerivAt (hv.mono Ioo_subset_Icc_self) hae hab.le)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hgi)
  -- Hence `Φ u` is almost everywhere a constant plus the primitive of `g`.
  have hprim := ((hasWeakLineDerivOn_const (μ := volume) (Ω := ⟨Ioo a b, isOpen_Ioo⟩) (v := 1)
    C).add (hasWeakLineDerivOn_intervalIntegral_left hgi)).congr_ae_deriv
      (EventuallyEq.of_eq (zero_add g))
  refine (hprim.congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
    simp only [Pi.add_apply, ht, hC t (Ioo_subset_Icc_self htI), hg]
  · filter_upwards [hae] with t ht
    simp only [hg, ht, add_comm]

/-- **The Leibniz rule on the line with a `C¹` operator-valued factor.** If `u'` is the weak
derivative of `u : ℝ → F` on the open set `Ω ⊆ ℝ` and `Φ : ℝ → F →L[ℝ] G` is `C¹` on `Ω`, then
`t ↦ Φ t (u t)` has the weak derivative `t ↦ Φ t (u' t) + Φ' t (u t)` on `Ω`, for an additive
Haar measure. The spaces `F` and `G` need not be finite-dimensional. -/
theorem HasWeakLineDerivOn.contDiffOn_clm_apply_deriv {μ : Measure ℝ} [μ.IsAddHaarMeasure]
    {Ω : Opens ℝ} (h : HasWeakLineDerivOn μ Ω u u' 1) (hΦ : ContDiffOn ℝ 1 Φ Ω) :
    HasWeakLineDerivOn μ Ω (fun t ↦ Φ t (u t)) (fun t ↦ Φ t (u' t) + deriv Φ t (u t)) 1 := by
  rw [hasWeakLineDerivOn_iff_of_isAddHaarMeasure μ volume] at h ⊢
  refine hasWeakLineDerivOn_iff_locally.2 fun x hx ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  have hsub : Icc (x - ε / 2) (x + ε / 2) ⊆ Ω := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨⟨Ioo (x - ε / 2) (x + ε / 2), isOpen_Ioo⟩, ⟨by linarith, by linarith⟩, ?_⟩
  exact contDiffOn_clm_apply_deriv_Ioo Ω.isOpen (by linarith) hsub
    (h.mono (Ω' := ⟨Ioo _ _, isOpen_Ioo⟩) (Ioo_subset_Icc_self.trans hsub))
    ((h.locallyIntegrableOn_deriv.integrableOn_compact_subset hsub isCompact_Icc).mono_set
      Ioo_subset_Icc_self) hΦ

end TauCeti
