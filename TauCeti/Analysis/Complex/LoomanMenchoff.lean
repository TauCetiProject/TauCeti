/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.LineDeriv.Increment
public import TauCeti.Analysis.Complex.HasPrimitives.Basic
import TauCeti.Analysis.Complex.Conformal.Morera
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Localization for the Looman–Menchoff theorem

If a continuous function with the specified directional derivatives fails to be holomorphic,
there is an open rectangle compactly contained in the domain on which two things happen.

* Increments from every nonanalytic point obey common linear bounds in the given directions.
* Some nondegenerate subrectangle has nonzero boundary integral.

For the Looman–Menchoff argument take the directions to be the real and imaginary axes.
The Cauchy–Riemann equations enter only later, in ruling out the second property by
estimating boundary integrals. Analyticity at a point expresses holomorphy on a neighborhood,
so the exceptional set is relatively closed even without any regularity of the partials.

This is the local Baire and Morera reduction in the argument of J. D. Gray and S. A. Morris,
*When Is a Function That Satisfies the Cauchy–Riemann Equations Analytic?*,
Amer. Math. Monthly 85 (1978), Theorem 3 (p. 247) and Appendix (pp. 252–254).
-/

public section

open Complex Set Topology

namespace IsOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℂ → E} {U D : Set ℂ}

/-- Failure of holomorphy forces a nonzero positively oriented rectangle integral
inside a box where the directional estimates hold uniformly. The estimates apply even
on the boundary of the box and allow the second endpoint anywhere in the domain. -/
theorem exists_rectangle_wedgeIntegral_add_ne_zero_of_not_differentiableOn
    (hU : IsOpen U) (hf : ContinuousOn f U) (hD : D.Finite)
    (hd : ∀ x ∈ U, ¬ AnalyticAt ℂ f x → ∀ v ∈ D, LineDifferentiableAt ℝ f x v)
    (hbad : ¬ DifferentiableOn ℂ f U) :
    ∃ (n : ℕ) (a b c d : ℝ), 0 < n ∧ Icc a b ×ℂ Icc c d ⊆ U ∧
      (∀ x ∈ Icc a b ×ℂ Icc c d, ¬ AnalyticAt ℂ f x →
        ∀ v ∈ D, ∀ t : ℝ, |t| ≤ (n : ℝ)⁻¹ → x + t • v ∈ U →
          ‖f (x + t • v) - f x‖ ≤ n * |t|) ∧
      ∃ z w : ℂ, z.re < w.re ∧ z.im < w.im ∧ Rectangle z w ⊆ Ioo a b ×ℂ Ioo c d ∧
        wedgeIntegral z w f + wedgeIntegral w z f ≠ 0 := by
  let S := U ∩ {x | AnalyticAt ℂ f x}ᶜ
  have hS : S.Nonempty :=
    Set.nonempty_of_not_subset (mt (Complex.analyticOnNhd_iff_differentiableOn hU).mp hbad)
  have hloc : IsLocallyClosed S :=
    hU.isLocallyClosed.inter (isOpen_analyticAt ℂ f).isClosed_compl.isLocallyClosed
  let : LocallyCompactSpace S := hloc.locallyCompactSpace
  obtain ⟨n, V, hn, hV, ⟨x, hx, hxV⟩, hbound⟩ :=
    hf.exists_open_norm_sub_le_mul_of_lineDifferentiableWithinAt (𝕜 := ℝ) hU inter_subset_left hS hD
      (fun y hy v hv => (hd y hy.1 hy.2 v hv).lineDifferentiableWithinAt)
  -- Shrink the ambient patch in product coordinates, retaining the bad point inside.
  have hcoord (y : ℂ) : equivRealProdCLM.symm (y.re, y.im) = y := by
    rw [equivRealProdCLM_symm_apply, re_add_im]
  have hp : equivRealProdCLM.symm ⁻¹' (U ∩ V) ∈ 𝓝 (x.re, x.im) :=
    equivRealProdCLM.symm.continuous.continuousAt.preimage_mem_nhds (by
      rw [hcoord]
      exact (hU.inter hV).mem_nhds ⟨hx.1, hxV⟩)
  obtain ⟨A, hA, B, hB, hbox⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨a, b, _, hab, ha⟩ := exists_Icc_mem_subset_of_mem_nhds hA
  obtain ⟨c, d, _, hcd, hc⟩ := exists_Icc_mem_subset_of_mem_nhds hB
  have hclosed : Icc a b ×ℂ Icc c d ⊆ U ∩ V := by
    intro y hy
    simpa only [mem_preimage, hcoord] using hbox (a := (y.re, y.im)) ⟨ha hy.1, hc hy.2⟩
  refine ⟨n, a, b, c, d, hn, hclosed.trans inter_subset_left, ?_, ?_⟩
  · intro y hy hna
    simpa only [Real.norm_eq_abs] using
      hbound y ⟨⟨(hclosed hy).1, hna⟩, (hclosed hy).2⟩
  · rw [← mem_interior_iff_mem_nhds, interior_Icc] at hab hcd
    have hopen : IsOpen (Ioo a b ×ℂ Ioo c d) := isOpen_Ioo.reProdIm isOpen_Ioo
    have hsub : Ioo a b ×ℂ Ioo c d ⊆ U :=
      fun y hy => (hclosed ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩).1
    by_contra! hzero
    have hcons := TauCeti.isConservativeOn_iff_wedgeIntegral_add_eq_zero.mpr hzero
    exact hx.2 ((TauCeti.morera hopen (hf.mono hsub) hcons).analyticAt (hopen.mem_nhds ⟨hab, hcd⟩))

end IsOpen
