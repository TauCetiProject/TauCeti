/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.Basic

/-!
# Blaschke products meromorphic on the plane

Let `(aᵢ)` be a family of points of the upper half-plane with `∑ Im aᵢ / (1 + |aᵢ|²) < ∞`. If
`|aᵢ| → ∞`, the Blaschke product of the `aᵢ` is meromorphic on `ℂ`
(`TauCeti.meromorphic_upperHalfPlaneBlaschkeProduct`): near a point `p`, it is the product of the
finitely many factors with pole `p` and of a Blaschke product that is analytic at `p`.
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace TauCeti

variable {ι : Type*} {a : ι → ℂ}

/-- **A Blaschke product whose zeros tend to infinity is meromorphic on `ℂ`.** -/
theorem meromorphic_upperHalfPlaneBlaschkeProduct (ha : ∀ i, 0 < (a i).im)
    (hs : Summable fun i ↦ (a i).im / (1 + ‖a i‖ ^ 2)) (htop : Tendsto a cofinite (cocompact ℂ)) :
    Meromorphic (upperHalfPlaneBlaschkeProduct a) := fun p ↦ by
  classical
  -- split off the finitely many factors with a pole at `p`
  set s : Set ι := {i | a i = conj p}
  have hsf : s.Finite := tendsto_cofinite_cocompact_iff.1 htop {conj p} isCompact_singleton
  have := hsf.fintype
  have hsub (t : Set ι) : IsClosed (range fun i : t ↦ conj (a i)) :=
    (htop.comp Subtype.val_injective.tendsto_cofinite).isClosed_range_conj_of_cofinite_cocompact
  have hs' : Summable fun i : ↑sᶜ ↦ (a i).im / (1 + ‖a i‖ ^ 2) := hs.subtype _
  have hp : p ∉ range fun i : ↑sᶜ ↦ conj (a i) := by
    rintro ⟨i, hi⟩
    exact i.property (by simp [s, ← hi])
  have hC : AnalyticAt ℂ (upperHalfPlaneBlaschkeProduct fun i : ↑sᶜ ↦ a i) p := by
    refine (differentiableOn_upperHalfPlaneBlaschkeProduct (fun i ↦ ha _) hs').analyticAt
      (isClosed_closure.isOpen_compl.mem_nhds ?_)
    rwa [mem_compl_iff, (hsub sᶜ).closure_eq]
  have hF : MeromorphicAt (fun z ↦ ∏ i : s, upperHalfPlaneBlaschkeFactor (a i) z) p := by
    refine MeromorphicAt.fun_prod fun i _ ↦ ?_
    rw [funext (upperHalfPlaneBlaschkeFactor_def (a i))]
    fun_prop
  refine (hF.mul hC.meromorphicAt).congr ?_
  filter_upwards [nhdsWithin_le_nhds ((hsub sᶜ).isOpen_compl.mem_nhds hp)] with z hz
  have hfin : ∏' i : s, upperHalfPlaneBlaschkeFactor (a i) z =
      ∏ i : s, upperHalfPlaneBlaschkeFactor (a i) z := tprod_fintype _
  rw [Pi.mul_apply, upperHalfPlaneBlaschkeProduct_def, upperHalfPlaneBlaschkeProduct_def, ← hfin]
  refine Multipliable.tprod_mul_tprod_compl (s := s)
    (f := fun i ↦ upperHalfPlaneBlaschkeFactor (a i) z) (.of_finite) ?_
  exact (hasProd_upperHalfPlaneBlaschkeProduct (fun i ↦ ha _) hs'
    (by rwa [(hsub sᶜ).closure_eq])).multipliable

end TauCeti
