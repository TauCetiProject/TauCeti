/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct
public import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.Meromorphic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Topology.CofiniteCocompact

/-!
# Blaschke products as inner functions

Let `(aᵢ)` be a family of points of the upper half-plane with
`∑ Im aᵢ / (1 + |aᵢ|²) < ∞`, and let `B` be its Blaschke product. If almost no real point is an
accumulation point of the `aᵢ`, then `B` is inner
(`TauCeti.isUpperHalfPlaneInner_upperHalfPlaneBlaschkeProduct`). If `|aᵢ| → ∞`, then `B` is
meromorphic on `ℂ` (`TauCeti.meromorphic_upperHalfPlaneBlaschkeProduct`), so it is meromorphic inner
(`TauCeti.isMeromorphicInner_upperHalfPlaneBlaschkeProduct`), and so is `α e^{icz} B(z)` for
`|α| = 1` and `c ≥ 0`
(`TauCeti.isMeromorphicInner_const_mul_cexp_mul_blaschkeProduct`). This is the converse of
`TauCeti.IsMeromorphicInner.exists_eqOn_const_mul_cexp_mul_blaschkeProduct`.

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter II.
* A. Poltoratski, *Pointwise convergence of the non-linear Fourier transform*, Ann. of Math. (2)
  199 (2024), 741–793.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {ι : Type*} {a : ι → ℂ}

/-- The conjugates of points that tend to infinity form a closed set. -/
theorem isClosed_range_conj_of_tendsto_cofinite_cocompact
    (htop : Tendsto a cofinite (cocompact ℂ)) :
    IsClosed (range fun i ↦ conj (a i)) :=
  (conjCLE.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp
    htop).isClosed_range_of_cofinite_cocompact

/-- If the non-real points `aᵢ` tend to infinity, no real point is in the closure of their
conjugates. -/
theorem ofReal_notMem_closure_range_conj_of_tendsto_cofinite_cocompact (ha : ∀ i, (a i).im ≠ 0)
    (htop : Tendsto a cofinite (cocompact ℂ)) (x : ℝ) :
    (x : ℂ) ∉ closure (range fun i ↦ conj (a i)) := by
  rw [(isClosed_range_conj_of_tendsto_cofinite_cocompact htop).closure_eq]
  rintro ⟨i, hi⟩
  exact ha i (by simpa using congrArg im hi)

variable (ha : ∀ i, 0 < (a i).im)
  (hs : Summable fun i ↦ (a i).im / (1 + ‖a i‖ ^ 2))

include ha hs

/-- **A Blaschke product is inner** if almost no real point is in the closure of its poles, or
equivalently is an accumulation point of its zeros. -/
theorem isUpperHalfPlaneInner_upperHalfPlaneBlaschkeProduct
    (h : ∀ᵐ x : ℝ, (x : ℂ) ∉ closure (range fun i ↦ conj (a i))) :
    IsUpperHalfPlaneInner (upperHalfPlaneBlaschkeProduct a) := by
  have hd := differentiableOn_upperHalfPlaneBlaschkeProduct ha hs
  refine (hd.mono fun z hz ↦ notMem_closure_range_conj_of_im_nonneg (fun i ↦ (ha i).le) hz
    ).isUpperHalfPlaneInner_of_ae_continuousWithinAt (S := 1)
    (fun z hz ↦ norm_upperHalfPlaneBlaschkeProduct_le_one ha (le_of_lt hz)) (h.mono fun x hx ↦ ?_)
  exact ⟨(hd.differentiableAt
    (isClosed_closure.isOpen_compl.mem_nhds hx)).continuousAt.continuousWithinAt,
      norm_upperHalfPlaneBlaschkeProduct_ofReal ha x⟩

variable (htop : Tendsto a cofinite (cocompact ℂ))

include htop

/-- **A Blaschke product whose zeros tend to infinity is meromorphic on `ℂ`**, with poles at the
conjugates of its zeros. -/
theorem meromorphic_upperHalfPlaneBlaschkeProduct :
    Meromorphic (upperHalfPlaneBlaschkeProduct a) := fun p ↦ by
  classical
  -- split off the finitely many factors with a pole at `p`
  set s : Set ι := {i | a i = conj p}
  have hsf : s.Finite := tendsto_cofinite_cocompact_iff.1 htop {conj p} isCompact_singleton
  have := hsf.fintype
  have hsub (t : Set ι) : IsClosed (range fun i : t ↦ conj (a i)) :=
    isClosed_range_conj_of_tendsto_cofinite_cocompact
      (htop.comp Subtype.val_injective.tendsto_cofinite)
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

/-- **A Blaschke product whose zeros tend to infinity is meromorphic inner.** -/
theorem isMeromorphicInner_upperHalfPlaneBlaschkeProduct :
    IsMeromorphicInner (upperHalfPlaneBlaschkeProduct a) := by
  refine (isUpperHalfPlaneInner_upperHalfPlaneBlaschkeProduct ha hs
    (.of_forall ?_)).isMeromorphicInner (meromorphic_upperHalfPlaneBlaschkeProduct ha hs htop)
  exact ofReal_notMem_closure_range_conj_of_tendsto_cofinite_cocompact (fun i ↦ (ha i).ne') htop

/-- For `|α| = 1`, `c ≥ 0` and a Blaschke product `B` whose zeros tend to infinity, `α e^{icz} B(z)`
is meromorphic inner. -/
theorem isMeromorphicInner_const_mul_cexp_mul_blaschkeProduct {α : ℂ} (hα : ‖α‖ = 1) {c : ℝ}
    (hc : 0 ≤ c) :
    IsMeromorphicInner fun z ↦ α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z :=
  ((isMeromorphicInner_const_iff.2 hα).mul (isMeromorphicInner_cexp_iff.2 hc)).mul
    (isMeromorphicInner_upperHalfPlaneBlaschkeProduct ha hs htop)

end TauCeti
