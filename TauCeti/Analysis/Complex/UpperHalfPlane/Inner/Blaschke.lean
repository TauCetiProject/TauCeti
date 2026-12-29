/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct
public import TauCeti.Analysis.Complex.UpperHalfPlane.Inner.Meromorphic
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.BlaschkeProduct.Meromorphic

/-!
# Blaschke products as inner functions

Let `(aᵢ)` be a family of points of the upper half-plane with
`∑ Im aᵢ / (1 + |aᵢ|²) < ∞`, and let `B` be its Blaschke product. If almost no real point is an
accumulation point of the `aᵢ`, then `B` is inner
(`TauCeti.isUpperHalfPlaneInner_upperHalfPlaneBlaschkeProduct`). If `|aᵢ| → ∞`, then `B` is
meromorphic on `ℂ` (`TauCeti.meromorphic_upperHalfPlaneBlaschkeProduct`), so it is meromorphic inner
(`TauCeti.isMeromorphicInner_upperHalfPlaneBlaschkeProduct`), and so is `α e^{icz} B(z)` for
`|α| = 1` and `c ≥ 0`
(`TauCeti.isMeromorphicInner_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct`). This is the
converse of
`TauCeti.IsMeromorphicInner.exists_eqOn_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct`.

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

/-- **A Blaschke product whose zeros tend to infinity is meromorphic inner.** -/
theorem isMeromorphicInner_upperHalfPlaneBlaschkeProduct :
    IsMeromorphicInner (upperHalfPlaneBlaschkeProduct a) := by
  refine (isUpperHalfPlaneInner_upperHalfPlaneBlaschkeProduct ha hs
    (.of_forall ?_)).isMeromorphicInner (meromorphic_upperHalfPlaneBlaschkeProduct ha hs htop)
  exact ofReal_notMem_closure_range_conj_of_tendsto_cofinite_cocompact (fun i ↦ (ha i).ne') htop

/-- For `|α| = 1`, `c ≥ 0` and a Blaschke product `B` whose zeros tend to infinity, `α e^{icz} B(z)`
is meromorphic inner. -/
theorem isMeromorphicInner_const_mul_cexp_mul_upperHalfPlaneBlaschkeProduct {α : ℂ}
    (hα : ‖α‖ = 1) {c : ℝ} (hc : 0 ≤ c) :
    IsMeromorphicInner fun z ↦ α * cexp (I * c * z) * upperHalfPlaneBlaschkeProduct a z :=
  ((isMeromorphicInner_const_iff.2 hα).mul (isMeromorphicInner_cexp_iff.2 hc)).mul
    (isMeromorphicInner_upperHalfPlaneBlaschkeProduct ha hs htop)

end TauCeti
