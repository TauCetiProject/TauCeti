/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction.Branch
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-!
# The degree of a rational map of the Riemann sphere

A rational function `r = P / Q` over `ℂ`, with `P` and `Q` coprime and `Q` monic (Mathlib's
`RatFunc.num` and `RatFunc.denom`), is a holomorphic map of the Riemann sphere
(`TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv`). Its degree is the larger of the degrees
`p` of `P` and `q` of `Q` (`TauCeti.RiemannSurface.degree_ratFuncEquiv`).

The degree is the sum of the local multiplicities over the fibre of `∞`. The finite points of this
fibre are the roots of `Q`, each with local multiplicity its multiplicity as a root of `Q`, so they
contribute `q`, since `ℂ` is algebraically closed. The point `∞` lies in the fibre exactly when
`p > q`, with local multiplicity `p - q`. In all cases the sum is `max p q`. For a constant `r`
both sides are `0`.

As a holomorphic map, a rational map of the sphere is also smooth for the underlying real
structure (`TauCeti.RiemannSurface.contMDiff_ratFuncEquiv`).

## Main results

* `TauCeti.RiemannSurface.degree_ratFuncEquiv`: the degree of the rational map of `r` is
  `max (deg r.num) (deg r.denom)`.
* `TauCeti.RiemannSurface.contMDiff_ratFuncEquiv`: a rational map of the sphere is smooth as a map
  of real manifolds.

## References

* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter II §4 (the degree of a rational map of the sphere).
-/

public section

open Polynomial Set
open scoped OnePoint Manifold

namespace TauCeti.RiemannSurface

open MeromorphicFunction FiniteHolomorphicMap

/-- **The degree of a rational map of the Riemann sphere** is the larger of the degrees of the
numerator and the denominator of the rational function. -/
@[simp]
theorem degree_ratFuncEquiv (r : RatFunc ℂ) :
    degree (ratFuncEquiv r) = max r.num.natDegree r.denom.natDegree := by
  classical
  by_cases hr : r ∈ range (algebraMap ℂ (RatFunc ℂ))
  · obtain ⟨c, rfl⟩ := hr
    have hfib (y : OnePoint ℂ) :
        fiberMultiplicitySum (ratFuncEquiv (algebraMap ℂ (RatFunc ℂ) c)) y = 0 := by
      rw [fiberMultiplicitySum_def]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      rw [AlgEquiv.commutes, coe_algebraMap, localMultiplicity_const]
    have h0 : degree (ratFuncEquiv (algebraMap ℂ (RatFunc ℂ) c)) = 0 := by
      simp only [degree_def, hfib, ciSup_const]
    rw [h0, RatFunc.algebraMap_eq_C, RatFunc.num_C, RatFunc.denom_C]
    simp
  set f := sphereRatFunc hr
  -- The degree is the multiplicity sum over the fibre of `∞`: the roots of the denominator,
  -- and `∞` itself when the numerator has the larger degree.
  have hS : {z : ℂ | r.denom.IsRoot z} = ↑r.denom.roots.toFinset := by
    ext z
    simp [r.denom_ne_zero]
  have hpoles : ∑ᶠ z ∈ {z : ℂ | r.denom.IsRoot z}, localMultiplicity (ratFuncEquiv r) z =
      r.denom.natDegree := by
    rw [hS, finsum_mem_coe_finset, ← IsAlgClosed.card_roots_eq_natDegree,
      ← Multiset.toFinset_sum_count_eq]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [count_roots, localMultiplicity_ratFuncEquiv_coe_of_isRoot]
    simpa [r.denom_ne_zero] using hz
  have hfinite : {z : ℂ | r.denom.IsRoot z}.Finite := hS ▸ Finset.finite_toSet _
  rw [← coe_sphereRatFunc hr,
    ← fiberMultiplicitySum_eq_degree f.holomorphic f.not_eventuallyConst ∞,
    fiberMultiplicitySum_def]
  have hfib : ⇑f ⁻¹' {∞} = (if 0 < r.intDegree then {∞} else ∅) ∪
      (fun z : ℂ ↦ (z : OnePoint ℂ)) '' {z | r.denom.IsRoot z} := by
    ext x
    induction x using OnePoint.rec with
    | infty => split_ifs with h <;> simp [f, ratFuncEquiv_apply_infty_eq_infty_iff, h]
    | coe z => simp [f, ratFuncEquiv_apply_coe_eq_infty_iff]
  have himage : ∑ᶠ x ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' {z | r.denom.IsRoot z},
      localMultiplicity f x = r.denom.natDegree := by
    rw [finsum_mem_image OnePoint.coe_injective.injOn, ← hpoles, coe_sphereRatFunc]
  have hdeg : r.intDegree = r.num.natDegree - r.denom.natDegree := by rw [RatFunc.intDegree]
  rw [hfib]
  split_ifs with h
  · rw [finsum_mem_union (by simp) (finite_singleton _) (hfinite.image _), himage,
      finsum_mem_singleton, coe_sphereRatFunc,
      localMultiplicity_ratFuncEquiv_infty_of_intDegree_ne_zero h.ne']
    omega
  · rw [empty_union, himage]
    omega

/-- A rational map of the Riemann sphere is smooth as a map of real manifolds. -/
theorem contMDiff_ratFuncEquiv (r : RatFunc ℂ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (⊤ : ℕ∞) (ratFuncEquiv r) := by
  simpa only [modelWithCornersSelf_restrictScalars] using
    ((ratFuncEquiv r).mdifferentiable.contMDiff (n := (⊤ : ℕ∞))).restrictScalars ℝ

end TauCeti.RiemannSurface
