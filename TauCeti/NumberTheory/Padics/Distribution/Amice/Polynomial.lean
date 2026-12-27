/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Mahler
public import TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic.Topology
public import TauCeti.NumberTheory.Padics.MahlerBasis.Polynomial

/-!
# Density of polynomial functions in the analytic stages

Let `E` be a complete ultrametric normed `ℤ_p`-module with contractive action which is also a
`ℚ_p`-vector space. The `E`-valued polynomial functions on `ℤ_p`
(`TauCeti.ContinuousMap.polynomialFunctions ℤ_[p] E`, the span of the monomials `x ↦ xᵏ • a`) are
analytic on the discs of every level `h`, and their coefficient vectors are dense in the analytic
stage `LA_h(E)`.
This is the one-variable case of the density of polynomials among locally analytic functions.

The proof reads Amice's theorem through Mahler coordinates. A continuous function is a polynomial
function exactly when only finitely many of its Mahler coefficients are nonzero
(`TauCeti.PadicInt.mem_polynomialFunctions_iff_eventually_mahlerEquiv_eq_zero`). The Mahler
coefficients of the function defined by `c ∈ LA_h(E)` are `⌊n / pʰ⌋!` times the Amice
coordinates of `c` (`TauCeti.AnalyticStage.mahlerEquiv_eval`), and these factorials act
invertibly on `E`. So `c` defines a polynomial function exactly when its Amice coordinates are
eventually zero. Amice's isometry `TauCeti.AnalyticStage.amiceEquiv : C₀(ℕ, E) ≃ₗᵢ LA_h(E)`
carries the dense set of finitely supported null sequences onto these vectors, which are
therefore dense. The density is for the Gauss norm of the stage, which bounds the supremum norm
of the functions.

Since every locally analytic function lies in some stage and the stages map continuously into
`LA(ℤ_p, E)`, the polynomial functions are also dense in `LA(ℤ_p, E)` for its inductive limit
topology.

## Main results

* `TauCeti.AnalyticStage.eval_mem_polynomialFunctions_iff`: a coefficient vector defines a
  polynomial function exactly when its Amice coordinates are eventually zero.
* `TauCeti.AnalyticStage.polynomialFunctions_subset_range_eval`: every polynomial function is
  analytic on the discs of every level.
* `TauCeti.AnalyticStage.dense_setOf_eval_mem_polynomialFunctions`: the coefficient vectors of
  polynomial functions are dense in every analytic stage.
* `TauCeti.LocallyAnalytic.dense_setOf_eval_mem_polynomialFunctions`: the polynomial functions are
  dense in the locally analytic functions.

## References

* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180.
* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.4.
-/

public section

open Filter Topology Nat PadicInt TauCeti.PadicInt
open scoped ZeroAtInfty

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti.AnalyticStage

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E] [Module ℚ_[p] E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]
  {h : ℕ}

/-- A coefficient vector `c ∈ LA_h(E)` defines a polynomial function exactly when its Amice
coordinates are eventually zero, that is, when `c` is a finite combination of Amice's
polynomials `e_{h,n}(x) = ⌊n / pʰ⌋! (x choose n)`. -/
theorem eval_mem_polynomialFunctions_iff (c : AnalyticStage p h E) :
    eval S c ∈ ContinuousMap.polynomialFunctions ℤ_[p] E ↔
      ∀ᶠ n in atTop, (amiceEquiv p h S).symm c n = 0 := by
  rw [mem_polynomialFunctions_iff_eventually_mahlerEquiv_eq_zero]
  refine eventually_congr (.of_forall fun n ↦ ?_)
  simp [amiceEquiv_symm_apply, factorial_ne_zero]

/-- Every polynomial function on `ℤ_p` is analytic on the discs of every level `h`: it is the
evaluation of a coefficient vector in `LA_h(E)`. -/
theorem polynomialFunctions_subset_range_eval :
    (ContinuousMap.polynomialFunctions ℤ_[p] E : Set C(ℤ_[p], E)) ⊆
      Set.range (eval (p := p) (h := h) S) := by
  intro f hf
  rw [SetLike.mem_coe, mem_polynomialFunctions_iff_eventually_mahlerEquiv_eq_zero] at hf
  rw [mem_range_eval_iff]
  exact tendsto_const_nhds.congr' (hf.mono fun n hn ↦ by simp [hn])

/-- **Density of polynomials in an analytic stage.** The coefficient vectors in `LA_h(E)` of the
polynomial functions on `ℤ_p` are dense in `LA_h(E)` for its Gauss norm. -/
theorem dense_setOf_eval_mem_polynomialFunctions :
    Dense {c : AnalyticStage p h E | eval S c ∈ ContinuousMap.polynomialFunctions ℤ_[p] E} := by
  refine ((amiceEquiv p h S (E := E)).surjective.denseRange.dense_image
    (amiceEquiv p h S).continuous ZeroAtInftyContinuousMap.dense_setOf_finite_support).mono ?_
  rintro _ ⟨d, hd, rfl⟩
  refine (eval_mem_polynomialFunctions_iff S _).mpr ?_
  rw [LinearIsometryEquiv.symm_apply_apply, ← Nat.cofinite_eq_atTop]
  exact eventually_cofinite.mpr hd

end TauCeti.AnalyticStage

namespace TauCeti.LocallyAnalytic

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E] [Module ℚ_[p] E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- **Density of polynomials in the locally analytic functions.** The polynomial functions on `ℤ_p`
are dense in `LA(ℤ_p, E)` for its inductive limit topology: each stage maps continuously into it,
and the polynomial functions are dense in each stage. -/
theorem dense_setOf_eval_mem_polynomialFunctions :
    Dense {f : LocallyAnalytic p S E | eval S f ∈ ContinuousMap.polynomialFunctions ℤ_[p] E} := by
  intro f
  obtain ⟨h, c, rfl⟩ := exists_ofStage S f
  refine map_mem_closure (continuous_ofStage S h)
    (AnalyticStage.dense_setOf_eval_mem_polynomialFunctions S c) fun d hd ↦ ?_
  simpa only [Set.mem_ofPred_eq, eval_ofStage] using hd

end TauCeti.LocallyAnalytic
