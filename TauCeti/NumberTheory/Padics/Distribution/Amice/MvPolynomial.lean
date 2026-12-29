/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Polynomial
public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.LocallyAnalytic.Topology
public import TauCeti.Topology.ContinuousMap.MvPolynomial

/-!
# Density of polynomial functions among locally analytic functions on `ℤ_pⁿ`

For a finite set of variables `ι` and `h : ℕ`, the analytic stage
`LA_h(ℤ_pᶥ, E) = C₀((ZMod (pʰ))ᶥ × ℕᶥ, E)`, `TauCeti.MvAnalyticStage p ι h E`, consists of the
coefficient vectors of the functions on `ℤ_pᶥ` analytic on every polydisc `a + pʰℤ_pᶥ`, normed by
the largest coefficient.

The main result is that the polynomial functions on `ℤ_pᶥ`, in the sense of
`TauCeti.ContinuousMap.mvPolynomialFunctions`, are dense in every stage for its Gauss norm, when
`E` is a `ℚ_p`-Banach space: this is Amice's density theorem in several variables. Every
polynomial function is analytic on the polydiscs of every level, so the stage contains them.

The proof reduces to one variable. A coordinate vector of the stage is the product
`TauCeti.MvAnalyticStage.prodSMul` of one-variable coordinate vectors
(`TauCeti.MvAnalyticStage.prodSMul_single`). Approximating each factor by polynomials, which is
Amice's theorem in one variable (`TauCeti.AnalyticStage.dense_setOf_eval_mem_polynomialFunctions`),
and using continuity of the product, approximates every coordinate vector by coefficient vectors
of products of one-variable polynomials (`TauCeti.MvAnalyticStage.eval_prodSMul`), which are
polynomials in several variables. The coordinate vectors span a dense subspace.

Since every locally analytic function on `ℤ_pᶥ` lies in some stage and the stages map continuously
into `LA(ℤ_pᶥ, E) = TauCeti.MvLocallyAnalytic p ι S E`, the polynomial functions are also locally
analytic and dense in `LA(ℤ_pᶥ, E)` for its inductive limit topology.

## Main results

* `TauCeti.MvAnalyticStage.mvPolynomialFunctions_subset_range_eval`: every polynomial function on
  `ℤ_pᶥ` is analytic on the polydiscs of every level.
* `TauCeti.MvAnalyticStage.dense_setOf_eval_mem_mvPolynomialFunctions`: the coefficient vectors
  of polynomial functions are dense in every analytic stage.
* `TauCeti.MvLocallyAnalytic.mvPolynomialFunctions_subset_range_eval`: every polynomial function
  on `ℤ_pᶥ` is locally analytic.
* `TauCeti.MvLocallyAnalytic.dense_setOf_eval_mem_mvPolynomialFunctions`: the polynomial functions
  are dense in the locally analytic functions on `ℤ_pᶥ`.

## References

* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964), 117–180.
* G. Dospinescu, V. Paškūnas, B. Schraen, *Infinitesimal characters in arithmetic families*,
  arXiv:2012.01041 (2020), §7, proof of Theorem 7.4.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

namespace MvAnalyticStage

variable {ι : Type*} {h : ℕ}

/-! ### Density of polynomial functions -/

section Density

variable [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [Module ℤ_[p] E]
  [IsBoundedSMul ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- Every polynomial function on `ℤ_pᶥ` is analytic on the polydiscs of every level `h`: it is
the evaluation of a coefficient vector in `LA_h(ℤ_pᶥ, E)`. -/
theorem mvPolynomialFunctions_subset_range_eval :
    (ContinuousMap.mvPolynomialFunctions ℤ_[p] ι E : Set C(ι → ℤ_[p], E)) ⊆
      Set.range (eval (p := p) (ι := ι) (h := h) S) := by
  have hrange : Set.range (eval (p := p) (ι := ι) (h := h) S) =
      (LinearMap.range (eval (p := p) (ι := ι) (h := h) (E := E) ℤ_[p]).toLinearMap :
        Set C(ι → ℤ_[p], E)) := by
    ext f
    simp [eval_eq_eval_padicInt]
  rw [hrange, SetLike.coe_subset_coe, ContinuousMap.mvPolynomialFunctions_le_iff]
  intro n a
  have hpow (i : ι) : ∃ d : AnalyticStage p h ℚ_[p], AnalyticStage.eval ℤ_[p] d =
      ContinuousMap.id ℤ_[p] ^ n i • ContinuousMap.const ℤ_[p] (1 : ℚ_[p]) :=
    AnalyticStage.polynomialFunctions_subset_range_eval ℤ_[p]
      (ContinuousMap.pow_smul_const_mem_polynomialFunctions (n i) 1)
  choose d hd using hpow
  refine ⟨prodSMul a d, ?_⟩
  simp only [ContinuousLinearMap.coe_coe, eval_prodSMul, hd]
  ext z
  simp [Finsupp.prod_fintype n _ fun _ ↦ pow_zero _, algebra_compatible_smul ℚ_[p] (_ : ℤ_[p]) a,
    Algebra.smul_def]

/-- A coordinate vector `single (a, n) e` lies in the closure of the coefficient vectors of
polynomial functions: it is the product of one-variable coordinate vectors, each a limit of
coefficient vectors of polynomials by Amice's theorem, and products are continuous in their
factors. -/
private theorem single_mem_closure (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) (e : E) :
    ZeroAtInftyContinuousMap.single x e ∈ closure {c : MvAnalyticStage p ι h E |
      eval ℤ_[p] c ∈ ContinuousMap.mvPolynomialFunctions ℤ_[p] ι E} := by
  rw [← prodSMul_single]
  refine map_mem_closure (prodSMul e).coe_continuous
    (s := Set.univ.pi fun _ ↦ {d : AnalyticStage p h ℚ_[p] |
      AnalyticStage.eval ℤ_[p] d ∈ ContinuousMap.polynomialFunctions ℤ_[p] ℚ_[p]}) ?_ ?_
  · simp [closure_pi_set, (AnalyticStage.dense_setOf_eval_mem_polynomialFunctions
      (p := p) (h := h) (E := ℚ_[p]) ℤ_[p]).closure_eq]
  · intro c hc
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies] at hc
    simp only [Set.mem_ofPred_eq, eval_prodSMul]
    exact ContinuousMap.prod_comp_eval_smul_const_mem_mvPolynomialFunctions hc e

/-- **Density of polynomials in an analytic stage of `ℤ_pᶥ`** (Amice's theorem in several
variables). The coefficient vectors in `LA_h(ℤ_pᶥ, E)` of the polynomial functions on `ℤ_pᶥ` are
dense in `LA_h(ℤ_pᶥ, E)` for its Gauss norm. -/
theorem dense_setOf_eval_mem_mvPolynomialFunctions :
    Dense {c : MvAnalyticStage p ι h E |
      eval S c ∈ ContinuousMap.mvPolynomialFunctions ℤ_[p] ι E} := by
  let M : Submodule ℤ_[p] (MvAnalyticStage p ι h E) :=
    (ContinuousMap.mvPolynomialFunctions ℤ_[p] ι E).comap (eval ℤ_[p]).toLinearMap
  have hM : {c : MvAnalyticStage p ι h E |
      eval S c ∈ ContinuousMap.mvPolynomialFunctions ℤ_[p] ι E} = M := by
    ext c
    simp [M, eval_eq_eval_padicInt]
  rw [hM, dense_iff_closure_eq, Set.eq_univ_iff_forall, ← M.topologicalClosure_coe]
  intro c
  refine M.isClosed_topologicalClosure.mem_of_tendsto (ZeroAtInftyContinuousMap.hasSum_single c)
    (.of_forall fun s ↦ sum_mem fun x _ ↦ ?_)
  rw [← SetLike.mem_coe, M.topologicalClosure_coe]
  exact single_mem_closure x (c x)

end Density

end MvAnalyticStage

namespace MvLocallyAnalytic

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]
  [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E] [IsUltrametricDist E]
  [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- Every polynomial function on `ℤ_pᶥ` is locally analytic: it is the evaluation of an element of
`LA(ℤ_pᶥ, E)`. -/
theorem mvPolynomialFunctions_subset_range_eval :
    (ContinuousMap.mvPolynomialFunctions ℤ_[p] ι E : Set C(ι → ℤ_[p], E)) ⊆
      Set.range (eval (p := p) (ι := ι) (E := E) S) :=
  (MvAnalyticStage.mvPolynomialFunctions_subset_range_eval (h := 0) S).trans <|
    range_eval (p := p) (ι := ι) (E := E) S ▸ Set.subset_iUnion_of_subset 0 subset_rfl

/-- **Density of polynomials in the locally analytic functions on `ℤ_pᶥ`.** The polynomial
functions on `ℤ_pᶥ` are dense in `LA(ℤ_pᶥ, E)` for its inductive limit topology: each stage maps
continuously into it, and the polynomial functions are dense in each stage. -/
theorem dense_setOf_eval_mem_mvPolynomialFunctions :
    Dense {f : MvLocallyAnalytic p ι S E |
      eval S f ∈ ContinuousMap.mvPolynomialFunctions ℤ_[p] ι E} := by
  intro f
  obtain ⟨h, c, rfl⟩ := exists_ofStage S f
  refine map_mem_closure (continuous_ofStage S h)
    (MvAnalyticStage.dense_setOf_eval_mem_mvPolynomialFunctions S c) fun d hd ↦ ?_
  simpa only [Set.mem_ofPred_eq, eval_ofStage] using hd

end MvLocallyAnalytic

end TauCeti
