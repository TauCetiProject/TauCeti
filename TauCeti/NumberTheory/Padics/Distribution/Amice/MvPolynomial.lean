/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Polynomial
public import TauCeti.NumberTheory.Padics.Distribution.PolydiscStage
public import TauCeti.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.Topology.ContinuousMap.MvPolynomial

/-!
# Density of polynomial functions in the analytic stages of `ℤ_pⁿ`

For a finite set of variables `ι` and `h : ℕ`, the residue classes `a ∈ (ZMod (pʰ))ᶥ` cut `ℤ_pᶥ`
into the polydiscs `a + pʰℤ_pᶥ`, on which `w = (z - a) / pʰ` is a coordinate running through
`ℤ_pᶥ`. A function analytic on each of these polydiscs is a family of restricted power series
`∑ₙ wⁿ • c(a, n)`, `wⁿ = ∏ᵢ wᵢ ^ nᵢ`, whose coefficients tend to zero. With coefficients in a
complete ultrametric normed `ℤ_p`-module `E` these coefficient families make up the analytic stage

`LA_h(ℤ_pᶥ, E) = C₀((ZMod (pʰ))ᶥ × ℕᶥ, E)`,

`TauCeti.MvAnalyticStage p ι h E`, normed by the largest coefficient. Its evaluation
`TauCeti.MvAnalyticStage.eval` is the realization `TauCeti.polydiscEval` of the polydisc charts,
read through the disc decomposition `TauCeti.PadicInt.discHomeomorph` of each coordinate. For one
variable the stage is `TauCeti.AnalyticStage`.

The main result is that the polynomial functions on `ℤ_pᶥ`, in the sense of
`TauCeti.ContinuousMap.mvPolynomialFunctions`, are dense in every stage for its Gauss norm, when
`E` is a `ℚ_p`-Banach space: this is Amice's density theorem in several variables. Every
polynomial function is analytic on the polydiscs of every level, so the stage contains them.

The proof reduces to one variable. The stage in several variables is spanned topologically by the
products of one-variable stages: for `cᵢ ∈ LA_h(ℚ_p)` and `e ∈ E`, the coefficient family
`(a, n) ↦ (∏ᵢ cᵢ(aᵢ, nᵢ)) • e` lies in `LA_h(ℤ_pᶥ, E)`. This is
`TauCeti.MvAnalyticStage.prodSMul e`, a continuous multilinear map of norm at most `‖e‖`; it
evaluates to `z ↦ (∏ᵢ eval cᵢ (zᵢ)) • e`, by the product formula
`TauCeti.hasSum_prod_of_nonarchimedean` for series in `ℚ_p`. A coordinate vector of the stage
is the product of one-variable coordinate vectors. Approximating each factor by polynomials,
which is Amice's theorem in one variable
(`TauCeti.AnalyticStage.dense_setOf_eval_mem_polynomialFunctions`), and using continuity of the
product, approximates every coordinate vector by coefficient vectors of products of one-variable
polynomials, which are polynomials in several variables. The coordinate vectors span a dense
subspace.

## Main definitions

* `TauCeti.MvAnalyticStage p ι h E`: the analytic stage of level `h` on `ℤ_pᶥ`.
* `TauCeti.MvAnalyticStage.eval`: its evaluation `LA_h(ℤ_pᶥ, E) →L C(ℤ_pᶥ, E)`.
* `TauCeti.MvAnalyticStage.prodSMul`: the coefficient family of `z ↦ (∏ᵢ fᵢ(zᵢ)) • e` from
  one-variable coefficient vectors of the `fᵢ`.

## Main results

* `TauCeti.MvAnalyticStage.hasSum_eval_apply`: the value of the evaluation at `z` is the power
  series of the polydisc of `z` at the polydisc coordinate of `z`.
* `TauCeti.MvAnalyticStage.eval_prodSMul`: the evaluation of a product.
* `TauCeti.MvAnalyticStage.prodSMul_single`: a coordinate vector is a product of one-variable
  coordinate vectors.
* `TauCeti.MvAnalyticStage.mvPolynomialFunctions_subset_range_eval`: every polynomial function on
  `ℤ_pᶥ` is analytic on the polydiscs of every level.
* `TauCeti.MvAnalyticStage.dense_setOf_eval_mem_mvPolynomialFunctions`: the coefficient vectors
  of polynomial functions are dense in every analytic stage.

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

variable (p) in
/-- The analytic stage `LA_h(ℤ_pᶥ, E) = C₀((ZMod (pʰ))ᶥ × ℕᶥ, E)` of level `h` on `ℤ_pᶥ`: the
coefficient vectors `c(a, n)` of families of restricted power series `∑ₙ wⁿ • c(a, n)`, one on
each polydisc `a + pʰℤ_pᶥ`, in the coordinate `w = (z - a) / pʰ`, where `wⁿ = ∏ᵢ wᵢ ^ nᵢ`. Its
norm is the largest coefficient norm. -/
abbrev MvAnalyticStage (ι : Type*) (h : ℕ) (E : Type*) [NormedAddCommGroup E] : Type _ :=
  C₀((ι → ZMod (p ^ h)) × (ι → ℕ), E)

namespace MvAnalyticStage

variable {ι : Type*} {h : ℕ}

/-! ### Evaluation -/

section Eval

variable (p h) in
/-- The polydisc decomposition of `ℤ_pᶥ`: a point goes to its residue classes modulo `pʰ` and to
its polydisc coordinate. -/
private noncomputable def chart : C(ι → ℤ_[p], (ι → ZMod (p ^ h)) × (ι → ℤ_[p])) :=
  ⟨fun z ↦ (fun i ↦ ((PadicInt.discHomeomorph p h).symm (z i)).1,
    fun i ↦ ((PadicInt.discHomeomorph p h).symm (z i)).2), by fun_prop⟩

variable [Fintype ι]

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- Evaluation of the analytic stage `LA_h(ℤ_pᶥ, E)`: the coefficient vector `c` defines the
continuous function equal to `∑ₙ wⁿ • c(a, n)` on the polydisc `a + pʰℤ_pᶥ`, where `w` is the
polydisc coordinate. It is linear over every scalar ring `S` acting on `E` compatibly with
`ℤ_p`. -/
noncomputable def eval : MvAnalyticStage p ι h E →L[S] C(ι → ℤ_[p], E) :=
  (ContinuousMap.compCLM S E (chart p h)).comp (polydiscEval p S)

/-- The value of the evaluation at `z` is the power series of the polydisc of `z`, the classes
of the coordinates `zᵢ` modulo `pʰ`, at the polydisc coordinate of `z`. -/
theorem hasSum_eval_apply (c : MvAnalyticStage p ι h E) (z : ι → ℤ_[p]) :
    HasSum (fun n : ι → ℕ ↦ (∏ i, ((PadicInt.discHomeomorph p h).symm (z i)).2 ^ n i) •
      c (fun i ↦ PadicInt.toZModPow h (z i), n)) (eval S c z) := by
  simpa [eval, chart] using hasSum_polydiscEval_apply S c _ _

/-- The evaluation of `c` at `z` is the sum of the power series of the polydisc of `z` at the
polydisc coordinate of `z`. -/
theorem eval_apply (c : MvAnalyticStage p ι h E) (z : ι → ℤ_[p]) :
    eval S c z = ∑' n : ι → ℕ, (∏ i, ((PadicInt.discHomeomorph p h).symm (z i)).2 ^ n i) •
      c (fun i ↦ PadicInt.toZModPow h (z i), n) :=
  (hasSum_eval_apply S c z).tsum_eq.symm

/-- The underlying function of `eval S c` does not depend on the auxiliary scalar ring `S`. -/
theorem eval_eq_eval_padicInt (c : MvAnalyticStage p ι h E) : eval S c = eval ℤ_[p] c := by
  ext z
  rw [eval_apply, eval_apply]

/-- Evaluation does not increase norms. -/
theorem norm_eval_le (c : MvAnalyticStage p ι h E) : ‖eval S c‖ ≤ ‖c‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg c)).mpr fun _ ↦
    ((polydiscEval p S c).norm_coe_le_norm _).trans (norm_polydiscEval_le S c)

end Eval

/-! ### Products of one-variable coefficient vectors -/

section Product

variable [Fintype ι]

/-- The coefficient `∏ᵢ cᵢ(aᵢ, nᵢ)` of a product of one-variable coefficient vectors, as a
multilinear function of the factors. -/
private noncomputable def coeff (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) :
    (Π _ : ι, AnalyticStage p h ℚ_[p]) →ₘₗ[ℚ_[p]] ℚ_[p] :=
  (MultilinearMap.mkPiAlgebra ℚ_[p] ι ℚ_[p]).compLinearMap fun i ↦
    (ZeroAtInftyContinuousMap.evalCLM ℚ_[p] (x.1 i, x.2 i)).toLinearMap

private theorem coeff_apply (x : (ι → ZMod (p ^ h)) × (ι → ℕ))
    (c : ι → AnalyticStage p h ℚ_[p]) : coeff x c = ∏ i, c i (x.1 i, x.2 i) := by
  simp [coeff]

/-- The coefficients `∏ᵢ cᵢ(aᵢ, nᵢ)` of a product tend to zero: along the tuples whose `i`-th
pair `(aᵢ, nᵢ)` leaves every finite set, the factor `cᵢ(aᵢ, nᵢ)` tends to zero and the others
are bounded. -/
private theorem tendsto_coeff (c : ι → AnalyticStage p h ℚ_[p]) :
    Tendsto (fun x : (ι → ZMod (p ^ h)) × (ι → ℕ) ↦ coeff x c) cofinite (𝓝 0) := by
  classical
  have key : Tendsto (fun u : ι → ZMod (p ^ h) × ℕ ↦ ∏ i, c i (u i)) cofinite (𝓝 0) := by
    rw [← coprodᵢ_cofinite, Filter.coprodᵢ, tendsto_iSup]
    intro i
    simp_rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    refine ((c i).tendsto_cofinite.comp tendsto_comap).zero_mul_isBoundedUnder_le
      (isBoundedUnder_of ⟨∏ j ∈ Finset.univ.erase i, ‖c j‖, fun u ↦ ?_⟩)
    simp only [Function.comp_apply, norm_prod]
    gcongr with j
    exact (c j).norm_coe_le_norm _
  refine (key.comp (Equiv.arrowProdEquivProdArrow ι _ _).symm.injective.tendsto_cofinite).congr
    fun x ↦ ?_
  simp [coeff_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

/-- The product of one-variable coefficient vectors `cᵢ`, scaled by `e`, as a multilinear map
before its norm bound. -/
private noncomputable def prodSMulAux (e : E) :
    (Π _ : ι, AnalyticStage p h ℚ_[p]) →ₘₗ[ℚ_[p]] MvAnalyticStage p ι h E where
  toFun c := ZeroAtInftyContinuousMap.mkOfDiscrete (fun x ↦ coeff x c • e) <| by
    simpa using (tendsto_coeff c).smul_const e
  map_update_add' c i a b := by
    ext x
    simp [MultilinearMap.map_update_add, add_smul]
  map_update_smul' c i r a := by
    ext x
    simp [MultilinearMap.map_update_smul, mul_smul]

private theorem prodSMulAux_apply (e : E) (c : ι → AnalyticStage p h ℚ_[p])
    (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) :
    prodSMulAux e c x = (∏ i, c i (x.1 i, x.2 i)) • e := by
  simp [prodSMulAux, ZeroAtInftyContinuousMap.coe_mkOfDiscrete, coeff_apply]

private theorem norm_prodSMulAux_le (e : E) (c : ι → AnalyticStage p h ℚ_[p]) :
    ‖prodSMulAux e c‖ ≤ ‖e‖ * ∏ i, ‖c i‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦ ?_
  rw [prodSMulAux_apply, norm_smul, norm_prod, mul_comm]
  gcongr with i
  exact (c i).norm_coe_le_norm _

/-- The **product of one-variable coefficient vectors**: for `cᵢ ∈ LA_h(ℚ_p)`, one for each
variable, and `e ∈ E`, the coefficient vector `(a, n) ↦ (∏ᵢ cᵢ(aᵢ, nᵢ)) • e` in `LA_h(ℤ_pᶥ, E)`.
It is the coefficient vector of the function `z ↦ (∏ᵢ fᵢ(zᵢ)) • e`, where `fᵢ` is the function
defined by `cᵢ` (`TauCeti.MvAnalyticStage.eval_prodSMul`), and it is continuous and multilinear
in the factors, with norm at most `‖e‖ * ∏ᵢ ‖cᵢ‖`. -/
noncomputable def prodSMul (e : E) :
    ContinuousMultilinearMap ℚ_[p] (fun _ : ι ↦ AnalyticStage p h ℚ_[p])
      (MvAnalyticStage p ι h E) :=
  (prodSMulAux e).mkContinuous ‖e‖ (norm_prodSMulAux_le e)

/-- The coefficients of `prodSMul e c` are `(∏ᵢ cᵢ(aᵢ, nᵢ)) • e`. -/
@[simp]
theorem prodSMul_apply (e : E) (c : ι → AnalyticStage p h ℚ_[p])
    (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) :
    prodSMul e c x = (∏ i, c i (x.1 i, x.2 i)) • e :=
  prodSMulAux_apply e c x

/-- The product of one-variable coefficient vectors has norm at most `‖e‖ * ∏ᵢ ‖cᵢ‖`. -/
theorem norm_prodSMul_apply_le (e : E) (c : ι → AnalyticStage p h ℚ_[p]) :
    ‖prodSMul e c‖ ≤ ‖e‖ * ∏ i, ‖c i‖ :=
  norm_prodSMulAux_le e c

/-- A coordinate vector `single (a, n) e` of `LA_h(ℤ_pᶥ, E)` is the product of the one-variable
coordinate vectors `single (aᵢ, nᵢ) 1`, scaled by `e`. -/
@[simp]
theorem prodSMul_single (e : E) (a : ι → ZMod (p ^ h)) (n : ι → ℕ) :
    prodSMul e (fun i ↦ ZeroAtInftyContinuousMap.single (a i, n i) (1 : ℚ_[p])) =
      ZeroAtInftyContinuousMap.single (a, n) e := by
  classical
  ext x
  have hx : (∀ i, (x.1 i, x.2 i) = (a i, n i)) ↔ x = (a, n) := by
    simp [Prod.ext_iff, funext_iff, forall_and]
  simp only [prodSMul_apply, ZeroAtInftyContinuousMap.single_apply, Finset.prod_boole,
    Finset.mem_univ, true_implies, hx]
  split_ifs <;> simp

variable [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsScalarTower ℤ_[p] ℚ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- **Evaluation of a product**: the coefficient vector `prodSMul e c` defines the function
`z ↦ (∏ᵢ fᵢ(zᵢ)) • e`, where `fᵢ` is the function on `ℤ_p` defined by `cᵢ`. -/
theorem eval_prodSMul (e : E) (c : ι → AnalyticStage p h ℚ_[p]) :
    eval S (prodSMul e c) =
      (∏ i, (AnalyticStage.eval ℤ_[p] (c i)).comp (ContinuousMap.eval i : C(ι → ℤ_[p], ℤ_[p]))) •
        ContinuousMap.const (ι → ℤ_[p]) e := by
  ext z
  have hprod := (hasSum_prod_of_nonarchimedean fun i ↦
    AnalyticStage.hasSum_eval_apply ℤ_[p] (c i) (z i)).smul_const e
  rw [(hasSum_eval_apply S _ z).unique (hprod.congr_fun fun n ↦ ?_)]
  · simp
  · simp only [prodSMul_apply, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod,
      ← smul_assoc]

end Product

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

end TauCeti
