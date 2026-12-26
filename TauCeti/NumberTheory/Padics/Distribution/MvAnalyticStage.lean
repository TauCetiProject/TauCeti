/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.Distribution.PolydiscStage
public import TauCeti.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Bilinear.Discrete
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# The analytic stages of `ℤ_pⁿ`

For a finite set of variables `ι` and `h : ℕ`, the residue classes `a ∈ (ZMod (pʰ))ᶥ` cut `ℤ_pᶥ`
into the polydiscs `a + pʰℤ_pᶥ`, on which `w = (z - a) / pʰ` is a coordinate running through
`ℤ_pᶥ`. A function analytic on each of these polydiscs is a family of restricted power series
`∑ₙ wⁿ • c(a, n)`, `wⁿ = ∏ᵢ wᵢ ^ nᵢ`, whose coefficients tend to zero. With coefficients in a
complete ultrametric normed `ℤ_p`-module `E` these coefficient families make up the analytic stage

`LA_h(ℤ_pᶥ, E) = C₀((ZMod (pʰ))ᶥ × ℕᶥ, E)`,

`TauCeti.MvAnalyticStage p ι h E`, normed by the largest coefficient. Its evaluation
`TauCeti.MvAnalyticStage.eval` is the realization `TauCeti.polydiscEval` of the polydisc charts,
read through the disc decomposition `TauCeti.PadicInt.discHomeomorph` of each coordinate. It is
injective when multiplication by `p` on `E` is, by the identity theorem
`TauCeti.polydiscEval_injective`. For one variable the stage is `TauCeti.AnalyticStage`; the
transitions between the stages of `ℤ_pᶥ` are in
`TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage.Transition`.

Products of one-variable stages land in the stage in several variables: for `cᵢ ∈ LA_h(ℚ_p)` and
`e ∈ E`, the coefficient family `(a, n) ↦ (∏ᵢ cᵢ(aᵢ, nᵢ)) • e` lies in `LA_h(ℤ_pᶥ, E)`. This is
`TauCeti.MvAnalyticStage.prodSMul e`, a continuous multilinear map of norm at most `‖e‖`; it
evaluates to `z ↦ (∏ᵢ eval cᵢ (zᵢ)) • e`, by the product formula
`TauCeti.hasSum_prod_of_nonarchimedean` for series in `ℚ_p`, and a coordinate vector of the
stage is the product of one-variable coordinate vectors. With coefficients in a complete
ultrametric normed commutative ring `R`, the same outer product `(a, n) ↦ ∏ᵢ cᵢ(aᵢ, nᵢ)` of
`cᵢ ∈ LA_h(R)` is `TauCeti.MvAnalyticStage.prod`, the coefficient vector of `z ↦ ∏ᵢ fᵢ(zᵢ)`; it
expresses a function of several variables that factors over the variables, such as a character
of `ℤ_pᶥ`, through its one-variable factors. Amice's density theorem in several
variables is deduced from these facts in
`TauCeti.NumberTheory.Padics.Distribution.Amice.MvPolynomial`.

## Main definitions

* `TauCeti.MvAnalyticStage p ι h E`: the analytic stage of level `h` on `ℤ_pᶥ`.
* `TauCeti.MvAnalyticStage.eval`: its evaluation `LA_h(ℤ_pᶥ, E) →L C(ℤ_pᶥ, E)`.
* `TauCeti.MvAnalyticStage.prodSMul`: the coefficient family of `z ↦ (∏ᵢ fᵢ(zᵢ)) • e` from
  one-variable coefficient vectors of the `fᵢ`.
* `TauCeti.MvAnalyticStage.prod`: the coefficient family of `z ↦ ∏ᵢ fᵢ(zᵢ)` from one-variable
  coefficient vectors of functions `fᵢ` with values in a commutative ring.

## Main results

* `TauCeti.MvAnalyticStage.hasSum_eval_apply`: the value of the evaluation at `z` is the power
  series of the polydisc of `z` at the polydisc coordinate of `z`.
* `TauCeti.MvAnalyticStage.eval_natCast_val_add_mul`: on the polydisc `a + pʰℤ_pᶥ`, evaluation is
  the realization of the chart `a`.
* `TauCeti.MvAnalyticStage.eval_injective`: evaluation is injective when multiplication by `p` on
  `E` is.
* `TauCeti.MvAnalyticStage.eval_prodSMul`: the evaluation of a product.
* `TauCeti.MvAnalyticStage.prodSMul_single`: a coordinate vector is a product of one-variable
  coordinate vectors.
* `TauCeti.MvAnalyticStage.eval_prod`: the evaluation of a product with values in a ring.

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

/-- On the polydisc `a + pʰℤ_pᶥ`, the evaluation of `c` at the point with coordinates
`(aᵢ).val + pʰ wᵢ` is the power series `∑ₙ wⁿ • c(a, n)` in the polydisc coordinate `w`, which is
the realization of `c` on the chart `a` at `w`. -/
theorem eval_natCast_val_add_mul (c : MvAnalyticStage p ι h E) (a : ι → ZMod (p ^ h))
    (w : ι → ℤ_[p]) :
    eval S c (fun i ↦ ((a i).val : ℤ_[p]) + (p : ℤ_[p]) ^ h * w i) = polydiscEval p S c (a, w) := by
  simp only [eval_apply, polydiscEval_apply, PadicInt.discHomeomorph_symm_natCast_val_add_mul,
    PadicInt.toZModPow_natCast_val_add_mul]

/-- **Injectivity of evaluation.** If multiplication by `p` on `E` is injective, a coefficient
vector of `LA_h(ℤ_pᶥ, E)` is determined by the function it defines on `ℤ_pᶥ`. -/
theorem eval_injective (hpE : IsSMulRegular E (p : ℤ_[p])) :
    Function.Injective (eval (p := p) (ι := ι) (h := h) (E := E) S) := by
  intro c d hcd
  refine polydiscEval_injective S hpE (ContinuousMap.ext fun ⟨a, w⟩ ↦ ?_)
  rw [← eval_natCast_val_add_mul, ← eval_natCast_val_add_mul, hcd]

end Eval

/-! ### Products of one-variable coefficient vectors -/

section Product

variable [Fintype ι]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

open ZeroAtInftyContinuousMap in
/-- The **product of one-variable coefficient vectors**: for `cᵢ ∈ LA_h(ℚ_p)`, one for each
variable, and `e ∈ E`, the coefficient vector `(a, n) ↦ (∏ᵢ cᵢ(aᵢ, nᵢ)) • e` in `LA_h(ℤ_pᶥ, E)`.
It is the coefficient vector of the function `z ↦ (∏ᵢ fᵢ(zᵢ)) • e`, where `fᵢ` is the function
defined by `cᵢ` (`TauCeti.MvAnalyticStage.eval_prodSMul`), and it is continuous and multilinear
in the factors, with norm at most `‖e‖ * ∏ᵢ ‖cᵢ‖`. It is the outer product
`ZeroAtInftyContinuousMap.piProdMul`, reindexed along `(ι → ZMod (pʰ) × ℕ) ≃ (ι → ZMod (pʰ)) × ℕᶥ`
and scaled by `e`. -/
noncomputable def prodSMul (e : E) :
    ContinuousMultilinearMap ℚ_[p] (fun _ : ι ↦ AnalyticStage p h ℚ_[p])
      (MvAnalyticStage p ι h E) :=
  (compLeft (ContinuousLinearMap.toSpanSingleton ℚ_[p] e)
      (ContinuousLinearMap.exists_norm_toSpanSingleton_apply_le ℚ_[p] e) ∘L
    (congrLeft ℚ_[p] ℚ_[p] (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ ZMod (p ^ h))
      (fun _ ↦ ℕ)).toHomeomorphOfDiscrete : _ →L[ℚ_[p]] _)).compContinuousMultilinearMap
    (piProdMul ℚ_[p] fun _ : ι ↦ ZMod (p ^ h) × ℕ)

/-- The coefficients of `prodSMul e c` are `(∏ᵢ cᵢ(aᵢ, nᵢ)) • e`. -/
@[simp]
theorem prodSMul_apply (e : E) (c : ι → AnalyticStage p h ℚ_[p])
    (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) :
    prodSMul e c x = (∏ i, c i (x.1 i, x.2 i)) • e := by
  simp [prodSMul, ZeroAtInftyContinuousMap.compLeft_apply, Equiv.toHomeomorphOfDiscrete]

/-- The product of one-variable coefficient vectors has norm at most `‖e‖ * ∏ᵢ ‖cᵢ‖`. -/
theorem norm_prodSMul_apply_le (e : E) (c : ι → AnalyticStage p h ℚ_[p]) :
    ‖prodSMul e c‖ ≤ ‖e‖ * ∏ i, ‖c i‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦ ?_
  rw [prodSMul_apply, norm_smul, norm_prod, mul_comm]
  gcongr with i
  exact (c i).norm_coe_le_norm _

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

/-! ### Products of one-variable functions with values in a ring -/

section RingProduct

variable [Fintype ι] {R : Type*} [NormedCommRing R]

/-- The **product of one-variable coefficient vectors with values in a commutative ring**: for
`cᵢ ∈ LA_h(R)`, one for each variable, the coefficient vector `(a, n) ↦ ∏ᵢ cᵢ(aᵢ, nᵢ)` in
`LA_h(ℤ_pᶥ, R)`. It is the coefficient vector of the function `z ↦ ∏ᵢ fᵢ(zᵢ)`, where `fᵢ` is the
function defined by `cᵢ` (`TauCeti.MvAnalyticStage.eval_prod`). It is the outer product
`ZeroAtInftyContinuousMap.piProd`, reindexed along
`(ι → ZMod (pʰ) × ℕ) ≃ (ι → ZMod (pʰ)) × ℕᶥ`. -/
noncomputable def prod (c : ι → AnalyticStage p h R) : MvAnalyticStage p ι h R :=
  ZeroAtInftyContinuousMap.congrLeft R R (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ ZMod (p ^ h))
    (fun _ ↦ ℕ)).toHomeomorphOfDiscrete (ZeroAtInftyContinuousMap.piProd c)

omit hp in
/-- The coefficients of `prod c` are `∏ᵢ cᵢ(aᵢ, nᵢ)`. -/
@[simp]
theorem prod_apply (c : ι → AnalyticStage p h R) (x : (ι → ZMod (p ^ h)) × (ι → ℕ)) :
    prod c x = ∏ i, c i (x.1 i, x.2 i) := by
  simp [prod, Equiv.toHomeomorphOfDiscrete]

omit hp in
/-- The product of one-variable coefficient vectors has norm at most `∏ᵢ ‖cᵢ‖`. -/
theorem norm_prod_le [NormOneClass R] (c : ι → AnalyticStage p h R) : ‖prod c‖ ≤ ∏ i, ‖c i‖ := by
  rw [prod, LinearIsometryEquiv.norm_map]
  exact ZeroAtInftyContinuousMap.norm_piProd_le c

variable [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]

/-- **Evaluation of a product with values in a ring**: the coefficient vector `prod c` defines
the function `z ↦ ∏ᵢ fᵢ(zᵢ)`, where `fᵢ` is the function on `ℤ_p` defined by `cᵢ`. -/
theorem eval_prod (c : ι → AnalyticStage p h R) :
    eval S (prod c) =
      ∏ i, (AnalyticStage.eval S (c i)).comp (ContinuousMap.eval i : C(ι → ℤ_[p], ℤ_[p])) := by
  ext z
  have hprod := hasSum_prod_of_nonarchimedean fun i ↦
    AnalyticStage.hasSum_eval_apply S (c i) (z i)
  rw [(hasSum_eval_apply S _ z).unique (hprod.congr_fun fun n ↦ ?_)]
  · simp
  · simp only [prod_apply, Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]

end RingProduct

end MvAnalyticStage

end TauCeti
