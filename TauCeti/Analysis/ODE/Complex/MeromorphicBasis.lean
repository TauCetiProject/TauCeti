/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Derivation
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Analytic.Wronskian
import TauCeti.Analysis.Contour.MeromorphicLaurent
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.ODE.Complex.SolutionGerm
import TauCeti.RingTheory.Derivation.Wronskian.Basic
import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.Topology.Algebra.Polynomial.Root.Isolated
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Linear equations with a full meromorphic solution basis at a point

Let `∑ i ≤ n, aᵢ(z) y⁽ⁱ⁾ = 0` be a linear differential equation of order `n` whose coefficients are
meromorphic at a point `α`. Near `α` solutions may be multivalued or have essential singularities.
The predicate `TauCeti.HasMeromorphicSolutionBasisAt a` on the germs `aᵢ` of the coefficients says
that the equation has `n` linearly independent solutions that are meromorphic at `α`. Poles are
allowed. If the coefficients do not all vanish at any point near `α`, then this excludes solutions
with an essential singularity (`TauCeti.HasMeromorphicSolutionBasisAt.meromorphicAt`).

Equations with polynomial coefficients over a commutative semiring `k` that maps to `ℂ`, such as a
subfield of `ℂ`, are the case `aᵢ = TauCeti.meromorphicGerms.ofPolynomial k α pᵢ`.

## Main results

* `TauCeti.hasMeromorphicSolutionBasisAt_mk_iff`: the condition in terms of functions meromorphic at
  `α` that satisfy the equation on a punctured neighbourhood.
* `TauCeti.hasMeromorphicSolutionBasisAt_mk_of_analyticAt`: the condition holds at every ordinary
  point, where the coefficients are analytic and the leading coefficient does not vanish. There the
  solutions can be taken analytic (`TauCeti.exists_analyticAt_solutionBasis`).
* `TauCeti.exists_eventuallyEq_sum_of_eventually_analyticAt`: if the coefficients do not all vanish
  at any point near `α`, then such solutions form a basis of the full local solution space. Every
  solution that is analytic on a punctured neighbourhood of `α` is a linear combination of them.
* `TauCeti.HasMeromorphicSolutionBasisAt.meromorphicAt`: in particular, under the same assumption on
  the coefficients, every solution that is analytic on a punctured neighbourhood of `α` is
  meromorphic at `α`.
* `TauCeti.hasMeromorphicSolutionBasisAt_ofPolynomial_iff`,
  `TauCeti.hasMeromorphicSolutionBasisAt_ofPolynomial_of_aeval_ne_zero`,
  `TauCeti.HasMeromorphicSolutionBasisAt.meromorphicAt_of_ofPolynomial`: the same for polynomial
  coefficients.
* `TauCeti.HasMeromorphicSolutionBasisAt.exists_laurentSeries_eq`: if the coefficients are not
  all zero and there is a full meromorphic solution basis, then every formal Laurent series solution
  is the expansion of a meromorphic one.
* `TauCeti.HasMeromorphicSolutionBasisAt.exists_taylorSeries_eq`: a formal power series solution of
  an equation with polynomial coefficients, not all zero, and a full meromorphic solution basis at
  `0` is the Taylor series of an analytic solution. The point `0` may be singular.
* `TauCeti.HasMeromorphicSolutionBasisAt.last_ne_zero`: if the coefficients are not all zero and
  there is a full meromorphic solution basis, then the leading coefficient is not zero.
* `TauCeti.exists_int_polynomial_forall_solutionBasis_analyticAt`: if an equation with polynomial
  coefficients over a field of algebraic numbers has a full meromorphic solution basis at every
  point of a set `U`, then one factor `q(θ)`, with `q` a nonzero polynomial over `ℤ`, clears the
  poles of a solution basis at every point of `U`. Here `θ` is a function analytic on `U` that takes
  algebraic values at the algebraic numbers in `U`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Definition 2.0.4 and the proof of Corollary 2.0.5, pp. 635–636.
-/

public noncomputable section

open Filter Polynomial Topology TopologicalSpace
open scoped LaurentSeries PowerSeries

namespace TauCeti

open meromorphicGerms

variable {n : ℕ} {α : ℂ}

/-- The equation `∑ i ≤ n, aᵢ y⁽ⁱ⁾ = 0`, whose coefficients are germs of functions meromorphic at
`α`, has a *full meromorphic solution basis* at `α` if it has `n` linearly independent solutions
among the germs of functions meromorphic at `α`. -/
def HasMeromorphicSolutionBasisAt (a : Fin (n + 1) → meromorphicGerms ℂ α) : Prop :=
  ∃ y : Fin n → meromorphicGerms ℂ α, LinearIndependent ℂ y ∧
    ∀ j, ∑ i, a i * derivation^[i] (y j) = 0

/-- Unfolding `HasMeromorphicSolutionBasisAt`: there are `n` linearly independent solutions in the
field of germs of functions meromorphic at `α`. -/
theorem hasMeromorphicSolutionBasisAt_def {a : Fin (n + 1) → meromorphicGerms ℂ α} :
    HasMeromorphicSolutionBasisAt a ↔ ∃ y : Fin n → meromorphicGerms ℂ α, LinearIndependent ℂ y ∧
      ∀ j, ∑ i, a i * derivation^[i] (y j) = 0 :=
  Iff.rfl

/-- If an equation of order at most `n`, whose coefficients are not all zero, has `n` linearly
independent solutions meromorphic at `α`, then its order is exactly `n`. -/
theorem HasMeromorphicSolutionBasisAt.last_ne_zero {a : Fin (n + 1) → meromorphicGerms ℂ α}
    (h : HasMeromorphicSolutionBasisAt a) (ha : a ≠ 0) : a (Fin.last n) ≠ 0 := by
  obtain ⟨y, hy, hsol⟩ := hasMeromorphicSolutionBasisAt_def.1 h
  intro h0
  -- Otherwise the other coefficients are in the left kernel of the Wronskian matrix of the `y j`.
  refine derivation.wronskian_ne_zero_of_linearIndependent
    (fun _ ↦ derivation_eq_zero_iff.1) hy ?_
  rw [Derivation.wronskian_def, ← Matrix.exists_vecMul_eq_zero_iff]
  refine ⟨Fin.init a, fun h ↦ ha (funext (Fin.lastCases h0 (congrFun h))), funext fun j ↦ ?_⟩
  simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, h0, Fin.init] using hsol j

/-! ### Meromorphic and analytic coefficients -/

section Function

variable {a : Fin (n + 1) → ℂ → ℂ}

/-- The germ of a function meromorphic at `α` satisfies the equation whose coefficients are the
germs of the functions `aᵢ` exactly when the function satisfies the equation with coefficients `aᵢ`
on a punctured neighbourhood of `α`. -/
theorem sum_mk_mul_iterate_derivation_mk_eq_zero_iff (ha : ∀ i, MeromorphicAt (a i) α) {f : ℂ → ℂ}
    (hf : MeromorphicAt f α) :
    ∑ i, mk (a i) (ha i) * derivation^[i] (mk f hf) = 0 ↔
      ∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i f z = 0 := by
  have hd (i : ℕ) : MeromorphicAt (iteratedDeriv i f) α := by
    simpa only [iteratedDeriv_eq_iterate] using hf.iterated_deriv
  simp only [iterate_derivation_mk, ← mk_mul]
  rw [← mk_sum _ fun i ↦ (ha i).mul (hd i), ← mk_zero, mk_eq_mk_iff]
  simp only [EventuallyEq, Pi.mul_apply]

/-- The equation with meromorphic coefficients `aᵢ` has a full meromorphic solution basis at `α`
exactly when there are `n` functions meromorphic at `α`, with linearly independent germs, that
satisfy it on a punctured neighbourhood of `α`. -/
theorem hasMeromorphicSolutionBasisAt_mk_iff (ha : ∀ i, MeromorphicAt (a i) α) :
    HasMeromorphicSolutionBasisAt (fun i ↦ mk (a i) (ha i)) ↔
      ∃ f : Fin n → ℂ → ℂ, (∀ j, MeromorphicAt (f j) α) ∧
        (∀ c : Fin n → ℂ, (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0) ∧
        ∀ j, ∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i (f j) z = 0 := by
  have hcomb {f : Fin n → ℂ → ℂ} (hf : ∀ j, MeromorphicAt (f j) α) (c : Fin n → ℂ) :
      ∑ j, c j • mk (f j) (hf j) = 0 ↔ ∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0 := by
    simp only [← mk_smul]
    rw [← mk_sum _ fun j ↦ (hf j).const_smul (c j), ← mk_zero, mk_eq_mk_iff]
    simp only [EventuallyEq, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨y, hy, hsol⟩
    choose f hf hfy using fun j ↦ exists_mk (y j)
    obtain rfl : y = fun j ↦ mk (f j) (hf j) := funext fun j ↦ (hfy j).symm
    exact ⟨f, hf, fun c hc ↦ funext (Fintype.linearIndependent_iff.1 hy c ((hcomb hf c).2 hc)),
      fun j ↦ (sum_mk_mul_iterate_derivation_mk_eq_zero_iff ha (hf j)).1 (hsol j)⟩
  · rintro ⟨f, hf, hli, hsol⟩
    exact ⟨fun j ↦ mk (f j) (hf j),
      Fintype.linearIndependent_iff.2 fun c hc ↦ congrFun (hli c ((hcomb hf c).1 hc)),
      fun j ↦ (sum_mk_mul_iterate_derivation_mk_eq_zero_iff ha (hf j)).2 (hsol j)⟩

/-- **Analytic solutions at an ordinary point.** Where the coefficients are analytic and the leading
coefficient does not vanish, the equation of order `n` has `n` solutions with linearly independent
germs that are analytic at `α`. -/
theorem exists_analyticAt_solutionBasis (ha : ∀ i, AnalyticAt ℂ (a i) α)
    (h : a (Fin.last n) α ≠ 0) :
    ∃ f : Fin n → ℂ → ℂ, (∀ j, AnalyticAt ℂ (f j) α) ∧
      (∀ c : Fin n → ℂ, (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0) ∧
      ∀ j, ∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i (f j) z = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨Fin.elim0, fun j ↦ j.elim0, fun _ _ ↦ Subsingleton.elim _ _, fun j ↦ j.elim0⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_all.2 fun i ↦ (ha i).eventually_analyticAt).and
      ((ha (Fin.last n)).continuousAt.eventually_ne h))
  let U : Opens ℂ := ⟨Metric.ball α r, Metric.isOpen_ball⟩
  have hα : α ∈ U := Metric.mem_ball_self hr
  have hUc : IsPreconnected (U : Set ℂ) := (convex_ball α r).isPreconnected
  have haU (i : Fin (n + 1)) : DifferentiableOn ℂ (a i) U :=
    fun z hz ↦ ((hball z hz).1 i).differentiableAt.differentiableWithinAt
  let E := LinearEquation.ofLeadingNeZero hn a haU fun z hz ↦ (hball z hz).2
  have := E.finiteDimensional_solutionSpace_of_isPreconnected hUc
  let b := Module.finBasisOfFinrankEq ℂ E.solutionSpace (E.finrank_solutionSpace_ball hr)
  have hb (j : Fin n) := (LinearEquation.isSolution_ofLeadingNeZero_iff _ _ _ _ _).1
    ((E.mem_solutionSpace _).1 (b j).property)
  refine ⟨fun j ↦ HolomorphicFunctions.extend (b j).val, fun j ↦ (hb j).1 α hα, fun c hc ↦ ?_,
    fun j ↦ ?_⟩
  · refine funext (Fintype.linearIndependent_iff.1 b.linearIndependent c ?_)
    -- The combination vanishes near `α`, so its germ and hence the solution itself is zero.
    refine E.toSolutionGerms_injective_of_isPreconnected hUc hα (Subtype.ext ?_)
    rw [map_zero, LinearEquation.coe_toSolutionGerms, Submodule.coe_zero, ← Germ.coe_zero,
      Germ.coe_eq]
    refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (HolomorphicFunctions.analyticOnNhd_extend subset_rfl _ α hα).continuousAt
      continuousAt_const).1 ?_
    filter_upwards [hc] with z hz
    exact Eq.trans (by simp [AddSubmonoidClass.coe_finsetSum]) hz
  · filter_upwards [nhdsWithin_le_nhds (U.isOpen.mem_nhds hα)] with z hz using (hb j).2 z hz

/-- **Ordinary points.** Where the coefficients are analytic and the leading coefficient does not
vanish, the equation has a full basis of meromorphic solutions. -/
theorem hasMeromorphicSolutionBasisAt_mk_of_analyticAt (ha : ∀ i, AnalyticAt ℂ (a i) α)
    (h : a (Fin.last n) α ≠ 0) :
    HasMeromorphicSolutionBasisAt fun i ↦ mk (a i) (ha i).meromorphicAt :=
  let ⟨f, hf, hli, hsol⟩ := exists_analyticAt_solutionBasis ha h
  (hasMeromorphicSolutionBasisAt_mk_iff _).2 ⟨f, fun j ↦ (hf j).meromorphicAt, hli, hsol⟩

/-- **Independent solutions span.** Suppose that `f₁, …, fₙ` are solutions, analytic on a punctured
neighbourhood of `α` and linearly independent there, of an equation of order `n` whose coefficients
do not all vanish at any point near `α`. Then every function `g` that is analytic on a punctured
neighbourhood of `α` and satisfies the equation there is a linear combination of `f₁, …, fₙ` near
`α`. The coefficients can be arbitrary functions. -/
theorem exists_eventuallyEq_sum_of_eventually_analyticAt
    (ha : ∀ᶠ z in 𝓝[≠] α, ∃ i, a i z ≠ 0) {f : Fin n → ℂ → ℂ}
    (hf : ∀ j, ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ (f j) z)
    (hli : ∀ c : Fin n → ℂ, (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0)
    (hsol : ∀ j, ∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i (f j) z = 0) {g : ℂ → ℂ}
    (hg : ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ g z)
    (hgsol : ∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i g z = 0) :
    ∃ c : Fin n → ℂ, g =ᶠ[𝓝[≠] α] fun z ↦ ∑ j, c j * f j z := by
  let v : Fin (n + 1) → ℂ → ℂ := Fin.snoc f g
  have hv : ∀ j, ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ (v j) z :=
    Fin.lastCases (by simpa [v] using hg) fun j ↦ by simpa [v] using hf j
  have hvsol : ∀ j, ∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i (v j) z = 0 :=
    Fin.lastCases (by simpa [v] using hgsol) fun j ↦ by simpa [v] using hsol j
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 <|
    ha.and ((eventually_all.2 hv).and (eventually_all.2 hvsol))
  have hU : Metric.ball α r \ {α} ∈ 𝓝[≠] α :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds α hr) _
  choose! haU hvU hvsolU using fun z (hz : z ∈ Metric.ball α r \ {α}) ↦ hball hz
  -- At each point `z` the vector `a z` is in the kernel of the Wronskian matrix of `f₁, …, fₙ, g`.
  have hW (z : ℂ) (hz : z ∈ Metric.ball α r \ {α}) : derivWronskian v z = 0 := by
    rw [derivWronskian_apply, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun i ↦ a i z, Function.ne_iff.2 (haU z hz), funext fun j ↦ ?_⟩
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hvsolU z hz j
  -- So `f₁, …, fₙ, g` are dependent, and `g` is in the span of the independent `f₁, …, fₙ`.
  have hdep := mt (exists_derivWronskian_ne_zero (Metric.isOpen_ball.sdiff isClosed_singleton)
    (isConnected_ball_sdiff_singleton (by simp) α hr) fun j z hz ↦ hvU z hz j) (by simpa using hW)
  have hfli : LinearIndependent ℂ fun j ↦ (Metric.ball α r \ {α}).domRestrict (f j) :=
    Fintype.linearIndependent_iff.2 fun c hc ↦ congrFun <| hli c <| by
      filter_upwards [hU] with z hz
      simpa using congrFun hc ⟨z, hz⟩
  have hspan : (Metric.ball α r \ {α}).domRestrict g ∈
      Submodule.span ℂ (Set.range fun j ↦ (Metric.ball α r \ {α}).domRestrict (f j)) := by
    by_contra h
    refine hdep ?_
    rw [← Function.comp_def, Fin.comp_snoc]
    exact hfli.finSnoc h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hspan
  refine ⟨c, ?_⟩
  filter_upwards [hU] with z hz
  simpa using (congrFun hc ⟨z, hz⟩).symm

/-- If an equation whose coefficients do not all vanish at any point near `α` has a full meromorphic
solution basis at `α`, then every solution that is analytic on a punctured neighbourhood of `α` is
meromorphic at `α`: there are no solutions with an essential singularity at `α`. -/
theorem HasMeromorphicSolutionBasisAt.meromorphicAt {ha : ∀ i, MeromorphicAt (a i) α}
    (h : HasMeromorphicSolutionBasisAt fun i ↦ mk (a i) (ha i))
    (ha0 : ∀ᶠ z in 𝓝[≠] α, ∃ i, a i z ≠ 0) {g : ℂ → ℂ} (hg : ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ g z)
    (hgsol : ∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i g z = 0) :
    MeromorphicAt g α := by
  obtain ⟨f, hf, hli, hsol⟩ := (hasMeromorphicSolutionBasisAt_mk_iff ha).1 h
  obtain ⟨c, hc⟩ := exists_eventuallyEq_sum_of_eventually_analyticAt ha0
    (fun j ↦ (hf j).eventually_analyticAt) hli hsol hg hgsol
  exact (MeromorphicAt.fun_sum fun j _ ↦ (MeromorphicAt.const (c j) α).mul (hf j)).congr hc.symm

end Function

/-! ### Formal solutions -/

/-- **Formal solutions converge.** Suppose that a linear differential equation of order `n`, whose
coefficients are germs of functions meromorphic at `α` and not all zero, has a full meromorphic
solution basis at `α`. Then every formal Laurent series that satisfies the equation whose
coefficients are the Laurent expansions at `α` is itself the Laurent expansion of a solution
meromorphic at `α`. -/
theorem HasMeromorphicSolutionBasisAt.exists_laurentSeries_eq
    {a : Fin (n + 1) → meromorphicGerms ℂ α} (h : HasMeromorphicSolutionBasisAt a) (ha : a ≠ 0)
    {g : ℂ⸨X⸩} (hg : ∑ i, laurentSeries α (a i) * (LaurentSeries.derivative ℂ)^[i] g = 0) :
    ∃ φ : meromorphicGerms ℂ α, laurentSeries α φ = g ∧ ∑ i, a i * derivation^[i] φ = 0 := by
  obtain ⟨y, hy, hsol⟩ := hasMeromorphicSolutionBasisAt_def.1 h
  have hD : ⇑(laurentSeriesAlgebraDerivation ℂ) = LaurentSeries.derivative ℂ :=
    funext laurentSeriesAlgebraDerivation_apply
  have hconst (x : ℂ⸨X⸩) (hx : laurentSeriesAlgebraDerivation ℂ x = 0) :
      ∃ c : ℂ, algebraMap ℂ ℂ⸨X⸩ c = x := by
    rw [hD, LaurentSeries.derivative_eq_zero_iff_exists_C] at hx
    simpa [HahnSeries.algebraMap_apply'] using hx
  -- The Laurent expansions of the `n` basis germs already span the solutions in `ℂ⸨X⸩`.
  obtain ⟨φ, hφ : laurentSeries α φ = g⟩ :=
    (laurentSeriesAlgebraDerivation ℂ).mem_range_of_sum_mul_iterate_eq_zero derivation
      (laurentSeries α) (fun φ ↦ by rw [hD, laurentSeries_derivation]) hconst ha hy hsol
      (by rwa [hD])
  refine ⟨φ, hφ, laurentSeries_injective ?_⟩
  have hDi (i : ℕ) : laurentSeries α (derivation^[i] φ) =
      (LaurentSeries.derivative ℂ)^[i] (laurentSeries α φ) :=
    Function.Semiconj.iterate_right laurentSeries_derivation i φ
  simpa only [map_sum, map_mul, hDi, hφ, map_zero] using hg

/-! ### Polynomial coefficients -/

section Polynomial

variable {k : Type*} [CommSemiring k] [Algebra k ℂ] {p : Fin (n + 1) → k[X]}

/-- The equation with polynomial coefficients `pᵢ` has a full meromorphic solution basis at `α`
exactly when there are `n` functions meromorphic at `α`, with linearly independent germs, that
satisfy it on a punctured neighbourhood of `α`. -/
theorem hasMeromorphicSolutionBasisAt_ofPolynomial_iff :
    HasMeromorphicSolutionBasisAt (fun i ↦ ofPolynomial k α (p i)) ↔
      ∃ f : Fin n → ℂ → ℂ, (∀ j, MeromorphicAt (f j) α) ∧
        (∀ c : Fin n → ℂ, (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0) ∧
        ∀ j, ∀ᶠ z in 𝓝[≠] α, ∑ i, aeval z (p i) * iteratedDeriv i (f j) z = 0 := by
  simp only [ofPolynomial_eq_mk, hasMeromorphicSolutionBasisAt_mk_iff]

/-- Where the leading coefficient does not vanish, an equation with polynomial coefficients has a
full basis of meromorphic solutions. -/
theorem hasMeromorphicSolutionBasisAt_ofPolynomial_of_aeval_ne_zero
    (h : aeval α (p (Fin.last n)) ≠ 0) :
    HasMeromorphicSolutionBasisAt fun i ↦ ofPolynomial k α (p i) := by
  simp only [ofPolynomial_eq_mk]
  exact hasMeromorphicSolutionBasisAt_mk_of_analyticAt
    (fun i ↦ (Polynomial.differentiable_aeval (p i)).analyticAt α) h

/-- If the scalars embed in `ℂ` and an equation with polynomial coefficients, not all zero, has a
full meromorphic solution basis at `α`, then every solution that is analytic on a punctured
neighbourhood of `α` is meromorphic at `α`. -/
theorem HasMeromorphicSolutionBasisAt.meromorphicAt_of_ofPolynomial [FaithfulSMul k ℂ]
    (h : HasMeromorphicSolutionBasisAt fun i ↦ ofPolynomial k α (p i)) (hp : p ≠ 0) {g : ℂ → ℂ}
    (hg : ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ g z)
    (hgsol : ∀ᶠ z in 𝓝[≠] α, ∑ i, aeval z (p i) * iteratedDeriv i g z = 0) :
    MeromorphicAt g α := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
  simp only [ofPolynomial_eq_mk] at h
  exact h.meromorphicAt
    ((Polynomial.eventually_aeval_ne_zero hi α).mono fun _ hz ↦ ⟨i, hz⟩) hg hgsol

/-- **Formal power series solutions converge.** Suppose that a linear differential equation of order
`n` with polynomial coefficients, not all zero, has a full meromorphic solution basis at `0`, and
that the scalars embed in `ℂ`. Then every formal power series solution is the Taylor series at `0`
of an analytic solution. -/
theorem HasMeromorphicSolutionBasisAt.exists_taylorSeries_eq [FaithfulSMul k ℂ]
    (h : HasMeromorphicSolutionBasisAt fun i ↦ ofPolynomial k (0 : ℂ) (p i)) (hp : p ≠ 0)
    {f : ℂ⟦X⟧} (hf : ∑ i, p i • (d⁄dX)^[i] f = 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ taylorSeries F 0 = f ∧
      ∀ᶠ z in 𝓝[≠] 0, ∑ i, Polynomial.aeval z (p i) * iteratedDeriv i F z = 0 := by
  have hDf (i : ℕ) : ((d⁄dX)^[i] f : ℂ⸨X⸩) = (LaurentSeries.derivative ℂ)^[i] (f : ℂ⸨X⸩) :=
    Function.Semiconj.iterate_right (f := HahnSeries.ofPowerSeries ℤ ℂ)
      PowerSeries.coe_derivative i f
  obtain ⟨φ, hφ, hφsol⟩ := h.exists_laurentSeries_eq (g := f)
    (Function.ne_iff.2 <| (Function.ne_iff.1 hp).imp fun i ↦
      (map_ne_zero_iff _ (ofPolynomial_injective 0)).2) <| by
    simp only [laurentSeries_ofPolynomial_zero, ← PowerSeries.algebraMap_apply', ← hDf,
      ← PowerSeries.coe_mul, ← Algebra.smul_def, ← map_sum, hf, map_zero]
  -- The solution `φ` has the power series `f` as its Laurent expansion, so it is analytic.
  obtain ⟨F, hF, rfl⟩ := order_nonneg_iff_exists_analyticAt.1 <|
    (mem_orderGE φ 0).1 <| (mem_orderGE_iff_coeff 0 0 φ).2 fun m hm ↦ by
      rw [hφ, PowerSeries.coeff_coe, ite_eq_left hm]
  refine ⟨F, hF, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_, ?_⟩
  · rw [← laurentSeries_mk_of_analyticAt hF, hφ]
  · exact (sum_mk_mul_iterate_derivation_mk_eq_zero_iff (fun i ↦
      ((Polynomial.differentiable_aeval (p i)).analyticAt 0).meromorphicAt) hF.meromorphicAt).1
      (by simpa only [ofPolynomial_eq_mk] using hφsol)

end Polynomial

/-! ### Clearing poles -/

/-- **Clearing the poles of all solutions.** Let a linear differential equation, whose coefficients
are polynomials over a field of algebraic numbers, have a full meromorphic solution basis at every
point of `U`. Let `θ` be analytic on `U` and take algebraic values at the algebraic numbers in `U`.
Then there is a nonzero polynomial `q` over `ℤ` such that, for every multiple `r` of `q`, every
point `α` of `U` has a basis of solutions `fⱼ` near it for which every product `r(θ) fⱼ` extends to
a function analytic at `α`. -/
theorem exists_int_polynomial_forall_solutionBasis_analyticAt {k : Type*} [Field k] [Algebra k ℂ]
    [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] {p : Fin (n + 1) → k[X]} {U : Set ℂ}
    (hU : ∀ α ∈ U, HasMeromorphicSolutionBasisAt fun i ↦ ofPolynomial k α (p i)) {θ : ℂ → ℂ}
    (hθ : ∀ α ∈ U, AnalyticAt ℂ θ α) (hθa : ∀ α ∈ U, IsAlgebraic ℚ α → IsAlgebraic ℚ (θ α)) :
    ∃ q : ℤ[X], q ≠ 0 ∧ ∀ r, q ∣ r → ∀ α ∈ U, ∃ f : Fin n → ℂ → ℂ,
      (∀ j, ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ (f j) z) ∧
      (∀ c : Fin n → ℂ, (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0) ∧
      (∀ j, ∀ᶠ z in 𝓝[≠] α, ∑ i, aeval z (p i) * iteratedDeriv i (f j) z = 0) ∧
      ∀ j, ∃ h, AnalyticAt ℂ h α ∧ (fun z ↦ aeval (θ z) r) * f j =ᶠ[𝓝[≠] α] h := by
  classical
  have hsa {α : ℂ} (hα : α ∈ U) (s : ℤ[X]) : AnalyticAt ℂ (fun z ↦ aeval (θ z) s) α :=
    (hθ α hα).aeval_polynomial s
  by_cases hp : p (Fin.last n) = 0
  · -- Then all coefficients are zero, and any `n` independent analytic functions are a basis.
    refine ⟨1, one_ne_zero, fun r _ α hα ↦ ?_⟩
    have hp0 (i) : p i = 0 := by
      by_contra hi
      exact (hU α hα).last_ne_zero (Function.ne_iff.2
        ⟨i, (map_ne_zero_iff _ (ofPolynomial_injective α)).2 hi⟩) (by simp [hp])
    obtain ⟨f, hf, hli, -⟩ := exists_analyticAt_solutionBasis (n := n) (a := fun _ _ ↦ 1) (α := α)
      (fun _ ↦ analyticAt_const) one_ne_zero
    exact ⟨f, fun j ↦ nhdsWithin_le_nhds (hf j).eventually_analyticAt, hli, by simp [hp0],
      fun j ↦ ⟨_, (hsa hα r).mul (hf j), EventuallyEq.rfl⟩⟩
  -- The singular points in `U` are finitely many algebraic numbers.
  have hfin : {α | α ∈ U ∧ aeval α (p (Fin.last n)) = 0}.Finite :=
    ((p (Fin.last n)).rootSet_finite ℂ).subset fun α hα ↦ Polynomial.mem_rootSet.2 ⟨hp, hα.2⟩
  have hroot (α : ℂ) (hα : α ∈ U ∧ aeval α (p (Fin.last n)) = 0) :
      ∃ r : ℤ[X], r ≠ 0 ∧ aeval (θ α) r = 0 :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 <| hθa α hα.1 <|
      IsAlgebraic.restrictScalars ℚ (S := k) ⟨_, hp, hα.2⟩
  choose! r hr0 hr using hroot
  choose! y hy hyli hysol using fun α hα ↦
    hasMeromorphicSolutionBasisAt_ofPolynomial_iff.1 (hU α hα)
  -- The pole of `y α j` at `α`, of order at most `N α j`, is cleared by the `N α j`-th power of
  -- `r α`.
  let N (α : ℂ) (j : Fin n) : ℕ := Contour.meromorphicPolarOrderAt (y α j) α
  refine ⟨∏ α ∈ hfin.toFinset, ∏ j, r α ^ N α j, ?_, fun s hs α hα ↦ ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun α hα ↦ Finset.prod_ne_zero_iff.2 fun j _ ↦
      pow_ne_zero _ (hr0 α (hfin.mem_toFinset.1 hα))
  by_cases h0 : aeval α (p (Fin.last n)) = 0
  · refine ⟨y α, fun j ↦ (hy α hα j).eventually_analyticAt, hyli α hα, hysol α hα, fun j ↦ ?_⟩
    refine ((hsa hα s).meromorphicAt.mul (hy α hα j)).meromorphicOrderAt_nonneg_iff.1 ?_
    rw [mul_comm]
    refine (hsa hα s).meromorphicOrderAt_mul_nonneg_of_le
      (Contour.meromorphicPolarOrderAt_le_iff.1 (le_refl (N α j))) ?_
    obtain ⟨t, rfl⟩ : r α ^ N α j ∣ s := (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans <|
      (Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 ⟨hα, h0⟩)).trans hs
    have h1 : (1 : ℕ∞) ≤ analyticOrderAt (fun z ↦ aeval (θ z) (r α)) α :=
      Order.one_le_iff_ne_zero.2 ((hsa hα _).analyticOrderAt_ne_zero.2 (hr α ⟨hα, h0⟩))
    have h2 := analyticOrderAt_mul ((hsa hα (r α)).pow (N α j)) (hsa hα t)
    rw [analyticOrderAt_pow (hsa hα (r α))] at h2
    simp only [map_mul, map_pow]
    refine le_trans ?_ (h2.symm ▸ le_self_add)
    simpa using nsmul_le_nsmul_right h1 (N α j)
  · -- At an ordinary point there is nothing to clear.
    obtain ⟨f, hf, hli, hsol⟩ := exists_analyticAt_solutionBasis
      (fun i ↦ (Polynomial.differentiable_aeval (p i)).analyticAt α) h0
    exact ⟨f, fun j ↦ nhdsWithin_le_nhds (hf j).eventually_analyticAt, hli, hsol,
      fun j ↦ ⟨_, (hsa hα s).mul (hf j), EventuallyEq.rfl⟩⟩

end TauCeti
