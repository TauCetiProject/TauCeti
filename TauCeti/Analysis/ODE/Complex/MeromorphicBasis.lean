/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.Derivation
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.ODE.Complex.SolutionGerm
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Polynomial

/-!
# Linear equations with a full meromorphic solution basis at a point

Let `∑ i ≤ n, pᵢ(z) y⁽ⁱ⁾ = 0` be a linear differential equation of order `n` whose coefficients are
polynomials over a commutative semiring `k` that maps to `ℂ`, such as a subfield of `ℂ`. Near a
point `α` where the leading coefficient `pₙ` vanishes, solutions may be multivalued or have
essential singularities. The predicate `TauCeti.HasMeromorphicSolutionBasisAt p α` says that this
does not happen: the equation has `n` linearly independent solutions that are meromorphic at `α`.
Poles are allowed.

## Main results

* `TauCeti.hasMeromorphicSolutionBasisAt_iff`: the condition in terms of functions meromorphic at
  `α` that satisfy the equation on a punctured neighbourhood.
* `TauCeti.hasMeromorphicSolutionBasisAt_of_aeval_ne_zero`: the condition always holds where the
  leading coefficient does not vanish.
* `TauCeti.exists_eventuallyEq_sum_of_eventually_analyticAt`: such solutions form a basis of the
  full local solution space. Every solution that is analytic on a punctured neighbourhood of `α` is
  a linear combination of them.
* `TauCeti.HasMeromorphicSolutionBasisAt.meromorphicAt`: in particular, every solution that is
  analytic on a punctured neighbourhood of `α` is meromorphic at `α`.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Definition 2.0.4, pp. 635–636.
-/

public noncomputable section

open Filter Polynomial Topology TopologicalSpace

namespace TauCeti

open meromorphicGerms

variable {k : Type*} [CommSemiring k] [Algebra k ℂ] {n : ℕ} {p : Fin (n + 1) → k[X]} {α : ℂ}

/-- The equation `∑ i ≤ n, pᵢ y⁽ⁱ⁾ = 0` with polynomial coefficients has a *full meromorphic
solution basis* at `α` if it has `n` linearly independent solutions among the germs of functions
meromorphic at `α`. -/
def HasMeromorphicSolutionBasisAt (p : Fin (n + 1) → k[X]) (α : ℂ) : Prop :=
  ∃ y : Fin n → meromorphicGerms ℂ α, LinearIndependent ℂ y ∧
    ∀ j, ∑ i, ofPolynomial k α (p i) * derivation^[i] (y j) = 0

/-- Unfolding `HasMeromorphicSolutionBasisAt`: there are `n` linearly independent solutions in the
field of germs of functions meromorphic at `α`. -/
theorem hasMeromorphicSolutionBasisAt_iff_germ :
    HasMeromorphicSolutionBasisAt p α ↔ ∃ y : Fin n → meromorphicGerms ℂ α, LinearIndependent ℂ y ∧
      ∀ j, ∑ i, ofPolynomial k α (p i) * derivation^[i] (y j) = 0 :=
  Iff.rfl

/-- The germ of a function meromorphic at `α` satisfies the equation with polynomial coefficients
`pᵢ` exactly when the function satisfies it on a punctured neighbourhood of `α`. -/
theorem sum_ofPolynomial_mul_iterate_derivation_mk_eq_zero_iff {f : ℂ → ℂ}
    (hf : MeromorphicAt f α) :
    ∑ i, ofPolynomial k α (p i) * derivation^[i] (mk f hf) = 0 ↔
      ∀ᶠ z in 𝓝[≠] α, ∑ i, aeval z (p i) * iteratedDeriv i f z = 0 := by
  have hP (P : k[X]) : MeromorphicAt (fun z ↦ aeval z P) α :=
    ((Polynomial.differentiable_aeval P).analyticAt α).meromorphicAt
  have hd (i : ℕ) : MeromorphicAt (iteratedDeriv i f) α :=
    iteratedDeriv_eq_iterate (f := f) ▸ hf.iterated_deriv
  simp only [ofPolynomial_eq_mk, iterate_derivation_mk, ← mk_mul]
  rw [← mk_sum _ fun i ↦ (hP (p i)).mul (hd i), ← mk_zero, mk_eq_mk_iff]
  rfl

/-- The equation has a full meromorphic solution basis at `α` exactly when there are `n` functions
meromorphic at `α`, with linearly independent germs, that satisfy it on a punctured neighbourhood
of `α`. -/
theorem hasMeromorphicSolutionBasisAt_iff :
    HasMeromorphicSolutionBasisAt p α ↔ ∃ f : Fin n → ℂ → ℂ, (∀ j, MeromorphicAt (f j) α) ∧
      (∀ c : Fin n → ℂ, (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0) ∧
      ∀ j, ∀ᶠ z in 𝓝[≠] α, ∑ i, aeval z (p i) * iteratedDeriv i (f j) z = 0 := by
  have hcomb {f : Fin n → ℂ → ℂ} (hf : ∀ j, MeromorphicAt (f j) α) (c : Fin n → ℂ) :
      ∑ j, c j • mk (f j) (hf j) = 0 ↔ ∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0 := by
    simp only [← mk_smul]
    rw [← mk_sum _ fun j ↦ (hf j).const_smul (c j), ← mk_zero, mk_eq_mk_iff]
    rfl
  constructor
  · rintro ⟨y, hy, hsol⟩
    choose f hf hfy using fun j ↦ exists_mk (y j)
    obtain rfl : y = fun j ↦ mk (f j) (hf j) := funext fun j ↦ (hfy j).symm
    exact ⟨f, hf, fun c hc ↦ funext (Fintype.linearIndependent_iff.1 hy c ((hcomb hf c).2 hc)),
      fun j ↦ (sum_ofPolynomial_mul_iterate_derivation_mk_eq_zero_iff (hf j)).1 (hsol j)⟩
  · rintro ⟨f, hf, hli, hsol⟩
    exact ⟨fun j ↦ mk (f j) (hf j),
      Fintype.linearIndependent_iff.2 fun c hc ↦ congrFun (hli c ((hcomb hf c).1 hc)),
      fun j ↦ (sum_ofPolynomial_mul_iterate_derivation_mk_eq_zero_iff (hf j)).2 (hsol j)⟩

/-- The monic equation on an open set where the leading coefficient does not vanish. -/
private def monicEquation (hn : 0 < n) (p : Fin (n + 1) → k[X]) (U : Opens ℂ)
    (hU : ∀ z ∈ U, aeval z (p (Fin.last n)) ≠ 0) : LinearEquation U n :=
  .ofLeadingNeZero hn (fun i z ↦ aeval z (p i))
    (fun i ↦ (Polynomial.differentiable_aeval (p i)).differentiableOn) hU

private theorem isSolution_monicEquation_iff {hn : 0 < n} {U : Opens ℂ}
    {hU : ∀ z ∈ U, aeval z (p (Fin.last n)) ≠ 0} {f : ℂ → ℂ} :
    (monicEquation hn p U hU).IsSolution f ↔ AnalyticOnNhd ℂ f U ∧
      ∀ z ∈ U, ∑ i, aeval z (p i) * iteratedDeriv i f z = 0 :=
  LinearEquation.isSolution_ofLeadingNeZero_iff _ _ _ _ _

private theorem extend_sum_smul {U : Opens ℂ} {E : LinearEquation U n} (c : Fin n → ℂ)
    (s : Fin n → E.solutionSpace) {z : ℂ} (hz : z ∈ U) :
    HolomorphicFunctions.extend (∑ j, c j • s j : E.solutionSpace).val z =
      ∑ j, c j * HolomorphicFunctions.extend (s j).val z := by
  simp only [HolomorphicFunctions.extend_apply _ ⟨z, hz⟩]
  simp [AddSubmonoidClass.coe_finsetSum]

/-- **Ordinary points.** Where the leading coefficient does not vanish, the equation has a full
basis of solutions, which are even analytic. -/
theorem hasMeromorphicSolutionBasisAt_of_aeval_ne_zero (h : aeval α (p (Fin.last n)) ≠ 0) :
    HasMeromorphicSolutionBasisAt p α := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨Fin.elim0, linearIndependent_empty_type, fun j ↦ j.elim0⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((Polynomial.continuous_aeval (p (Fin.last n))).continuousAt.eventually_ne h)
  let U : Opens ℂ := ⟨Metric.ball α r, Metric.isOpen_ball⟩
  have hα : α ∈ U := Metric.mem_ball_self hr
  have hUc : IsPreconnected (U : Set ℂ) := (convex_ball α r).isPreconnected
  let E := monicEquation hn p U hball
  have := E.finiteDimensional_solutionSpace_of_isPreconnected hUc
  let b := Module.finBasisOfFinrankEq ℂ E.solutionSpace (E.finrank_solutionSpace_ball hr)
  have hb (j : Fin n) := isSolution_monicEquation_iff.1 ((E.mem_solutionSpace _).1 (b j).property)
  refine hasMeromorphicSolutionBasisAt_iff.2 ⟨fun j ↦ HolomorphicFunctions.extend (b j).val,
    fun j ↦ ((hb j).1 α hα).meromorphicAt, fun c hc ↦ ?_, fun j ↦ ?_⟩
  · refine funext (Fintype.linearIndependent_iff.1 b.linearIndependent c ?_)
    -- The combination vanishes near `α`, so its germ and hence the solution itself is zero.
    refine E.toSolutionGerms_injective_of_isPreconnected hUc hα (Subtype.ext ?_)
    rw [map_zero, LinearEquation.coe_toSolutionGerms, Submodule.coe_zero, ← Germ.coe_zero,
      Germ.coe_eq]
    refine (ContinuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (HolomorphicFunctions.analyticOnNhd_extend subset_rfl _ α hα).continuousAt
      continuousAt_const).1 ?_
    filter_upwards [hc, nhdsWithin_le_nhds (U.isOpen.mem_nhds hα)] with z hz hzU
    exact (extend_sum_smul c b hzU).trans hz
  · filter_upwards [nhdsWithin_le_nhds (U.isOpen.mem_nhds hα)] with z hz using (hb j).2 z hz

/-- **Independent solutions span.** Suppose that `f₁, …, fₙ` are solutions, analytic on a punctured
neighbourhood of `α` and linearly independent there, of an equation of order `n` whose leading
coefficient is not zero. Then every function `g` that is analytic on a punctured neighbourhood of
`α` and satisfies the equation there is a linear combination of `f₁, …, fₙ` near `α`. -/
theorem exists_eventuallyEq_sum_of_eventually_analyticAt [FaithfulSMul k ℂ]
    (hp : p (Fin.last n) ≠ 0) {f : Fin n → ℂ → ℂ}
    (hf : ∀ j, ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ (f j) z)
    (hli : ∀ c : Fin n → ℂ, (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0)
    (hsol : ∀ j, ∀ᶠ z in 𝓝[≠] α, ∑ i, aeval z (p i) * iteratedDeriv i (f j) z = 0) {g : ℂ → ℂ}
    (hg : ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ g z)
    (hgsol : ∀ᶠ z in 𝓝[≠] α, ∑ i, aeval z (p i) * iteratedDeriv i g z = 0) :
    ∃ c : Fin n → ℂ, g =ᶠ[𝓝[≠] α] fun z ↦ ∑ j, c j * f j z := by
  have hlead := Polynomial.eventually_aeval_ne_zero hp α
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨0, ?_⟩
    filter_upwards [hlead, hgsol] with z hz h
    simpa using (mul_eq_zero.1 (by simpa using h)).resolve_left hz
  -- On a punctured disc the solutions live in a space of dimension at most `n`.
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 <| (hlead.and (hg.and (hgsol.and
    ((eventually_all.2 hf).and (eventually_all.2 hsol)))))
  let U : Opens ℂ := ⟨Metric.ball α r \ {α}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hU : ∀ z ∈ U, _ := fun z hz ↦ hball hz
  have hUα : (U : Set ℂ) ∈ 𝓝[≠] α := sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds α hr) _
  have hUc : IsPreconnected (U : Set ℂ) :=
    (isConnected_ball_sdiff_singleton (by simp) α hr).isPreconnected
  let E := monicEquation hn p U fun z hz ↦ (hU z hz).1
  have := E.finiteDimensional_solutionSpace_of_isPreconnected hUc
  have hfE (j : Fin n) : E.IsSolution (f j) := isSolution_monicEquation_iff.2
    ⟨fun z hz ↦ (hU z hz).2.2.2.1 j, fun z hz ↦ (hU z hz).2.2.2.2 j⟩
  have hgE : E.IsSolution g := isSolution_monicEquation_iff.2
    ⟨fun z hz ↦ (hU z hz).2.1, fun z hz ↦ (hU z hz).2.2.1⟩
  let s (j : Fin n) : E.solutionSpace := (hfE j).toSolutionSpace
  have hs (c : Fin n → ℂ) {z : ℂ} (hz : z ∈ U) :
      HolomorphicFunctions.extend (∑ j, c j • s j : E.solutionSpace).val z = ∑ j, c j * f j z := by
    rw [extend_sum_smul c s hz]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [(hfE j).eqOn_extend_toSolutionSpace hz]
  have hsli : LinearIndependent ℂ s := Fintype.linearIndependent_iff.2 fun c hc ↦ by
    refine congrFun (hli c ?_)
    filter_upwards [hUα] with z hz
    rw [← hs c hz, hc]
    simp
  have hspan := hsli.span_eq_top_of_card_eq_finrank' <| le_antisymm
    hsli.fintype_card_le_finrank (by simpa using E.finrank_solutionSpace_le_of_isPreconnected hUc)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1
    (hspan ▸ Submodule.mem_top : hgE.toSolutionSpace ∈ Submodule.span ℂ (Set.range s))
  refine ⟨c, ?_⟩
  filter_upwards [hUα] with z hz
  rw [← hs c hz, hc, hgE.eqOn_extend_toSolutionSpace hz]

/-- If an equation with nonzero leading coefficient has a full meromorphic solution basis at `α`,
then every solution that is analytic on a punctured neighbourhood of `α` is meromorphic at `α`:
there are no solutions with an essential singularity at `α`. -/
theorem HasMeromorphicSolutionBasisAt.meromorphicAt [FaithfulSMul k ℂ]
    (h : HasMeromorphicSolutionBasisAt p α) (hp : p (Fin.last n) ≠ 0) {g : ℂ → ℂ}
    (hg : ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ g z)
    (hgsol : ∀ᶠ z in 𝓝[≠] α, ∑ i, aeval z (p i) * iteratedDeriv i g z = 0) :
    MeromorphicAt g α := by
  obtain ⟨f, hf, hli, hsol⟩ := hasMeromorphicSolutionBasisAt_iff.1 h
  obtain ⟨c, hc⟩ := exists_eventuallyEq_sum_of_eventually_analyticAt hp
    (fun j ↦ (hf j).eventually_analyticAt) hli hsol hg hgsol
  exact (MeromorphicAt.fun_sum fun j _ ↦ (MeromorphicAt.const (c j) α).mul (hf j)).congr hc.symm

end TauCeti
