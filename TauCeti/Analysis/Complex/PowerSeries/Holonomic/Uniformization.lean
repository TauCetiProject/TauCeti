/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Uniformizes
public import TauCeti.Analysis.Complex.PowerSeries.Holonomic.Integral
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Analytic.Polynomial.Basic
import TauCeti.Analysis.Contour.MeromorphicLaurent
import TauCeti.Analysis.Meromorphic.Order
import TauCeti.Analysis.ODE.Complex.Continuation
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.Topology.Algebra.Polynomial.Root.Isolated

/-!
# Uniformization of holonomic power series after clearing poles

Let `U ⊆ ℂ` contain `0`, and let `f` be a power series that is holonomic on `U`: it satisfies a
linear differential equation with polynomial coefficients and nonzero leading coefficient that has a
full basis of meromorphic solutions at every point of `U`. Then `f` converges near `0`, and it
continues along every path in `U` as a meromorphic function whose poles lie at the finitely many
singular points of the equation in `U`. Let `p` be a rational function over `ℚ` without poles on
`U`. If the equation has algebraic coefficients, then the poles are cleared by a factor `q(p)` with
`q` a nonzero polynomial over `ℤ`: it suffices that `q` vanishes to high order at the algebraic
numbers `p(α)`, for `α` a singular point in `U`. So if `φ` is a holomorphic map from a simply
connected domain to `U` with `φ 0 = 0`, then `q(p) f` is uniformized along `φ` by a function
holomorphic on the whole domain.

The factor has integer coefficients because it must preserve integrality: if `p ∘ χ` and `f ∘ χ`
have integral coefficients, then so does the pullback of `q(p) f` along `χ`.

## Main results

* `PowerSeries.IsHolonomicOn.exists_forall_uniformizes`: the pole-clearing polynomial `q` for one
  series that is holonomic on `U` over a field of algebraic numbers. It works for all maps
  `φ` at once, and so does each of its multiples.
* `TauCeti.exists_forall_uniformizes_of_mem_integralHolonomicSeries`: if `p ∘ χ` has integral
  coefficients, a common polynomial `q` for a finite family in the ring `H(U, χ, ℤ)`, with `q(p) fᵢ`
  again in this ring.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), proof of Corollary 2.0.5, p. 636.
-/

public section

open Filter PowerSeries Set TauCeti TauCeti.meromorphicGerms Topology
open scoped LaurentSeries Polynomial

variable {k : Type*} [Field k] [Algebra k ℂ] {n : ℕ} {P : Fin (n + 1) → k[X]} {U : Set ℂ}

namespace TauCeti

/-- **Clearing the poles of all solutions.** Let the equation with coefficients `Pᵢ`, polynomials
with algebraic coefficients, have a full meromorphic solution basis at every point of `U`. Let `θ`
be analytic on `U` and take algebraic values at algebraic numbers. Then there is a nonzero
polynomial `q` over `ℤ` such that, for every multiple `r` of `q`, every point of `U` has a basis of
solutions `fⱼ` near it for which `r(θ) fⱼ` is analytic. -/
private theorem exists_polynomial_clearing [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
    (hP : P (Fin.last n) ≠ 0)
    (hU : ∀ α ∈ U, HasMeromorphicSolutionBasisAt fun i ↦ ofPolynomial k α (P i)) {θ : ℂ → ℂ}
    (hθ : ∀ α ∈ U, AnalyticAt ℂ θ α) (hθa : ∀ α ∈ U, IsAlgebraic ℚ α → IsAlgebraic ℚ (θ α)) :
    ∃ q : ℤ[X], q ≠ 0 ∧ ∀ r, q ∣ r → ∀ α ∈ U, ∃ f : Fin n → ℂ → ℂ,
      (∀ j, ∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ (f j) z) ∧
      (∀ c : Fin n → ℂ, (∀ᶠ z in 𝓝[≠] α, ∑ j, c j * f j z = 0) → c = 0) ∧
      (∀ j, ∀ᶠ z in 𝓝[≠] α, ∑ i, Polynomial.aeval z (P i) * iteratedDeriv i (f j) z = 0) ∧
      ∀ j, ∃ h, AnalyticAt ℂ h α ∧ (fun z ↦ Polynomial.aeval (θ z) r) * f j =ᶠ[𝓝[≠] α] h := by
  classical
  -- The singular points in `U` are finitely many algebraic numbers.
  have hfin : {α | α ∈ U ∧ Polynomial.aeval α (P (Fin.last n)) = 0}.Finite :=
    ((P (Fin.last n)).rootSet_finite ℂ).subset fun α hα ↦ Polynomial.mem_rootSet.2 ⟨hP, hα.2⟩
  have hroot (α : ℂ) (hα : α ∈ U ∧ Polynomial.aeval α (P (Fin.last n)) = 0) :
      ∃ r : ℤ[X], r ≠ 0 ∧ Polynomial.aeval (θ α) r = 0 :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 <| hθa α hα.1 <|
      IsAlgebraic.restrictScalars ℚ (S := k) ⟨_, hP, hα.2⟩
  choose! r hr0 hr using hroot
  choose! y hy hyli hysol using fun α hα ↦
    hasMeromorphicSolutionBasisAt_ofPolynomial_iff.1 (hU α hα)
  -- The pole of `y α j` at `α`, of order at most `N α j`, is cleared by the `N α j`-th power of
  -- `r α`.
  let N (α : ℂ) (j : Fin n) : ℕ := Contour.meromorphicPolarOrderAt (y α j) α
  have hN (α : ℂ) (j : Fin n) : ((-N α j : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (y α j) α :=
    Contour.meromorphicPolarOrderAt_le_iff.1 le_rfl
  refine ⟨∏ α ∈ hfin.toFinset, ∏ j, r α ^ N α j, ?_, fun s hs α hα ↦ ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun α hα ↦ Finset.prod_ne_zero_iff.2 fun j _ ↦
      pow_ne_zero _ (hr0 α (hfin.mem_toFinset.1 hα))
  by_cases h0 : Polynomial.aeval α (P (Fin.last n)) = 0
  · refine ⟨y α, fun j ↦ (hy α hα j).eventually_analyticAt, hyli α hα, hysol α hα, fun j ↦ ?_⟩
    have hsa (s : ℤ[X]) : AnalyticAt ℂ (fun z ↦ Polynomial.aeval (θ z) s) α :=
      (hθ α hα).aeval_polynomial s
    refine ((hsa s).meromorphicAt.mul (hy α hα j)).meromorphicOrderAt_nonneg_iff.1 ?_
    rw [mul_comm]
    refine (hsa s).meromorphicOrderAt_mul_nonneg_of_le (hN α j) ?_
    obtain ⟨t, rfl⟩ : r α ^ N α j ∣ s := (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans <|
      (Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 ⟨hα, h0⟩)).trans hs
    have h1 : (1 : ℕ∞) ≤ analyticOrderAt (fun z ↦ Polynomial.aeval (θ z) (r α)) α :=
      Order.one_le_iff_ne_zero.2 ((hsa _).analyticOrderAt_ne_zero.2 (hr α ⟨hα, h0⟩))
    have h2 := analyticOrderAt_mul ((hsa (r α)).pow (N α j)) (hsa t)
    rw [analyticOrderAt_pow (hsa (r α))] at h2
    simp only [map_mul, map_pow]
    refine le_trans ?_ (h2.symm ▸ le_self_add)
    simpa using nsmul_le_nsmul_right h1 (N α j)
  · -- At an ordinary point there is nothing to clear.
    obtain ⟨f, hf, hli, hsol⟩ := exists_analyticAt_solutionBasis
      (fun i ↦ (Polynomial.differentiable_aeval (P i)).analyticAt α) h0
    exact ⟨f, fun j ↦ nhdsWithin_le_nhds (hf j).eventually_analyticAt, hli, hsol,
      fun j ↦ ⟨_, ((hθ α hα).aeval_polynomial s).mul (hf j), EventuallyEq.rfl⟩⟩

end TauCeti

namespace PowerSeries

/-- **Uniformization after clearing poles.** Let `f` be holonomic on `U` over a field of algebraic
numbers, and let `p` be a rational function over `ℚ` without poles on `U`. Then there is a nonzero
polynomial `q` over `ℤ` with the following property for each of its multiples `r`. For every
holomorphic map `φ : D → U` from a simply connected open set containing `0`, with `φ 0 = 0`, the
series `r(p) f` is uniformized along `φ` by a function holomorphic on `D`. -/
theorem IsHolonomicOn.exists_forall_uniformizes [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k]
    {f : ℂ⟦X⟧} (hf : IsHolonomicOn k U f) {p : RatFunc ℚ}
    (hp : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0) {pSeries : ℚ⟦X⟧}
    (hreg : (pSeries : ℚ⸨X⸩) = p) :
    ∃ q : ℤ[X], q ≠ 0 ∧ ∀ r, q ∣ r → ∀ {D : Set ℂ} {φ : ℂ → ℂ}, IsOpen D → IsSimplyConnected D →
      0 ∈ D → AnalyticOnNhd ℂ φ D → MapsTo φ D U → φ 0 = 0 → ∃ u, AnalyticOnNhd ℂ u D ∧
        Uniformizes φ (map (algebraMap ℚ ℂ) (Polynomial.aeval pSeries r) * f) u := by
  -- If `0 ∉ U`, there are no such maps `φ`.
  by_cases h0 : 0 ∈ U
  swap
  · exact ⟨1, one_ne_zero, fun _ _ _ _ _ _ h0D _ hmaps hφ0 ↦ (h0 (hφ0 ▸ hmaps h0D)).elim⟩
  obtain ⟨n, P, hP, hPf, hU⟩ := isHolonomicOn_def.1 hf
  obtain ⟨F, hF, rfl, hFsol⟩ := (hU 0 h0).exists_taylorSeries_eq (fun h ↦ hP (congrFun h _)) hPf
  have hθ (α : ℂ) (hα : α ∈ U) : AnalyticAt ℂ (fun z ↦ p.eval (algebraMap ℚ ℂ) z) α :=
    analyticAt_id.ratFunc_eval (hp α hα)
  have hθa (α : ℂ) (_ : α ∈ U) (hα : IsAlgebraic ℚ α) :
      IsAlgebraic ℚ (p.eval (algebraMap ℚ ℂ) α) := by
    have hmem (s : ℚ[X]) : IsAlgebraic ℚ (Polynomial.aeval α s) :=
      not_not.1 fun h ↦ (transcendental_aeval_iff.1 h).1 hα
    rw [RatFunc.eval_algebraMap_eq_div, div_eq_mul_inv]
    exact (hmem p.num).mul (hmem p.denom).inv
  obtain ⟨q, hq, H⟩ := exists_polynomial_clearing hP hU hθ hθa
  refine ⟨q, hq, fun r hr D φ hDo hDc h0D hφ hmaps hφ0 ↦ ?_⟩
  -- `r(p) f` continues inside `U`; pull the continuation back along `φ` and use monodromy on `D`.
  have hcont := ContinuesInside.of_solutionBasis (a := fun i z ↦ Polynomial.aeval z (P i))
    (fun α _ ↦ (Polynomial.eventually_aeval_ne_zero hP α).mono fun _ hz ↦ ⟨_, hz⟩) (H r hr)
    (nhdsWithin_le_nhds hF.eventually_analyticAt) hFsol
    (((hθ 0 h0).aeval_polynomial r).mul hF) EventuallyEq.rfl
  obtain ⟨u, hu, hueq⟩ := ((hφ0.symm ▸ hcont).comp_analyticOnNhd hφ hmaps).exists_analyticOnNhd
    hDo hDc h0D
  refine ⟨u, hu, Uniformizes.congr ?_ EventuallyEq.rfl hueq.symm⟩
  exact (uniformizes_map_algebraMap_iff.2 ((uniformizes_ratFunc_eval φ hreg).aeval r)).mul
    (uniformizes_taylorSeries hF φ)

end PowerSeries

namespace TauCeti

/-- **Common pole clearing for a finite family.** Let `p` be a rational function over `ℚ` without
poles on `U` such that `p ∘ χ` has integral coefficients. For a finite family `fᵢ` in `H(U, χ, ℤ)`
there is a nonzero polynomial `q` over `ℤ` such that every `q(p) fᵢ` lies in `H(U, χ, ℤ)` and, for
every holomorphic map `φ : D → U` from a simply connected open set containing `0`, with `φ 0 = 0`,
is uniformized along `φ` by a function holomorphic on `D`. -/
theorem exists_forall_uniformizes_of_mem_integralHolonomicSeries {ι : Type*} [Finite ι]
    {χ : ℚ⟦X⟧} {hχ : HasSubst χ} {f : ι → ℚ⟦X⟧} (hf : ∀ i, f i ∈ integralHolonomicSeries U hχ)
    {p : RatFunc ℚ} (hp : ∀ α ∈ U, Polynomial.aeval α p.denom ≠ 0) {pSeries : ℚ⟦X⟧}
    (hreg : (pSeries : ℚ⸨X⸩) = p) (hpχ : IntegralSeries ℤ (pSeries.subst χ)) :
    ∃ q : ℤ[X], q ≠ 0 ∧
      (∀ i, Polynomial.aeval pSeries q * f i ∈ integralHolonomicSeries U hχ) ∧
      ∀ {D : Set ℂ} {φ : ℂ → ℂ}, IsOpen D → IsSimplyConnected D → 0 ∈ D → AnalyticOnNhd ℂ φ D →
        MapsTo φ D U → φ 0 = 0 → ∀ i, ∃ u, AnalyticOnNhd ℂ u D ∧
          Uniformizes φ (Polynomial.aeval pSeries q * f i) u := by
  have := Fintype.ofFinite ι
  choose q hq hqu using fun i ↦
    (mem_integralHolonomicSeries.1 (hf i)).1.exists_forall_uniformizes hp hreg
  refine ⟨∏ i, q i, Finset.prod_ne_zero_iff.2 fun i _ ↦ hq i, fun i ↦ ?_,
    fun hDo hDc h0D hφ hmaps hφ0 i ↦ ?_⟩
  · exact mul_mem (adjoin_le_integralHolonomicSeries hreg hpχ
      (Polynomial.aeval_mem_adjoin_singleton ℤ pSeries)) (hf i)
  · obtain ⟨u, hu, hfu⟩ := hqu i _ (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
      hDo hDc h0D hφ hmaps hφ0
    exact ⟨u, hu, uniformizes_map_algebraMap_iff.1 (by rwa [map_mul])⟩

end TauCeti
