/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.MeromorphicLaurent
public import TauCeti.Analysis.ODE.Complex.MeromorphicBasis

/-!
# A uniform pole bound for equations with a meromorphic solution basis

Let `∑ i ≤ n, aᵢ y⁽ⁱ⁾ = 0` be a linear differential equation of order `n` whose coefficients `aᵢ`
are meromorphic at `α` and do not all vanish near `α`. If the equation has a full meromorphic
solution basis at `α` (`TauCeti.HasMeromorphicSolutionBasisAt`), then the maximum of the pole
orders of the basis elements bounds the pole order of every solution: there is `N : ℕ` such that
every function `g` analytic on a punctured neighbourhood of `α` and satisfying the equation there
is meromorphic at `α` with `Contour.meromorphicPolarOrderAt g α ≤ N`.

The proof writes `g` as a linear combination of the basis elements near `α`
(`TauCeti.exists_eventuallyEq_sum_of_eventually_analyticAt`); the order of a finite sum is at
least the minimum of the orders of its summands, and multiplying by a nonzero scalar preserves
meromorphic order, while a zero summand has order `⊤`.

## Main result

* `TauCeti.HasMeromorphicSolutionBasisAt.exists_poleOrder_bound`: the uniform pole bound.
-/

public section

noncomputable section

open Filter Topology
open scoped LaurentSeries PowerSeries

namespace TauCeti

open meromorphicGerms

variable {n : ℕ} {α : ℂ}

/-- The negative of the canonical polar order is at most the meromorphic order. -/
private lemma neg_polarOrder_le_meromorphicOrderAt (f : ℂ → ℂ) (s : ℂ) :
    ((-(Contour.meromorphicPolarOrderAt f s : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f s :=
  Contour.meromorphicPolarOrderAt_le_iff.mp le_rfl

/-- A constant multiple of a function has order at least the negative of the function's polar
order. -/
private lemma neg_polarOrder_le_meromorphicOrderAt_mul (f : ℂ → ℂ) (c : ℂ) (s : ℂ) :
    ((-(Contour.meromorphicPolarOrderAt f s : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z => c * f z) s := by
  by_cases hc : c = 0
  · simp [hc, meromorphicOrderAt_const]
  · have hfun : (fun z => c * f z) = c • f := by
      funext z
      simp [smul_eq_mul]
    rw [hfun, meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (x := s) hc]
    exact neg_polarOrder_le_meromorphicOrderAt f s

/-- The arithmetic step of the finite-sum bound: the negative sum of polar orders over an
insertion is at most the minimum of the two pieces. -/
private lemma neg_sum_insert_le_min {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ → ℂ)
    (j : ι) (hj : j ∉ s) :
    ((-((∑ k ∈ insert j s, Contour.meromorphicPolarOrderAt (f k) α : ℕ) : ℤ) : ℤ) :
        WithTop ℤ) ≤
      min (((-(Contour.meromorphicPolarOrderAt (f j) α : ℤ) : ℤ) : WithTop ℤ))
        (((-(∑ k ∈ s, Contour.meromorphicPolarOrderAt (f k) α : ℕ) : ℤ) : ℤ) :
          WithTop ℤ) := by
  set Ns : ℕ := ∑ k ∈ s, Contour.meromorphicPolarOrderAt (f k) α with hNs_def
  have hsum_insert : (∑ k ∈ insert j s, Contour.meromorphicPolarOrderAt (f k) α : ℕ) =
      Contour.meromorphicPolarOrderAt (f j) α + Ns := by
    rw [Finset.sum_insert hj, hNs_def]
  rw [hsum_insert, hNs_def]
  refine le_min ?_ ?_
  · apply WithTop.coe_le_coe.mpr
    rw [Nat.cast_add]
    omega
  · apply WithTop.coe_le_coe.mpr
    rw [Nat.cast_add]
    omega

/-- A finite sum of meromorphic functions has order at least the negative of the sum of their
canonical polar orders. -/
private theorem neg_sum_polarOrder_le_meromorphicOrderAt_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ j ∈ s, MeromorphicAt (f j) α) (c : ι → ℂ) :
    ((-((∑ j ∈ s, Contour.meromorphicPolarOrderAt (f j) α : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z => ∑ j ∈ s, c j * f j z) α := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [meromorphicOrderAt_const]
  | insert j s hj ih =>
    have hf' : ∀ k ∈ s, MeromorphicAt (f k) α := fun k hk => hf k (Finset.mem_insert_of_mem hk)
    have hjM : MeromorphicAt (f j) α := hf j (Finset.mem_insert_self j s)
    have hsumM : MeromorphicAt (fun z => ∑ k ∈ s, c k * f k z) α :=
      MeromorphicAt.fun_sum fun k hk => (MeromorphicAt.const (c k) α).mul (hf' k hk)
    have htermM : MeromorphicAt (fun z => c j * f j z) α :=
      (MeromorphicAt.const (c j) α).mul hjM
    have htermOrder := neg_polarOrder_le_meromorphicOrderAt_mul (f j) (c j) α
    have hadd := meromorphicOrderAt_add htermM hsumM
    have hadd' : meromorphicOrderAt (fun z => ∑ k ∈ insert j s, c k * f k z) α =
        meromorphicOrderAt ((fun z => c j * f j z) + fun z => ∑ k ∈ s, c k * f k z) α := by
      congr 1
      funext z
      rw [Finset.sum_insert hj]
      rfl
    rw [hadd']
    exact (neg_sum_insert_le_min s f j hj).trans
      ((min_le_min htermOrder (ih hf')).trans hadd)

/-- **Uniform pole bound.** If an equation with meromorphic coefficients at `α`, not all vanishing
near `α`, has a full meromorphic solution basis at `α`, then the pole order of every solution
analytic on a punctured neighbourhood of `α` is bounded by the sum of the pole orders of the basis
elements. -/
theorem HasMeromorphicSolutionBasisAt.exists_poleOrder_bound
    {a : Fin (n + 1) → ℂ → ℂ} (ha : ∀ i, MeromorphicAt (a i) α)
    (h : HasMeromorphicSolutionBasisAt fun i => mk (a i) (ha i))
    (ha0 : ∀ᶠ z in 𝓝[≠] α, ∃ i, a i z ≠ 0) :
    ∃ N : ℕ, ∀ g : ℂ → ℂ, (∀ᶠ z in 𝓝[≠] α, AnalyticAt ℂ g z) →
      (∀ᶠ z in 𝓝[≠] α, ∑ i, a i z * iteratedDeriv i g z = 0) →
      MeromorphicAt g α ∧ Contour.meromorphicPolarOrderAt g α ≤ N := by
  obtain ⟨f, hf, hli, hsol⟩ := (hasMeromorphicSolutionBasisAt_mk_iff ha).1 h
  refine ⟨∑ j, Contour.meromorphicPolarOrderAt (f j) α, ?_⟩
  intro g hg hgsol
  have hgM : MeromorphicAt g α :=
    HasMeromorphicSolutionBasisAt.meromorphicAt (a := a) h ha0 hg hgsol
  refine ⟨hgM, ?_⟩
  obtain ⟨c, hc⟩ := exists_eventuallyEq_sum_of_eventually_analyticAt ha0
    (fun j => (hf j).eventually_analyticAt) hli hsol hg hgsol
  have hord : meromorphicOrderAt g α =
      meromorphicOrderAt (fun z => ∑ j, c j * f j z) α :=
    meromorphicOrderAt_congr hc
  rw [Contour.meromorphicPolarOrderAt_le_iff, hord]
  exact neg_sum_polarOrder_le_meromorphicOrderAt_sum (Finset.univ : Finset (Fin n))
    f (fun j _ => hf j) c

end TauCeti
