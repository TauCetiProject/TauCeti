/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.MultiplicativeRank
import TauCeti.NumberTheory.Transcendental.Baker.LinearIndependence

/-!
# Corollaries of Baker's theorem

Let `𝓛 = TauCeti.algebraicLogs` be the `ℚ`-vector space of logarithms of algebraic numbers, the
complex numbers `λ` with `exp λ` algebraic; no branch of the logarithm is chosen. Baker's theorem
(`TauCeti.Baker.eq_zero_of_add_sum_mul_eq_zero`) says that `1` and `ℚ`-linearly independent
elements of `𝓛` are linearly independent over the algebraic numbers. This file derives its
classical consequences, most of which assume no independence of the logarithms.

Every linear form `β₁λ₁ + ⋯ + βₙλₙ` with `λᵢ ∈ 𝓛` and algebraic `βᵢ` can be rewritten as a linear
form `γ₁μ₁ + ⋯ + γᵣμᵣ` in a `ℚ`-basis `μ₁, …, μᵣ` of the `ℚ`-span of the `λᵢ`, whose coefficients
`γₖ = ∑ᵢ cᵢₖ βᵢ` are rational combinations of the `βᵢ`. Baker's theorem applies to the latter. In
this way:

* a nonzero linear form `β₁λ₁ + ⋯ + βₙλₙ` is transcendental (Baker, Theorem 2.2);
* `β₀ + β₁λ₁ + ⋯ + βₙλₙ ≠ 0` and `exp (β₀ + β₁λ₁ + ⋯ + βₙλₙ)` is transcendental for algebraic
  `β₀ ≠ 0` (Baker, Theorems 2.2 and 2.3);
* `exp (β₁λ₁ + ⋯ + βₙλₙ)` is transcendental when the `λᵢ` are not all zero and `1, β₁, …, βₙ` are
  linearly independent over `ℚ` (Baker, Theorem 2.4), or when the `λᵢ` are linearly independent
  over `ℚ` and the `βᵢ` are not all rational. In Mathlib's principal branch,
  `α₁ ^ β₁ ⋯ αₙ ^ βₙ` is then transcendental for nonzero algebraic `αᵢ`, not all equal to `1`.
  This generalises the Gelfond–Schneider theorem, the case `n = 1`.

Irrationality of each `βᵢ` is not enough in the last statement: `2 ^ √2 · 2 ^ (-√2) = 1`.

## Main results

* `TauCeti.Baker.transcendental_sum_mul`: a nonzero linear form in logarithms of algebraic numbers
  with algebraic coefficients is transcendental.
* `TauCeti.Baker.add_sum_mul_ne_zero`: `β₀ + β₁λ₁ + ⋯ + βₙλₙ ≠ 0` for algebraic `β₀ ≠ 0`.
* `TauCeti.Baker.transcendental_exp_add_sum_mul`: `exp (β₀ + β₁λ₁ + ⋯ + βₙλₙ)` is transcendental
  for algebraic `β₀ ≠ 0`.
* `TauCeti.Baker.transcendental_exp_sum_mul`: `exp (β₁λ₁ + ⋯ + βₙλₙ)` is transcendental when the
  `λᵢ` are not all zero and `1, β₁, …, βₙ` are linearly independent over `ℚ`.
* `TauCeti.Baker.transcendental_prod_cpow`: its principal-branch form, the transcendence of
  `α₁ ^ β₁ ⋯ αₙ ^ βₙ`.
* `TauCeti.Baker.transcendental_exp_sum_mul_of_linearIndependent`: for `ℚ`-linearly independent
  `λ₁, …, λₙ ∈ 𝓛` and algebraic `β₁, …, βₙ`, not all rational, `exp (β₁λ₁ + ⋯ + βₙλₙ)` is
  transcendental.
* `TauCeti.Baker.transcendental_exp_sum_mul_of_forall_prod_exp_zpow_eq_one`: the same conclusion
  when the algebraic numbers `αᵢ = exp λᵢ` are multiplicatively independent.
* `TauCeti.transcendental_pi_add_log_two`: `π + log 2` is transcendental.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2,
  Theorems 2.2–2.4.
* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 4, §4.3, Corollary 4.20.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, §1.1, p. 4.
-/

public section

open Complex

namespace TauCeti

namespace Baker

/-- **Transcendence of `α₁ ^ β₁ ⋯ αₙ ^ βₙ`.** If `λ₁, …, λₙ ∈ 𝓛` are linearly independent over
`ℚ` and `β₁, …, βₙ` are algebraic numbers, not all rational, then `exp (β₁λ₁ + ⋯ + βₙλₙ)` is
transcendental. -/
theorem transcendental_exp_sum_mul_of_linearIndependent {ι : Type*} [Fintype ι] {l : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) (hind : LinearIndependent ℚ l) {β : ι → ℂ}
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hβℚ : ∃ i, ∀ q : ℚ, β i ≠ q) :
    Transcendental ℚ (exp (∑ i, β i * l i)) := by
  intro halg
  obtain ⟨i₀, hi₀⟩ := hβℚ
  by_cases hspan : ∑ i, β i * l i ∈ Submodule.span ℚ (Set.range l)
  · -- `∑ᵢ βᵢ λᵢ = ∑ᵢ rᵢ λᵢ` with rational `rᵢ`, so `∑ᵢ (βᵢ - rᵢ) λᵢ = 0` and `β = r`.
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hspan
    have hsum : ∑ i, (β i - r i) * l i = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← hr, Rat.smul_def, sub_self]
    have hβr : (fun i ↦ β i - r i) = 0 := by
      by_contra hne
      refine transcendental_sum_mul_of_linearIndependent hl hind (β := fun i ↦ β i - r i)
        (fun i ↦ (hβ i).sub (isAlgebraic_algebraMap (r i))) hne ?_
      rw [hsum]
      exact isAlgebraic_zero
    exact hi₀ (r i₀) (sub_eq_zero.1 (congrFun hβr i₀))
  · -- `∑ᵢ βᵢ λᵢ, λ₁, …, λₙ` are linearly independent, and `-1` is a nonzero coefficient of the
    -- vanishing combination `-(∑ᵢ βᵢ λᵢ) + ∑ᵢ βᵢ λᵢ`.
    refine transcendental_sum_mul_of_linearIndependent (β := fun o ↦ Option.casesOn' o (-1) β)
      (fun o ↦ ?_) (hind.option hspan) (fun o ↦ ?_) (Function.ne_iff.2 ⟨none, by simp⟩) ?_
    · cases o
      exacts [mem_algebraicLogs.2 halg, hl _]
    · cases o
      exacts [isAlgebraic_one.neg, hβ _]
    · rw [Fintype.sum_option]
      simpa using isAlgebraic_zero

/-- **Transcendence of `α₁ ^ β₁ ⋯ αₙ ^ βₙ`** (Evertse, Corollary 4.20). Let `λ₁, …, λₙ` be
logarithms of algebraic numbers `αᵢ = exp λᵢ` that are multiplicatively independent:
`α₁ ^ k₁ ⋯ αₙ ^ kₙ = 1` with `k ∈ ℤⁿ` only for `k = 0`. If `β₁, …, βₙ` are algebraic numbers, not
all rational, then `exp (β₁λ₁ + ⋯ + βₙλₙ)` is transcendental. -/
theorem transcendental_exp_sum_mul_of_forall_prod_exp_zpow_eq_one {ι : Type*} [Fintype ι]
    {l : ι → ℂ} (hl : ∀ i, IsAlgebraic ℚ (exp (l i)))
    (hmul : ∀ k : ι → ℤ, ∏ i, exp (l i) ^ k i = 1 → k = 0) {β : ι → ℂ}
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hβℚ : ∃ i, ∀ q : ℚ, β i ≠ q) :
    Transcendental ℚ (exp (∑ i, β i * l i)) :=
  transcendental_exp_sum_mul_of_linearIndependent (fun i ↦ mem_algebraicLogs.2 (hl i))
    (linearIndependent_rat_of_forall_prod_exp_zpow_eq_one hmul) hβ hβℚ

/-- Finitely many logarithms `λᵢ ∈ 𝓛` of algebraic numbers are rational combinations
`λᵢ = ∑ₖ cᵢₖ μₖ` of `ℚ`-linearly independent `μₖ ∈ 𝓛`: take a `ℚ`-basis of the `ℚ`-span of the
`λᵢ`. -/
private theorem exists_linearIndependent_eq_sum_mul {ι : Type*} [Finite ι] {l : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) :
    ∃ (r : ℕ) (m : Fin r → ℂ) (c : ι → Fin r → ℚ), (∀ k, m k ∈ algebraicLogs) ∧
      LinearIndependent ℚ m ∧ ∀ i, l i = ∑ k, (c i k : ℂ) * m k := by
  let V := Submodule.span ℚ (Set.range l)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range l)
  let b := Module.finBasis ℚ V
  refine ⟨_, fun k ↦ b k, fun i ↦ b.repr ⟨l i, Submodule.subset_span ⟨i, rfl⟩⟩,
    fun k ↦ Submodule.span_le.2 (Set.range_subset_iff.2 hl) (b k).property,
    b.linearIndependent.map' V.subtype V.ker_subtype, fun i ↦ ?_⟩
  have h := congrArg Subtype.val (b.sum_repr ⟨l i, Submodule.subset_span ⟨i, rfl⟩⟩).symm
  simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at h
  exact h

/-- Rewriting a linear form `∑ᵢ βᵢλᵢ` in the `λᵢ = ∑ₖ cᵢₖ μₖ` as the linear form
`∑ₖ (∑ᵢ βᵢ cᵢₖ) μₖ` in the `μₖ`. -/
private theorem sum_mul_eq_sum_sum_mul {ι κ : Type*} [Fintype ι] [Fintype κ] {l : ι → ℂ}
    {m : κ → ℂ} {c : ι → κ → ℚ} (h : ∀ i, l i = ∑ k, (c i k : ℂ) * m k) (β : ι → ℂ) :
    ∑ i, β i * l i = ∑ k, (∑ i, β i * c i k) * m k := by
  simp_rw [h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- A rational combination `∑ᵢ βᵢ cᵢ` of algebraic numbers `βᵢ` is algebraic. -/
private theorem isAlgebraic_sum_mul_ratCast {ι : Type*} [Fintype ι] {β : ι → ℂ}
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (c : ι → ℚ) : IsAlgebraic ℚ (∑ i, β i * c i) :=
  (Subalgebra.mem_algebraicClosure ℚ ℂ).1 <| Subalgebra.sum_mem _ fun i _ ↦
    (Subalgebra.mem_algebraicClosure ℚ ℂ).2 <| (hβ i).mul (isAlgebraic_ratCast ℚ (c i))

/-- **Baker's theorem on linear forms in logarithms** (Baker, Theorem 2.2). Let `λ₁, …, λₙ ∈ 𝓛`
be logarithms of algebraic numbers and `β₁, …, βₙ` algebraic numbers. If `β₁λ₁ + ⋯ + βₙλₙ` is
nonzero, then it is transcendental. No independence of the `λᵢ` is assumed. -/
theorem transcendental_sum_mul {ι : Type*} [Fintype ι] {l : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) {β : ι → ℂ} (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hΛ : ∑ i, β i * l i ≠ 0) : Transcendental ℚ (∑ i, β i * l i) := by
  -- Rewrite the linear form in a `ℚ`-basis `μ` of the span of the `λᵢ`.
  obtain ⟨r, m, c, hm, hind, hlc⟩ := exists_linearIndependent_eq_sum_mul hl
  rw [sum_mul_eq_sum_sum_mul hlc] at hΛ ⊢
  refine transcendental_sum_mul_of_linearIndependent hm hind
    (fun k ↦ isAlgebraic_sum_mul_ratCast hβ fun i ↦ c i k) fun h ↦ hΛ ?_
  exact Finset.sum_eq_zero fun k _ ↦ by rw [congrFun h k, Pi.zero_apply, zero_mul]

/-- **Baker's theorem**, inhomogeneous form (Baker, Theorem 2.2). Let `λ₁, …, λₙ ∈ 𝓛` be
logarithms of algebraic numbers and `β₀, β₁, …, βₙ` algebraic numbers. If `β₀ ≠ 0`, then
`β₀ + β₁λ₁ + ⋯ + βₙλₙ ≠ 0`. -/
theorem add_sum_mul_ne_zero {ι : Type*} [Fintype ι] {l : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) {β₀ : ℂ} {β : ι → ℂ} (hβ₀ : IsAlgebraic ℚ β₀)
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hβ₀0 : β₀ ≠ 0) : β₀ + ∑ i, β i * l i ≠ 0 := by
  intro h
  -- Then `β₁λ₁ + ⋯ + βₙλₙ = -β₀` would be nonzero and algebraic.
  have hΛ := eq_neg_of_add_eq_zero_right h
  refine transcendental_sum_mul hl hβ (by rw [hΛ]; exact neg_ne_zero.2 hβ₀0) ?_
  rw [hΛ]
  exact hβ₀.neg

/-- **Transcendence of `exp (β₀ + β₁λ₁ + ⋯ + βₙλₙ)`** (Baker, Theorem 2.3). Let `λ₁, …, λₙ ∈ 𝓛`
be logarithms of algebraic numbers and `β₀, β₁, …, βₙ` algebraic numbers. If `β₀ ≠ 0`, then
`exp (β₀ + β₁λ₁ + ⋯ + βₙλₙ)` is transcendental. In particular `e ^ β₀ = exp β₀` is
transcendental, which is the Hermite–Lindemann theorem. -/
theorem transcendental_exp_add_sum_mul {ι : Type*} [Fintype ι] {l : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) {β₀ : ℂ} {β : ι → ℂ} (hβ₀ : IsAlgebraic ℚ β₀)
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hβ₀0 : β₀ ≠ 0) :
    Transcendental ℚ (exp (β₀ + ∑ i, β i * l i)) := by
  intro halg
  -- `λ = β₀ + ∑ᵢ βᵢλᵢ` lies in `𝓛`, and `β₀ - λ + ∑ᵢ βᵢλᵢ = 0` contradicts
  -- `add_sum_mul_ne_zero` for the logarithms `λ, λ₁, …, λₙ`.
  refine add_sum_mul_ne_zero (l := fun o : Option ι ↦ o.elim (β₀ + ∑ i, β i * l i) l)
    (β := fun o : Option ι ↦ o.elim (-1) β) (fun o ↦ ?_) hβ₀ (fun o ↦ ?_) hβ₀0 ?_
  · cases o
    exacts [mem_algebraicLogs.2 halg, hl _]
  · cases o
    exacts [isAlgebraic_one.neg, hβ _]
  · simp [Fintype.sum_option]

/-- **Transcendence of `exp (β₁λ₁ + ⋯ + βₙλₙ)`** (Baker, Theorem 2.4; Waldschmidt, the corollary
of Theorem 1.6). Let `λ₁, …, λₙ ∈ 𝓛` be logarithms of algebraic numbers, not all zero, and let
`β₁, …, βₙ` be algebraic numbers such that `1, β₁, …, βₙ` are linearly independent over `ℚ`. Then
`exp (β₁λ₁ + ⋯ + βₙλₙ)` is transcendental. No branch of the logarithm is chosen: for instance
`λ = 2πi` has `exp λ = 1`, and `exp (√2 · 2πi)` is transcendental. -/
theorem transcendental_exp_sum_mul {ι : Type*} [Fintype ι] {l β : ι → ℂ} (hl0 : ∃ i, l i ≠ 0)
    (hl : ∀ i, l i ∈ algebraicLogs) (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hβli : LinearIndependent ℚ fun o : Option ι ↦ o.elim 1 β) :
    Transcendental ℚ (exp (∑ i, β i * l i)) := by
  -- Rewrite the linear form in a `ℚ`-basis `μ` of the span of the `λᵢ`, as `∑ₖ γₖ μₖ` with
  -- `γₖ = ∑ᵢ βᵢ cᵢₖ`.
  obtain ⟨r, m, c, hm, hind, hlc⟩ := exists_linearIndependent_eq_sum_mul hl
  obtain ⟨i₀, hi₀⟩ := hl0
  -- Since `λ_{i₀} ≠ 0`, some coefficient `c_{i₀ k}` is nonzero.
  obtain ⟨k, hk⟩ : ∃ k, c i₀ k ≠ 0 := by
    by_contra! h
    exact hi₀ (by simp [hlc i₀, h])
  rw [sum_mul_eq_sum_sum_mul hlc]
  refine transcendental_exp_sum_mul_of_linearIndependent hm hind
    (fun k ↦ isAlgebraic_sum_mul_ratCast hβ fun i ↦ c i k) ⟨k, fun q hq ↦ hk ?_⟩
  -- If `γₖ = q` were rational, then `-q · 1 + ∑ᵢ cᵢₖ βᵢ = 0` would be a nontrivial relation over
  -- `ℚ` between `1, β₁, …, βₙ`.
  refine Fintype.linearIndependent_iff.1 hβli (fun o ↦ o.elim (-q) fun i ↦ c i k) ?_ (some i₀)
  simp only [Fintype.sum_option, Option.elim, Rat.smul_def, mul_one, Rat.cast_neg, ← hq]
  simp [mul_comm]

/-- **Transcendence of `α₁ ^ β₁ ⋯ αₙ ^ βₙ`** (Baker, Theorem 2.4), in Mathlib's principal
branch. Let `α₁, …, αₙ` be nonzero algebraic numbers, not all equal to `1`, and let `β₁, …, βₙ` be
algebraic numbers such that `1, β₁, …, βₙ` are linearly independent over `ℚ`. Then
`α₁ ^ β₁ ⋯ αₙ ^ βₙ` is transcendental. Irrationality of each `βᵢ` is not enough:
`2 ^ √2 · 2 ^ (-√2) = 1`. -/
theorem transcendental_prod_cpow {ι : Type*} [Fintype ι] {α β : ι → ℂ}
    (hα : ∀ i, IsAlgebraic ℚ (α i)) (hα0 : ∀ i, α i ≠ 0) (hα1 : ∃ i, α i ≠ 1)
    (hβ : ∀ i, IsAlgebraic ℚ (β i))
    (hβli : LinearIndependent ℚ fun o : Option ι ↦ o.elim 1 β) :
    Transcendental ℚ (∏ i, α i ^ β i) := by
  -- `∏ᵢ αᵢ ^ βᵢ = exp (∑ᵢ βᵢ log αᵢ)`, and `log αᵢ ≠ 0` when `αᵢ ≠ 1`.
  have h : ∏ i, α i ^ β i = exp (∑ i, β i * log (α i)) := by
    rw [exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [cpow_def_of_ne_zero (hα0 i), mul_comm]
  obtain ⟨i, hi⟩ := hα1
  rw [h]
  refine transcendental_exp_sum_mul ⟨i, fun h0 ↦ hi ?_⟩
    (fun i ↦ log_mem_algebraicLogs_iff.2 (hα i)) hβ hβli
  rw [← exp_log (hα0 i), h0, exp_zero]

end Baker

/-- **`π + log 2` is transcendental.** It is the nonzero linear form `(-i) · πi + 1 · log 2` in the
logarithms `πi` of `-1` and `log 2` of `2`, with algebraic coefficients. -/
theorem transcendental_pi_add_log_two : Transcendental ℚ (Real.pi + Real.log 2) := by
  rw [← transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective]
  have h : algebraMap ℝ ℂ (Real.pi + Real.log 2) =
      ∑ i, ![-I, 1] i * ![(Real.pi : ℂ) * I, (Real.log 2 : ℂ)] i := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.coe_algebraMap,
      ofReal_add]
    linear_combination (Real.pi : ℂ) * I_sq
  have hpos : 0 < Real.pi + Real.log 2 := add_pos Real.pi_pos (Real.log_pos one_lt_two)
  rw [h]
  refine Baker.transcendental_sum_mul (fun i ↦ ?_) (fun i ↦ ?_) ?_
  · fin_cases i
    exacts [pi_mul_I_mem_algebraicLogs,
      ofReal_log_mem_algebraicLogs_iff.2 (by simpa using isAlgebraic_ratCast ℚ (2 : ℚ))]
  · fin_cases i
    exacts [(isIntegral_I ℚ).isAlgebraic.neg, isAlgebraic_one]
  · rw [← h]
    exact (map_ne_zero_iff _ (algebraMap ℝ ℂ).injective).2 hpos.ne'

end TauCeti
