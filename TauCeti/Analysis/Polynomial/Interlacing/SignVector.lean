/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import TauCeti.Analysis.Polynomial.Interlacing.Family
import Mathlib.Data.Int.Order.Units
import TauCeti.Analysis.Polynomial.Interlacing.ConvexCombination

/-!
# Polynomials indexed by random sign vectors

Let `f s` be real polynomials of one degree with positive leading coefficients, indexed by the
sign vectors `s : ι → ℤˣ` on a finite type `ι`. Choose the signs independently, `s i = 1` with
probability `p i` and `s i = -1` with probability `1 - p i`. If the expected polynomial
`Σ_s (Π_i (p i if s i = 1, 1 - p i otherwise)) f s` is real-rooted for all probabilities
`p i ∈ [0, 1]`, then some `f s` has every root at most some root of `Σ_s f s`
(`TauCeti.exists_isRoot_le_of_forall_splits_sum_prod`).

Marcus, Spielman and Srivastava apply this to the characteristic polynomials of the signed
adjacency matrices of a graph, to find a signing with small largest eigenvalue. The criterion
mentions neither an enumeration of `ι` nor interlacing, so it can be used without either.

## Proof

Enumerate `ι` as `Fin m`. Give the coordinates below `k` the probabilities `0` or `1` that force
the values of `τ`, the coordinate `k` the probability `t`, and the later ones the probability
`1 / 2`. The expected polynomial is then a positive multiple of `t F₁ + (1 - t) F₋₁`, where `F₁`
and `F₋₁` are the two children of the partial sum of `f` at level `k` along `τ`. So every convex
combination of the children is real-rooted and the children are commonly interlaced
(`TauCeti.commonlyInterlaced_pair_of_forall_splits`). Hence `f` is an interlacing family, and
`TauCeti.exists_isRoot_le_of_isInterlacingFamily` applies.

## Main results

* `TauCeti.exists_isRoot_le_of_forall_splits_sum_prod`: if all the expected polynomials of a
  random sign vector are real-rooted, some member has every root at most a root of the sum.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), 307–325; arXiv:1304.4132v2, Theorem 5.2 and its
  proof (p. 8).
-/

public section

open Finset Polynomial

namespace TauCeti

section Fin

variable {m : ℕ}

/-- The probabilities of the sign `1` that force the coordinates below `k` to agree with `τ`, give
the coordinate `k` the probability `t` and leave the later coordinates uniform. -/
private noncomputable def signProb (k : Fin m) (τ : Fin m → ℤˣ) (t : ℝ) (i : Fin m) : ℝ :=
  if i < k then (if τ i = 1 then 1 else 0) else if i = k then t else 1 / 2

/-- Under `signProb k τ t`, a sign vector has probability zero unless it agrees with `τ` below `k`,
and otherwise a constant times `t` or `1 - t`, according to its sign at `k`. -/
private theorem prod_signProb (k : Fin m) (τ s : Fin m → ℤˣ) (t : ℝ) :
    ∏ i, (if s i = 1 then signProb k τ t i else 1 - signProb k τ t i) =
      (∏ i, if k < i then (1 / 2 : ℝ) else 1) *
        if ∀ i < k, s i = τ i then (if s k = 1 then t else 1 - t) else 0 := by
  have hfac (i : Fin m) : (if s i = 1 then signProb k τ t i else 1 - signProb k τ t i) =
      (if k < i then (1 / 2 : ℝ) else 1) * ((if i < k → s i = τ i then 1 else 0) *
        if i = k then (if s k = 1 then t else 1 - t) else 1) := by
    unfold signProb
    rcases lt_trichotomy i k with h | rfl | h
    · rcases Int.units_eq_one_or (s i) with hs | hs <;>
        rcases Int.units_eq_one_or (τ i) with ht | ht <;> simp [h, h.ne, h.not_gt, hs, ht]
    · simp
    · simp [h, h.ne', h.not_gt]
      norm_num
  simp_rw [hfac, prod_mul_distrib, prod_boole, prod_ite_eq', mem_univ, ite_true, ite_mul, one_mul,
    zero_mul, forall_const]

/-- The expected polynomial under `signProb k τ t` is a constant multiple of the convex combination,
with weight `t`, of the two children of the partial sum of `f` at level `k` along `τ`. -/
private theorem sum_signProb (f : (Fin m → ℤˣ) → ℝ[X]) (k : Fin m) (τ : Fin m → ℤˣ) (t : ℝ) :
    ∑ s, C (∏ i, if s i = 1 then signProb k τ t i else 1 - signProb k τ t i) * f s =
      C (∏ i, if k < i then (1 / 2 : ℝ) else 1) *
        (t • partialSum f (k + 1) (Function.update τ k 1) +
          (1 - t) • partialSum f (k + 1) (Function.update τ k (-1))) := by
  have hagree (s : Fin m → ℤˣ) (u : ℤˣ) :
      (∀ i : Fin m, (i : ℕ) < k + 1 → s i = Function.update τ k u i) ↔
        (∀ i < k, s i = τ i) ∧ s k = u := by
    refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, by simpa using h k (by omega)⟩, fun h i hi ↦ ?_⟩
    · simpa [hi.ne] using h i (by omega)
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | hi
      · simpa [(Fin.lt_def.2 hi).ne] using h.1 i hi
      · obtain rfl := Fin.ext hi
        simpa using h.2
  simp_rw [partialSum_def, hagree, sum_filter, smul_sum, ← sum_add_distrib, mul_sum, prod_signProb]
  generalize (∏ i, if k < i then (1 / 2 : ℝ) else 1) = c
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases h : ∀ i < k, s i = τ i
  · rcases Int.units_eq_one_or (s k) with hs | hs <;>
      simp only [eq_true h, hs, smul_eq_C_mul] <;> simp [mul_assoc]
  · simp only [eq_false h]
    simp

/-- The criterion for sign vectors on `Fin m`: the family is an interlacing family. -/
private theorem isInterlacingFamily_of_forall_splits {n : ℕ} {f : (Fin m → ℤˣ) → ℝ[X]}
    (hdeg : ∀ s, (f s).natDegree = n) (hlc : ∀ s, 0 < (f s).leadingCoeff)
    (hf : ∀ p : Fin m → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
      (∑ s, C (∏ i, if s i = 1 then p i else 1 - p i) * f s).Splits) :
    IsInterlacingFamily f := by
  refine isInterlacingFamily_iff.2 fun k τ ↦ ?_
  have hc : (∏ i, if k < i then (1 / 2 : ℝ) else 1) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ by split_ifs <;> norm_num
  have hsplits (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (t • partialSum f (k + 1) (Function.update τ k 1) +
        (1 - t) • partialSum f (k + 1) (Function.update τ k (-1))).Splits := by
    have h := (hf (signProb k τ t) fun i ↦ by
      unfold signProb
      split_ifs
      exacts [by simp, by simp, ht, by norm_num]).C_mul (∏ i, if k < i then (1 / 2 : ℝ) else 1)⁻¹
    rwa [sum_signProb, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul] at h
  have hpair := commonlyInterlaced_pair_of_forall_splits
    ((natDegree_partialSum hdeg hlc _ _).trans (natDegree_partialSum hdeg hlc _ _).symm)
    (mul_pos (leadingCoeff_partialSum_pos hlc _ _) (leadingCoeff_partialSum_pos hlc _ _)) hsplits
  convert hpair.comp (fun u : ℤˣ ↦ if u = 1 then 0 else 1) using 1
  funext u
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

end Fin

/-- **Random sign vectors** (Marcus–Spielman–Srivastava). Let `f s`, for `s : ι → ℤˣ`, be real
polynomials of one degree with positive leading coefficients. If for all probabilities
`p i ∈ [0, 1]` the expected polynomial of a random sign vector, with independent signs equal to `1`
with probability `p i`, is real-rooted, then some `f s` has every root at most some root of the sum
of the whole family. -/
theorem exists_isRoot_le_of_forall_splits_sum_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {f : (ι → ℤˣ) → ℝ[X]} (hdeg : ∀ s, (f s).natDegree = n) (hlc : ∀ s, 0 < (f s).leadingCoeff)
    (hf : ∀ p : ι → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
      (∑ s, C (∏ i, if s i = 1 then p i else 1 - p i) * f s).Splits) :
    ∃ s, ∀ x : ℝ, (f s).IsRoot x → ∃ y : ℝ, (∑ s', f s').IsRoot y ∧ x ≤ y := by
  let e := Fintype.equivFin ι
  let E : (Fin (Fintype.card ι) → ℤˣ) ≃ (ι → ℤˣ) := e.symm.arrowCongr (Equiv.refl ℤˣ)
  have hE (s : Fin (Fintype.card ι) → ℤˣ) (i : ι) : E s i = s (e i) := by simp [E]
  obtain ⟨s, hs⟩ := exists_isRoot_le_of_isInterlacingFamily (fun s ↦ f (E s)) (fun s ↦ hlc _)
    (isInterlacingFamily_of_forall_splits (fun s ↦ hdeg _) (fun s ↦ hlc _) fun p hp ↦ by
      convert hf (fun i ↦ p (e i)) fun i ↦ hp _ using 1
      rw [← E.sum_comp]
      refine sum_congr rfl fun s _ ↦ ?_
      simp_rw [hE]
      rw [e.prod_comp fun i ↦ if s i = 1 then p i else 1 - p i])
  exact ⟨E s, by rwa [E.sum_comp f] at hs⟩

end TauCeti
