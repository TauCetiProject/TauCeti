/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hamming.Junta
public import Mathlib.Algebra.Field.Basic
import TauCeti.Data.Fintype.BigOperators

/-!
# Cylinder counts and sums of juntas

For words on a finite alphabet and `t` at most the word length, matching a scaled counting measure
on cylinders that fix `t` coordinates is equivalent to matching it on every function in the
`t`-junta space. This is the cylinder-indicator step in the characterization of Hamming-scheme
designs by orthogonal arrays (Martin and Tanaka, *Commutative association schemes*, Example 5.2).
-/

public section

open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

namespace TauCeti

/-- Matching the full-space sum up to a common factor for all functions in the `t`-junta
space is equivalent to matching the cylinder counts for all patterns on exactly `t` coordinates.
In the real-valued orthogonal array application the factor is the fraction of words in `Y`. -/
theorem sum_eq_mul_sum_of_mem_juntaSpan_iff {R : Type*} [Semiring R]
    {t : ℕ} (ht : t ≤ Fintype.card ι) (Y : Finset (ι → α)) (c : R) :
    (∀ f ∈ juntaSpan R (ι := ι) (α := α) t, ∑ x ∈ Y, f x = c * ∑ x, f x) ↔
      ∀ (S : Finset ι), #S = t → ∀ u : ι → α,
        (#{x ∈ Y | ∀ i ∈ S, x i = u i} : R) =
          c * (Fintype.card α : R) ^ (Fintype.card ι - t) := by
  classical
  rw [juntaSpan_eq_span_indicator_of_le_card (by simpa using ht)]
  constructor
  · intro h S hS u
    simpa [Set.indicator_apply, sum_boole, card_filter_forall_mem_eq_pow, hS]
      using h _ (Submodule.subset_span ⟨S, hS, u, rfl⟩)
  · intro h f hf
    have hmul : ∀ r : R, r * ∑ x ∈ Y, f x = c * (r * ∑ x, f x) := by
      induction hf using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨S, hS, u, rfl⟩ := hg
        intro r
        -- Both cylinder counts are natural casts and commute with every scalar.
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, sum_boole,
          card_filter_forall_mem_eq_pow, hS, Nat.cast_pow]
        rw [(Nat.cast_commute _ r).symm.eq, h S hS u, mul_assoc,
          ((Nat.cast_commute (Fintype.card α) r).pow_left _).eq]
      | zero => simp
      | add g k _ _ hg hk =>
        intro r
        simp only [Pi.add_apply, sum_add_distrib, mul_add, hg r, hk r]
      | smul a g _ hg =>
        intro r
        simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_assoc] using hg (r * a)
    simpa only [one_mul] using hmul 1

/-- If every pattern on a fixed coordinate set occurs equally often, its count times
the number of words equals the size of the sample times the size of a cylinder. -/
theorem _root_.Finset.card_filter_mul_card_fun_of_uniform (S : Finset ι) (Y : Finset (ι → α))
    (h : ∀ u v : ι → α, #{y ∈ Y | ∀ i ∈ S, y i = u i} = #{y ∈ Y | ∀ i ∈ S, y i = v i})
    (u : ι → α) :
    #{y ∈ Y | ∀ i ∈ S, y i = u i} * Fintype.card (ι → α) =
      #Y * Fintype.card α ^ (Fintype.card ι - #S) := by
  have hc (y : ι → α) :
      #{v : ι → α | ∀ i ∈ S, y i = v i} = Fintype.card α ^ (Fintype.card ι - #S) := by
    simpa only [eq_comm] using S.card_filter_forall_mem_eq_pow y
  calc
    _ = ∑ v : ι → α, #{y ∈ Y | ∀ i ∈ S, y i = v i} := by
      rw [sum_const_nat (fun v _ ↦ h v u), card_univ, Nat.mul_comm]
    _ = ∑ y ∈ Y, #{v : ι → α | ∀ i ∈ S, y i = v i} := by
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = _ := sum_const_nat fun y _ ↦ hc y

/-- For strength at most the word length, uniform pattern counts are equivalent to
the scaled sum identity on the junta space. This includes the empty sample. -/
theorem sum_eq_density_mul_sum_of_mem_juntaSpan_iff {R : Type*} [Field R] [CharZero R]
    {t : ℕ} (ht : t ≤ Fintype.card ι) (Y : Finset (ι → α)) :
    (∀ f ∈ juntaSpan R (ι := ι) (α := α) t,
      ∑ x ∈ Y, f x = (#Y : R) / Fintype.card (ι → α) * ∑ x, f x) ↔
      ∀ S : Finset ι, #S = t → ∀ u v : ι → α,
        #{y ∈ Y | ∀ i ∈ S, y i = u i} = #{y ∈ Y | ∀ i ∈ S, y i = v i} := by
  rw [sum_eq_mul_sum_of_mem_juntaSpan_iff ht]
  constructor
  · intro h S hS u v
    exact Nat.cast_injective (R := R) ((h S hS u).trans (h S hS v).symm)
  · intro h S hS u
    have : Nonempty (ι → α) := ⟨u⟩
    rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    have hc := card_filter_mul_card_fun_of_uniform S Y (h S hS) u
    rw [hS] at hc
    exact_mod_cast hc

end TauCeti
