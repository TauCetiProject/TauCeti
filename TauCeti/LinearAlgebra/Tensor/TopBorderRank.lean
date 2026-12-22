/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Polynomial
public import TauCeti.LinearAlgebra.CoordTensor.BorderRank
public import TauCeti.LinearAlgebra.Tensor.RankLE

/-!
# Topological border rank

The topological border rank of a tensor `T : (∀ p, Fin (n p)) → F` over a topological
commutative semiring `F` is the least `r` such that `T` is a limit of tensors of rank at most `r`,
that is, lies in the closure of `{S | IsRankLE r S}` for the product topology. If `T` lies in no
such closure, which can happen only with no party, it is the junk value `0`.

With at least one party, the closures increase with `r` and contain `T` for `r` its tensor rank,
so `topBorderRank T ≤ r` exactly when `T` lies in the closure of the tensors of rank at most `r`,
and the topological border rank is at most the tensor rank.

The algebraic border rank `TauCeti.CoordTensor.borderRank` counts the terms of an approximate
decomposition `∑ i, ∏ p, A p (x p) i = Xʰ T x + O(Xʰ⁺¹)` with polynomial factors. Over a
topological semifield in which `0` is not isolated, evaluating the factors at `ε ≠ 0` and dividing
the factors of one party by `εʰ` gives tensors of rank at most `r` that tend to `T` as `ε → 0`.
Hence, with at least one party, the topological border rank is at most the algebraic one.

## Main definitions

* `TauCeti.topBorderRank`: the least `r` with `T` in the closure of the tensors of rank at most
  `r`.

## Main results

* `TauCeti.IsRankLE.topBorderRank_le`, `TauCeti.topBorderRank_le_iff`,
  `TauCeti.topBorderRank_le_tensorRank`: the basic comparisons with the rank.
* `TauCeti.CoordTensor.HasBorderDecomposition.mem_closure_setOf_isRankLE`: an approximate
  decomposition with `r` terms makes `T` a limit of tensors of rank at most `r`.
* `TauCeti.topBorderRank_le_borderRank`: with at least one party, the topological border rank is
  at most the algebraic border rank.

## References

* W. Hackbusch, *Tensor Spaces and Numerical Tensor Calculus*, Springer Series in Computational
  Mathematics 42, Springer, 2012: Definition 9.12, p. 255.
* L.-H. Lim, *Tensors in computations*, Acta Numerica 30 (2021), 555–764: (3.42), p. 619.
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι] {n : ι → ℕ}

section Topological

variable {F : Type*} [CommSemiring F] [TopologicalSpace F]

/-- The **topological border rank** of a tensor `T`: the least `r` such that `T` lies in the
closure of the tensors of rank at most `r`, for the product topology. It is the junk value `0` when
`T` lies in no such closure, which can happen only with no party. -/
noncomputable def topBorderRank (T : (∀ p, Fin (n p)) → F) : ℕ :=
  sInf {r : ℕ | T ∈ closure {S | IsRankLE r S}}

/-- The topological border rank is the least `r` with `T` in the closure of the tensors of rank at
most `r`. -/
theorem topBorderRank_def (T : (∀ p, Fin (n p)) → F) :
    topBorderRank T = sInf {r : ℕ | T ∈ closure {S | IsRankLE r S}} := by
  rw [topBorderRank]

/-- A tensor of rank at most `r` has topological border rank at most `r`. -/
theorem IsRankLE.topBorderRank_le {r : ℕ} {T : (∀ p, Fin (n p)) → F} (h : IsRankLE r T) :
    topBorderRank T ≤ r := by
  rw [topBorderRank_def]
  exact Nat.sInf_le (subset_closure h)

/-- With at least one party, `topBorderRank T ≤ r` exactly when `T` lies in the closure of the
tensors of rank at most `r`. -/
theorem topBorderRank_le_iff [Nonempty ι] {r : ℕ} {T : (∀ p, Fin (n p)) → F} :
    topBorderRank T ≤ r ↔ T ∈ closure {S | IsRankLE r S} := by
  refine ⟨fun hr ↦ ?_, fun hT ↦ by rw [topBorderRank_def]; exact Nat.sInf_le hT⟩
  -- `T` has a decomposition, so the infimum is attained; the closures increase with `r`.
  have hmem : topBorderRank T ∈ {r : ℕ | T ∈ closure {S | IsRankLE r S}} := by
    rw [topBorderRank_def]
    exact Nat.sInf_mem ⟨_, subset_closure
      ((isRankLE_iff_tensorRank_le _ T).2 le_rfl)⟩
  exact closure_mono (fun S hS ↦ IsRankLE.mono hS hr) hmem

/-- With at least one party, the topological border rank is at most the tensor rank. -/
theorem topBorderRank_le_tensorRank [Nonempty ι] (T : (∀ p, Fin (n p)) → F) :
    topBorderRank T ≤ (⟨n, T⟩ : CoordTensor F ι).tensorRank :=
  ((isRankLE_iff_tensorRank_le _ T).2 le_rfl).topBorderRank_le

end Topological

section Semifield

variable {F : Type*} [Semifield F] [TopologicalSpace F] [IsTopologicalSemiring F]
  [(𝓝[≠] (0 : F)).NeBot]

/-- An approximate decomposition makes a limit: over a topological semifield in which `0` is not
isolated, a tensor `T` with an approximate decomposition of degree `h` with `r` terms lies in the
closure of the tensors of rank at most `r`. -/
theorem CoordTensor.HasBorderDecomposition.mem_closure_setOf_isRankLE
    {T : (∀ p, Fin (n p)) → F} {h r : ℕ}
    (hT : (⟨n, T⟩ : CoordTensor F ι).HasBorderDecomposition h r) :
    T ∈ closure {S | IsRankLE r S} := by
  classical
  obtain ⟨A, hA⟩ := CoordTensor.hasBorderDecomposition_iff.1 hT
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- With no party every entry polynomial is the constant `r`, so `T` is the scalar `r`.
    refine subset_closure (isRankLE_iff_of_isEmpty.2 (funext fun x ↦ ?_))
    obtain ⟨h1, h2⟩ := hA x
    simp only [univ_eq_empty, prod_empty, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, coeff_natCast_ite] at h1 h2
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · exact h1.symm
    · rw [ite_eq_right hh.ne'] at h1
      exact h1.symm.trans (by simpa using (h2 0 hh).symm)
  obtain ⟨p₀⟩ := hι
  -- Each entry is `Xʰ q x` with `q x` of constant coefficient `T x`.
  have hq (x : ∀ p, Fin (n p)) :
      ∃ q : F[X], ∑ i, ∏ p, A p (x p) i = X ^ h * q ∧ q.eval 0 = T x := by
    obtain ⟨q, hq⟩ := X_pow_dvd_iff.2 (hA x).2
    have h1 := (hA x).1
    rw [hq, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero] at h1
    -- the entry of the coordinate tensor `⟨n, T⟩` at `x` is `T x` by definition
    exact ⟨q, hq, h1⟩
  choose q hq hq0 using hq
  refine mem_closure_of_tendsto (f := fun ε x ↦ (q x).eval ε) (b := 𝓝[≠] 0) ?_ ?_
  · refine tendsto_pi_nhds.2 fun x ↦ ?_
    rw [← hq0 x]
    exact ((q x).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
  -- At `ε ≠ 0`, scale the factors of the party `p₀` by `ε⁻ʰ`.
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ^ h ≠ 0 := pow_ne_zero h hε
  refine isRankLE_iff.2 ⟨fun p a i ↦ (if p = p₀ then (ε ^ h)⁻¹ else 1) * (A p a i).eval ε,
    funext fun x ↦ ?_⟩
  have hev := congrArg (eval ε) (hq x)
  rw [eval_finsetSum, eval_mul, eval_pow, eval_X] at hev
  simp only [eval_prod] at hev
  simp only [prod_mul_distrib, prod_ite_eq' univ p₀, ite_eq_left (mem_univ p₀), ← mul_sum, hev,
    inv_mul_cancel_left₀ hε']

/-- **Topological and algebraic border rank.** Over a topological semifield in which `0` is not
isolated, such as `ℝ`, `ℂ` or `ℝ≥0`, and with at least one party, the topological border rank of
a tensor is at most its algebraic border rank. -/
theorem topBorderRank_le_borderRank [Nonempty ι] (T : (∀ p, Fin (n p)) → F) :
    topBorderRank T ≤ (⟨n, T⟩ : CoordTensor F ι).borderRank := by
  obtain ⟨h, hT⟩ := (CoordTensor.borderRank_le_iff (t := (⟨n, T⟩ : CoordTensor F ι))).1 le_rfl
  exact topBorderRank_le_iff.2 hT.mem_closure_setOf_isRankLE

end Semifield

end TauCeti
