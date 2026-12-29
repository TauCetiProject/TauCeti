/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Multinomial
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Combinatorics.Enumerative.Partition.AnalyticGenFun
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.ColumnSquares
import TauCeti.Combinatorics.Enumerative.Partition.LargestPart
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Vandermonde
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow
import TauCeti.Topology.Algebra.UniformRing

/-!
# Hall's partition identity

For a partition `λ` of `n`, with conjugate partition `λ'` and multiplicities `mᵢ` of its parts,
put

`w_q(λ) = q ^ (∑ᵢ (λ'ᵢ) ^ 2) / ∏ᵢ (q; q)_{mᵢ}`,

where `(q; q)_m = (1 - q) (1 - q ^ 2) ⋯ (1 - q ^ m)`.

At `q = p⁻¹` for a prime `p`, `w_q(λ)` is `1 / |Aut A_λ|`, the inverse of the number of
automorphisms of the finite abelian `p`-group `A_λ = ⊕ᵢ ℤ/p^{λᵢ}`
(`TauCeti.FinAbPGroupClass.natCard_addEquiv_toGroup_eq_pow_mul_prod_qPochhammer`). Hall's identity
evaluates the sum of these weights over the partitions of `n`:

`∑_{λ ⊢ n} w_q(λ) = q ^ n / (q; q)_n`

in every field in which `(q; q)_n ≠ 0`. Multiplied by `(q; q)_n`, which `∏ᵢ (q; q)_{mᵢ}` divides, it
is an identity without division that holds in every commutative ring. For `‖q‖ < 1` the right side
is also `∑_N #{ν ⊢ N : the largest part of ν is n} q ^ N`
(`Nat.Partition.hasSum_card_filter_sup_eq_mul_pow`). It is the identity that, combined with the
count of partitions with large parts by their largest part
(`Nat.Partition.card_restricted_lt_eq_sum_card_filter_sup_eq`), evaluates the weighted sum
`∑_A 1 / (|A| ^ u |Aut A|)` over all finite abelian `p`-groups behind the Cohen–Lenstra mass
formula.

## Main results

* `Nat.Partition.sum_gaussianBinomial_mul_qPochhammer_mul_pow_div_eq`: the finite form
  `∑_{λ ⊢ n} [a ℓ(λ)]_q (q; q)_{ℓ(λ)} w_q(λ) = q ^ n [n + a - 1 n]_q`, where `ℓ(λ)` is the number
  of parts of `λ`, over every field in which `(q; q)_n ≠ 0`.
* `TauCeti.sum_partition_pow_mul_qPochhammer_mul_qMultinomial`: the identity of successive Durfee
  squares, `∑_{λ ⊢ n} q ^ (∑ᵢ (λ'ᵢ) ^ 2) (q; q)_n / ∏ᵢ (q; q)_{mᵢ} = q ^ n`, in every commutative
  ring. The quotient is written without division as `(q ^ (ℓ(λ) + 1); q)_{n - ℓ(λ)}` times a
  Gaussian multinomial coefficient
  (`Nat.Partition.qPochhammer_mul_qMultinomial_mul_prod_qPochhammer`), so `∏ᵢ (q; q)_{mᵢ}` divides
  `(q; q)_n` (`Nat.Partition.prod_qPochhammer_count_dvd`).
* `TauCeti.sum_partition_pow_mul_prod_ringInverse_qPochhammer`: **Hall's identity**
  `∑_{λ ⊢ n} w_q(λ) = q ^ n / (q; q)_n` in every commutative ring in which `(q; q)_n` is a unit.
  `Nat.Partition.sum_pow_div_prod_qPochhammer_eq` is the case of a field in which `(q; q)_n ≠ 0`,
  and `TauCeti.sum_partition_X_pow_mul_prod_ringInverse_qPochhammer` the case `q = X` of formal
  power series.
* `TauCeti.sum_partition_filter_card_parts_pow_mul_qMultinomial`: **Hall's identity for a given
  number of parts**, `∑_{λ ⊢ m + k, ℓ(λ) = k} q ^ (∑ᵢ (λ'ᵢ) ^ 2) [k; m₁, m₂, …]_q =
  q ^ (k ^ 2 + m) [m + k - 1 m]_q`, in every commutative ring.
  `Nat.Partition.sum_filter_card_parts_pow_div_prod_qPochhammer_eq` divides it by `(q; q)_k`, in a
  field in which `(q; q)_k ≠ 0`, to evaluate the sum of the weights `w_q(λ)` over these partitions.
* `Nat.Partition.hasSum_card_filter_sup_eq_mul_pow`: the right side as a generating function,
  `∑_N #{ν ⊢ N : the largest part of ν is n} q ^ N = q ^ n / (q; q)_n` in a normed field, for
  `‖q‖ < 1`. It evaluates the formal identity
  `Nat.Partition.powerSeriesMk_card_filter_sup_eq_mul_qPochhammer`; the partition counts are
  dominated by the partition function, whose series converges on the unit disc
  (`TauCeti.hasSum_partitionGenFun_ofReal`).

## Proof

Removing the first column of `λ`, which has `b = ℓ(λ)` cells, leaves a partition `ν` of `n - b`
with at most `b` parts (`Nat.Partition.removeFirstColumnEquiv`). Then
`∑ᵢ (λ'ᵢ) ^ 2 = b ^ 2 + ∑ᵢ (ν'ᵢ) ^ 2`, the multiplicities of the parts of `ν` are those of the parts
of `λ` larger than `1`, shifted down by one, and `λ` has `b - ℓ(ν)` parts equal to `1`. Hence
`(q; q)_b ∑_{λ ⊢ n, ℓ(λ) = b} w_q(λ) = q ^ (b ^ 2) ∑_{ν ⊢ n - b} [b ℓ(ν)]_q (q; q)_{ℓ(ν)} w_q(ν)`,
and the finite form follows by strong induction on `n` from the q-Vandermonde identity
`[n - 1 + a n]_q = ∑_{c < n} q ^ (c (c + 1)) [a c+1]_q [n-1 c]_q`
(`TauCeti.gaussianBinomial_add_succ_eq_sum_pow_mul`). Since
`[a ℓ]_q (q; q)_ℓ = ∏_{i < ℓ} (1 - q ^ (a - i))` tends to `1` as `a → ∞` when `‖q‖ < 1`, and
`(q; q)_n [n + a - 1 n]_q` tends to `1` likewise, letting `a → ∞` in the finite form gives Hall's
identity for real `0 < q < 1` (`TauCeti.tendsto_prod_one_sub_pow`). Multiplied by `(q; q)_n`, both
sides are values at `q` of integer polynomials. These agree at infinitely many real numbers, hence
they are equal, and the identity holds in every commutative ring.

## References

* P. Majumder, *An elementary proof of a power series identity for the weighted sum of all finite
  abelian p-groups*, arXiv:1407.3066, pp. 5–6, following P. Hall, *A partition formula connected
  with Abelian groups*, Comment. Math. Helv. 11 (1938), 126–129.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  equation (1.111) in the proof of Lemma 1.10.9, for the identity of successive Durfee squares.
-/

public section

open Finset Filter Topology TauCeti

namespace Nat.Partition

section Weight

/-! ### The weight of a multiset of parts -/

variable {K : Type*} [Field K] (q : K)

/-- The sum `∑_{x, y ∈ s} min x y` over ordered pairs; for the parts of a partition it is the sum
of the squared parts of the conjugate partition. -/
private def minSum (s : Multiset ℕ) : ℕ := (s.map fun i ↦ (s.map (min i)).sum).sum

/-- The product `∏ᵢ (q; q)_{mᵢ}` over the multiplicities `mᵢ` of the elements of `s`. -/
private noncomputable def multProd {R : Type*} [CommRing R] (t : R) (s : Multiset ℕ) : R :=
  ∏ i ∈ s.toFinset, qPochhammer t t (s.count i)

/-- The weight `q ^ (∑_{x, y ∈ s} min x y) / ∏ᵢ (q; q)_{mᵢ}` of a multiset of parts. -/
private noncomputable def weight (s : Multiset ℕ) : K := q ^ minSum s / multProd q s

private theorem weight_parts {n : ℕ} (μ : n.Partition) :
    weight q μ.parts = q ^ (μ.conjugate.parts.map (· ^ 2)).sum /
      ∏ i ∈ μ.parts.toFinset, qPochhammer q q (μ.parts.count i) := by
  rw [weight, minSum, μ.sum_map_sum_map_min_eq_sum_sq_conjugate_parts, multProd]

private theorem minSum_map_add_one (s : Multiset ℕ) :
    minSum (s.map (· + 1)) = minSum s + Multiset.card s * Multiset.card s := by
  simp only [minSum, Multiset.map_map, Function.comp_def, min_add_add_right,
    Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]

private theorem minSum_add_replicate_zero (s : Multiset ℕ) (c : ℕ) :
    minSum (s + Multiset.replicate c 0) = minSum s := by
  simp [minSum, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate]

private theorem multProd_map_add_one (s : Multiset ℕ) :
    multProd q (s.map (· + 1)) = multProd q s := by
  rw [multProd, Multiset.toFinset_map, prod_image fun _ _ _ _ h ↦ Nat.add_right_cancel h]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Multiset.count_map_eq_count' _ _ (add_left_injective 1)]

private theorem multProd_add_replicate_zero {s : Multiset ℕ} (hs : 0 ∉ s) (c : ℕ) :
    multProd q (s + Multiset.replicate c 0) = qPochhammer q q c * multProd q s := by
  have hsub : (s + Multiset.replicate c 0).toFinset ⊆ insert 0 s.toFinset := by
    intro i hi
    simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate] at hi
    simp only [mem_insert, Multiset.mem_toFinset]
    tauto
  rw [multProd, prod_subset hsub fun i _ hi ↦ by
      rw [Multiset.count_eq_zero_of_notMem fun h ↦ hi (Multiset.mem_toFinset.2 h),
        qPochhammer_zero],
    prod_insert (by simpa using hs), multProd]
  congr 1
  · simp [Multiset.count_eq_zero_of_notMem hs]
  · refine prod_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := fun h ↦ hs (h ▸ Multiset.mem_toFinset.1 hi)
    simp [Multiset.count_replicate, Ne.symm hi0]

end Weight

section FirstColumn

/-! ### Removing the first column -/

variable {K : Type*} [Field K] (q : K)

/-- The weight of `λ`, obtained from `ν` with `ℓ(ν) = j ≤ b` by adding a first column of `b` cells,
is `q ^ (b ^ 2) w_q(ν) / (q; q)_{b - j}`, so
`(q; q)_b w_q(λ) = q ^ (b ^ 2) [b j]_q (q; q)_j w_q(ν)`. -/
private theorem weight_removeFirstColumnEquiv_symm {m b : ℕ}
    (ν : {ν : m.Partition // Multiset.card ν.parts ≤ b})
    (hb : qPochhammer q q (b - Multiset.card ν.val.parts) ≠ 0) :
    qPochhammer q q b * weight q ((removeFirstColumnEquiv m b).symm ν).val.parts =
      q ^ (b * b) * (gaussianBinomial q b (Multiset.card ν.val.parts) *
        qPochhammer q q (Multiset.card ν.val.parts) * weight q ν.val.parts) := by
  obtain ⟨ν, h⟩ := ν
  have h0 : 0 ∉ ν.parts := fun h0 ↦ lt_irrefl 0 (ν.parts_pos h0)
  have hcard : Multiset.card ν.parts + (b - Multiset.card ν.parts) = b := by omega
  rw [weight, removeFirstColumnEquiv_symm_apply_parts, minSum_map_add_one, multProd_map_add_one,
    minSum_add_replicate_zero, multProd_add_replicate_zero q h0, Multiset.card_add,
    Multiset.card_replicate, hcard, ← gaussianBinomial_mul_qPochhammer_mul_qPochhammer q h, weight]
  set c := qPochhammer q q (b - Multiset.card ν.parts)
  rw [show ∀ x y z w : K, x * y * c * (z / (c * w)) = x * y * (c * z / (c * w)) by
    intros; ring, mul_div_mul_left _ _ hb, pow_add]
  ring

/-- **Removing the first column**, summed: the partitions of `m + b` with `b` parts satisfy
`(q; q)_b ∑_{ℓ(λ) = b} w_q(λ) = q ^ (b ^ 2) ∑_{ν ⊢ m} [b ℓ(ν)]_q (q; q)_{ℓ(ν)} w_q(ν)`. -/
private theorem qPochhammer_mul_sum_card_eq (m b : ℕ) (hb : qPochhammer q q b ≠ 0) :
    qPochhammer q q b * ∑ μ : (m + b).Partition with Multiset.card μ.parts = b, weight q μ.parts =
      q ^ (b * b) * ∑ ν : m.Partition, gaussianBinomial q b (Multiset.card ν.parts) *
        qPochhammer q q (Multiset.card ν.parts) * weight q ν.parts := by
  -- Only the partitions `ν` with at most `b` parts contribute on the right.
  rw [mul_sum, mul_sum, ← sum_filter_of_ne (p := fun ν : m.Partition ↦ Multiset.card ν.parts ≤ b)
      fun ν _ hν ↦ not_lt.1 fun hlt ↦ hν (by rw [gaussianBinomial_eq_zero_of_lt q hlt]; ring),
    sum_subtype (p := fun μ : (m + b).Partition ↦ Multiset.card μ.parts = b) _ (by simp),
    sum_subtype (p := fun ν : m.Partition ↦ Multiset.card ν.parts ≤ b) _ (by simp),
    ← (removeFirstColumnEquiv m b).symm.sum_comp]
  exact sum_congr rfl fun ν _ ↦ weight_removeFirstColumnEquiv_symm q ν
    (ne_zero_of_dvd_ne_zero hb (qPochhammer_dvd_of_le q q (Nat.sub_le _ _)))

end FirstColumn

section Finite

/-! ### The finite form -/

variable {K : Type*} [Field K] (q : K)

/-- The sum of the weights of the partitions of `n` with `b` parts. -/
private noncomputable def cardSum (n b : ℕ) : K :=
  ∑ μ : n.Partition with Multiset.card μ.parts = b, weight q μ.parts

/-- The sum `∑_{ν ⊢ n} [a ℓ(ν)]_q (q; q)_{ℓ(ν)} w_q(ν)`. -/
private noncomputable def bSum (n a : ℕ) : K :=
  ∑ ν : n.Partition, gaussianBinomial q a (Multiset.card ν.parts) *
    qPochhammer q q (Multiset.card ν.parts) * weight q ν.parts

private theorem bSum_eq_sum_cardSum (n a : ℕ) :
    bSum q n a = ∑ b ∈ range (n + 1),
      gaussianBinomial q a b * qPochhammer q q b * cardSum q n b := by
  rw [bSum, ← sum_fiberwise_of_maps_to (g := fun ν : n.Partition ↦ Multiset.card ν.parts)
    (t := range (n + 1)) fun ν _ ↦ mem_range.2 (Nat.lt_succ_of_le ν.card_parts_le)]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [cardSum, mul_sum]
  exact sum_congr rfl fun ν hν ↦ by rw [(mem_filter.1 hν).2]

private theorem cardSum_zero_right {n : ℕ} (hn : n ≠ 0) : cardSum q n 0 = 0 :=
  sum_eq_zero fun μ hμ ↦ absurd (Multiset.card_eq_zero.1 (mem_filter.1 hμ).2) (μ.parts_ne_zero hn)

private theorem bSum_eq (n a : ℕ) (hq : qPochhammer q q n ≠ 0) :
    bSum q n a = q ^ n * gaussianBinomial q (n + a - 1) n := by
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  rcases n with _ | k
  · simp [bSum, weight, minSum, multProd]
  -- Sort by the number `c + 1` of parts and remove the first column.
  rw [bSum_eq_sum_cardSum, sum_range_succ', cardSum_zero_right q k.succ_ne_zero, mul_zero,
    add_zero, show k + 1 + a - 1 = k + a by omega, gaussianBinomial_add_succ_eq_sum_pow_mul,
    mul_sum]
  refine sum_congr rfl fun c hc ↦ ?_
  have hck : c ≤ k := Nat.le_of_lt_succ (mem_range.1 hc)
  have hdvd (i : ℕ) (hi : i ≤ k + 1) : qPochhammer q q i ≠ 0 :=
    ne_zero_of_dvd_ne_zero hq (qPochhammer_dvd_of_le q q hi)
  have hpeel := qPochhammer_mul_sum_card_eq q (k - c) (c + 1) (hdvd _ (by omega))
  rw [show k - c + (c + 1) = k + 1 by omega] at hpeel
  rw [mul_assoc, cardSum, hpeel, ← bSum, ih (k - c) (by omega) _ (hdvd _ (by omega)),
    show k - c + (c + 1) - 1 = k by omega, gaussianBinomial_symm q hck]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hck
  rw [Nat.add_sub_cancel_left]
  ring

/-- **The finite form of Hall's identity.** Write `ℓ(λ)` for the number of parts of a partition
`λ`, `λ'` for its conjugate and `mᵢ` for the multiplicity of its part `i`. If `(q; q)_n ≠ 0`, then
for every `a`,

`∑_{λ ⊢ n} [a ℓ(λ)]_q (q; q)_{ℓ(λ)} q ^ (∑ᵢ (λ'ᵢ) ^ 2) / ∏ᵢ (q; q)_{mᵢ} = q ^ n [n + a - 1 n]_q`.

The factor `[a ℓ]_q (q; q)_ℓ = ∏_{i < ℓ} (1 - q ^ (a - i))` vanishes for `ℓ > a`, and the right
side is the generating function of the partitions into exactly `n` parts, all at most `a`. -/
theorem sum_gaussianBinomial_mul_qPochhammer_mul_pow_div_eq {K : Type*} [Field K] {q : K}
    {n : ℕ} (hq : qPochhammer q q n ≠ 0) (a : ℕ) :
    ∑ μ : n.Partition, gaussianBinomial q a (Multiset.card μ.parts) *
        qPochhammer q q (Multiset.card μ.parts) *
        (q ^ (μ.conjugate.parts.map (· ^ 2)).sum /
          ∏ i ∈ μ.parts.toFinset, qPochhammer q q (μ.parts.count i)) =
      q ^ n * gaussianBinomial q (n + a - 1) n := by
  simp only [← weight_parts]
  exact bSum_eq q n a hq

end Finite

section Hall

/-! ### Hall's identity -/

variable {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}

/-- Hall's identity for the weights in a normed field, for `‖q‖ < 1`: let `a → ∞` in the finite
form. -/
private theorem sum_weight_eq_of_norm_lt_one (hq : ‖q‖ < 1) (n : ℕ) :
    (∑ μ : n.Partition, weight q μ.parts) * qPochhammer q q n = q ^ n := by
  have hq0 := qPochhammer_ne_zero_of_norm_lt_one hq hq.le n
  -- Let `a → ∞` in the finite form: `[a ℓ]_q (q; q)_ℓ → 1` and `(q; q)_n [n + a - 1 n]_q → 1`.
  have h1 : Tendsto (fun a ↦ bSum q n a) atTop (𝓝 (∑ μ : n.Partition, weight q μ.parts)) := by
    simp only [bSum, gaussianBinomial_mul_qPochhammer]
    refine tendsto_finsetSum _ fun μ _ ↦ ?_
    simpa using (tendsto_prod_one_sub_pow hq (Finset.range _) fun i _ ↦
      tendsto_sub_atTop_nat i).mul_const (weight q μ.parts)
  have h2 : Tendsto (fun a ↦ qPochhammer q q n * bSum q n a) atTop (𝓝 (q ^ n)) := by
    simp only [bSum_eq q n _ hq0, mul_left_comm _ (q ^ n), mul_comm (qPochhammer q q n),
      gaussianBinomial_mul_qPochhammer]
    simpa using (tendsto_prod_one_sub_pow hq (Finset.range n) (e := fun a i ↦ n + a - 1 - i)
      fun i _ ↦ tendsto_atTop_atTop.2 fun b ↦ ⟨b + i + 1, fun a ha ↦ by omega⟩).const_mul (q ^ n)
  rw [mul_comm]
  exact tendsto_nhds_unique (h1.const_mul _) h2

end Hall

section HallRing

/-! ### Hall's identity in a commutative ring -/

/-- The Gaussian multinomial coefficient of the multiplicities `mᵢ` of the parts of a partition with
`ℓ` parts is the quotient of `(q; q)_ℓ` by `∏ᵢ (q; q)_{mᵢ}`, in every commutative ring. -/
theorem qMultinomial_mul_prod_qPochhammer {R : Type*} [CommRing R] {n : ℕ} (μ : n.Partition)
    (q : R) :
    (Multiset.toFinsupp μ.parts).qMultinomial q *
        ∏ i ∈ μ.parts.toFinset, qPochhammer q q (μ.parts.count i) =
      qPochhammer q q (Multiset.card μ.parts) := by
  have h := (Multiset.toFinsupp μ.parts).qMultinomial_mul_prod_qPochhammer q
  rw [Multiset.toFinsupp_sum_eq, Finsupp.prod, Multiset.toFinsupp_support] at h
  simpa only [Multiset.toFinsupp_apply] using h

/-- **The quotient of `(q; q)_n` by `∏ᵢ (q; q)_{mᵢ}`**, where `mᵢ` is the multiplicity of the part
`i` of a partition `μ` of `n`. With `ℓ` the number of parts of `μ`, it is
`(q ^ (ℓ + 1); q)_{n - ℓ} = ∏_{i = ℓ + 1}^{n} (1 - q ^ i)` times the Gaussian multinomial
coefficient `[ℓ; m₁, m₂, …]_q`, in every commutative ring. -/
theorem qPochhammer_mul_qMultinomial_mul_prod_qPochhammer {R : Type*} [CommRing R] {n : ℕ}
    (μ : n.Partition) (q : R) :
    qPochhammer (q ^ (Multiset.card μ.parts + 1)) q (n - Multiset.card μ.parts) *
        (Multiset.toFinsupp μ.parts).qMultinomial q *
        ∏ i ∈ μ.parts.toFinset, qPochhammer q q (μ.parts.count i) = qPochhammer q q n := by
  rw [mul_assoc, μ.qMultinomial_mul_prod_qPochhammer, mul_comm,
    qPochhammer_self_mul_qPochhammer_pow_succ,
    Nat.add_sub_cancel' μ.card_parts_le]

/-- For a partition of `n` with multiplicities `mᵢ`, the product `∏ᵢ (q; q)_{mᵢ}` divides
`(q; q)_n`. -/
theorem prod_qPochhammer_count_dvd {R : Type*} [CommRing R] {n : ℕ} (μ : n.Partition) (q : R) :
    ∏ i ∈ μ.parts.toFinset, qPochhammer q q (μ.parts.count i) ∣ qPochhammer q q n :=
  Dvd.intro_left _ (μ.qPochhammer_mul_qMultinomial_mul_prod_qPochhammer q)

/-- **The identity of successive Durfee squares**, without division. For a partition `λ` of `n`
write `ℓ` for the number of its parts, `λ'` for its conjugate and `mᵢ` for the multiplicity of its
part `i`. In every commutative ring,

`∑_{λ ⊢ n} q ^ (∑ᵢ (λ'ᵢ) ^ 2) (q ^ (ℓ + 1); q)_{n - ℓ} [ℓ; m₁, m₂, …]_q = q ^ n`.

The factor after the power of `q` is the quotient of `(q; q)_n` by `∏ᵢ (q; q)_{mᵢ}`
(`Nat.Partition.qPochhammer_mul_qMultinomial_mul_prod_qPochhammer`). For `q = X` in `ℤ[X]` this is
a polynomial identity. -/
theorem _root_.TauCeti.sum_partition_pow_mul_qPochhammer_mul_qMultinomial {R : Type*} [CommRing R]
    (q : R) (n : ℕ) :
    ∑ μ : n.Partition, q ^ (μ.conjugate.parts.map (· ^ 2)).sum *
        (qPochhammer (q ^ (Multiset.card μ.parts + 1)) q (n - Multiset.card μ.parts) *
          (Multiset.toFinsupp μ.parts).qMultinomial q) = q ^ n := by
  -- It suffices to treat the variable of `ℤ[X]`, and there the evaluations at real `0 < x < 1`.
  suffices h : ∑ μ : n.Partition, (Polynomial.X : Polynomial ℤ) ^
      (μ.conjugate.parts.map (· ^ 2)).sum *
        (qPochhammer (Polynomial.X ^ (Multiset.card μ.parts + 1)) Polynomial.X
          (n - Multiset.card μ.parts) *
          (Multiset.toFinsupp μ.parts).qMultinomial Polynomial.X) = Polynomial.X ^ n by
    simpa using congrArg (Polynomial.aeval q) h
  refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    (Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite (zero_lt_one' ℝ)).mono ?_))
  rintro x ⟨hx0, hx1⟩
  have hx : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0.le]
  have hne := qPochhammer_ne_zero_of_norm_lt_one hx hx.le n
  simp only [Set.mem_ofPred_eq, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def,
    map_sum, map_mul, map_pow, map_qPochhammer, map_finsupp_qMultinomial, Polynomial.aeval_X]
  rw [← sum_weight_eq_of_norm_lt_one hx n, sum_mul]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hM := ne_zero_of_dvd_ne_zero hne (μ.prod_qPochhammer_count_dvd x)
  rw [weight_parts, ← μ.qPochhammer_mul_qMultinomial_mul_prod_qPochhammer x]
  field_simp

/-- **Hall's identity in a commutative ring** in which `(q; q)_n` is a unit: with `λ'` the conjugate
of a partition `λ` of `n` and `mᵢ` the multiplicity of its part `i`,
`∑_{λ ⊢ n} q ^ (∑ᵢ (λ'ᵢ) ^ 2) ∏ᵢ (q; q)_{mᵢ}⁻¹ = q ^ n (q; q)_n⁻¹`. -/
theorem _root_.TauCeti.sum_partition_pow_mul_prod_ringInverse_qPochhammer {R : Type*} [CommRing R]
    {q : R} {n : ℕ} (hq : IsUnit (qPochhammer q q n)) :
    ∑ μ : n.Partition, q ^ (μ.conjugate.parts.map (· ^ 2)).sum *
        ∏ i ∈ μ.parts.toFinset, Ring.inverse (qPochhammer q q (μ.parts.count i)) =
      q ^ n * Ring.inverse (qPochhammer q q n) := by
  rw [← sum_partition_pow_mul_qPochhammer_mul_qMultinomial q n, sum_mul]
  refine sum_congr rfl fun μ _ ↦ ?_
  have hunit := IsUnit.prod_iff.1 (isUnit_of_dvd_unit (μ.prod_qPochhammer_count_dvd q) hq)
  have hinv : (∏ i ∈ μ.parts.toFinset, Ring.inverse (qPochhammer q q (μ.parts.count i))) *
      ∏ i ∈ μ.parts.toFinset, qPochhammer q q (μ.parts.count i) = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun i hi ↦ Ring.inverse_mul_cancel _ (hunit i hi)
  rw [mul_assoc]
  congr 1
  rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ hq,
    ← μ.qPochhammer_mul_qMultinomial_mul_prod_qPochhammer q, mul_left_comm, hinv, mul_one]

/-- **Hall's identity for formal power series**: over every commutative ring, with `λ'` the
conjugate of a partition `λ` of `n` and `mᵢ` the multiplicity of its part `i`,
`∑_{λ ⊢ n} X ^ (∑ᵢ (λ'ᵢ) ^ 2) ∏ᵢ (X; X)_{mᵢ}⁻¹ = X ^ n (X; X)_n⁻¹`. Every `(X; X)_m` is a unit. -/
theorem _root_.TauCeti.sum_partition_X_pow_mul_prod_ringInverse_qPochhammer (R : Type*) [CommRing R]
    (n : ℕ) :
    ∑ μ : n.Partition, (PowerSeries.X : PowerSeries R) ^ (μ.conjugate.parts.map (· ^ 2)).sum *
        ∏ i ∈ μ.parts.toFinset,
          Ring.inverse (qPochhammer PowerSeries.X PowerSeries.X (μ.parts.count i)) =
      PowerSeries.X ^ n * Ring.inverse (qPochhammer PowerSeries.X PowerSeries.X n) :=
  sum_partition_pow_mul_prod_ringInverse_qPochhammer <| (isUnit_qPochhammer_self_iff _ n).2
    fun i _ ↦ PowerSeries.isUnit_one_sub_X_pow i.succ_ne_zero

/-- **Hall's identity.** The weights `q ^ (∑ᵢ (λ'ᵢ) ^ 2) / ∏ᵢ (q; q)_{mᵢ}` of the partitions `λ`
of `n`, where `λ'` is the conjugate partition and `mᵢ` the multiplicity of the part `i`, sum to
`q ^ n / (q; q)_n`, in every field in which `(q; q)_n ≠ 0`. At `q = p⁻¹` the weight of `λ` is the
inverse of the number of automorphisms of the finite abelian `p`-group of type `λ`. -/
theorem sum_pow_div_prod_qPochhammer_eq {K : Type*} [Field K] {q : K} {n : ℕ}
    (hq : qPochhammer q q n ≠ 0) :
    ∑ μ : n.Partition, q ^ (μ.conjugate.parts.map (· ^ 2)).sum /
        ∏ i ∈ μ.parts.toFinset, qPochhammer q q (μ.parts.count i) =
      q ^ n / qPochhammer q q n := by
  simpa only [Ring.inverse_eq_inv, prod_inv_distrib, ← div_eq_mul_inv] using
    sum_partition_pow_mul_prod_ringInverse_qPochhammer hq.isUnit

/-- Hall's identity for the partitions with `k` parts, over a field in which no `(q; q)_n`
vanishes. -/
private theorem sum_filter_card_parts_pow_mul_qMultinomial_of_ne_zero {K : Type*} [Field K] {q : K}
    (hq : ∀ n, qPochhammer q q n ≠ 0) (m k : ℕ) :
    ∑ μ : (m + k).Partition with Multiset.card μ.parts = k,
        q ^ (μ.conjugate.parts.map (· ^ 2)).sum * (Multiset.toFinsupp μ.parts).qMultinomial q =
      q ^ (k ^ 2 + m) * gaussianBinomial q (m + k - 1) m := by
  -- Remove the first column and apply the finite form of Hall's identity to what remains.
  have h := qPochhammer_mul_sum_card_eq q m k (hq k)
  rw [← bSum, bSum_eq q m k (hq m), ← mul_assoc, ← pow_add, ← sq, mul_sum] at h
  rw [← h]
  refine sum_congr rfl fun μ hμ ↦ ?_
  have hμ' := μ.qMultinomial_mul_prod_qPochhammer q
  have hne : ∏ i ∈ μ.parts.toFinset, qPochhammer q q (μ.parts.count i) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ ↦ hq _
  rw [(mem_filter.1 hμ).2] at hμ'
  rw [weight_parts, ← hμ']
  field_simp

/-- **Hall's identity for a given number of parts**, without division. For a partition `λ` write
`λ'` for its conjugate and `mᵢ` for the multiplicity of its part `i`. In every commutative ring, the
partitions of `m + k` with exactly `k` parts satisfy

`∑_{λ ⊢ m + k, ℓ(λ) = k} q ^ (∑ᵢ (λ'ᵢ) ^ 2) [k; m₁, m₂, …]_q = q ^ (k ^ 2 + m) [m + k - 1 m]_q`. -/
theorem _root_.TauCeti.sum_partition_filter_card_parts_pow_mul_qMultinomial {R : Type*} [CommRing R]
    (q : R) (m k : ℕ) :
    ∑ μ : (m + k).Partition with Multiset.card μ.parts = k,
        q ^ (μ.conjugate.parts.map (· ^ 2)).sum * (Multiset.toFinsupp μ.parts).qMultinomial q =
      q ^ (k ^ 2 + m) * gaussianBinomial q (m + k - 1) m := by
  -- It suffices to treat the variable of `ℤ[X]`, and there to pass to the field of fractions.
  suffices h : ∑ μ : (m + k).Partition with Multiset.card μ.parts = k,
      (Polynomial.X : Polynomial ℤ) ^ (μ.conjugate.parts.map (· ^ 2)).sum *
        (Multiset.toFinsupp μ.parts).qMultinomial Polynomial.X =
      Polynomial.X ^ (k ^ 2 + m) * gaussianBinomial Polynomial.X (m + k - 1) m by
    simpa using congrArg (Polynomial.aeval q) h
  have hinj := IsFractionRing.injective (Polynomial ℤ) (FractionRing (Polynomial ℤ))
  refine hinj ?_
  simp only [map_sum, map_mul, map_pow, map_finsupp_qMultinomial, map_gaussianBinomial]
  refine sum_filter_card_parts_pow_mul_qMultinomial_of_ne_zero (fun n ↦ ?_) m k
  rw [← map_qPochhammer, Ne, map_eq_zero_iff _ hinj, qPochhammer_self, prod_eq_zero_iff]
  rintro ⟨i, -, hi⟩
  simpa using congrArg (Polynomial.eval 0) hi

/-- **Hall's identity for a given number of parts.** The weights
`q ^ (∑ᵢ (λ'ᵢ) ^ 2) / ∏ᵢ (q; q)_{mᵢ}` of the partitions `λ` of `m + k` with exactly `k` parts, where
`λ'` is the conjugate partition and `mᵢ` the multiplicity of the part `i`, sum to
`q ^ (k ^ 2 + m) [m + k - 1 m]_q / (q; q)_k`, in every field in which `(q; q)_k ≠ 0`. -/
theorem sum_filter_card_parts_pow_div_prod_qPochhammer_eq {K : Type*} [Field K] {q : K} {k : ℕ}
    (hq : qPochhammer q q k ≠ 0) (m : ℕ) :
    ∑ μ : (m + k).Partition with Multiset.card μ.parts = k,
        q ^ (μ.conjugate.parts.map (· ^ 2)).sum /
          ∏ i ∈ μ.parts.toFinset, qPochhammer q q (μ.parts.count i) =
      q ^ (k ^ 2 + m) * gaussianBinomial q (m + k - 1) m / qPochhammer q q k := by
  rw [← sum_partition_filter_card_parts_pow_mul_qMultinomial, sum_div]
  refine sum_congr rfl fun μ hμ ↦ ?_
  have h := μ.qMultinomial_mul_prod_qPochhammer q
  rw [(mem_filter.1 hμ).2, mul_comm] at h
  rw [← h, mul_div_mul_right _ _ (right_ne_zero_of_mul (h ▸ hq))]

end HallRing

section LargestPart

/-! ### The partitions with a given largest part

The right side `q ^ n / (q; q)_n` of Hall's identity is the generating function of the partitions
with largest part `n`, evaluated at `q`. -/

open PowerSeries

/-- The evaluation of the generating function of the partitions with largest part `n` in a
complete normed field. -/
private theorem hasSum_card_filter_sup_eq_mul_pow_of_completeSpace {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    HasSum (fun N ↦ (#{ν : N.Partition | ν.parts.sup = n} : 𝕜) * q ^ N)
      (q ^ n / qPochhammer q q n) := by
  set F : 𝕜⟦X⟧ := PowerSeries.mk fun N ↦ (#{ν : N.Partition | ν.parts.sup = n} : 𝕜)
  have hP : (qPochhammer X X n : 𝕜⟦X⟧) =
      ((qPochhammer (Polynomial.X : Polynomial 𝕜) Polynomial.X n : Polynomial 𝕜) : 𝕜⟦X⟧) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_qPochhammer,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  -- The counts are at most the partition numbers, whose series converges at `‖q‖`.
  have hF : Summable fun N ↦ ‖coeff N F • q ^ N‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (hasSum_partitionGenFun_ofReal (x := ‖q‖) (by rwa [abs_norm])).summable
    rw [coeff_mk, smul_eq_mul, norm_mul, norm_pow]
    gcongr
    refine (Nat.norm_cast_le _).trans ?_
    rw [norm_one, mul_one, Nat.cast_le]
    exact card_filter_le _ _
  have hev := congrArg (evalAt · q) (powerSeriesMk_card_filter_sup_eq_mul_qPochhammer (R := 𝕜) n)
  rw [evalAt_mul_of_summable_norm hF (by rw [hP]; exact summable_norm_coeff_coe_smul_pow _ q),
    hP, evalAt_coe, map_qPochhammer, Polynomial.aeval_X, X_pow_eq, evalAt_monomial,
    one_smul] at hev
  rw [← hev, mul_div_cancel_right₀ _ (qPochhammer_ne_zero_of_norm_lt_one hq hq.le n)]
  simpa [F] using hasSum_evalAt_of_summable_norm hF

/-- **The generating function of the partitions with largest part `n`**: in a normed field, for
`‖q‖ < 1`,
`∑_N #{ν ⊢ N : the largest part of ν is n} q ^ N = q ^ n / (q; q)_n`. -/
theorem hasSum_card_filter_sup_eq_mul_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (n : ℕ) :
    HasSum (fun N ↦ (#{ν : N.Partition | ν.parts.sup = n} : 𝕜) * q ^ N)
      (q ^ n / qPochhammer q q n) := by
  -- Sum in the completion, then pull the sum back along the dense embedding.
  have h := hasSum_card_filter_sup_eq_mul_pow_of_completeSpace
    (q := (q : UniformSpace.Completion 𝕜)) (by rwa [UniformSpace.Completion.norm_coe]) n
  rw [← hasSum_iff_hasSum_compl]
  convert h using 1
  · ext N
    rw [Function.comp_apply, UniformSpace.Completion.toCompl_apply,
      ← UniformSpace.Completion.coeRingHom_apply, map_mul, map_pow, map_natCast,
      UniformSpace.Completion.coeRingHom_apply]
  · rw [← UniformSpace.Completion.coeRingHom_apply,
      map_div₀, map_pow, map_qPochhammer, UniformSpace.Completion.coeRingHom_apply]

end LargestPart

end Nat.Partition
