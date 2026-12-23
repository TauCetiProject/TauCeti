/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Combinatorics.Enumerative.Partition.AnalyticGenFun
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.ColumnSquares
import TauCeti.Combinatorics.Enumerative.Partition.LargestPart
import TauCeti.RingTheory.Polynomial.GaussianBinomial.Vandermonde
import TauCeti.RingTheory.PowerSeries.EvalAt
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

in every field in which `(q; q)_n ≠ 0`. For `‖q‖ < 1` the right side is also
`∑_N #{ν ⊢ N : the largest part of ν is n} q ^ N`
(`Nat.Partition.hasSum_card_filter_sup_eq_mul_pow`). It is the identity that, combined with the
count of partitions with large parts by their largest part
(`Nat.Partition.card_restricted_lt_eq_sum_card_filter_sup_eq`), evaluates the weighted sum
`∑_A 1 / (|A| ^ u |Aut A|)` over all finite abelian `p`-groups behind the Cohen–Lenstra mass
formula.

## Main results

* `Nat.Partition.sum_gaussianBinomial_mul_qPochhammer_mul_pow_div_eq`: the finite form
  `∑_{λ ⊢ n} [a ℓ(λ)]_q (q; q)_{ℓ(λ)} w_q(λ) = q ^ n [n + a - 1 n]_q`, where `ℓ(λ)` is the number
  of parts of `λ`, over every field in which `(q; q)_n ≠ 0`.
* `Nat.Partition.sum_pow_div_prod_qPochhammer_eq`: **Hall's identity**
  `∑_{λ ⊢ n} w_q(λ) = q ^ n / (q; q)_n` over every field in which `(q; q)_n ≠ 0`.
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
identity for real `0 < q < 1` (`TauCeti.tendsto_prod_one_sub_pow`). Cleared of denominators, it
is an identity between integer polynomials with infinitely many real roots, hence it holds in every
field.

## References

* P. Majumder, *An elementary proof of a power series identity for the weighted sum of all finite
  abelian p-groups*, arXiv:1407.3066, pp. 5–6, following P. Hall, *A partition formula connected
  with Abelian groups*, Comment. Math. Helv. 11 (1938), 126–129.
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

section HallField

/-! ### Hall's identity in a field -/

/-- The polynomial `(∑_μ X ^ e(μ) ∏_{ν ≠ μ} M_ν) (X; X)_n - X ^ n ∏_ν M_ν` over the partitions
of `n`, where `e(μ) = ∑ᵢ (μ'ᵢ) ^ 2` and `M_ν = ∏ᵢ (X; X)_{mᵢ(ν)}`: Hall's identity with its
denominators cleared. -/
private noncomputable def hallPoly (n : ℕ) : Polynomial ℤ :=
  (∑ μ : n.Partition, Polynomial.X ^ minSum μ.parts *
      ∏ ν ∈ univ.erase μ, multProd Polynomial.X ν.parts) * qPochhammer Polynomial.X Polynomial.X n -
    Polynomial.X ^ n * ∏ ν : n.Partition, multProd Polynomial.X ν.parts

private theorem multProd_ne_zero {K : Type*} [Field K] {q : K} {n : ℕ}
    (hq : qPochhammer q q n ≠ 0) (ν : n.Partition) : multProd q ν.parts ≠ 0 :=
  prod_ne_zero_iff.2 fun _ _ ↦ ne_zero_of_dvd_ne_zero hq
    (qPochhammer_dvd_of_le q q ((Multiset.count_le_card _ _).trans ν.card_parts_le))

private theorem aeval_hallPoly {K : Type*} [Field K] {q : K} {n : ℕ}
    (hq : qPochhammer q q n ≠ 0) :
    Polynomial.aeval q (hallPoly n) = (∏ ν : n.Partition, multProd q ν.parts) *
      ((∑ μ : n.Partition, weight q μ.parts) * qPochhammer q q n - q ^ n) := by
  have hM : ∀ ν : n.Partition, Polynomial.aeval q (multProd (Polynomial.X : Polynomial ℤ) ν.parts) =
      multProd q ν.parts := fun ν ↦ by
    simp only [multProd, _root_.map_prod, map_qPochhammer, Polynomial.aeval_X]
  have hw : ∀ μ : n.Partition, q ^ minSum μ.parts * ∏ ν ∈ univ.erase μ, multProd q ν.parts =
      (∏ ν : n.Partition, multProd q ν.parts) * weight q μ.parts := fun μ ↦ by
    rw [← mul_prod_erase univ _ (mem_univ μ), weight]
    field_simp [multProd_ne_zero hq μ]
  simp only [hallPoly, map_sub, map_mul, map_sum, _root_.map_prod, map_pow, Polynomial.aeval_X,
    map_qPochhammer, hM, hw, ← mul_sum]
  ring

private theorem hallPoly_eq_zero (n : ℕ) : hallPoly n = 0 := by
  refine Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective ?_
  rw [Polynomial.map_zero]
  refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite (zero_lt_one' ℝ)).mono ?_)
  rintro x ⟨hx0, hx1⟩
  have hx : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx0.le]
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_map, ← algebraMap_int_eq,
    ← Polynomial.aeval_def, aeval_hallPoly (qPochhammer_ne_zero_of_norm_lt_one hx hx.le n),
    sum_weight_eq_of_norm_lt_one hx, sub_self, mul_zero]

/-- **Hall's identity.** The weights `q ^ (∑ᵢ (λ'ᵢ) ^ 2) / ∏ᵢ (q; q)_{mᵢ}` of the partitions `λ`
of `n`, where `λ'` is the conjugate partition and `mᵢ` the multiplicity of the part `i`, sum to
`q ^ n / (q; q)_n`, in every field in which `(q; q)_n ≠ 0`. At `q = p⁻¹` the weight of `λ` is the
inverse of the number of automorphisms of the finite abelian `p`-group of type `λ`. -/
theorem sum_pow_div_prod_qPochhammer_eq {K : Type*} [Field K] {q : K} {n : ℕ}
    (hq : qPochhammer q q n ≠ 0) :
    ∑ μ : n.Partition, q ^ (μ.conjugate.parts.map (· ^ 2)).sum /
        ∏ i ∈ μ.parts.toFinset, qPochhammer q q (μ.parts.count i) =
      q ^ n / qPochhammer q q n := by
  have h := aeval_hallPoly hq
  rw [hallPoly_eq_zero, map_zero, eq_comm] at h
  simp only [← weight_parts]
  exact (eq_div_iff hq).2 (sub_eq_zero.1 ((_root_.mul_eq_zero.1 h).resolve_left
    (prod_ne_zero_iff.2 fun ν _ ↦ multProd_ne_zero hq ν)))

end HallField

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
