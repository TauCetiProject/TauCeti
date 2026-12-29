/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Basic
public import TauCeti.RingTheory.Polynomial.GaussianBinomial.Basic
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Combinatorics.Enumerative.Partition.HallIdentity
import TauCeti.GroupTheory.FiniteAbelian.AutCount

/-!
# Inverse automorphism counts of the finite abelian `p`-groups of a given order

Let `p` be a prime and `q = p⁻¹`. **Hall's identity** evaluates the sum of the inverse
automorphism counts of the finite abelian `p`-groups of order `p ^ n`, one for each isomorphism
class:

`∑_{|A| = p ^ n} 1 / |Aut A| = q ^ n / (q; q)_n = ∑_N #{ν ⊢ N : the largest part of ν is n} q ^ N`,

where `(q; q)_n = (1 - q) (1 - q ^ 2) ⋯ (1 - q ^ n)`. For instance the groups `ℤ/p²` and
`(ℤ/p)²` have `p (p - 1)` and `(p² - 1) (p² - p)` automorphisms, and the identity reads
`1 / (p (p - 1)) + 1 / ((p² - 1) (p² - p)) = p⁻² / ((1 - p⁻¹) (1 - p⁻²))`.

Summed over `n` with the extra weights `|A|⁻ᵘ = q ^ (u n)`, and combined with the count of the
partitions whose parts all exceed `u` by their largest part
(`Nat.Partition.card_restricted_lt_eq_sum_card_filter_sup_eq`), it gives the weighted sum
`∑_A 1 / (|A| ^ u |Aut A|) = ∏_{j > u} (1 - p ^ (-j))⁻¹` behind the Cohen–Lenstra mass formula.

The isomorphism classes are those of the standard representatives
`TauCeti.FinAbPGroupClass.toGroup p (n, λ)`, one for each partition `λ` of `n`. By the
automorphism count
(`TauCeti.FinAbPGroupClass.natCard_addEquiv_toGroup_eq_pow_mul_prod_qPochhammer`),
`1 / |Aut A_λ| = q ^ (∑ᵢ (λ'ᵢ) ^ 2) / ∏ᵢ (q; q)_{mᵢ}`, and the identity is the partition identity
`Nat.Partition.sum_pow_div_prod_qPochhammer_eq` at `q = p⁻¹`.

## Main results

* `TauCeti.FinAbPGroupClass.sum_inv_natCard_addEquiv_toGroup`:
  `∑_{λ ⊢ n} 1 / |Aut A_λ| = p⁻ⁿ / (p⁻¹; p⁻¹)_n`.
* `TauCeti.FinAbPGroupClass.sum_filter_card_parts_inv_natCard_addEquiv_toGroup`: the part of this
  sum over the partitions with exactly `k` parts, that is, over the groups of rank `k`.
* `TauCeti.FinAbPGroupClass.hasSum_card_filter_sup_eq_mul_inv_pow`: **Hall's identity**
  `∑_N #{ν ⊢ N : the largest part of ν is n} p ^ (-N) = ∑_{λ ⊢ n} 1 / |Aut A_λ|`.

## References

* P. Majumder, *An elementary proof of a power series identity for the weighted sum of all finite
  abelian p-groups*, arXiv:1407.3066, pp. 5–6.
* P. Hall, *A partition formula connected with Abelian groups*, Comment. Math. Helv. 11 (1938),
  126–129.
-/

public section

open Finset

namespace TauCeti.FinAbPGroupClass

variable {p : ℕ}

/-- The inverse automorphism count of a finite abelian `p`-group, as a weight of its partition. -/
private theorem inv_natCard_addEquiv_toGroup (hp : p.Prime) (A : FinAbPGroupClass) :
    ((Nat.card (toGroup p A ≃+ toGroup p A) : ℝ))⁻¹ =
      (p : ℝ)⁻¹ ^ (A.2.conjugate.parts.map (· ^ 2)).sum /
        ∏ i ∈ A.2.parts.toFinset, qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ (A.2.parts.count i) := by
  rw [natCard_addEquiv_toGroup_eq_pow_mul_prod_qPochhammer hp (Nat.cast_ne_zero.2 hp.ne_zero),
    mul_inv, inv_pow, div_eq_mul_inv]

/-- **The inverse automorphism counts of the finite abelian `p`-groups of order `p ^ n`** sum to
`p⁻ⁿ / (p⁻¹; p⁻¹)_n = p⁻ⁿ / ∏_{i=1}^{n} (1 - p⁻ⁱ)`: the standard representatives
`A_λ = toGroup p (n, λ)`, one for each partition `λ` of `n`, satisfy
`∑_{λ ⊢ n} 1 / |Aut A_λ| = p⁻ⁿ / (p⁻¹; p⁻¹)_n`. -/
theorem sum_inv_natCard_addEquiv_toGroup (hp : p.Prime) (n : ℕ) :
    ∑ μ : n.Partition, ((Nat.card (toGroup p ⟨n, μ⟩ ≃+ toGroup p ⟨n, μ⟩) : ℝ))⁻¹ =
      (p : ℝ)⁻¹ ^ n / qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ n := by
  have hq := RCLike.norm_natCast_inv_lt_one (K := ℝ) hp.one_lt
  rw [← Nat.Partition.sum_pow_div_prod_qPochhammer_eq
    (qPochhammer_ne_zero_of_norm_lt_one hq hq.le n)]
  exact sum_congr rfl fun μ _ ↦ inv_natCard_addEquiv_toGroup hp ⟨_, μ⟩

/-- **The inverse automorphism counts of the finite abelian `p`-groups of order `p ^ (m + k)` and
rank `k`.** With `q = p⁻¹`, the standard representatives `A_λ = toGroup p (m + k, λ)`, one for each
partition `λ` of `m + k` with exactly `k` parts, satisfy
`∑_λ 1 / |Aut A_λ| = q ^ (k ^ 2 + m) [m + k - 1 m]_q / (q; q)_k`. -/
theorem sum_filter_card_parts_inv_natCard_addEquiv_toGroup (hp : p.Prime) (m k : ℕ) :
    ∑ μ : (m + k).Partition with Multiset.card μ.parts = k,
        ((Nat.card (toGroup p ⟨m + k, μ⟩ ≃+ toGroup p ⟨m + k, μ⟩) : ℝ))⁻¹ =
      (p : ℝ)⁻¹ ^ (k ^ 2 + m) * gaussianBinomial (p : ℝ)⁻¹ (m + k - 1) m /
        qPochhammer (p : ℝ)⁻¹ (p : ℝ)⁻¹ k := by
  have hq := RCLike.norm_natCast_inv_lt_one (K := ℝ) hp.one_lt
  rw [← Nat.Partition.sum_filter_card_parts_pow_div_prod_qPochhammer_eq
    (qPochhammer_ne_zero_of_norm_lt_one hq hq.le k)]
  exact sum_congr rfl fun μ _ ↦ inv_natCard_addEquiv_toGroup hp ⟨_, μ⟩

/-- **Hall's identity.** For a prime `p`, the generating function
`f_n(X) = ∑_N #{ν ⊢ N : the largest part of ν is n} X ^ N` of the partitions with largest part
`n`, evaluated at `X = p⁻¹`, is the sum `∑_{λ ⊢ n} 1 / |Aut A_λ|` of the inverse automorphism
counts of the finite abelian `p`-groups `A_λ = toGroup p (n, λ)` of order `p ^ n`. -/
theorem hasSum_card_filter_sup_eq_mul_inv_pow (hp : p.Prime) (n : ℕ) :
    HasSum (fun N ↦ (#{ν : N.Partition | ν.parts.sup = n} : ℝ) * (p : ℝ)⁻¹ ^ N)
      (∑ μ : n.Partition, ((Nat.card (toGroup p ⟨n, μ⟩ ≃+ toGroup p ⟨n, μ⟩) : ℝ))⁻¹) := by
  rw [sum_inv_natCard_addEquiv_toGroup hp]
  exact Nat.Partition.hasSum_card_filter_sup_eq_mul_pow
    (RCLike.norm_natCast_inv_lt_one (K := ℝ) hp.one_lt) n

end TauCeti.FinAbPGroupClass
