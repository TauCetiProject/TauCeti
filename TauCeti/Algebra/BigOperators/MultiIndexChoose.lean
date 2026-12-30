/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Pi.Interval
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Data.Finsupp.Choose

/-!
# The multi-index binomial coefficient

For multi-indices `α β : ι → ℕ` over a finite type, `TauCeti.multiIndexChoose α β` is the
binomial coefficient `(α choose β) = ∏ᵢ (αᵢ choose βᵢ)`. It vanishes exactly when `¬β ≤ α`
(`TauCeti.multiIndexChoose_eq_zero_iff`, `TauCeti.multiIndexChoose_pos_iff`) and satisfies
Pascal's rule in each coordinate (`TauCeti.multiIndexChoose_add_single`); both are transported
from the finitely supported form `Finsupp.prod_choose_eq_zero_iff` and
`Finsupp.prod_choose_add_single` through `Finsupp.equivFunOnFinite`, along the comparison
`TauCeti.multiIndexChoose_eq_finsupp_prod`. Summed against an arbitrary
family, Pascal's rule reads
`Σ_{β ≤ α + eᵢ} (α + eᵢ choose β) T β = Σ_{β ≤ α} (α choose β) (T (β + eᵢ) + T β)`
(`TauCeti.sum_Iic_add_single_multiIndexChoose`), the inductive step of multi-index Leibniz rules.
The binomial theorem is
`∏ᵢ (aᵢ + bᵢ) ^ αᵢ = Σ_{β ≤ α} (α choose β) (∏ᵢ aᵢ ^ βᵢ) (∏ᵢ bᵢ ^ (αᵢ - βᵢ))`
(`TauCeti.sum_Iic_multiIndexChoose_mul_prod_pow`); it expands `∏ᵢ xᵢ ^ mᵢ (1 - xᵢ) ^ nᵢ` as an
alternating sum of the products `∏ᵢ xᵢ ^ (mᵢ + jᵢ)` (`TauCeti.prod_pow_mul_one_sub_pow`).

The multi-indices of order `|α| = Σᵢ αᵢ ≤ r` form the finite set `TauCeti.multiIndicesLE ι r`
(`TauCeti.mem_multiIndicesLE`); for `r = 0` it is `{0}` (`TauCeti.multiIndicesLE_zero`). For
`ι = Fin n`, a sum over it splits by order into sums over `Finset.Nat.antidiagonalTuple n m`
(`TauCeti.sum_multiIndicesLE_eq_sum_antidiagonalTuple`). Every nonzero multi-index is obtained
by raising one entry of a multi-index of smaller order (`TauCeti.exists_eq_add_single`), so a sum
over the multi-indices of order `m + 1` is at most the sum over all ways to raise one entry of a
multi-index of order `m` (`TauCeti.sum_antidiagonalTuple_succ_le`).
-/

public section

open Finset

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The multi-index binomial coefficient `(α choose β) = ∏ᵢ (αᵢ choose βᵢ)`. -/
def multiIndexChoose (α β : ι → ℕ) : ℕ := ∏ i, (α i).choose (β i)

/-- The multi-index binomial coefficient is the product of the coordinate binomial coefficients. -/
theorem multiIndexChoose_def (α β : ι → ℕ) :
    multiIndexChoose α β = ∏ i, (α i).choose (β i) := by
  rw [multiIndexChoose]

/-- Choosing the zero multi-index gives `1`. -/
@[simp]
theorem multiIndexChoose_zero_right (α : ι → ℕ) : multiIndexChoose α 0 = 1 := by
  simp [multiIndexChoose]

/-- Choosing all of a multi-index gives `1`. -/
@[simp]
theorem multiIndexChoose_self (α : ι → ℕ) : multiIndexChoose α α = 1 := by
  simp [multiIndexChoose]

/-- The multi-index binomial coefficient is the finitely supported product
`β.prod fun j k ↦ (α j).choose k` of `TauCeti/Data/Finsupp/Choose.lean`, with `α` and `β`
transported along `Finsupp.equivFunOnFinite`. This bridges the function and the finitely
supported encodings of multi-indices. -/
theorem multiIndexChoose_eq_finsupp_prod (α β : ι → ℕ) :
    multiIndexChoose α β = (Finsupp.equivFunOnFinite.symm β).prod
      fun j k ↦ (Finsupp.equivFunOnFinite.symm α j).choose k := by
  rw [multiIndexChoose_def, Finsupp.prod_fintype _ _ fun _ ↦ Nat.choose_zero_right _]
  simp

/-- The multi-index binomial coefficient vanishes exactly when `¬β ≤ α`. -/
theorem multiIndexChoose_eq_zero_iff {α β : ι → ℕ} : multiIndexChoose α β = 0 ↔ ¬β ≤ α := by
  rw [multiIndexChoose_eq_finsupp_prod, Finsupp.prod_choose_eq_zero_iff]
  simp [Finsupp.le_def, Pi.le_def]

/-- The multi-index binomial coefficient is positive exactly when `β ≤ α`. -/
theorem multiIndexChoose_pos_iff {α β : ι → ℕ} : 0 < multiIndexChoose α β ↔ β ≤ α := by
  rw [Nat.pos_iff_ne_zero, Ne, multiIndexChoose_eq_zero_iff, not_not]

/-- The multi-index binomial coefficient vanishes unless `β ≤ α`. -/
theorem multiIndexChoose_eq_zero_of_not_le {α β : ι → ℕ} (h : ¬β ≤ α) :
    multiIndexChoose α β = 0 :=
  multiIndexChoose_eq_zero_iff.2 h

variable [DecidableEq ι]

/-- Pascal's rule in the `i`th coordinate:
`(α + eᵢ choose β) = [βᵢ > 0] (α choose β − eᵢ) + (α choose β)`. -/
theorem multiIndexChoose_add_single (α β : ι → ℕ) (i : ι) :
    multiIndexChoose (α + Pi.single i 1) β =
      (if 0 < β i then multiIndexChoose α (β - Pi.single i 1) else 0) + multiIndexChoose α β := by
  have h₁ : Finsupp.equivFunOnFinite.symm (α + Pi.single i 1) =
      Finsupp.equivFunOnFinite.symm α + Finsupp.single i 1 := by
    ext j
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  have h₂ : Finsupp.equivFunOnFinite.symm (β - Pi.single i 1) =
      Finsupp.equivFunOnFinite.symm β - Finsupp.single i 1 := by
    ext j
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  rw [multiIndexChoose_eq_finsupp_prod, multiIndexChoose_eq_finsupp_prod,
    multiIndexChoose_eq_finsupp_prod, h₁, h₂, Finsupp.prod_choose_add_single, add_comm]
  simp [Nat.pos_iff_ne_zero, ite_not]

/-- Pascal's rule in the `i`th coordinate: if `βᵢ > 0`, then
`(α + eᵢ choose β) = (α choose β − eᵢ) + (α choose β)`. -/
theorem multiIndexChoose_add_single_of_pos (α β : ι → ℕ) (i : ι) (hβ : 0 < β i) :
    multiIndexChoose (α + Pi.single i 1) β =
      multiIndexChoose α (β - Pi.single i 1) + multiIndexChoose α β := by
  rw [multiIndexChoose_add_single, ite_eq_left hβ]

/-- Pascal's rule in the `i`th coordinate when `βᵢ = 0`: `(α + eᵢ choose β) = (α choose β)`. -/
theorem multiIndexChoose_add_single_of_eq_zero (α β : ι → ℕ) (i : ι) (hβ : β i = 0) :
    multiIndexChoose (α + Pi.single i 1) β = multiIndexChoose α β := by
  rw [multiIndexChoose_add_single, ite_eq_right hβ.not_gt, zero_add]

/-- Reindexing the second Pascal summand by `β ↦ β + eᵢ`. -/
private theorem sum_Iic_add_single_pascal {E : Type*} [AddCommMonoid E] (α : ι → ℕ) (i : ι)
    (f : (ι → ℕ) → E) :
    ∑ β ∈ Iic (α + Pi.single i 1),
        (if 0 < β i then multiIndexChoose α (β - Pi.single i 1) else 0) • f β =
      ∑ β ∈ Iic α, multiIndexChoose α β • f (β + Pi.single i 1) := by
  have hinj : Set.InjOn (fun β : ι → ℕ ↦ β + Pi.single i 1) (Iic α) :=
    fun _ _ _ _ h ↦ add_right_cancel h
  rw [← sum_subset (s₁ := (Iic α).image fun β ↦ β + Pi.single i 1), sum_image hinj]
  · exact sum_congr rfl fun β _ ↦ by simp
  · intro β hβ
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hβ
    exact mem_Iic.2 (add_le_add_left (mem_Iic.1 hγ) _)
  · intro β hβ hβ'
    split_ifs with hpos
    · obtain ⟨γ, rfl⟩ := Pi.exists_eq_add_single_one hpos
      exact absurd (mem_image.2 ⟨γ, mem_Iic.2 (le_of_add_le_add_right (mem_Iic.1 hβ)), rfl⟩) hβ'
    · simp

/-- Pascal's rule summed over multi-indices:
`Σ_{β ≤ α + eᵢ} (α + eᵢ choose β) T β = Σ_{β ≤ α} (α choose β) (T (β + eᵢ) + T β)`. -/
theorem sum_Iic_add_single_multiIndexChoose {E : Type*} [AddCommMonoid E] (α : ι → ℕ) (i : ι)
    (T : (ι → ℕ) → E) :
    ∑ β ∈ Iic (α + Pi.single i 1), multiIndexChoose (α + Pi.single i 1) β • T β =
      ∑ β ∈ Iic α, multiIndexChoose α β • (T (β + Pi.single i 1) + T β) := by
  simp only [multiIndexChoose_add_single, add_smul, sum_add_distrib, sum_Iic_add_single_pascal,
    smul_add]
  congr 1
  refine (Finset.sum_subset (fun β (hβ : β ∈ Iic α) ↦ mem_Iic.2 ((mem_Iic.1 hβ).trans le_self_add))
    fun β _ hβ ↦ ?_).symm
  rw [multiIndexChoose_eq_zero_of_not_le (mt mem_Iic.2 hβ), zero_smul]

/-- **The multi-index binomial theorem.** For `a b : ι → R` in a commutative semiring,
`Σ_{β ≤ α} (α choose β) (∏ᵢ aᵢ ^ βᵢ) (∏ᵢ bᵢ ^ (αᵢ - βᵢ)) = ∏ᵢ (aᵢ + bᵢ) ^ αᵢ`. -/
theorem sum_Iic_multiIndexChoose_mul_prod_pow {R : Type*} [CommSemiring R] (α : ι → ℕ)
    (a b : ι → R) :
    ∑ β ∈ Iic α, (multiIndexChoose α β : R) * ((∏ i, a i ^ β i) * ∏ i, b i ^ (α i - β i)) =
      ∏ i, (a i + b i) ^ α i := by
  have hset : Iic α = Fintype.piFinset fun i ↦ range (α i + 1) := by
    ext β
    simp [Pi.le_def]
  simp only [add_pow]
  rw [prod_univ_sum, hset]
  refine sum_congr rfl fun β _ ↦ ?_
  rw [multiIndexChoose_def, Nat.cast_prod, mul_comm, prod_mul_distrib, prod_mul_distrib]

/-- The multi-index binomial expansion of `∏ᵢ xᵢ ^ mᵢ (1 - xᵢ) ^ nᵢ` in a commutative ring:
`∏ᵢ xᵢ ^ mᵢ (1 - xᵢ) ^ nᵢ = Σ_{j ≤ n} (-1) ^ |j| (n choose j) ∏ᵢ xᵢ ^ (mᵢ + jᵢ)`. -/
theorem prod_pow_mul_one_sub_pow {R : Type*} [CommRing R] (x : ι → R) (m n : ι → ℕ) :
    ∏ i, x i ^ m i * (1 - x i) ^ n i =
      ∑ j ∈ Iic n, ((-1) ^ (∑ i, j i) * multiIndexChoose n j : ℤ) • ∏ i, x i ^ (m + j) i := by
  simp_rw [prod_mul_distrib, sub_eq_neg_add, ← sum_Iic_multiIndexChoose_mul_prod_pow, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [neg_pow (x _), one_pow, prod_const_one, mul_one, prod_mul_distrib,
    prod_pow_eq_pow_sum, Pi.add_apply, pow_add, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

/-! ### Multi-indices of bounded order -/

variable (ι) in
/-- The multi-indices `α : ι → ℕ` of order `|α| = Σᵢ αᵢ ≤ r`. -/
def multiIndicesLE (r : ℕ) : Finset (ι → ℕ) :=
  (Iic fun _ ↦ r).filter fun α ↦ ∑ i, α i ≤ r

/-- A multi-index lies in `multiIndicesLE ι r` exactly when its order is at most `r`. -/
@[simp] theorem mem_multiIndicesLE {r : ℕ} {α : ι → ℕ} :
    α ∈ multiIndicesLE ι r ↔ ∑ i, α i ≤ r := by
  rw [multiIndicesLE, mem_filter, mem_Iic, and_iff_right_iff_imp]
  intro hα i
  exact (Finset.single_le_sum (fun l _ ↦ Nat.zero_le (α l)) (mem_univ i)).trans hα

/-- The zero multi-index lies in `multiIndicesLE ι r` for every `r`. -/
theorem zero_mem_multiIndicesLE (r : ℕ) : (0 : ι → ℕ) ∈ multiIndicesLE ι r := by
  simp

variable (ι) in
/-- The only multi-index of order `0` is `0`. -/
@[simp] theorem multiIndicesLE_zero : multiIndicesLE ι 0 = {0} := by
  ext α
  simp only [mem_multiIndicesLE, Nat.le_zero, sum_eq_zero_iff, mem_univ, true_implies,
    mem_singleton]
  exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩

/-- Over `Fin n`, a sum over the multi-indices of order at most `r` splits into the sums over the
multi-indices of each order `m ≤ r`. -/
theorem sum_multiIndicesLE_eq_sum_antidiagonalTuple {M : Type*} [AddCommMonoid M] (n r : ℕ)
    (f : (Fin n → ℕ) → M) :
    ∑ α ∈ multiIndicesLE (Fin n) r, f α =
      ∑ m ∈ range (r + 1), ∑ α ∈ Nat.antidiagonalTuple n m, f α := by
  rw [← sum_fiberwise_of_maps_to (s := multiIndicesLE (Fin n) r) (g := fun α ↦ ∑ j, α j)
    (t := range (r + 1)) fun α hα ↦ mem_range.2 (Nat.lt_succ_of_le (mem_multiIndicesLE.1 hα))]
  refine sum_congr rfl fun m hm ↦ sum_congr (ext fun α ↦ ?_) fun _ _ ↦ rfl
  rw [mem_filter, mem_multiIndicesLE, Nat.mem_antidiagonalTuple]
  exact ⟨And.right, fun h ↦ ⟨h ▸ Nat.le_of_lt_succ (mem_range.1 hm), h⟩⟩

/-- A nonzero multi-index is obtained by raising one entry of a multi-index of smaller order. -/
theorem exists_eq_add_single {α : ι → ℕ} (hα : α ≠ 0) :
    ∃ (β : ι → ℕ) (i : ι), α = β + Pi.single i 1 ∧ ∑ j, α j = ∑ j, β j + 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hα
  obtain ⟨β, rfl⟩ := Pi.exists_eq_add_single_one (Nat.pos_of_ne_zero hi)
  exact ⟨β, i, rfl, by simp [sum_add_distrib]⟩

/-- The multi-indices of order `m + 1` arise from those of order `m` by raising one entry, in
general in several ways, so a sum over them is at most the sum over all these ways. -/
theorem sum_antidiagonalTuple_succ_le {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] [CanonicallyOrderedAdd M] (n m : ℕ) (f : (Fin n → ℕ) → M) :
    ∑ α ∈ Nat.antidiagonalTuple n (m + 1), f α ≤
      ∑ i, ∑ β ∈ Nat.antidiagonalTuple n m, f (β + Pi.single i 1) := by
  classical
  rw [← sum_product']
  have hsub : Nat.antidiagonalTuple n (m + 1) ⊆
      (univ ×ˢ Nat.antidiagonalTuple n m).image fun p ↦ p.2 + Pi.single p.1 1 := fun α hα ↦ by
    rw [Nat.mem_antidiagonalTuple] at hα
    have h0 : α ≠ 0 := by rintro rfl; simp at hα
    obtain ⟨β, i, rfl, hβ⟩ := exists_eq_add_single h0
    have hβ' : β ∈ Nat.antidiagonalTuple n m := Nat.mem_antidiagonalTuple.2 (by omega)
    exact mem_image.2 ⟨(i, β), mem_product.2 ⟨mem_univ i, hβ'⟩, rfl⟩
  exact (sum_le_sum_of_subset hsub).trans (sum_image_le_of_nonneg fun _ _ ↦ zero_le)

end TauCeti
