/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.NthProduct
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Data.Int.PascalRecurrence
import TauCeti.RingTheory.Binomial.Convolution
import TauCeti.RingTheory.Binomial.PascalSum

/-!
# Field-level Borcherds identity

For any two mutually local vertex operators `A` and `B` over an arbitrary commutative ring `R`
(requiring neither `TauCeti.FormalVertexAxioms` nor `[HasUniqueDiv V]`), their `n`-th products
`VertexOperator.nthProduct` satisfy the three-parameter **Borcherds identity**:
`∑ᶠ i : ℕ, (m choose i) • ((A_{(n+i)} B)_{(m+r-i)}) v =`
`∑ᶠ i : ℕ, (-1)ⁱ (n choose i) • (A_{(m+n-i)} (B_{(r+i)} v) - (-1)ⁿ B_{(n+r-i)} (A_{(m+i)} v))`.

The proof follows from the Pascal recurrence on `(m, n, r)` via
`TauCeti.eq_zero_of_pascal_recurrence`, with the `m = 0` iterate formula
(`VertexOperator.ncoeff_nthProduct_apply_eq_finsum`) and the `n = 0` commutator formula
(`VertexOperator.IsLocalOfOrder.lie_ncoeff_eq_sum_nthProduct`) as base cases.

The operators `C ↦ A₍ₘ₎ C` on the space of all fields satisfy the same commutator formula as the
modes `A₍ₘ₎`: if `A` and `B` are local of order `N`, then
`A₍ₘ₎ (B₍ₙ₎ C) - B₍ₙ₎ (A₍ₘ₎ C) = ∑ l < N, (m choose l) (A₍ₗ₎ B)₍ₘ₊ₙ₋ₗ₎ C`
for every field `C`, local to `A` and `B` or not. Here the terms in which a mode of `C` stands
between modes of `A` and `B` cancel, and the rest is Vandermonde's identity.

Multiplying the left factor by a power of `z` needs no locality:
`(zᵐ A)₍ₙ₎ B = ∑_{i + j = m} (m choose i) zʲ (A₍ₙ₊ᵢ₎ B)` for `m : ℕ` and any two fields. This is the
Borcherds identity for `m : ℕ`, whose right side is a mode of `(zᵐ A)₍ₙ₎ B`, and it follows from
the Pascal recurrence in `m` alone.

## Main results

* `VertexOperator.IsLocalOfOrder.borcherds_finsum`: the field-level Borcherds identity in
  `finsum` form over any commutative ring.
* `VertexOperator.nthProduct_single_one_smul_left`, `VertexOperator.nthProduct_single_smul_left`:
  the products `(z A)₍ₙ₎ B` and `(zᵐ A)₍ₙ₎ B`, for any two fields.
* `VertexOperator.IsLocalOfOrder.nthProduct_nthProduct_sub`: the commutator formula for the
  operators `C ↦ A₍ₘ₎ C` on fields.

## References

* H. Li, *Local systems of vertex operators, vertex superalgebras and modules*, J. Pure Appl.
  Algebra 109 (1996), 143–195, §2.
* V. Kac, *Vertex Algebras for Beginners*, 2nd ed., §4.8.
-/

public section

noncomputable section

open scoped LaurentSeries VertexOperator
open Finset

namespace VertexOperator

section BorcherdsField

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem IsLocalOfOrder.exists_nthProduct_add_cutoff {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (s : ℤ) :
    ∃ K : ℕ, ∀ i : ℕ, K ≤ i → nthProduct (s + i) A B = 0 :=
  ⟨(N - s).toNat, fun i hi ↦ h.nthProduct_eq_zero (by omega)⟩

private def borcherdsLHSTerm (A B : VertexOperator R V) (v : V) (m n r : ℤ) (i : ℕ) : V :=
  ((nthProduct (n + i) A B)[[m + r - i]]) v

private def borcherdsLHS (A B : VertexOperator R V) (v : V) (m n r : ℤ) : V :=
  ∑ᶠ i : ℕ, Ring.choose m i • borcherdsLHSTerm A B v m n r i

private def borcherdsRHSTerm₁ (A B : VertexOperator R V) (v : V) (m n r : ℤ) (i : ℕ) : V :=
  (A[[m + n - i]]) ((B[[r + i]]) v)

private def borcherdsRHSTerm₂ (A B : VertexOperator R V) (v : V) (m n r : ℤ) (i : ℕ) : V :=
  (n.negOnePow : ℤ) • (B[[n + r - i]]) ((A[[m + i]]) v)

private def borcherdsRHSWeighted₁ (A B : VertexOperator R V) (v : V) (m n r : ℤ) (i : ℕ) : V :=
  ((-1 : ℤ) ^ i * Ring.choose n i) • borcherdsRHSTerm₁ A B v m n r i

private def borcherdsRHSWeighted₂ (A B : VertexOperator R V) (v : V) (m n r : ℤ) (i : ℕ) : V :=
  ((-1 : ℤ) ^ i * Ring.choose n i) • borcherdsRHSTerm₂ A B v m n r i

private def borcherdsRHS (A B : VertexOperator R V) (v : V) (m n r : ℤ) : V :=
  ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
    (borcherdsRHSTerm₁ A B v m n r i - borcherdsRHSTerm₂ A B v m n r i)

private theorem borcherdsLHS_eq_sum {A B : VertexOperator R V} {v : V} {m n r : ℤ} {M : ℕ}
    (hM : ∀ i : ℕ, M ≤ i → nthProduct (n + i) A B = 0) :
    borcherdsLHS A B v m n r =
      ∑ i ∈ range M, Ring.choose m i • borcherdsLHSTerm A B v m n r i := by
  unfold borcherdsLHS
  exact TauCeti.finsum_eq_sum_range_of_forall_eq_zero fun i hi ↦ by
    simp [borcherdsLHSTerm, hM i hi]

private theorem borcherdsRHS_eq_sub (A B : VertexOperator R V) (v : V) (m n r : ℤ) :
    borcherdsRHS A B v m n r =
      (∑ᶠ i : ℕ, borcherdsRHSWeighted₁ A B v m n r i) -
        ∑ᶠ i : ℕ, borcherdsRHSWeighted₂ A B v m n r i := by
  obtain ⟨K₁, hK₁⟩ := B.exists_forall_ncoeff_add_apply_eq_zero v r
  obtain ⟨K₂, hK₂⟩ := A.exists_forall_ncoeff_add_apply_eq_zero v m
  have h₁ : Function.HasFiniteSupport (borcherdsRHSWeighted₁ A B v m n r) :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero K₁ fun i hi ↦ by
      simp [borcherdsRHSWeighted₁, borcherdsRHSTerm₁, hK₁ i hi]
  have h₂ : Function.HasFiniteSupport (borcherdsRHSWeighted₂ A B v m n r) :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero K₂ fun i hi ↦ by
      simp [borcherdsRHSWeighted₂, borcherdsRHSTerm₂, hK₂ i hi]
  simp only [borcherdsRHS, smul_sub]
  exact finsum_sub_distrib h₁ h₂

private theorem negOnePow_smul_add_one {M : Type*} [AddCommGroup M] (n : ℤ) (x : M) :
    (n.negOnePow : ℤ) • x = -(((n + 1).negOnePow : ℤ) • x) := by
  rw [Int.negOnePow_succ, Units.val_neg, neg_smul, neg_neg]

private theorem borcherdsLHS_add_one {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (v : V) (m n r : ℤ) :
    borcherdsLHS A B v (m + 1) n r =
      borcherdsLHS A B v m n (r + 1) + borcherdsLHS A B v m (n + 1) r := by
  obtain ⟨K, hK⟩ := h.exists_nthProduct_add_cutoff n
  have hu : Function.HasFiniteSupport (borcherdsLHSTerm A B v (m + 1) n r) :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero K fun i hi ↦ by
      simp [borcherdsLHSTerm, hK i hi]
  have h₁ (i : ℕ) :
      borcherdsLHSTerm A B v (m + 1) n r i = borcherdsLHSTerm A B v m n (r + 1) i := by
    simp only [borcherdsLHSTerm]
    rw [show m + 1 + r - (i : ℤ) = m + (r + 1) - i by omega]
  have h₂ (i : ℕ) :
      borcherdsLHSTerm A B v (m + 1) n r (i + 1) = borcherdsLHSTerm A B v m (n + 1) r i := by
    simp only [borcherdsLHSTerm, Nat.cast_add, Nat.cast_one]
    rw [show n + ((i : ℤ) + 1) = n + 1 + i by omega,
      show m + 1 + r - ((i : ℤ) + 1) = m + r - i by omega]
  have hsum := hu.finsum_ringChoose_add_one_smul m
  rw [finsum_congr fun i ↦ congrArg (Ring.choose m i • ·) (h₁ i),
    finsum_congr fun i ↦ congrArg (Ring.choose m i • ·) (h₂ i)] at hsum
  exact hsum

private theorem borcherdsRHS_add_one (A B : VertexOperator R V) (v : V) (m n r : ℤ) :
    borcherdsRHS A B v (m + 1) n r =
      borcherdsRHS A B v m n (r + 1) + borcherdsRHS A B v m (n + 1) r := by
  obtain ⟨K₁, hK₁⟩ := B.exists_forall_ncoeff_add_apply_eq_zero v r
  obtain ⟨K₂, hK₂⟩ := A.exists_forall_ncoeff_add_apply_eq_zero v m
  have hu₁ : Function.HasFiniteSupport (borcherdsRHSTerm₁ A B v (m + 1) n r) :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero K₁ fun i hi ↦ by
      simp [borcherdsRHSTerm₁, hK₁ i hi]
  have hu₂ : Function.HasFiniteSupport (borcherdsRHSTerm₂ A B v m n (r + 1)) :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero K₂ fun i hi ↦ by
      simp [borcherdsRHSTerm₂, hK₂ i hi]
  have h₁ := hu₁.finsum_neg_one_pow_mul_ringChoose_smul n
  have h₂ := hu₂.finsum_neg_one_pow_mul_ringChoose_smul n
  have h₁_shift (i : ℕ) :
      borcherdsRHSTerm₁ A B v (m + 1) n r (i + 1) = borcherdsRHSTerm₁ A B v m n (r + 1) i := by
    simp only [borcherdsRHSTerm₁, Nat.cast_add, Nat.cast_one]
    rw [show m + 1 + n - ((i : ℤ) + 1) = m + n - i by omega,
      show r + ((i : ℤ) + 1) = r + 1 + i by omega]
  have h₁_inc (i : ℕ) :
      borcherdsRHSTerm₁ A B v (m + 1) n r i = borcherdsRHSTerm₁ A B v m (n + 1) r i := by
    simp only [borcherdsRHSTerm₁]
    rw [show m + 1 + n - (i : ℤ) = m + (n + 1) - i by omega]
  have h₂_shift (i : ℕ) :
      borcherdsRHSTerm₂ A B v m n (r + 1) (i + 1) = borcherdsRHSTerm₂ A B v (m + 1) n r i := by
    simp only [borcherdsRHSTerm₂, Nat.cast_add, Nat.cast_one]
    rw [show n + (r + 1) - ((i : ℤ) + 1) = n + r - i by omega,
      show m + ((i : ℤ) + 1) = m + 1 + i by omega]
  have h₂_inc (i : ℕ) :
      ((-1 : ℤ) ^ i * Ring.choose (n + 1) i) • borcherdsRHSTerm₂ A B v m n (r + 1) i =
        -(((-1 : ℤ) ^ i * Ring.choose (n + 1) i) • borcherdsRHSTerm₂ A B v m (n + 1) r i) := by
    simp only [borcherdsRHSTerm₂]
    rw [show n + (r + 1) - (i : ℤ) = n + 1 + r - i by omega, negOnePow_smul_add_one, smul_neg]
  rw [finsum_congr fun i ↦ congrArg (((-1 : ℤ) ^ i * Ring.choose n i) • ·) (h₁_shift i),
    finsum_congr fun i ↦ congrArg (((-1 : ℤ) ^ i * Ring.choose (n + 1) i) • ·) (h₁_inc i)] at h₁
  rw [finsum_congr fun i ↦ congrArg (((-1 : ℤ) ^ i * Ring.choose n i) • ·) (h₂_shift i),
    finsum_congr h₂_inc, finsum_neg_distrib] at h₂
  rw [borcherdsRHS_eq_sub, borcherdsRHS_eq_sub, borcherdsRHS_eq_sub]
  simp only [borcherdsRHSWeighted₁, borcherdsRHSWeighted₂]
  rw [h₁, h₂]
  abel

/-- The right side of the Borcherds identity is a mode of the product of `zᵐ A(z)` with `B`. -/
private theorem borcherdsRHS_eq_ncoeff_nthProduct_single_smul (A B : VertexOperator R V) (v : V)
    (m n r : ℤ) :
    borcherdsRHS A B v m n r =
      ((nthProduct n ((HahnSeries.single m 1 : R⸨X⸩) • A) B)[[r]]) v := by
  rw [ncoeff_nthProduct_apply_eq_finsum, borcherdsRHS]
  refine finsum_congr fun i ↦ ?_
  simp only [borcherdsRHSTerm₁, borcherdsRHSTerm₂, ncoeff_single_smul, one_smul]
  rw [show n - (i : ℤ) + m = m + n - i by ring, show (i : ℤ) + m = m + i by ring]

/-- **Multiplying the left factor by `z`**: `(z A)₍ₙ₎ B = z (A₍ₙ₎ B) + A₍ₙ₊₁₎ B`, for any two
fields, local or not. -/
theorem nthProduct_single_one_smul_left (n : ℤ) (A B : VertexOperator R V) :
    nthProduct n ((HahnSeries.single 1 1 : R⸨X⸩) • A) B =
      (HahnSeries.single 1 1 : R⸨X⸩) • nthProduct n A B + nthProduct (n + 1) A B := by
  refine ext_ncoeff fun r ↦ LinearMap.ext fun v ↦ ?_
  have h := borcherdsRHS_add_one A B v 0 n r
  rw [zero_add, borcherdsRHS_eq_ncoeff_nthProduct_single_smul,
    borcherdsRHS_eq_ncoeff_nthProduct_single_smul, borcherdsRHS_eq_ncoeff_nthProduct_single_smul,
    HahnSeries.single_zero_one, one_smul] at h
  rw [h, map_add, Pi.add_apply, LinearMap.add_apply, ncoeff_single_smul, one_smul]

/-- **Multiplying the left factor by `zᵐ`**:
`(zᵐ A)₍ₙ₎ B = ∑_{i + j = m} (m choose i) zʲ (A₍ₙ₊ᵢ₎ B)`, the expansion of
`zᵐ = ((z - w) + w)ᵐ` in the residue defining the product. It holds for any two fields, local or
not; it is the Borcherds identity for `m : ℕ`, in which the right side is a mode of
`(zᵐ A)₍ₙ₎ B`. -/
theorem nthProduct_single_smul_left (m : ℕ) (n : ℤ) (A B : VertexOperator R V) :
    nthProduct n ((HahnSeries.single (m : ℤ) 1 : R⸨X⸩) • A) B =
      ∑ ij ∈ antidiagonal m, m.choose ij.1 •
        (HahnSeries.single (ij.2 : ℤ) 1 : R⸨X⸩) • nthProduct (n + ij.1) A B := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hz : (HahnSeries.single ((m + 1 : ℕ) : ℤ) 1 : R⸨X⸩) • A =
        (HahnSeries.single 1 1 : R⸨X⸩) • (HahnSeries.single (m : ℤ) 1 : R⸨X⸩) • A := by
      rw [smul_smul, HahnSeries.single_mul_single, one_mul, Nat.cast_succ, add_comm]
    rw [hz, nthProduct_single_one_smul_left, ih, ih, Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j ↦ (HahnSeries.single (j : ℤ) 1 : R⸨X⸩) • nthProduct (n + i) A B), smul_sum]
    congr 1
    · refine sum_congr rfl fun ij _ ↦ ?_
      rw [smul_comm, smul_smul, HahnSeries.single_mul_single, one_mul, Nat.cast_succ, add_comm]
    · refine sum_congr rfl fun ij hij ↦ ?_
      rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, Nat.cast_succ, add_assoc,
        add_comm 1]

private theorem borcherds_eq_of_zero {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) {v : V}
    (h0n : ∀ q s : ℤ, borcherdsLHS A B v 0 q s = borcherdsRHS A B v 0 q s)
    (hm0 : ∀ p s : ℤ, borcherdsLHS A B v p 0 s = borcherdsRHS A B v p 0 s)
    (m n r : ℤ) : borcherdsLHS A B v m n r = borcherdsRHS A B v m n r := by
  refine sub_eq_zero.mp <| TauCeti.eq_zero_of_pascal_recurrence
    (fun p q s ↦ borcherdsLHS A B v p q s - borcherdsRHS A B v p q s)
    (fun p q s ↦ ?_) (fun q s ↦ sub_eq_zero.mpr (h0n q s))
    (fun p s ↦ sub_eq_zero.mpr (hm0 p s)) m n r
  simp only [borcherdsLHS_add_one h, borcherdsRHS_add_one]
  abel

private theorem borcherds_eq {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (v : V) (m n r : ℤ) :
    borcherdsLHS A B v m n r = borcherdsRHS A B v m n r := by
  refine borcherds_eq_of_zero h (fun q s ↦ ?_) (fun p s ↦ ?_) m n r
  · rw [borcherdsLHS, finsum_eq_single _ 0 (fun i hi ↦ by
      simp [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)])]
    simpa [borcherdsRHS, borcherdsLHSTerm, borcherdsRHSTerm₁, borcherdsRHSTerm₂] using
      ncoeff_nthProduct_apply_eq_finsum A B q s v
  · rw [borcherdsRHS, finsum_eq_single _ 0 (fun i hi ↦ by
      simp [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)])]
    have hL : borcherdsLHS A B v p 0 s = (⁅A[[p]], B[[s]]⁆) v := by
      rw [h.lie_ncoeff_eq_sum_nthProduct p s, LinearMap.sum_apply,
        borcherdsLHS_eq_sum (M := N) fun i hi ↦ h.nthProduct_eq_zero (by omega)]
      exact sum_congr rfl fun i _ ↦ by
        simp only [zero_add, LinearMap.smul_apply, borcherdsLHSTerm]
    simpa [borcherdsRHSTerm₁, borcherdsRHSTerm₂, Ring.lie_def, mul_apply_eq_comp] using hL

/-- **Field-level Borcherds identity** in `finsum` form, over any commutative ring: for mutually
local fields `A, B` (local of order `N`), any `v : V`, and all integers `m, n, r : ℤ`,
`∑ᶠ i : ℕ, (m choose i) ((A_{(n+i)} B)_{(m+r-i)}) v =`
`∑ᶠ i : ℕ, (-1)ⁱ (n choose i) (A₍ₘ₊ₙ₋ᵢ₎ (B₍ᵣ₊ᵢ₎ v) - (-1)ⁿ B₍ₙ₊ᵣ₋ᵢ₎ (A₍ₘ₊ᵢ₎ v))`. -/
theorem IsLocalOfOrder.borcherds_finsum {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (v : V) (m n r : ℤ) :
    (∑ᶠ i : ℕ, Ring.choose m i • ((nthProduct (n + i) A B)[[m + r - i]]) v) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        ((A[[m + n - i]]) ((B[[r + i]]) v) -
          (n.negOnePow : ℤ) • (B[[n + r - i]]) ((A[[m + i]]) v)) := by
  simpa only [borcherdsLHS, borcherdsRHS, borcherdsLHSTerm, borcherdsRHSTerm₁,
    borcherdsRHSTerm₂] using borcherds_eq h v m n r

end BorcherdsField

/-! ### Commutators of product operators -/

section ProductOperators

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The binomial convolution of the commutators `⁅A₍ₘ₋ᵢ₎, B₍ₙ₋ⱼ₎⁆` over `i + j = s`, in terms of the
products `A₍ₗ₎ B`. -/
private theorem IsLocalOfOrder.sum_antidiagonal_choose_smul_lie_ncoeff_sub
    {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (m n : ℤ) (s : ℕ) :
    ∑ ij ∈ antidiagonal s, (Ring.choose m ij.1 * Ring.choose n ij.2) •
        ⁅A[[m - ij.1]], B[[n - ij.2]]⁆ =
      ∑ l ∈ range N, (Ring.choose m l * Ring.choose (m + n - l) s) •
        (nthProduct (l : ℤ) A B)[[m + n - l - s]] := by
  have hidx : ∀ ij ∈ antidiagonal s, ∀ l : ℕ,
      m - ij.1 + (n - ij.2) - l = m + n - l - s := fun ij hij l ↦ by
    rw [← mem_antidiagonal.1 hij]; push_cast; ring
  rw [sum_congr rfl fun ij hij ↦ by
    rw [h.lie_ncoeff_eq_sum_nthProduct, smul_sum, sum_congr rfl fun l _ ↦ by
      rw [hidx ij hij l, smul_smul] ], sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sum_smul, show m + n - (l : ℤ) = m - l + n by ring,
    Ring.add_choose_eq s (Commute.all (m - l) n), mul_sum]
  congr 1
  refine sum_congr rfl fun ij _ ↦ ?_
  -- `C(m, i) C(m - i, l) = C(m, l) C(m - l, i)`: both count disjoint pairs of subsets.
  have hc (i l : ℕ) : Ring.choose m i * Ring.choose (m - i) l =
      (i + l).choose i * Ring.choose m (i + l) := by
    simpa using (Ring.choose_smul_choose m (Nat.le_add_right i l)).symm
  rw [mul_right_comm, hc, ← mul_assoc, hc, add_comm l, Nat.choose_symm_add]

/-- The binomial convolution of the commutators `⁅A₍ᵢ₎, B₍ⱼ₎⁆` over `i + j = s`, in terms of the
products `A₍ₗ₎ B`. -/
private theorem IsLocalOfOrder.sum_antidiagonal_choose_smul_lie_ncoeff
    {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (m n : ℤ) (s : ℕ) :
    ∑ ij ∈ antidiagonal s, (Ring.choose m ij.1 * Ring.choose n ij.2) •
        ⁅A[[(ij.1 : ℤ)]], B[[(ij.2 : ℤ)]]⁆ =
      ∑ l ∈ range N, if l ≤ s then (Ring.choose m l * Ring.choose (m + n - l) (s - l)) •
        (nthProduct (l : ℤ) A B)[[(s : ℤ) - l]] else 0 := by
  have hidx : ∀ ij ∈ antidiagonal s, ∀ l : ℕ,
      (ij.1 : ℤ) + ij.2 - l = s - l := fun ij hij l ↦ by
    rw [← mem_antidiagonal.1 hij]; push_cast; ring
  rw [sum_congr rfl fun ij hij ↦ by
    rw [h.lie_ncoeff_eq_sum_nthProduct, smul_sum, sum_congr rfl fun l _ ↦ by
      rw [hidx ij hij l, smul_smul] ], sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sum_smul]
  split_ifs with hl
  · rw [TauCeti.Ring.sum_antidiagonal_choose_mul_choose_mul_choose m n s l hl]
  · rw [sum_eq_zero fun ij hij ↦ ?_, zero_smul]
    rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt
      (by have := mem_antidiagonal.1 hij; omega), Nat.cast_zero, mul_zero]

/-- The modes of `A₍ₘ₎ (B₍ₙ₎ C)` on a vector, as a double sum over any large enough square. -/
private theorem exists_ncoeff_nthProduct_nthProduct_apply_eq_sum (A B C : VertexOperator R V)
    (m n k : ℤ) (v : V) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → ((nthProduct m A (nthProduct n B C))[[k]]) v =
      ∑ i ∈ range K, ∑ j ∈ range K, ((-1 : ℤ) ^ (i + j) * (Ring.choose m i * Ring.choose n j)) •
        ((A[[m - i]]) ((B[[n - j]]) ((C[[k + i + j]]) v)) -
          (n.negOnePow : ℤ) • (A[[m - i]]) ((C[[n + k + i - j]]) ((B[[(j : ℤ)]]) v)) -
          (m.negOnePow : ℤ) • (B[[n - j]]) ((C[[m + k - i + j]]) ((A[[(i : ℤ)]]) v)) +
          ((m + n).negOnePow : ℤ) •
            (C[[m + n + k - i - j]]) ((B[[(j : ℤ)]]) ((A[[(i : ℤ)]]) v))) := by
  obtain ⟨K₁, h₁⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨K₂, h₂⟩ := (nthProduct n B C).exists_forall_ncoeff_add_apply_eq_zero v k
  obtain ⟨K₃, h₃⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨K₄, h₄⟩ := C.exists_forall_ncoeff_add_apply_eq_zero v k
  obtain ⟨K₅, h₅⟩ := B.exists_forall_ncoeff_apply_ncoeff_eq_zero A v
  obtain ⟨K₆, h₆⟩ := C.exists_forall_ncoeff_add_apply_ncoeff_eq_zero A v (m + k - ·)
  refine ⟨K₁ + K₂ + K₃ + K₄ + K₅ + K₆, fun K hK ↦ ?_⟩
  rw [ncoeff_nthProduct_apply_eq_sum m A _ k v (K := K) (fun i hi ↦ h₁ i (by omega))
    (fun i hi ↦ h₂ i (by omega))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [ncoeff_nthProduct_apply_eq_sum n B C (k + i) v (K := K) (fun j hj ↦ h₃ j (by omega))
      (fun j hj ↦ by
        rw [show k + (i : ℤ) + j = k + ((i + j : ℕ) : ℤ) by push_cast; ring]
        exact h₄ (i + j) (by omega)),
    ncoeff_nthProduct_apply_eq_sum n B C (m + k - i) ((A[[(i : ℤ)]]) v) (K := K)
      (fun j hj ↦ h₅ i j (by omega)) (fun j hj ↦ h₆ i j (by omega)),
    map_sum, smul_sum, ← sum_sub_distrib, smul_sum, smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show n + (k + i) - (j : ℤ) = n + k + i - j by ring,
    show n + (m + k - i) - (j : ℤ) = m + n + k - i - j by ring, Int.negOnePow_add, Units.val_mul]
  simp only [map_zsmul, map_sub, Units.smul_def]
  module

/-- The modes of `A₍ₘ₎ (B₍ₙ₎ C) - B₍ₙ₎ (A₍ₘ₎ C)` on a vector only involve commutators of modes of
`A` and `B`. -/
private theorem exists_nthProduct_nthProduct_sub_apply_eq_sum (A B C : VertexOperator R V)
    (m n k : ℤ) (v : V) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      ((nthProduct m A (nthProduct n B C) - nthProduct n B (nthProduct m A C))[[k]]) v =
      ∑ s ∈ range K, (-1 : ℤ) ^ s •
        ((∑ ij ∈ antidiagonal s, (Ring.choose m ij.1 * Ring.choose n ij.2) •
            ⁅A[[m - ij.1]], B[[n - ij.2]]⁆) ((C[[k + s]]) v) -
          ((m + n).negOnePow : ℤ) • (C[[m + n + k - s]])
            ((∑ ij ∈ antidiagonal s, (Ring.choose m ij.1 * Ring.choose n ij.2) •
              ⁅A[[(ij.1 : ℤ)]], B[[(ij.2 : ℤ)]]⁆) v)) := by
  obtain ⟨K₁, h₁⟩ := exists_ncoeff_nthProduct_nthProduct_apply_eq_sum A B C m n k v
  obtain ⟨K₂, h₂⟩ := exists_ncoeff_nthProduct_nthProduct_apply_eq_sum B A C n m k v
  obtain ⟨K₃, h₃⟩ := C.exists_forall_ncoeff_add_apply_eq_zero v k
  obtain ⟨K₄, h₄⟩ := A.exists_forall_ncoeff_apply_ncoeff_eq_zero B v
  obtain ⟨K₅, h₅⟩ := B.exists_forall_ncoeff_apply_ncoeff_eq_zero A v
  refine ⟨K₁ + K₂ + K₃ + K₄ + K₅, fun K hK ↦ ?_⟩
  -- In the difference the terms with `C` in the middle cancel.
  let f (i j : ℕ) : V := ((-1 : ℤ) ^ (i + j) * (Ring.choose m i * Ring.choose n j)) •
    (⁅A[[m - i]], B[[n - j]]⁆ ((C[[k + (i + j : ℕ)]]) v) -
      ((m + n).negOnePow : ℤ) • (C[[m + n + k - (i + j : ℕ)]])
        (⁅A[[(i : ℤ)]], B[[(j : ℤ)]]⁆ v))
  have hf (i j : ℕ) (hij : K ≤ i + j) : f i j = 0 := by
    simp only [f, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]
    rw [h₃ _ (by omega), h₄ j i (by omega), h₅ i j (by omega)]
    simp
  have h₂' := h₂ K (by omega)
  rw [sum_comm] at h₂'
  rw [map_sub, Pi.sub_apply, LinearMap.sub_apply, h₁ K (by omega), h₂', ← sum_sub_distrib]
  trans ∑ i ∈ range K, ∑ j ∈ range K, f i j
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [f, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
    push_cast
    rw [show k + (j : ℤ) + i = k + i + j by ring, show k + ((i : ℤ) + j) = k + i + j by ring,
      show m + k + (j : ℤ) - i = m + k - i + j by ring,
      show n + k - (j : ℤ) + i = n + k + i - j by ring,
      show n + m + k - (j : ℤ) - i = m + n + k - i - j by ring,
      show m + n + k - ((i : ℤ) + j) = m + n + k - i - j by ring, add_comm n m, add_comm j i]
    module
  · rw [← TauCeti.sum_range_triangle K f hf]
    simp only [← Nat.sum_antidiagonal_eq_sum_range_succ f]
    refine sum_congr rfl fun s _ ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, smul_sum]
    rw [← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun ij hij ↦ ?_
    simp only [f, mem_antidiagonal.1 hij]
    module

/-- The modes of `D₍ₚ₋ₗ₎ C` on a vector, with the second half of the sum shifted by `l`. -/
private theorem exists_nthProduct_apply_eq_sum (D C : VertexOperator R V) (p k : ℤ) (l : ℕ)
    (v : V) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → ((nthProduct (p - l) D C)[[k]]) v =
      ∑ s ∈ range K, (-1 : ℤ) ^ s •
        (Ring.choose (p - l) s • (D[[p - l - s]]) ((C[[k + s]]) v) -
          (p.negOnePow : ℤ) • (C[[p + k - s]])
            (if l ≤ s then Ring.choose (p - l) (s - l) • (D[[(s : ℤ) - l]]) v else 0)) := by
  obtain ⟨K₁, h₁⟩ := D.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨K₂, h₂⟩ := C.exists_forall_ncoeff_add_apply_eq_zero v k
  refine ⟨K₁ + K₂ + l, fun K hK ↦ ?_⟩
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ K by omega)
  rw [ncoeff_nthProduct_apply_eq_sum (p - l) D C k v (K := l + K) (fun i hi ↦ h₁ i (by omega))
    (fun i hi ↦ h₂ i (by omega))]
  simp only [smul_sub, sum_sub_distrib]
  congr 1
  -- The last `l` terms on the left vanish, and so do the first `l` terms on the right.
  rw [eventually_constant_sum (N := K) (fun s hs ↦ by
      rw [h₁ s (by omega), map_zero, smul_zero, smul_zero, smul_zero]) (Nat.le_add_left K l),
    sum_range_add, sum_eq_zero (s := range l) (fun s hs ↦ by
      rw [ite_eq_right (by have := mem_range.1 hs; omega), map_zero, smul_zero, smul_zero]),
    zero_add]
  refine sum_congr rfl fun s _ ↦ ?_
  have hsign : ((p - l).negOnePow : ℤ) = (-1) ^ l * (p.negOnePow : ℤ) := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.coe_negOnePow_natCast, mul_comm]
  rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, Units.smul_def, hsign, pow_add,
    show p + k - ((l + s : ℕ) : ℤ) = p - l + k - s by push_cast; ring,
    show ((l + s : ℕ) : ℤ) - l = s by push_cast; ring, map_zsmul]
  module

/-- **The commutator formula for product operators.** If `A` and `B` are local of order `N`, then
for every field `C` and all `m n : ℤ`,
`A₍ₘ₎ (B₍ₙ₎ C) - B₍ₙ₎ (A₍ₘ₎ C) = ∑ l < N, (m choose l) (A₍ₗ₎ B)₍ₘ₊ₙ₋ₗ₎ C`.
So the operators `C ↦ A₍ₘ₎ C` on all fields satisfy the commutator formula
`VertexOperator.IsLocalOfOrder.lie_ncoeff_eq_sum_nthProduct` of the modes `A₍ₘ₎`. No locality with
`C` is needed. -/
theorem IsLocalOfOrder.nthProduct_nthProduct_sub {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (C : VertexOperator R V) (m n : ℤ) :
    nthProduct m A (nthProduct n B C) - nthProduct n B (nthProduct m A C) =
      ∑ l ∈ range N, Ring.choose m l • nthProduct (m + n - l) (nthProduct (l : ℤ) A B) C := by
  refine ext_ncoeff fun k ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨K₁, h₁⟩ := exists_nthProduct_nthProduct_sub_apply_eq_sum A B C m n k v
  choose K₂ h₂ using fun l : ℕ ↦
    exists_nthProduct_apply_eq_sum (nthProduct (l : ℤ) A B) C (m + n) k l v
  have hK (l : ℕ) (hl : l ∈ range N) : K₂ l ≤ K₁ + (range N).sup K₂ :=
    (le_sup hl).trans (Nat.le_add_left _ _)
  simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply, map_zsmul, Pi.smul_apply,
    LinearMap.smul_apply]
  rw [h₁ _ (Nat.le_add_right _ ((range N).sup K₂)),
    sum_congr rfl fun l hl ↦ congrArg (Ring.choose m l • ·) (h₂ l _ (hK l hl)),
    sum_congr rfl fun l _ ↦ smul_sum, sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [h.sum_antidiagonal_choose_smul_lie_ncoeff_sub, h.sum_antidiagonal_choose_smul_lie_ncoeff]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, smul_sum]
  rw [← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  split_ifs
  · simp only [LinearMap.smul_apply, map_zsmul]
    module
  · simp only [LinearMap.zero_apply, map_zero]
    module

end ProductOperators

end VertexOperator
