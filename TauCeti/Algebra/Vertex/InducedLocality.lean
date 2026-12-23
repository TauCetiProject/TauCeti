/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.NthProduct

/-!
# Locality of the fields induced by residue products

A field `A` on `V` acts on all fields on `V` by the integer residue products `X ↦ A₍ₘ₎ X`. If `A`
and `B` are mutually local of order `N`, then so are the families of operators `A₍ₘ₎` and `B₍ₙ₎`:
`∑_{i + j = N} (-1)ʲ (N choose i) (A₍ₘ₊ᵢ₎ (B₍ₙ₊ⱼ₎ X) - B₍ₙ₊ⱼ₎ (A₍ₘ₊ᵢ₎ X)) = 0`
for every field `X`. Neither `A` nor `B` need be local with `X`, and the base ring is an arbitrary
commutative ring.

In terms of generating functions, `A₍ₘ₎ B₍ₙ₎ X - B₍ₙ₎ A₍ₘ₎ X` is the residue in `x` and `y` of
`(x - z)ᵐ (y - z)ⁿ` times expressions in which `A(x)` and `B(y)` occur only through their
commutator, and the assertion follows from `(x - z) - (y - z) = x - y`. In modes this becomes two
steps:

* each mode of `A₍ₘ₎ B₍ₙ₎ X - B₍ₙ₎ A₍ₘ₎ X` evaluated on a fixed vector admits a finite double sum
  of commutators of modes of `A` and `B` (with cutoff depending on the mode index and vector),
  because the terms in which `X` stands between `A` and `B` cancel;
* the products satisfy `(z A)₍ₘ₎ X = A₍ₘ₊₁₎ X + z (A₍ₘ₎ X)`
  (`VertexOperator.nthProduct_zpowMul_add_one_left`), which exchanges differences in the indices
  `m`, `n` for differences in powers of the coordinate multiplying `A` and `B`
  (`TauCeti.FormalDistribution.mulSub_pow_apply_comm`).

## Main results

* `VertexOperator.IsLocalOfOrder.sum_nthProduct_nthProduct_sub_eq_zero`: mutually local fields
  induce mutually local families of residue product operators.

## References

* H. Li, *Local systems of vertex operators, vertex superalgebras and modules*, J. Pure Appl.
  Algebra 109 (1996), 143–195, §3.2.
* The proof of `VertexOperator.IsLocalOfOrder.sum_nthProduct_nthProduct_sub_eq_zero` is adapted
  from Kim Morrison's Lean project `fusion-implies-pivotal`, with a shorter treatment of the
  finite sums.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset Filter TauCeti

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-! ### Commutators of residue product operators -/

/-- Each mode of `A₍ₘ₎ (B₍ₙ₎ X)` evaluated on a fixed vector `v` admits a finite double sum, with
one cutoff (depending on the mode index `r` and vector `v`) for both sums. -/
private theorem eventually_ncoeff_nthProduct_nthProduct (A B X : VertexOperator R V) (m n r : ℤ)
    (v : V) : ∀ᶠ K : ℕ in atTop, ((nthProduct m A (nthProduct n B X))[[r]]) v =
      ∑ i ∈ range K, ∑ j ∈ range K,
        ((-1 : ℤ) ^ i * Ring.choose m i * ((-1) ^ j * Ring.choose n j)) •
          ((A[[m - i]]) ((B[[n - j]]) ((X[[r + i + j]]) v)) -
            (n.negOnePow : ℤ) • (A[[m - i]]) ((X[[n + r + i - j]]) ((B[[(j : ℤ)]]) v)) -
            (m.negOnePow : ℤ) • (B[[n - j]]) ((X[[m + r - i + j]]) ((A[[(i : ℤ)]]) v)) +
            ((m.negOnePow : ℤ) * n.negOnePow) •
              (X[[m + n + r - i - j]]) ((B[[(j : ℤ)]]) ((A[[(i : ℤ)]]) v))) := by
  obtain ⟨P, hP⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q, hQ⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨T, hT⟩ := X.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨U, hU⟩ := (nthProduct n B X).exists_forall_ncoeff_apply_eq_zero v
  -- The inner product is also evaluated on the finitely many nonzero vectors `A₍ᵢ₎ v`.
  have hin : ∀ᶠ K : ℕ in atTop, ∀ i ∈ range P, ∀ j : ℕ, K ≤ j →
      (B[[(j : ℤ)]]) ((A[[(i : ℤ)]]) v) = 0 ∧
        (X[[m + r - i + j]]) ((A[[(i : ℤ)]]) v) = 0 := by
    refine (eventually_all_finset _).2 fun i _ ↦ ?_
    obtain ⟨Q', hQ'⟩ := B.exists_forall_ncoeff_add_apply_eq_zero ((A[[(i : ℤ)]]) v) 0
    obtain ⟨T', hT'⟩ := X.exists_forall_ncoeff_add_apply_eq_zero ((A[[(i : ℤ)]]) v) (m + r - i)
    filter_upwards [eventually_ge_atTop (max Q' T')] with K hK j hj
    exact ⟨by simpa using hQ' j (by omega), hT' j (by omega)⟩
  filter_upwards [hin, eventually_ge_atTop (P + Q + T + U + r.natAbs)] with K hin hK
  have hin' (i j : ℕ) (hj : K ≤ j) : (B[[(j : ℤ)]]) ((A[[(i : ℤ)]]) v) = 0 ∧
      (X[[m + r - i + j]]) ((A[[(i : ℤ)]]) v) = 0 := by
    by_cases hi : i < P
    · exact hin i (mem_range.2 hi) j hj
    · simp [hP i (by omega)]
  rw [ncoeff_nthProduct_apply_eq_sum m A _ r v (K := K) (fun i hi ↦ hP _ (by omega))
    (fun i hi ↦ hU _ (by omega))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [ncoeff_nthProduct_apply_eq_sum n B X (r + i) v (K := K) (fun j hj ↦ hQ _ (by omega))
      (fun j hj ↦ hT _ (by omega)),
    ncoeff_nthProduct_apply_eq_sum n B X (m + r - i) _ (K := K) (fun j hj ↦ (hin' i j hj).1)
      (fun j hj ↦ (hin' i j hj).2),
    map_sum, smul_sum, ← sum_sub_distrib, smul_sum, smul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [Units.smul_def, map_zsmul, map_sub, ← add_assoc,
    show n + (m + r - i) - (j : ℤ) = m + n + r - i - j by ring]
  module

/-- In the commutator of the operators `A₍ₘ₎` and `B₍ₙ₎` on fields, each mode evaluated on a fixed
vector admits a finite double sum (with cutoff depending on the mode index and vector) in which
`A` and `B` occur only through commutators of their modes. -/
private theorem eventually_ncoeff_nthProduct_nthProduct_sub (A B X : VertexOperator R V)
    (m n r : ℤ) (v : V) : ∀ᶠ K : ℕ in atTop,
      ((nthProduct m A (nthProduct n B X) - nthProduct n B (nthProduct m A X))[[r]]) v =
      ∑ i ∈ range K, ∑ j ∈ range K,
        ((-1 : ℤ) ^ i * Ring.choose m i * ((-1) ^ j * Ring.choose n j)) •
          ((A[[m - i]] * B[[n - j]] - B[[n - j]] * A[[m - i]]) ((X[[r + i + j]]) v) -
            ((m.negOnePow : ℤ) * n.negOnePow) • (X[[m + n + r - i - j]])
              ((A[[(i : ℤ)]] * B[[(j : ℤ)]] - B[[(j : ℤ)]] * A[[(i : ℤ)]]) v)) := by
  filter_upwards [eventually_ncoeff_nthProduct_nthProduct A B X m n r v,
    eventually_ncoeff_nthProduct_nthProduct B A X n m r v] with K hAB hBA
  rw [map_sub, Pi.sub_apply, LinearMap.sub_apply, hAB, hBA, sum_comm (s := range K) (t := range K)
    (f := fun j i ↦ ((-1 : ℤ) ^ j * Ring.choose n j * ((-1) ^ i * Ring.choose m i)) • _),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
    show r + (j : ℤ) + i = r + i + j by ring, show m + r + (j : ℤ) - i = m + r - i + j by ring,
    show n + r - (j : ℤ) + i = n + r + i - j by ring,
    show n + m + r - (j : ℤ) - i = m + n + r - i - j by ring]
  module

/-- Locality of `A` and `B` in the powers of the coordinate, at fixed product indices. -/
private theorem IsLocalOfOrder.sum_nthProduct_zpowMul_sub_eq_zero {A B : VertexOperator R V}
    {N : ℕ} (h : A.IsLocalOfOrder B N) (m n : ℤ) (X : VertexOperator R V) :
    ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
      (nthProduct m (zpowMul ij.1 A) (nthProduct n (zpowMul ij.2 B) X) -
        nthProduct n (zpowMul ij.2 B) (nthProduct m (zpowMul ij.1 A) X)) = 0 := by
  refine ext_ncoeff fun r ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨K, hK⟩ := ((eventually_all_finset (antidiagonal N)).2 fun ij _ ↦
    eventually_ncoeff_nthProduct_nthProduct_sub (zpowMul ij.1 A) (zpowMul ij.2 B) X m n r v).exists
  simp only [map_sum, map_nsmul, map_zsmul, Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  rw [sum_congr rfl fun ij hij ↦ by rw [hK ij hij] ]
  simp only [smul_sum]
  rw [sum_comm, map_zero]
  refine sum_eq_zero fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_eq_zero fun j _ ↦ ?_
  have h₁ := LinearMap.congr_fun (isLocalOfOrder_iff.1 h (m - i) (n - j)) ((X[[r + i + j]]) v)
  have h₂ := congrArg (X[[m + n + r - i - j]]) (LinearMap.congr_fun (isLocalOfOrder_iff.1 h i j) v)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, map_sum, map_nsmul,
    map_zsmul, map_zero] at h₁ h₂
  have h₃ := congrArg₂ (fun x y ↦ ((-1 : ℤ) ^ i * Ring.choose m i * ((-1) ^ j * Ring.choose n j)) •
    (x - ((m.negOnePow : ℤ) * n.negOnePow) • y)) h₁ h₂
  simp only [smul_zero, sub_zero, smul_sum, ← sum_sub_distrib] at h₃
  refine Eq.trans (sum_congr rfl fun ij _ ↦ ?_) h₃
  simp only [ncoeff_zpowMul]
  module

/-! ### Locality -/

/-- **Locality of induced fields.** If `A` and `B` are mutually local of order `N`, then so are the
families of operators `X ↦ A₍ₘ₎ X` and `X ↦ B₍ₙ₎ X` on the space of all fields. -/
theorem IsLocalOfOrder.sum_nthProduct_nthProduct_sub_eq_zero {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (m n : ℤ) (X : VertexOperator R V) :
    ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
      (nthProduct (m + ij.1) A (nthProduct (n + ij.2) B X) -
        nthProduct (n + ij.2) B (nthProduct (m + ij.1) A X)) = 0 := by
  let c : ℤ → ℤ → FormalDistribution (VertexOperator R V) := fun a b m n ↦
    nthProduct m (zpowMul a A) (nthProduct n (zpowMul b B) X) -
      nthProduct n (zpowMul b B) (nthProduct m (zpowMul a A) X)
  have hc := FormalDistribution.mulSub_pow_apply_comm c (fun a b m n ↦ by
    simp only [c, nthProduct_zpowMul_add_one_left, map_add, nthProduct_zpowMul_right]
    abel) N 0 0 m n
  rw [FormalDistribution.mulSub_pow_apply, FormalDistribution.mulSub_pow_apply] at hc
  simp only [c, zpowMul_zero, zero_add] at hc
  rw [hc, h.sum_nthProduct_zpowMul_sub_eq_zero m n X]

end VertexOperator
