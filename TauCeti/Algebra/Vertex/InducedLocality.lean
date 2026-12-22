/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.NthProduct
import TauCeti.RingTheory.Binomial.PascalSum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Module

/-!
# Locality of the fields induced by residue products

A field `A` on `V` acts on all fields on `V` by the integer residue products `X ↦ A₍ₘ₎ X`. If `A`
and `B` are mutually local of order `N`, then so are the families of operators `A₍ₘ₎` and `B₍ₙ₎`:
`∑_{i + j = N} (-1)ʲ (N choose i) (A₍ₘ₊ᵢ₎ (B₍ₙ₊ⱼ₎ X) - B₍ₙ₊ⱼ₎ (A₍ₘ₊ᵢ₎ X)) = 0`
for every field `X`. Neither `A` nor `B` need be local with `X`, and the base ring is arbitrary.

In terms of generating functions, `A₍ₘ₎ B₍ₙ₎ X - B₍ₙ₎ A₍ₘ₎ X` is the residue in `x` and `y` of
`(x - z)ᵐ (y - z)ⁿ` times expressions in which `A(x)` and `B(y)` occur only through their
commutator, and the assertion follows from `(x - z) - (y - z) = x - y`. In modes this becomes two
steps:

* `A₍ₘ₎ B₍ₙ₎ X - B₍ₙ₎ A₍ₘ₎ X` is a finite double sum of commutators of modes of `A` and `B`,
  because the terms in which `X` stands between `A` and `B` cancel;
* the products satisfy `(z A)₍ₘ₎ X = A₍ₘ₊₁₎ X + z (A₍ₘ₎ X)`, which exchanges differences in the
  indices `m`, `n` for differences in powers of the coordinate multiplying `A` and `B`.

## Main definitions

* `VertexOperator.zpowMul`: multiplication of a field by a power of the coordinate.

## Main results

* `VertexOperator.nthProduct_zpowMul_right`, `VertexOperator.nthProduct_zpowMul_add_one_left`:
  residue products of fields multiplied by powers of the coordinate.
* `VertexOperator.IsLocalOfOrder.sum_nthProduct_nthProduct_sub_eq_zero`: mutually local fields
  induce mutually local families of residue product operators.

## References

* H. Li, *Local systems of vertex operators, vertex superalgebras and modules*, J. Pure Appl.
  Algebra 109 (1996), 143–195, §3.2.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset Filter TauCeti

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-! ### Multiplication by powers of the coordinate -/

/-- The field `zᵃ A(z)`, for `a : ℤ`. -/
def zpowMul (a : ℤ) (A : VertexOperator R V) : VertexOperator R V :=
  of_coeff (fun n ↦ A[[-n - 1 + a]]) fun v ↦ by
    obtain ⟨K, hK⟩ := A.exists_forall_ncoeff_apply_eq_zero v
    exact Function.bddBelow_support_of_eventually_mode_eq_zero _ (N := K - a) fun n hn ↦
      hK _ (by omega)

/-- The modes of `zᵃ A(z)` are `A₍ₙ₊ₐ₎`. -/
@[simp]
theorem ncoeff_zpowMul (a n : ℤ) (A : VertexOperator R V) : (zpowMul a A)[[n]] = A[[n + a]] := by
  rw [zpowMul, ncoeff_of_coeff]
  simp

/-- Multiplication by `z⁰` is the identity. -/
@[simp]
theorem zpowMul_zero (A : VertexOperator R V) : zpowMul 0 A = A :=
  ext_ncoeff fun n ↦ by simp

/-- Multiplication by `zᵃ` and then by `zᵇ` is multiplication by `zᵃ⁺ᵇ`. -/
theorem zpowMul_zpowMul (a b : ℤ) (A : VertexOperator R V) :
    zpowMul b (zpowMul a A) = zpowMul (a + b) A :=
  ext_ncoeff fun n ↦ by simp [add_right_comm, add_assoc]

/-- Powers of the coordinate pass through the second factor: `A₍ₘ₎ (zᵃ X) = zᵃ (A₍ₘ₎ X)`. -/
theorem nthProduct_zpowMul_right (a m : ℤ) (A X : VertexOperator R V) :
    nthProduct m A (zpowMul a X) = zpowMul a (nthProduct m A X) := by
  refine ext_ncoeff fun r ↦ LinearMap.ext fun v ↦ ?_
  rw [ncoeff_zpowMul, ncoeff_nthProduct_apply_eq_finsum, ncoeff_nthProduct_apply_eq_finsum]
  refine finsum_congr fun i ↦ ?_
  rw [ncoeff_zpowMul, ncoeff_zpowMul, add_right_comm r,
    show m + r - i + a = m + (r + a) - i by ring]

private theorem nthProduct_zpowMul_one_left (m : ℤ) (A X : VertexOperator R V) :
    nthProduct m (zpowMul 1 A) X = nthProduct (m + 1) A X + zpowMul 1 (nthProduct m A X) := by
  refine ext_ncoeff fun r ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨P, hP⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q, hQ⟩ := X.exists_forall_ncoeff_apply_eq_zero v
  let K := P + Q + r.natAbs
  let u : ℕ → V := fun i ↦ (A[[m + 1 - i]]) ((X[[r + i]]) v) -
    (m + 1).negOnePow • (X[[m + 1 + r - i]]) ((A[[(i : ℤ)]]) v)
  have hu : u K = 0 := by simp [u, hP K (by omega), hQ (r + K) (by omega)]
  have hpascal := Nat.sum_range_neg_one_pow_mul_ringChoose_smul K m u
  rw [sum_range_succ, hu, smul_zero, add_zero] at hpascal
  rw [map_add, Pi.add_apply, LinearMap.add_apply, ncoeff_zpowMul,
    ncoeff_nthProduct_apply_eq_sum m _ X r v (K := K)
      (fun i hi ↦ by rw [ncoeff_zpowMul]; exact hP _ (by omega)) (fun i hi ↦ hQ _ (by omega)),
    ncoeff_nthProduct_apply_eq_sum (m + 1) A X r v (K := K + 1)
      (fun i hi ↦ hP _ (by omega)) (fun i hi ↦ hQ _ (by omega)),
    ncoeff_nthProduct_apply_eq_sum m A X (r + 1) v (K := K)
      (fun i hi ↦ hP _ (by omega)) (fun i hi ↦ hQ _ (by omega))]
  simp only [smul_smul]
  change _ = ∑ i ∈ range (K + 1), ((-1 : ℤ) ^ i * Ring.choose (m + 1) i) • u i + _
  rw [eq_sub_of_add_eq' hpascal.symm, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [u, ncoeff_zpowMul, Int.negOnePow_succ, Nat.cast_succ,
    show m - (i : ℤ) + 1 = m + 1 - i by ring, show m + 1 - ((i : ℤ) + 1) = m - i by ring,
    show r + ((i : ℤ) + 1) = r + 1 + i by ring, show m + 1 + r - ((i : ℤ) + 1) = m + r - i by ring,
    show m + 1 + r - (i : ℤ) = m + (r + 1) - i by ring, Units.smul_def]
  module

/-- A further factor `z` on the first field raises the index of the product or multiplies it:
`(zᵃ⁺¹ A)₍ₘ₎ X = (zᵃ A)₍ₘ₊₁₎ X + z ((zᵃ A)₍ₘ₎ X)`. -/
theorem nthProduct_zpowMul_add_one_left (a m : ℤ) (A X : VertexOperator R V) :
    nthProduct m (zpowMul (a + 1) A) X =
      nthProduct (m + 1) (zpowMul a A) X + zpowMul 1 (nthProduct m (zpowMul a A) X) := by
  rw [← zpowMul_zpowMul, nthProduct_zpowMul_one_left]

/-! ### Commutators of residue product operators -/

/-- The modes of `A₍ₘ₎ (B₍ₙ₎ X)` as finite double sums, with one cutoff for both sums. -/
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

/-- In the commutator of the operators `A₍ₘ₎` and `B₍ₙ₎` on fields, the fields `A` and `B` occur
only through commutators of their modes. -/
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

/-- If differences in `(a, b)` agree with differences in `(m, n)`, then so do their powers. -/
private theorem mulSub_pow_apply_comm {D : Type*} [AddCommGroup D]
    (c : ℤ → ℤ → FormalDistribution D)
    (h : ∀ a b m n, c (a + 1) b m n - c a (b + 1) m n = c a b (m + 1) n - c a b m (n + 1))
    (N : ℕ) (a b m n : ℤ) :
    (FormalDistribution.mulSub ^ N) (c a b) m n =
      (FormalDistribution.mulSub ^ N) (fun a b ↦ c a b m n) a b := by
  induction N generalizing m n with
  | zero => rfl
  | succ N ih =>
    have hc : FormalDistribution.mulSub (fun a b ↦ c a b m n) =
        (fun a b ↦ c a b (m + 1) n) - fun a b ↦ c a b m (n + 1) := by
      ext a b
      simpa using h a b m n
    calc
      _ = (FormalDistribution.mulSub ^ N) (c a b) (m + 1) n -
          (FormalDistribution.mulSub ^ N) (c a b) m (n + 1) := by
        rw [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, FormalDistribution.mulSub_apply]
      _ = (FormalDistribution.mulSub ^ N) (FormalDistribution.mulSub fun a b ↦ c a b m n) a b := by
        rw [ih, ih, hc, map_sub, Pi.sub_apply, Pi.sub_apply]
      _ = _ := by rw [pow_succ, AddMonoid.End.coe_mul, Function.comp_apply]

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
  have hc := mulSub_pow_apply_comm c (fun a b m n ↦ by
    simp only [c, nthProduct_zpowMul_add_one_left, map_add, nthProduct_zpowMul_right]
    abel) N 0 0 m n
  rw [FormalDistribution.mulSub_pow_apply, FormalDistribution.mulSub_pow_apply] at hc
  simp only [c, zpowMul_zero, zero_add] at hc
  rw [hc, h.sum_nthProduct_zpowMul_sub_eq_zero m n X]

end VertexOperator
