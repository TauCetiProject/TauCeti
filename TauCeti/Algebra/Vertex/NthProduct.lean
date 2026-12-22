/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.HasseDeriv
public import TauCeti.Algebra.Vertex.ResidueProduct
public import TauCeti.Algebra.Vertex.NormalOrder
public import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Nat.Choose.Sum
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.Binomial.Convolution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Integer residue products of vertex operators

For any integer `n : ℤ`, the `n`-th product `A₍ₙ₎ B` (`VertexOperator.nthProduct n A B`) of two
fields `A, B : VertexOperator R V` over a commutative ring `R` combines:

* for `0 ≤ n`, the singular residue product `nonnegResidueProduct n.toNat A B`;
* for `n < 0`, say `n = -k - 1`, the normal-ordered Hasse-derivative product
  `normalOrder (hasseDeriv k A) B`.

Using Hasse derivatives avoids dividing by `k!`, so `nthProduct` is `R`-bilinear over every
commutative ring and needs no mutual-locality hypothesis.

On any vector `v`, both branches satisfy the single finite-sum mode formula
`((nthProduct n A B)[[m]]) v =`
`∑ i < K, (-1)^i (n choose i) (A₍ₙ₋ᵢ₎ B₍ₘ₊ᵢ₎ v - (-1)ⁿ B₍ₙ₊ₘ₋ᵢ₎ A₍ᵢ₎ v)`
once `K` exceeds the truncation cutoffs of `A` and `B` on `v` (`ncoeff_nthProduct_apply_eq_sum`);
specializing this expansion evaluates `nthProduct n A B` on a vacuum vector
(`ncoeff_nthProduct_apply_of_nonneg` and `ncoeff_neg_one_nthProduct_apply`).
Formal differentiation acts as a derivation (`derivative_nthProduct`) and satisfies
`(∂A)₍ₙ₎ B = -n A₍ₙ₋₁₎ B` (`nthProduct_derivative_left`); together with the general endomorphism
derivation rule `lie_ncoeff_nthProduct_eq_add`, this implies translation covariance of all `n`-th
products (`lie_ncoeff_nthProduct`).

## Main definitions

* `VertexOperator.nthProduct`: the `R`-bilinear `n`-th product on `VertexOperator R V` for `n : ℤ`.

## Main results

* `VertexOperator.ncoeff_nthProduct_apply_eq_sum` and
  `VertexOperator.ncoeff_nthProduct_apply_eq_finsum`: unified mode formula for all `n, m : ℤ` in
  finite-sum and `finsum` forms.
* `VertexOperator.comp_ncoeff_nthProduct`: `n`-th products are natural for linear maps
  intertwining the modes of their factors.
* `VertexOperator.nthProduct_derivative_left`: `(∂A)₍ₙ₎ B = -n • A₍ₙ₋₁₎ B`.
* `VertexOperator.derivative_nthProduct`: `∂(A₍ₙ₎ B) = (∂A)₍ₙ₎ B + A₍ₙ₎ (∂B)`.
* `VertexOperator.hasseDeriv_nthProduct`: the Leibniz rule for the Hasse derivatives of `A₍ₙ₎ B`.
* `VertexOperator.nthProduct_idField_left`: `id₍ₙ₎ B` is `B` for `n = -1` and zero otherwise.
* `VertexOperator.lie_ncoeff_nthProduct_eq_add`, `VertexOperator.lie_ncoeff_nthProduct`:
  endomorphism derivations and translation covariance of `nthProduct n A B`.
* `VertexOperator.ncoeff_nthProduct_apply_of_nonneg`,
  `VertexOperator.ncoeff_neg_one_nthProduct_apply`: evaluation of `nthProduct n A B` on a vacuum
  vector.
* `VertexOperator.IsLocalOfOrder.lie_ncoeff_eq_sum_nthProduct`: the commutator formula for local
  fields in terms of `nthProduct`.

## References

* V. Kac, *Vertex Algebras for Beginners*, 2nd ed., §3.1 and §4.4.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.3–§2.4 and §3.1.
* H. Li, *Local systems of vertex operators, vertex superalgebras and modules*, J. Pure Appl.
  Algebra 109 (1996), §2.
* Identity-field products use the vacuum-collapse law adapted from Popov and Rastelli's
  Lean_VOA `VOA/Modules/Translation.lean`, revision
  faedf8eb9e3fe275d3ac09e645aac694e496e965.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset TauCeti

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The `R`-bilinear `n`-th product `A₍ₙ₎ B` of two fields for any `n : ℤ`: the nonnegative residue
product for `0 ≤ n`, and `normalOrder (hasseDeriv (-n - 1).toNat A) B` for `n < 0`. -/
def nthProduct (n : ℤ) :
    VertexOperator R V →ₗ[R] VertexOperator R V →ₗ[R] VertexOperator R V :=
  if 0 ≤ n then
    nonnegResidueProduct n.toNat
  else
    normalOrderₗ.comp (hasseDeriv (-n - 1).toNat)

/-- For `0 ≤ n`, `nthProduct n` is `nonnegResidueProduct n.toNat`. -/
theorem nthProduct_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    nthProduct (R := R) (V := V) n = nonnegResidueProduct n.toNat := by
  simp [nthProduct, hn]

/-- On natural numbers, `nthProduct ↑n` is `nonnegResidueProduct n`. -/
@[simp]
theorem nthProduct_natCast (n : ℕ) :
    nthProduct (R := R) (V := V) (n : ℤ) = nonnegResidueProduct n := by
  rw [nthProduct_of_nonneg (Nat.cast_nonneg n), Int.toNat_natCast]

/-- On nonnegative integer numerals, `nthProduct ofNat(n)` is `nonnegResidueProduct n`. -/
@[simp]
theorem nthProduct_ofNat (n : ℕ) :
    nthProduct (R := R) (V := V) ofNat(n) = nonnegResidueProduct (OfNat.ofNat n) :=
  nthProduct_natCast n

/-- At `0`, `nthProduct 0` is `nonnegResidueProduct 0`. -/
theorem nthProduct_zero :
    nthProduct (R := R) (V := V) 0 = nonnegResidueProduct 0 :=
  nthProduct_natCast 0

/-- The zero product's normalized coefficients are the zero-mode commutators. -/
theorem ncoeff_nthProduct_zero (A B : VertexOperator R V) (n : ℤ) :
    (nthProduct 0 A B)[[n]] = ⁅A[[0]], B[[n]]⁆ := by
  simp [ncoeff_nonnegResidueProduct, Ring.lie_def]

/-- At `1`, `nthProduct 1` is `nonnegResidueProduct 1`. -/
theorem nthProduct_one :
    nthProduct (R := R) (V := V) 1 = nonnegResidueProduct 1 :=
  nthProduct_natCast 1

/-- For `n < 0`, `nthProduct n A B` is `normalOrder (hasseDeriv (-n - 1).toNat A) B`. -/
theorem nthProduct_of_neg {n : ℤ} (hn : n < 0) (A B : VertexOperator R V) :
    nthProduct n A B = normalOrder (hasseDeriv (-n - 1).toNat A) B := by
  simp [nthProduct, hn.not_ge]

/-- At `-1`, `nthProduct (-1)` is `normalOrderₗ`. -/
@[simp]
theorem nthProduct_neg_one :
    nthProduct (R := R) (V := V) (-1) = normalOrderₗ := by
  simp [nthProduct]

/-- At `-k - 1` for `k : ℕ`, `nthProduct (-k - 1) A B = normalOrder (hasseDeriv k A) B`. -/
theorem nthProduct_neg_natCast_sub_one (k : ℕ) (A B : VertexOperator R V) :
    nthProduct (-(k : ℤ) - 1) A B = normalOrder (hasseDeriv k A) B := by
  rw [nthProduct_of_neg (by omega)]
  have hk : (-(-(k : ℤ) - 1) - 1).toNat = k := by omega
  rw [hk]

/-- Products of negative index with the identity field are Hasse derivatives. -/
@[simp]
theorem nthProduct_neg_natCast_sub_one_idField (F : VertexOperator R V) (k : ℕ) :
    nthProduct (-(k : ℤ) - 1) F idField = hasseDeriv k F := by
  rw [nthProduct_neg_natCast_sub_one, normalOrder_idField]

/-- The product of index `-2` with the identity field is the formal derivative. -/
@[simp]
theorem nthProduct_neg_two_idField (F : VertexOperator R V) :
    nthProduct (-2) F idField = derivative F := by
  have hidx : -((1 : ℕ) : ℤ) - 1 = -2 := by norm_num
  simpa only [hidx, hasseDeriv_one] using nthProduct_neg_natCast_sub_one_idField F 1

namespace IsLocalOfOrder

/-- Mutual locality of order `N` kills every `n`-th product with `N ≤ n`. -/
theorem nthProduct_eq_zero {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) {n : ℤ} (hn : (N : ℤ) ≤ n) :
    nthProduct n A B = 0 := by
  rw [nthProduct_of_nonneg (by omega)]
  exact h.nonnegResidueProduct_eq_zero (by omega)

/-- **Operator product commutator formula.** If `A` and `B` are local of order `N`, the commutator
of their modes is `⁅A₍ₘ₎, B₍ₙ₎⁆ = ∑ j < N, (m choose j) (A₍ⱼ₎ B)₍ₘ₊ₙ₋ⱼ₎`. -/
theorem lie_ncoeff_eq_sum_nthProduct {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (m n : ℤ) :
    ⁅A[[m]], B[[n]]⁆ =
      ∑ j ∈ range N, Ring.choose m j • (nthProduct (j : ℤ) A B)[[m + n - j]] := by
  have hc := congrFun (congrFun h.commutatorDistribution_eq_sum_deltaTerm m) n
  rw [Finset.sum_apply, Finset.sum_apply, commutatorDistribution_apply] at hc
  rw [Ring.lie_def, hc]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [nthProduct_natCast, FormalDistribution.deltaTerm_apply,
    ncoeff_nonnegResidueProduct_eq_residue]

end IsLocalOfOrder

/-! ### Unified mode expansion -/

private theorem ncoeff_nonnegResidueProduct_apply_eq_sum (p : ℕ) (A B : VertexOperator R V)
    (m : ℤ) (v : V) {K : ℕ} (hA : ∀ i : ℕ, K ≤ i → (A[[(i : ℤ)]]) v = 0)
    (hB : ∀ i : ℕ, K ≤ i → (B[[m + i]]) v = 0) :
    ((nonnegResidueProduct p A B)[[m]]) v =
      ∑ i ∈ range K, (-1 : ℤ) ^ i • Ring.choose (p : ℤ) i •
        ((A[[(p : ℤ) - i]]) ((B[[m + i]]) v) -
          Int.negOnePow (p : ℤ) • (B[[(p : ℤ) + m - i]]) ((A[[(i : ℤ)]]) v)) := by
  have hL := FormalDistribution.sum_antidiagonal_choose_eq_sum_range_left p
    (fun x y ↦ (A[[x]]) ((B[[y]]) v)) 0 m (K := K) fun i hi ↦ by simp [hB i hi]
  have hR := FormalDistribution.sum_antidiagonal_choose_eq_sum_range_right p
    (fun x y ↦ (B[[y]]) ((A[[x]]) v)) 0 m (K := K) fun i hi ↦ by simp [hA i hi]
  simp only [zero_add] at hL hR
  rw [ncoeff_nonnegResidueProduct, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp, smul_sub,
    sum_sub_distrib]
  rw [hL, hR, ← sum_sub_distrib]

/-- **Unified mode expansion of `nthProduct`.** For any `n, m : ℤ` and any cutoff `K` beyond which
`A[[i]] v = 0` and `B[[m + i]] v = 0`, the mode `(nthProduct n A B)[[m]] v` is given by the single
finite binomial sum over `range K`. -/
theorem ncoeff_nthProduct_apply_eq_sum (n : ℤ) (A B : VertexOperator R V) (m : ℤ) (v : V)
    {K : ℕ} (hA : ∀ i : ℕ, K ≤ i → (A[[(i : ℤ)]]) v = 0)
    (hB : ∀ i : ℕ, K ≤ i → (B[[m + i]]) v = 0) :
    ((nthProduct n A B)[[m]]) v =
      ∑ i ∈ range K, (-1 : ℤ) ^ i • Ring.choose n i •
        ((A[[n - i]]) ((B[[m + i]]) v) -
          Int.negOnePow n • (B[[n + m - i]]) ((A[[(i : ℤ)]]) v)) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simpa only [nthProduct_natCast] using ncoeff_nonnegResidueProduct_apply_eq_sum p A B m v hA hB
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [nthProduct_neg_natCast_sub_one, ncoeff_normalOrder,
      normalOrderCoeff_eq_sum (hasseDeriv k A) B m v hB (Q := k + K) (fun j hj ↦ by
        rw [ncoeff_hasseDeriv, LinearMap.smul_apply, LinearMap.smul_apply,
          show (j : ℤ) - k = ((j - k : ℕ) : ℤ) by omega, hA (j - k) (by omega),
          smul_zero, smul_zero])]
    rw [sum_range_add]
    have hzero : ∑ x ∈ range k, (B[[m - x - 1]]) (((hasseDeriv k A)[[(x : ℤ)]]) v) = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      simp [ncoeff_hasseDeriv, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (mem_range.mp hx)]
    rw [hzero, zero_add]
    simp_rw [smul_sub, sum_sub_distrib]
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [ncoeff_hasseDeriv, LinearMap.smul_apply, LinearMap.smul_apply, smul_smul, smul_smul,
        TauCeti.Ring.neg_one_pow_mul_choose_neg_natCast_sub_one_comm (R := ℤ) k i,
        show -(i : ℤ) - 1 - k = -(k : ℤ) - 1 - i by omega]
    · refine sum_congr rfl fun i _ ↦ ?_
      have hsign : (-(k : ℤ) - 1).negOnePow = -((k : ℤ).negOnePow) := by
        rw [show -(k : ℤ) - 1 = -((k : ℤ) + 1) by omega, Int.negOnePow_neg, Int.negOnePow_succ]
      have hchoose := TauCeti.Ring.neg_one_pow_mul_choose_neg_natCast_sub_one (R := ℤ) k i
      have hidx₁ : m - ((k + i : ℕ) : ℤ) - 1 = -(k : ℤ) - 1 + m - i := by push_cast; omega
      have hidx₂ : ((k + i : ℕ) : ℤ) - k = (i : ℤ) := by push_cast; omega
      rw [ncoeff_hasseDeriv, hidx₁, hidx₂, Ring.choose_natCast, Nat.choose_symm_add, ← hchoose,
        LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, map_zsmul, hsign,
        Units.neg_smul, Units.smul_def, Int.coe_negOnePow_natCast]
      module

/-- **Naturality of `nthProduct`.** A linear map `f` which intertwines the modes of `A` with
those of `A'` and the modes of `B` with those of `B'` intertwines the modes of their `n`-th
products: `f ∘ (A₍ₙ₎ B)₍ₘ₎ = (A'₍ₙ₎ B')₍ₘ₎ ∘ f`. -/
theorem comp_ncoeff_nthProduct {W : Type*} [AddCommGroup W] [Module R W] (f : V →ₗ[R] W)
    {A B : VertexOperator R V} {A' B' : VertexOperator R W}
    (hA : ∀ k : ℤ, f ∘ₗ A[[k]] = A'[[k]] ∘ₗ f) (hB : ∀ k : ℤ, f ∘ₗ B[[k]] = B'[[k]] ∘ₗ f)
    (n m : ℤ) : f ∘ₗ (nthProduct n A B)[[m]] = (nthProduct n A' B')[[m]] ∘ₗ f := by
  have hA' (k : ℤ) (v : V) : f ((A[[k]]) v) = (A'[[k]]) (f v) := LinearMap.congr_fun (hA k) v
  have hB' (k : ℤ) (v : V) : f ((B[[k]]) v) = (B'[[k]]) (f v) := LinearMap.congr_fun (hB k) v
  ext v
  obtain ⟨K₁, hK₁⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨K₂, hK₂⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  -- A common cutoff for `A` and `B` on `v`, hence for `A'` and `B'` on `f v`.
  have hA₀ (i : ℕ) (hi : K₁ + K₂ + m.natAbs ≤ i) : (A[[(i : ℤ)]]) v = 0 := hK₁ i (by omega)
  have hB₀ (i : ℕ) (hi : K₁ + K₂ + m.natAbs ≤ i) : (B[[m + i]]) v = 0 := hK₂ _ (by omega)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ncoeff_nthProduct_apply_eq_sum n A B m v hA₀ hB₀,
    ncoeff_nthProduct_apply_eq_sum n A' B' m (f v)
      (fun i hi ↦ by rw [← hA', hA₀ i hi, map_zero]) (fun i hi ↦ by rw [← hB', hB₀ i hi, map_zero])]
  simp [map_sum, hA', hB', Units.smul_def]

/-! ### Derivatives and translation covariance -/

/-- Differentiating the first factor of an `n`-th product gives `(∂A)₍ₙ₎ B = -n • A₍ₙ₋₁₎ B`,
for all `n : ℤ` and over any commutative ring. -/
theorem nthProduct_derivative_left (n : ℤ) (A B : VertexOperator R V) :
    nthProduct n (derivative A) B = (-n) • nthProduct (n - 1) A B := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    cases k with
    | zero =>
      rw [Nat.cast_zero, neg_zero, zero_smul, nthProduct_zero]
      refine ext_ncoeff fun m ↦ ?_
      simp [ncoeff_nonnegResidueProduct]
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [nthProduct_natCast, hk, nthProduct_natCast]
      refine ext_ncoeff fun m ↦ ?_
      rw [ncoeff_nonnegResidueProduct, map_zsmul, Pi.smul_apply, ncoeff_nonnegResidueProduct]
      have hterm : ∀ ij ∈ antidiagonal (k + 1),
          (k + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 •
            ((derivative A)[[(ij.1 : ℤ)]] * B[[m + ij.2]] -
              B[[m + ij.2]] * (derivative A)[[(ij.1 : ℤ)]]) =
          -((k + 1).choose ij.1 • ij.1 • (-1 : ℤ) ^ ij.2 •
            (A[[(ij.1 : ℤ) - 1]] * B[[m + ij.2]] -
              B[[m + ij.2]] * A[[(ij.1 : ℤ) - 1]])) := by
        intro ij _
        rw [ncoeff_derivative, smul_mul_assoc, mul_smul_comm, ← smul_sub]
        simp only [← natCast_zsmul]
        module
      rw [sum_congr rfl hterm, sum_neg_distrib,
        sum_antidiagonal_choose_succ_nsmul_nsmul (fun i j ↦ (-1 : ℤ) ^ j •
          (A[[(i : ℤ) - 1]] * B[[m + j]] - B[[m + j]] * A[[(i : ℤ) - 1]])) k,
        neg_zsmul, natCast_zsmul]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    have hk₁ : -(-(k : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have hk₂ : -(k : ℤ) - 1 - 1 = -((k + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [nthProduct_neg_natCast_sub_one, hk₁, hk₂, nthProduct_neg_natCast_sub_one,
      hasseDeriv_derivative, ← Nat.cast_smul_eq_nsmul R, normalOrder_smul_left,
      Nat.cast_smul_eq_nsmul R, natCast_zsmul]

private theorem sum_antidiagonal_choose_succ_tail (k : ℕ) (A B : VertexOperator R V) (m : ℤ) :
    ∑ ij ∈ antidiagonal (k + 1), (k + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 • ij.2 •
        (A[[(ij.1 : ℤ)]] * B[[m - 1 + ij.2]] - B[[m - 1 + ij.2]] * A[[(ij.1 : ℤ)]]) =
      -((k + 1) • ∑ ij ∈ antidiagonal k, k.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[(ij.1 : ℤ)]] * B[[m + ij.2]] - B[[m + ij.2]] * A[[(ij.1 : ℤ)]])) := by
  rw [← Nat.sum_antidiagonal_swap]
  have hswap : ∀ ij ∈ antidiagonal (k + 1),
      (k + 1).choose ij.swap.1 • (-1 : ℤ) ^ ij.swap.2 • ij.swap.2 •
        (A[[(ij.swap.1 : ℤ)]] * B[[m - 1 + ij.swap.2]] -
          B[[m - 1 + ij.swap.2]] * A[[(ij.swap.1 : ℤ)]]) =
      (k + 1).choose ij.1 • ij.1 • ((-1 : ℤ) ^ ij.1 •
        (A[[(ij.2 : ℤ)]] * B[[m - 1 + ij.1]] - B[[m - 1 + ij.1]] * A[[(ij.2 : ℤ)]])) := by
    intro ij hij
    rw [Prod.fst_swap, Prod.snd_swap,
      Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm,
      smul_comm ((-1 : ℤ) ^ ij.1) ij.1]
  rw [sum_congr rfl hswap,
    sum_antidiagonal_choose_succ_nsmul_nsmul (fun i j ↦ (-1 : ℤ) ^ i •
      (A[[(j : ℤ)]] * B[[m - 1 + i]] - B[[m - 1 + i]] * A[[(j : ℤ)]])) k,
    ← Nat.sum_antidiagonal_swap (n := k)]
  have hswap₂ : ∀ ij ∈ antidiagonal k,
      k.choose ij.swap.1 • (-1 : ℤ) ^ (ij.swap.1 + 1) •
        (A[[(ij.swap.2 : ℤ)]] * B[[m - 1 + ↑(ij.swap.1 + 1)]] -
          B[[m - 1 + ↑(ij.swap.1 + 1)]] * A[[(ij.swap.2 : ℤ)]]) =
      -(k.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[(ij.1 : ℤ)]] * B[[m + ij.2]] - B[[m + ij.2]] * A[[(ij.1 : ℤ)]])) := by
    intro ij hij
    have hidx : m - 1 + ((ij.2 + 1 : ℕ) : ℤ) = m + ij.2 := by push_cast; omega
    rw [Prod.fst_swap, Prod.snd_swap,
      Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm, hidx, pow_succ]
    module
  rw [sum_congr rfl hswap₂, sum_neg_distrib, smul_neg]

private theorem ncoeff_nonnegResidueProduct_derivative_right_succ (k : ℕ)
    (A B : VertexOperator R V) (m : ℤ) :
    (nonnegResidueProduct (k + 1) A (derivative B))[[m]] =
      (-m) • (nonnegResidueProduct (k + 1) A B)[[m - 1]] +
        ((k + 1 : ℕ) : ℤ) • (nonnegResidueProduct k A B)[[m]] := by
  rw [ncoeff_nonnegResidueProduct (k + 1) A (derivative B) m,
    ncoeff_nonnegResidueProduct (k + 1) A B (m - 1),
    ncoeff_nonnegResidueProduct k A B m]
  have hsplit : ∀ ij ∈ antidiagonal (k + 1),
      (k + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[(ij.1 : ℤ)]] * (derivative B)[[m + ij.2]] -
          (derivative B)[[m + ij.2]] * A[[(ij.1 : ℤ)]]) =
      (-m) • ((k + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[(ij.1 : ℤ)]] * B[[m - 1 + ij.2]] - B[[m - 1 + ij.2]] * A[[(ij.1 : ℤ)]])) -
      (k + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 • ij.2 •
        (A[[(ij.1 : ℤ)]] * B[[m - 1 + ij.2]] - B[[m - 1 + ij.2]] * A[[(ij.1 : ℤ)]]) := by
    intro ij _
    have hidx : m + (ij.2 : ℤ) - 1 = m - 1 + ij.2 := by omega
    rw [ncoeff_derivative, hidx, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    simp only [← natCast_zsmul]
    module
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← smul_sum,
    sum_antidiagonal_choose_succ_tail, sub_neg_eq_add, natCast_zsmul]

/-- **Leibniz rule for `nthProduct`.** Formal differentiation is a derivation of every integer
`n`-th product: `∂(A₍ₙ₎ B) = (∂A)₍ₙ₎ B + A₍ₙ₎ (∂B)`. -/
theorem derivative_nthProduct (n : ℤ) (A B : VertexOperator R V) :
    derivative (nthProduct n A B) =
      nthProduct n (derivative A) B + nthProduct n A (derivative B) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    cases k with
    | zero =>
      rw [Nat.cast_zero, nthProduct_derivative_left, neg_zero, zero_smul, zero_add,
        nthProduct_zero]
      refine ext_ncoeff fun m ↦ ?_
      simp only [ncoeff_derivative, ncoeff_nonnegResidueProduct, Nat.antidiagonal_zero,
        sum_singleton, Nat.choose_self, one_smul, pow_zero, Nat.cast_zero, add_zero]
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [nthProduct_derivative_left, hk, nthProduct_natCast, nthProduct_natCast]
      refine ext_ncoeff fun m ↦ ?_
      rw [ncoeff_derivative, map_add, Pi.add_apply, map_zsmul, Pi.smul_apply,
        ncoeff_nonnegResidueProduct_derivative_right_succ]
      simp only [neg_zsmul]
      rw [add_comm (-(m • _)) _, neg_add_cancel_left]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [nthProduct_neg_natCast_sub_one, nthProduct_neg_natCast_sub_one,
      nthProduct_neg_natCast_sub_one, derivative_normalOrder, derivative_hasseDeriv,
      hasseDeriv_derivative]

/-- Differentiating the second factor of an `n`-th product gives
`A₍ₙ₎ (∂B) = ∂(A₍ₙ₎ B) + n • A₍ₙ₋₁₎ B`. -/
theorem nthProduct_derivative_right (n : ℤ) (A B : VertexOperator R V) :
    nthProduct n A (derivative B) =
      derivative (nthProduct n A B) + n • nthProduct (n - 1) A B := by
  rw [derivative_nthProduct, nthProduct_derivative_left, neg_zsmul]
  abel

open Ring in
/-- Trinomial revision for generalized binomial coefficients. -/
private theorem choose_mul_choose_sub_eq (k : ℤ) (i q : ℕ) :
    choose k i * choose (k - i) q = (i + q).choose i * choose k (i + q) := by
  simpa using (choose_smul_choose k (Nat.le_add_right i q)).symm

/-- The coefficients of the modes `A₍ₖ₋ₚ₎ B₍ₘ₋ₗ₊ₚ₎` in the Leibniz rule `hasseDeriv_nthProduct`. -/
private theorem sum_hasseDeriv_nthProduct_left (l K : ℕ) (k m : ℤ) (T : ℕ → V)
    (hT : ∀ p, K ≤ p → T p = 0) :
    ∑ ij ∈ antidiagonal l, ∑ q ∈ range K, ((-1 : ℤ) ^ ij.1 * Ring.choose k ij.1 *
        ((-1) ^ q * Ring.choose (k - ij.1) q * ((-1) ^ ij.2 * Ring.choose (m + q) ij.2))) •
          T (ij.1 + q) =
      ∑ p ∈ range K, ((-1 : ℤ) ^ l * Ring.choose m l * ((-1) ^ p * Ring.choose k p)) • T p := by
  have hshift : ∀ ij ∈ antidiagonal l, ∑ q ∈ range K, ((-1 : ℤ) ^ ij.1 * Ring.choose k ij.1 *
        ((-1) ^ q * Ring.choose (k - ij.1) q * ((-1) ^ ij.2 * Ring.choose (m + q) ij.2))) •
          T (ij.1 + q) = ∑ p ∈ range K, ((-1 : ℤ) ^ l * ((-1) ^ p * Ring.choose k p) *
            ((-1) ^ ij.1 * Ring.choose (p : ℤ) ij.1 * Ring.choose (p + m - ij.1) ij.2)) • T p := by
    rintro ⟨i, j⟩ hij
    obtain rfl := mem_antidiagonal.1 hij
    let g : ℕ → V := fun p ↦ ((-1 : ℤ) ^ (i + j) * ((-1) ^ p * Ring.choose k p) *
            ((-1) ^ i * Ring.choose (p : ℤ) i * Ring.choose (p + m - i) j)) • T p
    have h₁ : ∑ p ∈ range (i + K), g p = ∑ p ∈ range K, g p :=
      (sum_subset (range_mono (Nat.le_add_left K i)) fun p _ hp ↦ by
        simp [g, hT p (by simpa using hp)]).symm
    rw [sum_range_add, sum_eq_zero fun p hp ↦ by
      simp [g, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (mem_range.1 hp)], zero_add] at h₁
    refine Eq.trans (sum_congr rfl fun q _ ↦ ?_) h₁
    have hs : (-1 : ℤ) ^ i * (-1) ^ i = 1 := by simp [← mul_pow]
    have hc := choose_mul_choose_sub_eq k i q
    simp only [g]
    rw [Ring.choose_natCast, show ((i + q : ℕ) : ℤ) + m - i = m + q by push_cast; ring]
    congr 1
    simp only [pow_add]
    linear_combination ((-1 : ℤ) ^ i * (-1) ^ q * (-1) ^ j * Ring.choose (m + q) j) * hc -
      ((-1 : ℤ) ^ i * (-1) ^ q * (-1) ^ j * Ring.choose (m + q) j * (i + q).choose i *
        Ring.choose k (i + q)) * hs
  rw [sum_congr rfl hshift, sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [← sum_smul, ← mul_sum, TauCeti.Ring.sum_antidiagonal_neg_one_pow_choose_mul_choose]
  congr 1
  ring

/-- The coefficients of the modes `B₍ₖ₊ₘ₋ₗ₋ᵢ₎ A₍ᵢ₎` in the Leibniz rule `hasseDeriv_nthProduct`. -/
private theorem sum_hasseDeriv_nthProduct_right (l K : ℕ) (k m : ℤ) (T : ℕ → V) :
    ∑ ij ∈ antidiagonal l, ∑ q ∈ range K, ((-1 : ℤ) ^ ij.1 * Ring.choose k ij.1 *
        ((-1) ^ q * Ring.choose (k - ij.1) q * (((k - ij.1).negOnePow : ℤ) *
          ((-1) ^ ij.2 * Ring.choose (k - ij.1 + m - q) ij.2)))) • T q =
      ∑ q ∈ range K, ((-1 : ℤ) ^ l * Ring.choose m l *
        ((-1) ^ q * Ring.choose k q * (k.negOnePow : ℤ))) • T q := by
  rw [sum_comm]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← sum_smul, ← TauCeti.Ring.sum_antidiagonal_neg_one_pow_choose_mul_choose (k - q) m l,
    mul_sum, sum_mul]
  refine congrArg (· • T q) (sum_congr rfl ?_)
  rintro ⟨i, j⟩ hij
  obtain rfl := mem_antidiagonal.1 hij
  have hc : Ring.choose k i * Ring.choose (k - i) q = Ring.choose k q * Ring.choose (k - q) i := by
    rw [choose_mul_choose_sub_eq, choose_mul_choose_sub_eq, add_comm q i, Nat.choose_symm_add]
  have hs : ((k - i).negOnePow : ℤ) = k.negOnePow * (-1) ^ i := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.coe_negOnePow_natCast]
  rw [hs, show k - (i : ℤ) + m - q = k - q + m - i by ring, pow_add]
  linear_combination ((-1 : ℤ) ^ i * (-1) ^ q * k.negOnePow * (-1) ^ i * (-1) ^ j *
    Ring.choose (k - q + m - i) j) * hc

/-- **Leibniz rule for Hasse derivatives of `nthProduct`**, over any commutative ring:
`∂^{(l)}(A₍ₖ₎ B) = ∑_{i + j = l} (-1)ⁱ (k choose i) A₍ₖ₋ᵢ₎ (∂^{(j)} B)`. -/
theorem hasseDeriv_nthProduct (l : ℕ) (k : ℤ) (A B : VertexOperator R V) :
    hasseDeriv l (nthProduct k A B) = ∑ ij ∈ antidiagonal l,
      (-1 : ℤ) ^ ij.1 • Ring.choose k ij.1 • nthProduct (k - ij.1) A (hasseDeriv ij.2 B) := by
  refine ext_ncoeff fun m ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨P, hP⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q, hQ⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  let K := P + Q + m.natAbs + l
  have hB (p : ℕ) (hp : K ≤ p) : (B[[m - l + p]]) v = 0 := hQ _ (by omega)
  have hA (p : ℕ) (hp : K ≤ p) : (A[[(p : ℤ)]]) v = 0 := hP _ (by omega)
  have hL := sum_hasseDeriv_nthProduct_left l K k m
    (fun p ↦ (A[[k - p]]) ((B[[m - l + p]]) v)) fun p hp ↦ by simp [hB p hp]
  have hR := sum_hasseDeriv_nthProduct_right l K k m
    (fun q ↦ (B[[k + (m - l) - q]]) ((A[[(q : ℤ)]]) v))
  have hterm : ∀ ij ∈ antidiagonal l,
      ((nthProduct (k - ij.1) A (hasseDeriv ij.2 B))[[m]]) v = ∑ q ∈ range K,
        (((-1 : ℤ) ^ q * Ring.choose (k - ij.1) q * ((-1) ^ ij.2 * Ring.choose (m + q) ij.2)) •
          (A[[k - (ij.1 + q : ℕ)]]) ((B[[m - l + (ij.1 + q : ℕ)]]) v) -
        ((-1 : ℤ) ^ q * Ring.choose (k - ij.1) q * (((k - ij.1).negOnePow : ℤ) *
          ((-1) ^ ij.2 * Ring.choose (k - ij.1 + m - q) ij.2))) •
          (B[[k + (m - l) - q]]) ((A[[(q : ℤ)]]) v)) := by
    rintro ⟨i, j⟩ hij
    have hl : (l : ℤ) = i + j := by exact_mod_cast (mem_antidiagonal.1 hij).symm
    rw [ncoeff_nthProduct_apply_eq_sum _ A _ m v (K := K) hA fun p hp ↦ by
      rw [ncoeff_hasseDeriv, LinearMap.smul_apply, LinearMap.smul_apply, hQ _ (by grind),
        smul_zero, smul_zero] ]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [ncoeff_hasseDeriv, ncoeff_hasseDeriv,
      show k - ((i + q : ℕ) : ℤ) = k - i - q by push_cast; ring,
      show m - (l : ℤ) + ((i + q : ℕ) : ℤ) = m + q - j by rw [hl]; push_cast; ring,
      show k + (m - (l : ℤ)) - q = k - i + m - q - j by rw [hl]; ring]
    simp only [LinearMap.smul_apply, map_zsmul, Units.smul_def, smul_sub, smul_smul, mul_assoc]
  rw [map_sum, Finset.sum_apply, LinearMap.sum_apply]
  simp only [map_zsmul, Pi.smul_apply, LinearMap.smul_apply]
  rw [sum_congr rfl fun ij hij ↦ by rw [hterm ij hij], ncoeff_hasseDeriv, LinearMap.smul_apply,
    LinearMap.smul_apply, ncoeff_nthProduct_apply_eq_sum k A B (m - l) v hA hB]
  simp only [smul_sum, smul_sub, sum_sub_distrib, smul_smul, Units.smul_def]
  simp only [mul_assoc] at hL hR ⊢
  rw [hL, hR]

/-- **Derivation rule for `nthProduct` under mode commutators.** If an endomorphism `T` acts on
the modes of `A` and `B` by `⁅T, A[[k]]⁆ = A'[[k]]` and `⁅T, B[[k]]⁆ = B'[[k]]` for fields `A'`
and `B'`, then
`⁅T, (nthProduct n A B)[[m]]⁆ = (nthProduct n A' B)[[m]] + (nthProduct n A B')[[m]]`. -/
theorem lie_ncoeff_nthProduct_eq_add {T : Module.End R V} {A A' B B' : VertexOperator R V}
    (hA : ∀ k : ℤ, ⁅T, A[[k]]⁆ = A'[[k]]) (hB : ∀ k : ℤ, ⁅T, B[[k]]⁆ = B'[[k]]) (n m : ℤ) :
    ⁅T, (nthProduct n A B)[[m]]⁆ =
      (nthProduct n A' B)[[m]] + (nthProduct n A B')[[m]] := by
  ext v
  obtain ⟨P, hP⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q, hQ⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨P', hP'⟩ := B'.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨Q', hQ'⟩ := A'.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨PT, hPT⟩ := B.exists_forall_ncoeff_apply_eq_zero (T v)
  obtain ⟨QT, hQT⟩ := A.exists_forall_ncoeff_apply_eq_zero (T v)
  let K := max (max (max P Q) (max P' Q')) (max PT QT) + m.natAbs
  rw [LinearMap.add_apply, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp,
    ncoeff_nthProduct_apply_eq_sum n A B m (T v) (K := K)
      (fun i hi ↦ hQT _ (by omega)) (fun i hi ↦ hPT _ (by omega)),
    ncoeff_nthProduct_apply_eq_sum n A B m v (K := K)
      (fun i hi ↦ hQ _ (by omega)) (fun i hi ↦ hP _ (by omega)),
    ncoeff_nthProduct_apply_eq_sum n A' B m v (K := K)
      (fun i hi ↦ hQ' _ (by omega)) (fun i hi ↦ hP _ (by omega)),
    ncoeff_nthProduct_apply_eq_sum n A B' m v (K := K)
      (fun i hi ↦ hQ _ (by omega)) (fun i hi ↦ hP' _ (by omega)),
    map_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have hcomm (X Y : Module.End R V) :
      T ((X * Y) v) - (X * Y) (T v) = (⁅T, X⁆ * Y + X * ⁅T, Y⁆) v := by
    simp [Ring.lie_def, mul_apply_eq_comp, sub_eq_add_neg, add_assoc]
  rw [map_zsmul, map_zsmul, ← smul_sub, ← smul_sub, ← smul_add, ← smul_add]
  congr 2
  have h₁ := hcomm (A[[n - i]]) (B[[m + i]])
  have h₂ := hcomm (B[[n + m - i]]) (A[[(i : ℤ)]])
  rw [hA, hB] at h₁ h₂
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h₁ h₂
  simp only [Units.smul_def]
  rw [map_sub, map_zsmul, sub_sub_sub_comm, h₁, ← smul_sub, h₂, smul_add]
  abel

/-- **Translation covariance of `nthProduct`.** If an endomorphism `T` acts as `∂_z` on `A` and
`B` by commutation, it acts as `∂_z` on every `n`-th product `nthProduct n A B`. -/
theorem lie_ncoeff_nthProduct {T : Module.End R V} {A B : VertexOperator R V}
    (hA : ∀ k : ℤ, ⁅T, A[[k]]⁆ = (derivative A)[[k]])
    (hB : ∀ k : ℤ, ⁅T, B[[k]]⁆ = (derivative B)[[k]]) (n m : ℤ) :
    ⁅T, (nthProduct n A B)[[m]]⁆ = (derivative (nthProduct n A B))[[m]] := by
  rw [lie_ncoeff_nthProduct_eq_add hA hB, derivative_nthProduct, map_add, Pi.add_apply]

/-! ### Action on a vacuum vector -/

/-- If all nonnegative modes of `A` and `B` annihilate `vac`, then so do all nonnegative modes of
`nthProduct n A B`. -/
theorem ncoeff_nthProduct_apply_of_nonneg {A B : VertexOperator R V} {vac : V}
    (hA : ∀ k : ℤ, 0 ≤ k → (A[[k]]) vac = 0) (hB : ∀ k : ℤ, 0 ≤ k → (B[[k]]) vac = 0)
    (n : ℤ) {m : ℤ} (hm : 0 ≤ m) :
    ((nthProduct n A B)[[m]]) vac = 0 := by
  rw [ncoeff_nthProduct_apply_eq_sum n A B m vac (K := 0)
    (fun i _ ↦ hA i (Nat.cast_nonneg i)) (fun i _ ↦ hB (m + i) (by omega))]
  simp

/-- If all nonnegative modes of `A` and `B` annihilate `vac`, then the `(-1)`-st mode of
`nthProduct n A B` on `vac` is `A₍ₙ₎ (B₍₋₁₎ vac)`. -/
theorem ncoeff_neg_one_nthProduct_apply {A B : VertexOperator R V} {vac : V}
    (hA : ∀ k : ℤ, 0 ≤ k → (A[[k]]) vac = 0) (hB : ∀ k : ℤ, 0 ≤ k → (B[[k]]) vac = 0)
    (n : ℤ) :
    ((nthProduct n A B)[[-1]]) vac = (A[[n]]) ((B[[-1]]) vac) := by
  rw [ncoeff_nthProduct_apply_eq_sum n A B (-1) vac (K := 1)
    (fun i _ ↦ hA i (Nat.cast_nonneg i)) (fun i hi ↦ hB (-1 + i) (by omega))]
  simp [hA 0 le_rfl]

/-- **Mode iterate formula** (`m = 0` case of the Borcherds identity) for any two vertex operators
over a commutative ring, in `finsum` form:
`((A_{(n)} B)_{(r)}) v = ∑ᶠ i : ℕ, (-1)ⁱ (n choose i) (A₍ₙ₋ᵢ₎ (B₍ᵣ₊ᵢ₎ v) - (-1)ⁿ B₍ₙ₊ᵣ₋ᵢ₎ (A₍ᵢ₎ v))`
for all `A, B : VertexOperator R V`, `n, r : ℤ`, and `v : V`. -/
theorem ncoeff_nthProduct_apply_eq_finsum (A B : VertexOperator R V) (n r : ℤ) (v : V) :
    ((nthProduct n A B)[[r]]) v =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        ((A[[n - i]]) ((B[[r + i]]) v) -
          (n.negOnePow : ℤ) • (B[[n + r - i]]) ((A[[(i : ℤ)]]) v)) := by
  obtain ⟨P, hP⟩ := B.exists_forall_ncoeff_add_apply_eq_zero v r
  obtain ⟨Q, hQ⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  let K := max P Q
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K) fun i hi ↦ by
      simp [hP i (le_trans (le_max_left _ _) hi), hQ i (by omega)],
    ncoeff_nthProduct_apply_eq_sum n A B r v (K := K) (fun i hi ↦ hQ i (by omega))
      (fun i hi ↦ hP i (le_trans (le_max_left _ _) hi))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_smul, Units.smul_def]

/-- Products with the identity field on the left: `id₍₋₁₎ B = B` and `id₍ₙ₎ B = 0` otherwise. -/
theorem nthProduct_idField_left (n : ℤ) (B : VertexOperator R V) :
    nthProduct n idField B = if n = -1 then B else 0 := by
  split_ifs with h
  · subst h
    refine ext_ncoeff fun m ↦ LinearMap.ext fun v ↦ ?_
    rw [ncoeff_nthProduct_apply_eq_finsum, finsum_eq_single _ 0 fun i hi ↦ ?_]
    · simp
    · have h₁ : (-1 : ℤ) - i ≠ -1 := by omega
      have h₂ : (i : ℤ) ≠ -1 := by omega
      simp [ncoeff_idField, h₁, h₂]
  · by_cases hn : 0 ≤ n
    · exact (isLocalOfOrder_idField B).nthProduct_eq_zero (by simpa using hn)
    · refine ext_ncoeff fun m ↦ LinearMap.ext fun v ↦ ?_
      rw [ncoeff_nthProduct_apply_eq_finsum, finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_]
      · simp
      · have h₁ : n - i ≠ -1 := by omega
        have h₂ : (i : ℤ) ≠ -1 := by omega
        simp [ncoeff_idField, h₁, h₂]

end VertexOperator
