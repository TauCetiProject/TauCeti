/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.SignedPermutation
public import TauCeti.Data.Fin.ReversalPair
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Elementary symmetric functions of the ratios `x i / x i.rev`

Let `x` be a family of `N` units. The ratios `x i / x i.rev` are `y p` and `(y p)⁻¹` at the two
elements of a pair `p` of indices exchanged by the reversal of `Fin N`, and `1` at the fixed index
if `N` is odd. So their elementary symmetric functions are Laurent polynomials in the variables
`y p`, indexed by `TauCeti.ReversalPair N`.

For the unitary group in `N` variables of an unramified quadratic extension, these Laurent
polynomials form the group algebra of the relative lattice, which is
`TauCeti.antiReversalLattice N`. The elementary symmetric functions are invariant under the relative
Weyl group, which consists of the signed permutations of the pairs.

## Main definitions

* `TauCeti.reversalEsymm`: the elementary symmetric functions of the ratios, as Laurent polynomials
  in the variables indexed by the pairs.

## Main results

* `TauCeti.reversalEsymm_eq_sum`: `reversalEsymm` as a sum over the subsets of `Fin N`.
* `TauCeti.aeval_reversalEsymm`: its value at the ratios, as a sum over the subsets of `Fin N`.
* `TauCeti.sum_reversalEsymm_mul_X_pow`: with `μ p = y p + (y p)⁻¹`, the generating function is
  `(∏ p, (1 + μ p T + T²)) (1 + T) ^ (N % 2)`.
* `TauCeti.reversalEsymm_mem_signedPermInvariants`: the elementary symmetric functions of the ratios
  are invariant under signed permutations.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson-Bloch-Kato conjecture for
  Rankin-Selberg motives*, Invent. Math. 228 (2022), Appendix B.1.
-/

public section

noncomputable section

open Finset

namespace TauCeti

/-! ### Elementary symmetric functions of the ratios `x i / x i.rev` -/

section Esymm

variable (N : ℕ) (R : Type*) [CommSemiring R] (d : ℕ)

/-- The Laurent polynomial in the variables `y p`, for the pairs `p` exchanged by the reversal of
`Fin N`, which is the elementary symmetric function of degree `d` of the `N` units `y p`, `(y p)⁻¹`,
and `1` if `N` is odd. -/
def reversalEsymm : LaurentRing R (ReversalPair N) :=
  MvPolynomial.aeval (fun i ↦ ((reversalPairExtend LaurentRing.unitX i :
    (LaurentRing R (ReversalPair N))ˣ) : LaurentRing R (ReversalPair N)))
      (MvPolynomial.esymm (Fin N) R d)

variable {N R}

/-- In the Laurent ring, `reversalEsymm` is the sum over the subsets of `Fin N` of cardinality `d`
of the products of the units `y p`, `(y p)⁻¹` and `1` at their elements. -/
theorem reversalEsymm_eq_sum : reversalEsymm N R d =
    ∑ S ∈ powersetCard d univ, ∏ i ∈ S, ((reversalPairExtend LaurentRing.unitX i :
      (LaurentRing R (ReversalPair N))ˣ) : LaurentRing R (ReversalPair N)) := by
  simp [reversalEsymm, MvPolynomial.esymm, map_sum, map_prod]

/-- At `y p = x i / x i.rev`, for `i` the smaller element of `p`, the value is the sum of the
products of the `x i / x i.rev` over the subsets of `Fin N` of cardinality `d`. -/
theorem aeval_reversalEsymm {A : Type*} [CommSemiring A] [Algebra R A] (x : Fin N → Aˣ) :
    LaurentRing.aeval (R := R) (fun i : ReversalPair N ↦ x i / x (i : Fin N).rev)
        (reversalEsymm N R d) =
      ∑ S ∈ powersetCard d univ, ∏ i ∈ S, ((x i / x i.rev : Aˣ) : A) := by
  rw [reversalEsymm_eq_sum, map_sum]
  refine sum_congr rfl fun S _ ↦ (map_prod _ _ _).trans (prod_congr rfl fun i _ ↦ ?_)
  have h := map_reversalPairExtend (Units.map (LaurentRing.aeval (R := R)
    (fun i : ReversalPair N ↦ x i / x (i : Fin N).rev) :
      LaurentRing R (ReversalPair N) →* A)) LaurentRing.unitX i
  rw [show Units.map _ ∘ LaurentRing.unitX = fun i : ReversalPair N ↦ x i / x (i : Fin N).rev from
    funext fun _ ↦ LaurentRing.map_aeval_unitX _ _,
    reversalPairExtend_comp_coe (f := fun i ↦ x i / x i.rev) (by simp) (by simp +contextual)] at h
  exact congrArg Units.val h

open Polynomial in
/-- **The generating function of the elementary symmetric functions of the ratios.** With
`μ p = y p + (y p)⁻¹`, it is the product of `1 + μ p T + T²` over the pairs, times `1 + T` if `N` is
odd. -/
theorem sum_reversalEsymm_mul_X_pow :
    ∑ d ∈ range (N + 1), C (reversalEsymm N R d) * X ^ d =
      (∏ i : ReversalPair N, (1 + C (LaurentRing.reciprocalSum i) * X + X ^ 2)) *
        (1 + X) ^ (N % 2) := by
  have h := prod_one_add_mul_eq_sum_esymm
    (fun i : Fin N ↦ C ((reversalPairExtend LaurentRing.unitX i :
      (LaurentRing R (ReversalPair N))ˣ) : LaurentRing R (ReversalPair N))) X
  rw [Fintype.card_fin] at h
  calc
    _ = ∏ i : Fin N, (1 + X * C ((reversalPairExtend LaurentRing.unitX i :
        (LaurentRing R (ReversalPair N))ˣ) : LaurentRing R (ReversalPair N))) := by
      rw [h]
      simp [reversalEsymm_eq_sum, MvPolynomial.esymm, map_sum, map_prod]
    _ = _ := by
      rw [prod_eq_prod_reversalPair_mul]
      congr 1
      · refine prod_congr rfl fun i _ ↦ ?_
        rw [reversalPairExtend_rev_coe, reversalPairExtend_coe, LaurentRing.reciprocalSum_def,
          LaurentRing.val_unitX, map_add]
        have hmul (a b : LaurentRing R (ReversalPair N)) (hab : a * b = 1) :
            (1 + X * C a) * (1 + X * C b) = 1 + (C a + C b) * X + X ^ 2 := by
          calc
            _ = 1 + (C a + C b) * X + X ^ 2 * (C a * C b) := by ring
            _ = _ := by rw [← C_mul, hab, C_1, mul_one]
        exact hmul _ _ (LaurentRing.X_mul_inv_unitX i)
      · rw [← card_filter_rev_eq_self, ← prod_const]
        refine prod_congr rfl fun i hi ↦ ?_
        rw [reversalPairExtend_of_rev_eq _ (mem_filter.1 hi).2, Units.val_one, map_one, mul_one]

open Polynomial in
/-- The elementary symmetric functions of the ratios are the coefficients of a product over the
pairs. -/
theorem reversalEsymm_eq_coeff : reversalEsymm N R d =
    ((∏ i : ReversalPair N, (1 + C (LaurentRing.reciprocalSum i : LaurentRing R (ReversalPair N)) *
      X + X ^ 2)) * (1 + X) ^ (N % 2)).coeff d := by
  rw [← sum_reversalEsymm_mul_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · rw [reversalEsymm_eq_sum, powersetCard_eq_empty.2 (by simp; omega), sum_empty]

/-- An automorphism that permutes the elements `y p + (y p)⁻¹` fixes the elementary symmetric
functions of the ratios. -/
private theorem map_reversalEsymm
    (φ : LaurentRing R (ReversalPair N) ≃ₐ[R] LaurentRing R (ReversalPair N))
    (e : Equiv.Perm (ReversalPair N))
    (h : ∀ i, φ (LaurentRing.reciprocalSum i) = LaurentRing.reciprocalSum (e i)) :
    φ (reversalEsymm N R d) = reversalEsymm N R d := by
  have h' := Polynomial.coeff_map (RingHomClass.toRingHom φ) d
    (p := (∏ i : ReversalPair N, (1 + .C (LaurentRing.reciprocalSum i) * .X + .X ^ 2)) *
      (1 + .X) ^ (N % 2))
  have hφ (x) : RingHomClass.toRingHom φ x = φ x := rfl
  rw [← reversalEsymm_eq_coeff, hφ] at h'
  refine (h'.symm.trans ?_)
  rw [reversalEsymm_eq_coeff]
  congr 1
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hφ, h]
  congr 2
  exact Equiv.prod_comp e fun i ↦
    (1 + .C (LaurentRing.reciprocalSum i) * .X + .X ^ 2 :
      Polynomial (LaurentRing R (ReversalPair N)))

/-- The elementary symmetric functions of the ratios are invariant under all signed permutations of
the pairs. -/
theorem reversalEsymm_mem_signedPermInvariants :
    reversalEsymm N R d ∈ LaurentRing.signedPermInvariants R (ReversalPair N) :=
  LaurentRing.mem_signedPermInvariants.2
    ⟨fun i ↦ map_reversalEsymm d _ (Equiv.refl _) fun j ↦ by simp,
      fun e ↦ map_reversalEsymm d _ e fun j ↦ by simp⟩

end Esymm

end TauCeti
