/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.SignedPermutation
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Pairs of indices exchanged by the reversal, and Laurent polynomials in their ratios

The reversal `i ↦ i.rev` of `Fin N` exchanges `⌊N / 2⌋` pairs of indices and fixes one index if `N`
is odd. This file indexes the pairs by their smaller elements, `TauCeti.ReversalPair N`, and studies
the ratios `x i / x i.rev` of a family `x` of `N` units. They are `y p` and `(y p)⁻¹` at the two
elements of the pair `p`, and `1` at the fixed index.

The dual torus of the quasi-split unitary group in `N` variables consists of the diagonal matrices
`x` in `GL_N`, and the Frobenius element acts on its characters by `a ↦ -(a ∘ rev)`. The fixed
characters form the relative lattice, `TauCeti.antiReversalLattice N`. It is free on the pairs, and
its group algebra is the ring of Laurent polynomials in the `y p`. The elementary symmetric
functions of the `N` ratios are elements of this ring. They are invariant under the relative Weyl
group, which consists of the signed permutations of the pairs.

## Main definitions

* `TauCeti.ReversalPair`: the pairs of indices of `Fin N` exchanged by the reversal.
* `TauCeti.reversalPairExtend`: the extension of a function on the pairs to `Fin N`, with inverse
  values at the two elements of a pair.
* `TauCeti.antiReversalLattice` and `TauCeti.antiReversalLatticeEquiv`: the lattice of the
  exponents `a` with `a i.rev = -a i`, and its basis indexed by the pairs.
* `TauCeti.reversalEsymm`: the elementary symmetric functions of the ratios, as Laurent polynomials
  in the variables indexed by the pairs.

## Main results

* `TauCeti.prod_eq_prod_reversalPair_mul`: products over `Fin N`, grouped by pairs.
* `TauCeti.prod_zpow_antiReversalLatticeEquiv`: the character with exponent in the lattice is a
  monomial in the ratios.
* `TauCeti.aeval_reversalEsymm`: the value of `reversalEsymm` is a sum over the subsets of `Fin N`.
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

/-- The pairs `{i, i.rev}` of distinct indices in `Fin N` exchanged by the reversal, each
represented by its smaller element. -/
abbrev ReversalPair (N : ℕ) : Type := {i : Fin N // i < i.rev}

variable {N : ℕ}

/-- There are no such pairs for `N ≤ 1`. -/
theorem isEmpty_reversalPair (hN : N ≤ 1) : IsEmpty (ReversalPair N) :=
  ⟨fun i ↦ by have := i.property; rw [Fin.lt_def, Fin.val_rev] at this; omega⟩

/-- The number of indices of `Fin N` fixed by the reversal is the parity of `N`. -/
theorem card_filter_rev_eq_self (N : ℕ) : #{i : Fin N | i.rev = i} = N % 2 := by
  have h (i : Fin N) : i.rev = i ↔ 2 * (i : ℕ) + 1 = N := by
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  obtain hN | hN := Nat.mod_two_eq_zero_or_one N
  · rw [hN, card_eq_zero, filter_eq_empty_iff]
    intro i _ hi
    have := (h i).1 hi
    omega
  · rw [hN, card_eq_one]
    refine ⟨⟨N / 2, by omega⟩, ?_⟩
    ext i
    rw [mem_filter_univ, h, mem_singleton, Fin.ext_iff]
    dsimp only
    omega

/-- A product over `Fin N` is the product over the pairs exchanged by the reversal, times the
product over the indices that the reversal fixes. -/
theorem prod_eq_prod_reversalPair_mul {M : Type*} [CommMonoid M] (f : Fin N → M) :
    ∏ i, f i = (∏ i : ReversalPair N, f i * f (i : Fin N).rev) * ∏ i with i.rev = i, f i := by
  have hgt : ∏ i : Fin N with i.rev < i, f i = ∏ i : Fin N with i < i.rev, f i.rev :=
    prod_nbij' Fin.rev Fin.rev (by simp) (by simp) (by simp) (by simp) (by simp)
  have hge : ∏ i : Fin N with ¬ i < i.rev, f i =
      (∏ i : Fin N with i.rev < i, f i) * ∏ i with i.rev = i, f i := by
    rw [← prod_filter_mul_prod_filter_not (filter (fun i : Fin N ↦ ¬ i < i.rev) univ)
      (fun i ↦ i.rev < i), filter_filter, filter_filter]
    congr 2 <;> ext i <;> simp only [mem_filter_univ] <;> grind
  rw [prod_mul_distrib, ← prod_subtype (filter (fun i : Fin N ↦ i < i.rev) univ) (by simp) f,
    ← prod_subtype (filter (fun i : Fin N ↦ i < i.rev) univ) (by simp) fun i ↦ f i.rev, ← hgt,
    mul_assoc, ← hge, prod_filter_mul_prod_filter_not]

/-- The reversal exchanges `⌊N / 2⌋` pairs of indices of `Fin N`. -/
theorem card_reversalPair (N : ℕ) : Fintype.card (ReversalPair N) = N / 2 := by
  have h := prod_eq_prod_reversalPair_mul fun _ : Fin N ↦ Multiplicative.ofAdd 1
  have h' : N = Fintype.card (ReversalPair N) * 2 + N % 2 := by
    simpa [prod_const, card_filter_rev_eq_self, ← ofAdd_add, ← ofAdd_nsmul] using h
  omega

/-! ### The lattice of anti-invariant exponents -/

/-- The value at `i : Fin N` of the antisymmetric extension of a function on the pairs: `f p` at the
smaller element of the pair `p`, `(f p)⁻¹` at the larger one, and `1` at the fixed index. -/
@[to_additive reversalPairNegExtend /-- The value at `i : Fin N` of the antisymmetric extension of a
function on the pairs: `f p` at the smaller element of the pair `p`, `-f p` at the larger one, and
`0` at the fixed index. -/]
def reversalPairExtend {G : Type*} [One G] [Inv G] (f : ReversalPair N → G) (i : Fin N) : G :=
  if h : i < i.rev then f ⟨i, h⟩ else
    if h' : i.rev < i then (f ⟨i.rev, by rwa [Fin.rev_rev]⟩)⁻¹ else 1

section Extend

variable {G : Type*}

/-- On the smaller elements of the pairs, the extension is the given function. -/
@[to_additive (attr := simp) reversalPairNegExtend_coe /-- On the smaller elements of the pairs, the
extension is the given function. -/]
theorem reversalPairExtend_coe [One G] [Inv G] (f : ReversalPair N → G) (i : ReversalPair N) :
    reversalPairExtend f i = f i := by
  rw [reversalPairExtend, dite_eq_left i.property]

/-- The extension is `1` at an index fixed by the reversal. -/
@[to_additive reversalPairNegExtend_of_rev_eq /-- The extension is `0` at an index fixed by the
reversal. -/]
theorem reversalPairExtend_of_rev_eq [One G] [Inv G] (f : ReversalPair N → G) {i : Fin N}
    (h : i.rev = i) : reversalPairExtend f i = 1 := by
  rw [reversalPairExtend, dite_eq_right (by simp [h]), dite_eq_right (by simp [h])]

/-- The extension takes inverse values at the two elements of a pair. -/
@[to_additive (attr := simp) reversalPairNegExtend_rev /-- The extension takes opposite values at
the two elements of a pair. -/]
theorem reversalPairExtend_rev [DivisionMonoid G] (f : ReversalPair N → G) (i : Fin N) :
    reversalPairExtend f i.rev = (reversalPairExtend f i)⁻¹ := by
  obtain h | h | h := lt_trichotomy i i.rev
  · simp [reversalPairExtend, h, h.not_gt]
  · rw [reversalPairExtend_of_rev_eq f h.symm, ← h, reversalPairExtend_of_rev_eq f h.symm, inv_one]
  · simp [reversalPairExtend, h, h.not_gt]

/-- A function with inverse values at the two elements of each pair, and with value `1` at a fixed
index, is the extension of its restriction. -/
@[to_additive reversalPairNegExtend_comp_coe /-- A function with opposite values at the two elements
of each pair, and with value `0` at a fixed index, is the extension of its restriction. -/]
theorem reversalPairExtend_comp_coe [DivisionMonoid G] {f : Fin N → G}
    (h : ∀ i, f i.rev = (f i)⁻¹) (h' : ∀ i, i.rev = i → f i = 1) :
    reversalPairExtend (fun i : ReversalPair N ↦ f i) = f := by
  funext i
  obtain hi | hi | hi := lt_trichotomy i i.rev
  · exact reversalPairExtend_coe _ ⟨i, hi⟩
  · rw [reversalPairExtend_of_rev_eq _ hi.symm, h' i hi.symm]
  · have := reversalPairExtend_coe (fun i : ReversalPair N ↦ f i) ⟨i.rev, by rwa [Fin.rev_rev]⟩
    rwa [reversalPairExtend_rev, h, inv_inj] at this

/-- Group homomorphisms commute with the extension. -/
@[to_additive map_reversalPairNegExtend /-- Homomorphisms of additive groups commute with the
extension. -/]
theorem map_reversalPairExtend {H F : Type*} [Group G] [DivisionMonoid H] [FunLike F G H]
    [MonoidHomClass F G H] (φ : F) (f : ReversalPair N → G) (i : Fin N) :
    φ (reversalPairExtend f i) = reversalPairExtend (φ ∘ f) i := by
  simp only [reversalPairExtend]
  split_ifs <;> simp

end Extend

variable (N) in
/-- The sublattice of `ℤ ^ N` fixed by `a ↦ -(a ∘ rev)`, the action of the pinned graph automorphism
of `GL_N` on the cocharacters of the diagonal torus. -/
def antiReversalLattice : AddSubgroup (Fin N → ℤ) where
  carrier := {a | ∀ i, a i.rev = -a i}
  zero_mem' := by simp
  add_mem' ha hb i := by rw [Pi.add_apply, Pi.add_apply, ha i, hb i, neg_add]
  neg_mem' ha i := by rw [Pi.neg_apply, Pi.neg_apply, ha i]

/-- Membership in the lattice of exponents `a` with `a i.rev = -a i`. -/
theorem mem_antiReversalLattice {a : Fin N → ℤ} :
    a ∈ antiReversalLattice N ↔ ∀ i, a i.rev = -a i :=
  Iff.rfl

variable (N) in
/-- The lattice of exponents `a` with `a i.rev = -a i` is free on the pairs. -/
def antiReversalLatticeEquiv : (ReversalPair N →₀ ℤ) ≃+ antiReversalLattice N where
  toFun c := ⟨reversalPairNegExtend c, reversalPairNegExtend_rev c⟩
  invFun a := Finsupp.equivFunOnFinite.symm fun i ↦ (a : Fin N → ℤ) i
  left_inv c := by ext; simp
  right_inv a := Subtype.ext <| reversalPairNegExtend_comp_coe a.property fun i hi ↦ by
    have := a.property i
    rw [hi] at this
    exact self_eq_neg.1 this
  map_add' c c' := by
    ext i
    simp only [AddSubgroup.coe_add, Pi.add_apply, reversalPairNegExtend]
    split_ifs <;> simp [add_comm]

/-- The exponent attached to `c` is `c p` and `-c p` at the two elements of the pair `p`. -/
@[simp]
theorem coe_antiReversalLatticeEquiv_apply (c : ReversalPair N →₀ ℤ) (i : Fin N) :
    (antiReversalLatticeEquiv N c : Fin N → ℤ) i = reversalPairNegExtend c i :=
  (rfl)

/-- The character of the torus attached to an exponent `a` with `a i.rev = -a i` is a Laurent
monomial in the ratios `x i / x i.rev`. -/
theorem prod_zpow_antiReversalLatticeEquiv {G : Type*} [DivisionCommMonoid G] (x : Fin N → G)
    (c : ReversalPair N →₀ ℤ) :
    ∏ i, x i ^ (antiReversalLatticeEquiv N c : Fin N → ℤ) i =
      c.prod fun i n ↦ (x i / x (i : Fin N).rev) ^ n := by
  rw [prod_eq_prod_reversalPair_mul, Finsupp.prod_fintype _ _ fun _ ↦ zpow_zero _,
    prod_eq_one (s := filter _ _) fun i hi ↦ by
      rw [coe_antiReversalLatticeEquiv_apply,
        reversalPairNegExtend_of_rev_eq _ (mem_filter.1 hi).2, zpow_zero], mul_one]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [coe_antiReversalLatticeEquiv_apply, coe_antiReversalLatticeEquiv_apply,
    reversalPairNegExtend_rev, reversalPairNegExtend_coe, div_zpow, zpow_neg, div_eq_mul_inv]

/-! ### Elementary symmetric functions of the ratios `x i / x i.rev` -/

section Esymm

variable (R : Type*) [CommSemiring R] (N) (d : ℕ)

/-- The Laurent polynomial in the variables `y p`, for the pairs `p` exchanged by the reversal of
`Fin N`, which is the elementary symmetric function of degree `d` of the `N` units `y p`, `(y p)⁻¹`,
and `1` if `N` is odd. -/
def reversalEsymm : LaurentRing R (ReversalPair N) :=
  MvPolynomial.aeval (fun i ↦ ((reversalPairExtend LaurentRing.unitX i :
    (LaurentRing R (ReversalPair N))ˣ) : LaurentRing R (ReversalPair N)))
      (MvPolynomial.esymm (Fin N) R d)

variable {R N}

/-- At `y p = x i / x i.rev`, for `i` the smaller element of `p`, the value is the sum of the
products of the `x i / x i.rev` over the subsets of `Fin N` of cardinality `d`. -/
theorem aeval_reversalEsymm {A : Type*} [CommSemiring A] [Algebra R A] (x : Fin N → Aˣ) :
    LaurentRing.aeval (R := R) (fun i : ReversalPair N ↦ x i / x (i : Fin N).rev)
        (reversalEsymm N R d) =
      ∑ S ∈ powersetCard d univ, ∏ i ∈ S, ((x i / x i.rev : Aˣ) : A) := by
  have h (i : Fin N) : LaurentRing.aeval (R := R)
      (fun i : ReversalPair N ↦ x i / x (i : Fin N).rev)
        ((reversalPairExtend LaurentRing.unitX i : (LaurentRing R (ReversalPair N))ˣ) :
          LaurentRing R (ReversalPair N)) = (x i / x i.rev : Aˣ) := by
    have := map_reversalPairExtend (Units.map (LaurentRing.aeval (R := R)
      (fun i : ReversalPair N ↦ x i / x (i : Fin N).rev) :
        LaurentRing R (ReversalPair N) →* A)) LaurentRing.unitX i
    rw [show Units.map _ ∘ LaurentRing.unitX = fun i : ReversalPair N ↦ x i / x (i : Fin N).rev from
      funext fun _ ↦ LaurentRing.map_aeval_unitX _ _,
      reversalPairExtend_comp_coe (f := fun i ↦ x i / x i.rev) (by simp) (by simp +contextual)]
      at this
    exact congrArg Units.val this
  simp [reversalEsymm, MvPolynomial.esymm, h, map_sum, map_prod]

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
      simp [reversalEsymm, MvPolynomial.esymm, map_sum, map_prod]
    _ = _ := by
      rw [prod_eq_prod_reversalPair_mul]
      congr 1
      · refine prod_congr rfl fun i _ ↦ ?_
        rw [reversalPairExtend_rev, reversalPairExtend_coe, LaurentRing.reciprocalSum_def,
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
  · rw [reversalEsymm, MvPolynomial.esymm, powersetCard_eq_empty.2 (by simp; omega), sum_empty,
      map_zero]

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
