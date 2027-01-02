/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import TauCeti.Algebra.MvPolynomial.Laurent.Basic
public import TauCeti.LinearAlgebra.Finsupp.SignReversal
import TauCeti.Data.Finsupp.MapRange
import TauCeti.Data.Finsupp.Multiset

/-!
# Laurent polynomials invariant under signed permutations of the variables

A signed permutation of the variables `X i`, `i ∈ K`, permutes them and replaces some of them by
their inverses. Let `μ i = X i + (X i)⁻¹`. Over every commutative ring `R` and for every type `K`,
the Laurent polynomials fixed by the inversion of each single variable are the polynomials in the
`μ i`, and the `μ i` are algebraically independent. Hence the Laurent polynomials fixed by all
signed permutations are the symmetric polynomials in the `μ i`. If `K` has `n` elements, they form
a polynomial ring in the `n` elementary symmetric functions of the `μ i`.

The signed permutations of `n` letters form the Weyl group of type `B_n`, `C_n` or `BC_n`. This is
the relative Weyl group of an unramified unitary group, and the invariants are then the target of
its Satake isomorphism. The elementary symmetric functions in the `μ i` are the coordinates used
in [LTXZZ, Remark B.1.1].

## Main definitions

* `TauCeti.LaurentRing.invertVar`: the automorphism of the Laurent ring that inverts one variable.
* `TauCeti.LaurentRing.reciprocalSum`: the element `X i + (X i)⁻¹`.
* `TauCeti.LaurentRing.signedPermInvariants`: the subalgebra fixed by all signed permutations.
* `TauCeti.LaurentRing.symmetricEquivSignedPermInvariants`: it is the algebra of symmetric
  polynomials in the `X i + (X i)⁻¹`.
* `TauCeti.LaurentRing.esymmEquivSignedPermInvariants`: it is a polynomial ring in the elementary
  symmetric functions of the `X i + (X i)⁻¹`.

## Main results

* `TauCeti.LaurentRing.aeval_reciprocalSum_injective`: the elements `X i + (X i)⁻¹` are
  algebraically independent.
* `TauCeti.LaurentRing.mem_range_aeval_reciprocalSum_iff`: the polynomials in them are the Laurent
  polynomials fixed by the inversion of each variable.

## Implementation notes

The proof compares coefficients. Among the exponents `a` with `∑ |a i| ≥ ∑ b i`, the product
`∏ i, μ i ^ b i` has coefficient one at those with `|a i| = b i` for all `i` and zero at the others.
So the `μ`-monomials of a given total degree have independent leading terms, which gives the
algebraic independence, and subtracting leading terms gives the surjectivity.

`TauCeti.SymplecticSimilitude` treats the invariants of the Weyl group of `GSp` on its character
lattice over `ℤ`, where the two letters of a pair multiply to the multiplier instead of to one.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson-Bloch-Kato conjecture for
  Rankin-Selberg motives*, Invent. Math. 228 (2022), Appendix B.1.
-/

public section

noncomputable section

open AddMonoidAlgebra

namespace TauCeti.LaurentRing

variable {R K : Type*}

/-! ### The sums `X i + (X i)⁻¹` -/

section Semiring

variable [Semiring R]

/-- The sum `X i + (X i)⁻¹` of a variable and its inverse. -/
def reciprocalSum (i : K) : LaurentRing R K :=
  X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K)

/-- The definition of `reciprocalSum`. -/
theorem reciprocalSum_def (i : K) : (reciprocalSum i : LaurentRing R K) =
    X i + (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K) :=
  (rfl)

/-- Multiplication by `X i + (X i)⁻¹` adds the two coefficients at distance one in the
direction `i`. -/
theorem coeff_mul_reciprocalSum (p : LaurentRing R K) (i : K) (a : K →₀ ℤ) :
    (p * reciprocalSum i).coeff a =
      p.coeff (a - Finsupp.single i 1) + p.coeff (a + Finsupp.single i 1) := by
  rw [reciprocalSum, mul_add, coeff_add, X_def, val_inv_unitX]
  simp [coeff_mul_single_apply, sub_eq_add_neg]

end Semiring

section CommSemiring

variable [CommSemiring R]

open scoped Classical in
variable (R) in
/-- The involution of the Laurent ring that inverts the variable `X i` and fixes the others. On
exponents it is the sign reversal of the coordinate `i`. -/
def invertVar (i : K) : LaurentRing R K ≃ₐ[R] LaurentRing R K :=
  domCongr R R (Finsupp.signReversal ℤ {i}).toAddEquiv

open scoped Classical in
/-- The coefficients of the image are the coefficients at the reflected exponents. -/
@[simp]
theorem coeff_invertVar (i : K) (p : LaurentRing R K) (a : K →₀ ℤ) :
    (invertVar R i p).coeff a = p.coeff (Finsupp.signReversal ℤ {i} a) := by
  simp [invertVar]

open scoped Classical in
/-- The image of a monomial is the monomial of the reflected exponent. -/
@[simp]
theorem invertVar_single (i : K) (a : K →₀ ℤ) (r : R) :
    invertVar R i (single a r) = single (Finsupp.signReversal ℤ {i} a) r := by
  simp [invertVar]

/-- The automorphism `invertVar R i` inverts the variable `X i`. -/
@[simp]
theorem invertVar_X_self (i : K) :
    invertVar R i (X i) = ((unitX i)⁻¹ : (LaurentRing R K)ˣ) := by
  simp [X_def]

/-- The automorphism `invertVar R i` fixes the variables other than `X i`. -/
@[simp]
theorem invertVar_X_of_ne {i j : K} (h : j ≠ i) : invertVar R i (X j) = X j := by
  simp [X_def, h]

/-- Inverting a variable twice is the identity. -/
@[simp↓]
theorem invertVar_invertVar (i : K) (p : LaurentRing R K) :
    invertVar R i (invertVar R i p) = p := by
  ext a
  simp only [coeff_invertVar, Finsupp.signReversal_signReversal]

/-- Evaluation at units `x` sends `X i + (X i)⁻¹` to `x i + (x i)⁻¹`. -/
@[simp]
theorem aeval_reciprocalSum {A : Type*} [CommSemiring A] [Algebra R A] (x : K → Aˣ) (i : K) :
    aeval (R := R) x (reciprocalSum i) = x i + ((x i)⁻¹ : Aˣ) := by
  rw [reciprocalSum, map_add, aeval_X, ← map_aeval_unitX (R := R) x i, Units.coe_map_inv,
    MonoidHom.coe_ofClass]

/-- Renaming the variables renames the elements `X i + (X i)⁻¹`. -/
@[simp]
theorem rename_reciprocalSum {K' : Type*} (f : K → K') (i : K) :
    rename f (reciprocalSum i : LaurentRing R K) = reciprocalSum (f i) := by
  rw [reciprocalSum, reciprocalSum, map_add, rename_X, rename_inv_unitX]

/-- Inverting a variable fixes all elements `X j + (X j)⁻¹`. -/
@[simp]
theorem invertVar_reciprocalSum (i j : K) :
    invertVar R i (reciprocalSum j) = reciprocalSum j := by
  obtain rfl | h := eq_or_ne j i
  · rw [reciprocalSum, map_add, ← invertVar_X_self, invertVar_invertVar, add_comm]
  · have hj : Units.map (invertVar R i : LaurentRing R K →* LaurentRing R K) (unitX j) = unitX j :=
      Units.ext (by simp [h])
    have hj' := Units.coe_map_inv (invertVar R i : LaurentRing R K →* LaurentRing R K) (unitX j)
    rw [hj, MonoidHom.coe_ofClass] at hj'
    rw [reciprocalSum, map_add, invertVar_X_of_ne h, ← hj']

/-! ### Signed permutations -/

variable (R K) in
/-- The Laurent polynomials fixed by all signed permutations of the variables. -/
def signedPermInvariants : Subalgebra R (LaurentRing R K) where
  carrier := {p | (∀ i, invertVar R i p = p) ∧ ∀ e : Equiv.Perm K, renameEquiv R e p = p}
  mul_mem' hp hq := ⟨fun i ↦ by rw [map_mul, hp.1, hq.1], fun e ↦ by rw [map_mul, hp.2, hq.2]⟩
  add_mem' hp hq := ⟨fun i ↦ by rw [map_add, hp.1, hq.1], fun e ↦ by rw [map_add, hp.2, hq.2]⟩
  algebraMap_mem' r := ⟨fun i ↦ AlgEquiv.commutes _ r, fun e ↦ AlgEquiv.commutes _ r⟩

/-- Membership in the algebra of invariants of the signed permutations. -/
theorem mem_signedPermInvariants {p : LaurentRing R K} : p ∈ signedPermInvariants R K ↔
    (∀ i, invertVar R i p = p) ∧ ∀ e : Equiv.Perm K, renameEquiv R e p = p :=
  Iff.rfl

/-- Without variables, there is no invariance condition. -/
theorem signedPermInvariants_eq_top [IsEmpty K] : signedPermInvariants R K = ⊤ := by
  refine eq_top_iff.2 fun p _ ↦ ⟨isEmptyElim, fun e ↦ ?_⟩
  rw [Subsingleton.elim e (Equiv.refl K), renameEquiv_refl]
  rfl

/-- A single variable is not invariant. -/
theorem X_notMem_signedPermInvariants [Nontrivial R] (i : K) :
    X i ∉ signedPermInvariants R K := by
  intro h
  have := h.1 i
  rw [invertVar_X_self, val_inv_unitX, X_def, AddMonoidAlgebra.single_left_inj one_ne_zero] at this
  simpa using DFunLike.congr_fun this i

/-! ### Coefficients of polynomials in the `X i + (X i)⁻¹` -/

open Classical in
/-- The leading-coefficient computation behind everything below: among exponents `a` of total
absolute value at least `∑ b i`, the only monomials of `∏ i, (X i + (X i)⁻¹) ^ b i` are those with
`|a i| = b i` for all `i`, and they have coefficient one. -/
private theorem coeff_aeval_reciprocalSum_monomial (b : K →₀ ℕ) : ∀ a : K →₀ ℤ,
    b.degree ≤ (a.mapRange Int.natAbs Int.natAbs_zero).degree →
    (MvPolynomial.aeval (reciprocalSum (R := R)) (MvPolynomial.monomial b (1 : R))).coeff a =
      if a.mapRange Int.natAbs Int.natAbs_zero = b then 1 else 0 := by
  induction b using Finsupp.induction_add_single_one with
  | zero =>
    intro a _
    have h : a.mapRange Int.natAbs Int.natAbs_zero = 0 ↔ a = 0 := by simp [DFunLike.ext_iff]
    rw [MvPolynomial.monomial_zero', map_one, map_one, one_def, coeff_single,
      Finsupp.single_apply]
    simp only [h]
  | add_single_one i b ih =>
    intro a ha
    rw [map_add, Finsupp.degree_single] at ha
    rw [show MvPolynomial.monomial (b + Finsupp.single i 1) (1 : R) =
        MvPolynomial.monomial b 1 * MvPolynomial.X i by simp [MvPolynomial.X], map_mul,
      MvPolynomial.aeval_X, coeff_mul_reciprocalSum]
    -- Of the two exponents `a ∓ eᵢ`, one moves away from zero and is too large to contribute.
    have big (c : K →₀ ℤ) (h : c.mapRange Int.natAbs Int.natAbs_zero =
        a.mapRange Int.natAbs Int.natAbs_zero + Finsupp.single i 1) :
        (MvPolynomial.aeval (reciprocalSum (R := R))
          (MvPolynomial.monomial b (1 : R))).coeff c = 0 := by
      have hc := congrArg Finsupp.degree h
      rw [map_add, Finsupp.degree_single] at hc
      rw [ih c (by omega), ite_eq_right]
      rintro rfl
      omega
    have small (c : K →₀ ℤ) (h : a.mapRange Int.natAbs Int.natAbs_zero =
        c.mapRange Int.natAbs Int.natAbs_zero + Finsupp.single i 1) :
        (MvPolynomial.aeval (reciprocalSum (R := R))
          (MvPolynomial.monomial b (1 : R))).coeff c =
            if a.mapRange Int.natAbs Int.natAbs_zero = b + Finsupp.single i 1 then 1 else 0 := by
      have hc := congrArg Finsupp.degree h
      rw [map_add, Finsupp.degree_single] at hc
      rw [ih c (by omega), h]
      simp only [add_left_inj]
    obtain h | h | h := lt_trichotomy (a i) 0
    · rw [big (a - Finsupp.single i 1) (by simpa using Finsupp.mapRange_natAbs_sub_single h.le 1),
        zero_add, small]
      have := Finsupp.mapRange_natAbs_sub_single (a := a + Finsupp.single i 1) (i := i)
        (by simpa using Int.add_one_le_iff.2 h) 1
      rwa [Nat.cast_one, add_sub_cancel_right] at this
    · rw [big (a - Finsupp.single i 1) (by simpa using Finsupp.mapRange_natAbs_sub_single h.le 1),
        big (a + Finsupp.single i 1) (by simpa using Finsupp.mapRange_natAbs_add_single h.ge 1),
        ite_eq_right, add_zero]
      intro h'
      simpa [h] using DFunLike.congr_fun h' i
    · rw [big (a + Finsupp.single i 1) (by simpa using Finsupp.mapRange_natAbs_add_single h.le 1),
        add_zero, small]
      have := Finsupp.mapRange_natAbs_add_single (a := a - Finsupp.single i 1) (i := i)
        (by simpa using Int.add_one_le_iff.2 h) 1
      rwa [Nat.cast_one, sub_add_cancel] at this

/-- At an exponent `a` of total absolute value at least the total degree of `q`, the coefficient of
`q(X i + (X i)⁻¹)` is the coefficient of `q` at the absolute value of `a`. -/
private theorem coeff_aeval_reciprocalSum (q : MvPolynomial K R) (a : K →₀ ℤ)
    (h : ∀ b ∈ q.support, b.degree ≤ (a.mapRange Int.natAbs Int.natAbs_zero).degree) :
    (MvPolynomial.aeval (reciprocalSum (R := R)) q).coeff a =
      q.coeff (a.mapRange Int.natAbs Int.natAbs_zero) := by
  classical
  have hq (b : K →₀ ℕ) (hb : b ∈ q.support) :
      (MvPolynomial.aeval (reciprocalSum (R := R))
        (MvPolynomial.monomial b (q.coeff b))).coeff a =
      if b = a.mapRange Int.natAbs Int.natAbs_zero then q.coeff b else 0 := by
    rw [← mul_one (q.coeff b), ← smul_eq_mul, ← MvPolynomial.smul_monomial, map_smul,
      coeff_smul_apply, coeff_aeval_reciprocalSum_monomial b a (h b hb)]
    simp [eq_comm]
  conv_lhs => rw [q.as_sum, map_sum, coeff_sum, sum_apply]
  rw [Finset.sum_congr rfl hq, Finset.sum_ite_eq']
  simp [eq_comm]

open scoped Classical in
/-- A Laurent polynomial fixed by all inversions of variables has the same coefficient at an
exponent and at its coordinatewise absolute value. -/
private theorem coeff_natCast_natAbs {p : LaurentRing R K} (hp : ∀ i, invertVar R i p = p)
    (a : K →₀ ℤ) : p.coeff ((a.mapRange Int.natAbs Int.natAbs_zero).mapRange Nat.cast
      Nat.cast_zero) = p.coeff a := by
  -- Induct on a finite set of coordinates outside which `a` is nonnegative.
  suffices H : ∀ (s : Finset K) (a : K →₀ ℤ), (∀ i ∉ s, 0 ≤ a i) →
      p.coeff ((a.mapRange Int.natAbs Int.natAbs_zero).mapRange Nat.cast Nat.cast_zero) =
        p.coeff a from
    H a.support a fun i hi ↦ by simp [Finsupp.notMem_support_iff.1 hi]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    congr 1
    ext i
    simpa using ha i
  | insert i s _ ih =>
    intro a ha
    obtain h | h := le_total 0 (a i)
    · refine ih a fun j hj ↦ ?_
      obtain rfl | hji := eq_or_ne j i
      exacts [h, ha j (by simp [hj, hji])]
    · have habs : (Finsupp.signReversal ℤ {i} a).mapRange Int.natAbs Int.natAbs_zero =
          a.mapRange Int.natAbs Int.natAbs_zero := by
        ext j
        obtain rfl | hji := eq_or_ne j i <;> simp [*]
      rw [← habs, ih (Finsupp.signReversal ℤ {i} a) fun j hj ↦ ?_, ← coeff_invertVar, hp]
      obtain rfl | hji := eq_or_ne j i
      · simpa using h
      · simpa [hji] using ha j (by simp [hj, hji])

end CommSemiring

section CommRing

variable [CommRing R]

/-- The elements `X i + (X i)⁻¹` are algebraically independent. -/
theorem aeval_reciprocalSum_injective : Function.Injective
    (MvPolynomial.aeval (reciprocalSum (R := R)) : MvPolynomial K R →ₐ[R] LaurentRing R K) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  by_contra hne
  obtain ⟨b, hb, hmax⟩ := q.support.exists_max_image Finsupp.degree
    (MvPolynomial.support_nonempty.2 hne)
  have := coeff_aeval_reciprocalSum q (b.mapRange Nat.cast Nat.cast_zero)
    (by rwa [Finsupp.mapRange_natAbs_mapRange_natCast])
  rw [hq, Finsupp.mapRange_natAbs_mapRange_natCast] at this
  exact MvPolynomial.mem_support_iff.1 hb (by simpa using this.symm)

/-- A polynomial in the elements `X j + (X j)⁻¹` is fixed by the inversion of each variable. -/
private theorem invertVar_of_mem_range (i : K) {p : LaurentRing R K}
    (hp : p ∈ (MvPolynomial.aeval (R := R) (reciprocalSum (R := R) (K := K))).range) :
    invertVar R i p = p := by
  obtain ⟨q, rfl⟩ := hp
  have h : ((invertVar R i).toAlgHom).comp (MvPolynomial.aeval (reciprocalSum (K := K))) =
      MvPolynomial.aeval reciprocalSum := MvPolynomial.algHom_ext fun j ↦ by simp
  exact DFunLike.congr_fun h q

/-- **Invariants of the inversions of the variables**: a Laurent polynomial is a polynomial in the
elements `X i + (X i)⁻¹` exactly when it is fixed by the inversion of each variable. -/
theorem mem_range_aeval_reciprocalSum_iff {p : LaurentRing R K} :
    p ∈ (MvPolynomial.aeval (R := R) (reciprocalSum (R := R) (K := K))).range ↔
      ∀ i, invertVar R i p = p := by
  refine ⟨fun hp i ↦ invertVar_of_mem_range i hp, fun hp ↦ ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, ∀ a ∈ p.coeff.support,
        (a.mapRange Int.natAbs Int.natAbs_zero).degree < n :=
      ⟨_, fun a ha ↦ Nat.lt_succ_of_le (Finset.le_sup
        (f := fun a ↦ (a.mapRange Int.natAbs Int.natAbs_zero).degree) ha)⟩
    induction n generalizing p with
    | zero =>
      have : p = 0 := by
        ext a
        by_contra h
        simpa using hn a (by simpa using h)
      exact this ▸ zero_mem _
    | succ n ih =>
      -- Subtract the combination of products of the `X i + (X i)⁻¹` with the same leading terms.
      -- Its coefficients are those of `p` at the natural exponents.
      let q : MvPolynomial K R := AddMonoidAlgebra.comapDomain
        (Finsupp.mapRange Nat.cast Nat.cast_zero : (K →₀ ℕ) → K →₀ ℤ)
        (Finsupp.mapRange_injective _ _ Nat.cast_injective) p
      have hqc (b : K →₀ ℕ) : q.coeff b = p.coeff (b.mapRange Nat.cast Nat.cast_zero) := by
        rw [coeff_comapDomain, Finsupp.comapDomain_apply]
      have hq (a : K →₀ ℤ) : q.coeff (a.mapRange Int.natAbs Int.natAbs_zero) = p.coeff a := by
        rw [hqc, coeff_natCast_natAbs hp]
      have hqs (b : K →₀ ℕ) (hb : b ∈ q.support) : b.degree < n + 1 := by
        rw [MvPolynomial.mem_support_iff, hqc, ← Finsupp.mem_support_iff] at hb
        simpa only [Finsupp.mapRange_natAbs_mapRange_natCast] using hn _ hb
      have hinv : MvPolynomial.aeval (reciprocalSum (R := R)) q ∈
          (MvPolynomial.aeval (R := R) (reciprocalSum (R := R) (K := K))).range := ⟨q, rfl⟩
      rw [← sub_add_cancel p (MvPolynomial.aeval (reciprocalSum (R := R)) q)]
      refine add_mem (ih (fun i ↦ ?_) fun a ha ↦ ?_) hinv
      · rw [map_sub, hp, invertVar_of_mem_range i hinv]
      · by_contra! h
        refine Finsupp.mem_support_iff.1 ha ?_
        rw [coeff_sub_apply, coeff_aeval_reciprocalSum q a fun b hb ↦ ?_, hq, sub_self]
        have := hqs b hb
        omega

/-- A polynomial in the elements `X i + (X i)⁻¹` is invariant under signed permutations exactly when
the polynomial is symmetric. -/
theorem aeval_reciprocalSum_mem_signedPermInvariants_iff {q : MvPolynomial K R} :
    MvPolynomial.aeval reciprocalSum q ∈ signedPermInvariants R K ↔ q.IsSymmetric := by
  have h (e : Equiv.Perm K) : renameEquiv R e (MvPolynomial.aeval reciprocalSum q) =
      MvPolynomial.aeval reciprocalSum (MvPolynomial.rename e q) := by
    have h : ((renameEquiv R e).toAlgHom).comp (MvPolynomial.aeval reciprocalSum) =
        (MvPolynomial.aeval reciprocalSum).comp (MvPolynomial.rename e) :=
      MvPolynomial.algHom_ext fun j ↦ by simp
    exact DFunLike.congr_fun h q
  simp only [mem_signedPermInvariants, h, aeval_reciprocalSum_injective.eq_iff]
  exact and_iff_right fun i ↦ invertVar_of_mem_range i ⟨q, rfl⟩

variable (R K) in
/-- **The invariants of the signed permutations are the symmetric polynomials in the elements
`X i + (X i)⁻¹`.** -/
def symmetricEquivSignedPermInvariants :
    MvPolynomial.symmetricSubalgebra K R ≃ₐ[R] signedPermInvariants R K :=
  .ofBijective (((MvPolynomial.aeval reciprocalSum).comp
      (MvPolynomial.symmetricSubalgebra K R).val).codRestrict _ fun q ↦
        aeval_reciprocalSum_mem_signedPermInvariants_iff.2 q.property) <| by
    refine ⟨fun p q h ↦ Subtype.ext (aeval_reciprocalSum_injective congr(($h : LaurentRing R K))),
      fun p ↦ ?_⟩
    obtain ⟨q, hq⟩ := mem_range_aeval_reciprocalSum_iff.2 (mem_signedPermInvariants.1 p.property).1
    exact ⟨⟨q, aeval_reciprocalSum_mem_signedPermInvariants_iff.1 (hq ▸ p.property)⟩,
      Subtype.ext hq⟩

/-- The isomorphism evaluates a symmetric polynomial at the elements `X i + (X i)⁻¹`. -/
@[simp]
theorem coe_symmetricEquivSignedPermInvariants_apply (q : MvPolynomial.symmetricSubalgebra K R) :
    (symmetricEquivSignedPermInvariants R K q : LaurentRing R K) =
      MvPolynomial.aeval reciprocalSum (q : MvPolynomial K R) :=
  (rfl)

variable (R) in
/-- **The invariants of the signed permutations of `n` variables are a polynomial ring** in the `n`
elementary symmetric functions of the elements `X i + (X i)⁻¹`. -/
def esymmEquivSignedPermInvariants [Fintype K] {n : ℕ} (hn : Fintype.card K = n) :
    MvPolynomial (Fin n) R ≃ₐ[R] signedPermInvariants R K :=
  (MvPolynomial.esymmAlgEquiv K R hn).trans (symmetricEquivSignedPermInvariants R K)

/-- The `i`-th variable goes to the elementary symmetric function of degree `i + 1`. -/
@[simp]
theorem coe_esymmEquivSignedPermInvariants_X [Fintype K] {n : ℕ} (hn : Fintype.card K = n)
    (i : Fin n) : (esymmEquivSignedPermInvariants R hn (MvPolynomial.X i) : LaurentRing R K) =
      MvPolynomial.aeval reciprocalSum (MvPolynomial.esymm K R (i + 1)) := by
  rw [esymmEquivSignedPermInvariants, AlgEquiv.trans_apply,
    coe_symmetricEquivSignedPermInvariants_apply, MvPolynomial.esymmAlgEquiv_apply,
    MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_X]

end CommRing
end TauCeti.LaurentRing
