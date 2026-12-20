/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Elimination
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Spanning
public import TauCeti.KnotTheory.Foam.CircleAlgebra.Specialization
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.PerfectPairing
public import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Transport
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Tactic.Ring

/-!
# One-labelled equivariant circle algebras

The one-labelled circle at rank `N > 0` is the quotient by the monic polynomial
`x^N - e₁ x^(N-1) + ⋯ + (-1)^N e_N`. Its powers through `x^(N-1)` form a basis
over the full equivariant coefficient ring, and coincide with the prescribed rectangular
Schur classes. Extracting the last coordinate and multiplying by a unit `σ` gives the
normalized perfect sphere trace over arbitrary commutative rings. These bases and
pairings supply the algebraic circle decomposition, without a separability assumption.

The Chern presentation follows H. Wu, *Equivariant colored sl(N)-homology for links*,
arXiv:1002.2662v2, §2.3. The coefficient trace uses the monic-quotient pairing from
`TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot.PerfectPairing`.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial
open scoped Polynomial TensorProduct

variable (R : Type*) [CommRing R] (N : ℕ)

private def partialPolynomial : ℕ → Polynomial (MvPolynomial (Fin N) R)
  | 0 => 1
  | n + 1 => Polynomial.X * partialPolynomial n +
      Polynomial.C ((-1) ^ (n + 1) * (chernPolynomial (X : Fin N → MvPolynomial _ R)).coeff (n + 1))

private theorem partialPolynomial_monic (n : ℕ) : (partialPolynomial R N n).Monic := by
  nontriviality R
  induction n with
  | zero => exact Polynomial.monic_one
  | succ n ih =>
    apply (Polynomial.monic_X.mul ih).add_of_left
    apply Polynomial.degree_C_le.trans_lt
    exact Polynomial.natDegree_pos_iff_degree_pos.mp (by
      rw [Polynomial.natDegree_X_mul ih.ne_zero]; omega)

private theorem partialPolynomial_natDegree [Nontrivial R] (n : ℕ) :
    (partialPolynomial R N n).natDegree = n := by
  induction n with
  | zero => simp [partialPolynomial]
  | succ n ih =>
    rw [partialPolynomial, Polynomial.natDegree_add_C,
      Polynomial.natDegree_X_mul (partialPolynomial_monic R N n).ne_zero, ih]

private theorem complementaryCoefficient_single_succ (n : ℕ) :
    complementaryCoefficient R N 1 (n + 1) =
      (chernPolynomial (fun i : Fin N ↦ (C (X i) : DecorationPolynomial R N 1))).coeff (n + 1) -
        X 0 * complementaryCoefficient R N 1 n := by
  rw [complementaryCoefficient_succ]
  congr 1
  rw [Finset.sum_eq_single (0, n)]
  · have hc : (chernPolynomial (X : Fin 1 → DecorationPolynomial R N 1)).coeff 1 = X 0 :=
      chernPolynomial_coeff_succ _ (0 : Fin 1)
    simp only [zero_add, hc]
  · intro ij hij hne
    have hij' : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    have hi0 : ij.1 ≠ 0 := by
      intro h
      apply hne
      exact Prod.ext h (by omega)
    have hi : 1 < ij.1 + 1 := by omega
    rw [chernPolynomial_coeff_eq_zero _ hi, zero_mul]
  · simp

private theorem unique_complementaryCoefficient (n : ℕ) :
    uniqueAlgEquiv (MvPolynomial (Fin N) R) (Fin 1) (complementaryCoefficient R N 1 n) =
      Polynomial.C ((-1) ^ n) * partialPolynomial R N n := by
  induction n with
  | zero => simp [partialPolynomial]
  | succ n ih =>
    rw [complementaryCoefficient_single_succ, map_sub, map_mul, ih]
    have hc := (uniqueAlgEquiv (MvPolynomial (Fin N) R) (Fin 1)).toRingHom.map_chernPolynomial
      (fun i : Fin N ↦ (C (X i) : DecorationPolynomial R N 1))
    have hc' := congrArg (fun p ↦ p.coeff (n + 1)) hc
    simp only [Polynomial.coeff_map, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, AlgEquiv.coe_toRingEquiv] at hc'
    rw [hc']
    have he := Polynomial.C.map_chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)
    simp only [uniqueAlgEquiv_apply, eval₂_C, eval₂_X]
    rw [← he, Polynomial.coeff_map]
    simp only [partialPolynomial, map_mul, map_pow, map_neg, map_one,
      pow_succ]
    have hs : (-1 : Polynomial (MvPolynomial (Fin N) R)) ^ n * (-1) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    ring_nf at hs ⊢
    simp_all only [mul_one]

private theorem partialPolynomial_coeff (n i : ℕ) (hi : i ≤ n) :
    (partialPolynomial R N n).coeff i = (-1) ^ (n - i) *
      (chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)).coeff (n - i) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [partialPolynomial]
  | succ n ih =>
    cases i with
    | zero =>
      rw [partialPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
        Polynomial.coeff_C_zero, zero_add, Nat.sub_zero]
    | succ i =>
      simpa only [partialPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_C, Nat.succ_ne_zero, ite_false, add_zero, Nat.succ_sub_succ_eq_sub]
        using ih i (by omega)

/-- The monic characteristic polynomial with equivariant elementary coefficients.
It is `x^N - e₁ x^(N-1) + ⋯ + (-1)^N e_N`. -/
def singleLabelPolynomial : Polynomial (MvPolynomial (Fin N) R) := partialPolynomial R N N

/-- The characteristic polynomial is monic over every commutative coefficient ring. -/
theorem singleLabelPolynomial_monic : (singleLabelPolynomial R N).Monic :=
  partialPolynomial_monic R N N

/-- Over a nonzero base ring, the characteristic polynomial has degree `N`. -/
@[simp] theorem singleLabelPolynomial_natDegree [Nontrivial R] :
    (singleLabelPolynomial R N).natDegree = N := partialPolynomial_natDegree R N N

/-- The coefficient of `x^i` is the signed equivariant elementary coefficient `e_(N-i)`;
coefficient `e₀` is one. -/
theorem singleLabelPolynomial_coeff (i : ℕ) (hi : i ≤ N) :
    (singleLabelPolynomial R N).coeff i = (-1) ^ (N - i) *
      (chernPolynomial (X : Fin N → MvPolynomial (Fin N) R)).coeff (N - i) :=
  partialPolynomial_coeff R N N i hi

/-- The coefficient of `X ^ (N - (i + 1))` in `singleLabelPolynomial R N` is
`(-1) ^ (i + 1) * e_{i+1}`. -/
@[simp] theorem singleLabelPolynomial_coeff_sub (i : Fin N) :
    (singleLabelPolynomial R N).coeff (N - (i.val + 1)) =
      (-1) ^ (i.val + 1) * MvPolynomial.X i := by
  rw [singleLabelPolynomial_coeff R N (N - (i.val + 1)) (Nat.sub_le _ _)]
  have hsub : N - (N - (i.val + 1)) = i.val + 1 := by omega
  rw [hsub, chernPolynomial_coeff_succ]

/-- The degree-`N` coefficient of `singleLabelPolynomial R N` is `1`. -/
@[simp] theorem singleLabelPolynomial_coeff_self :
    (singleLabelPolynomial R N).coeff N = 1 := by
  rw [singleLabelPolynomial_coeff R N N le_rfl, Nat.sub_self, pow_zero, one_mul,
    chernPolynomial_coeff_zero]

/-- All coefficients of `singleLabelPolynomial R N` above degree `N` vanish. -/
theorem singleLabelPolynomial_coeff_of_gt {i : ℕ} (hi : N < i) :
    (singleLabelPolynomial R N).coeff i = 0 := by
  nontriviality R
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (by rwa [singleLabelPolynomial_natDegree R N])

/-- Mapping `singleLabelPolynomial R N` along a ring homomorphism `φ` yields `Q` whenever `Q`
has coefficient `1` in degree `N`, vanishes above degree `N`, and satisfies
`φ (X i) = (-1) ^ (i + 1) * Q.coeff (N - (i + 1))` for all `i : Fin N`. -/
theorem map_singleLabelPolynomial_eq {S : Type*} [CommRing S]
    (φ : MvPolynomial (Fin N) R →+* S) {Q : S[X]}
    (h1 : Q.coeff N = 1) (h0 : ∀ k, N < k → Q.coeff k = 0)
    (h : ∀ i : Fin N, φ (MvPolynomial.X i) = (-1) ^ (i.val + 1) * Q.coeff (N - (i.val + 1))) :
    (singleLabelPolynomial R N).map φ = Q := by
  ext k
  rw [Polynomial.coeff_map]
  by_cases hk : k < N
  · let j : Fin N := ⟨N - 1 - k, by omega⟩
    have hj : N - (j.val + 1) = k := by dsimp [j]; omega
    rw [← hj, singleLabelPolynomial_coeff_sub, map_mul, map_pow, map_neg, map_one, h j,
      ← mul_assoc, ← mul_pow]
    simp
  · by_cases hkn : k = N
    · subst hkn; rw [singleLabelPolynomial_coeff_self, map_one, h1]
    · rw [singleLabelPolynomial_coeff_of_gt R N (by omega), map_zero, h0 k (by omega)]

/-- The universal circle polynomial as a `Polynomial.MonicDegreeEq`. -/
def singleLabelMonic : Polynomial.MonicDegreeEq (MvPolynomial (Fin N) R) N :=
  ⟨singleLabelPolynomial R N, singleLabelPolynomial_coeff_self R N,
    fun _ hi ↦ singleLabelPolynomial_coeff_of_gt R N hi⟩

/-- The underlying polynomial of `singleLabelMonic` is `singleLabelPolynomial`. -/
@[simp] theorem singleLabelMonic_val :
    (singleLabelMonic R N).val = singleLabelPolynomial R N := (rfl)

/-- The explicit sum presentation `X^N + ∑ i : Fin N, (-1)^(i+1) e_{i+1} X^(N-(i+1))` of the
universal circle polynomial `singleLabelPolynomial R N`. -/
theorem singleLabelPolynomial_eq_sum :
    singleLabelPolynomial R N =
      Polynomial.X ^ N +
        ∑ i : Fin N, Polynomial.C ((-1) ^ (i.val + 1) * MvPolynomial.X i) *
          Polynomial.X ^ (N - (i.val + 1)) := by
  rw [← @Polynomial.map_id _ _ (singleLabelPolynomial R N)]
  refine map_singleLabelPolynomial_eq R N (RingHom.id _) ?_ ?_ ?_
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_left rfl, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero],
      add_zero]
  · intro k hk
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_eq_right hk.ne', zero_add,
      Polynomial.finsetSum_coeff, Finset.sum_eq_zero fun i _ ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]]
  · intro i
    rw [RingHom.id_apply, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      ite_eq_right (by omega : N - (i.val + 1) ≠ N), zero_add, Polynomial.finsetSum_coeff,
      Finset.sum_eq_single i]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one,
        ← mul_assoc, ← mul_pow]
      simp
    · intro j _ hji
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right (fun h ↦ hji (Fin.ext (by omega))), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Mapping coefficients of the universal circle polynomial along `MvPolynomial.map f` yields the
universal circle polynomial over the target ring. -/
@[simp] theorem map_map_singleLabelPolynomial {S : Type*} [CommRing S] (f : R →+* S) :
    (singleLabelPolynomial R N).map (MvPolynomial.map f) = singleLabelPolynomial S N := by
  simp only [singleLabelPolynomial_eq_sum, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_neg, Polynomial.map_one, map_mul, map_pow, map_neg, map_one,
    MvPolynomial.map_X]

/-- At rank `N = 1`, the universal circle polynomial is `X - e₁`. -/
theorem singleLabelPolynomial_one :
    singleLabelPolynomial R 1 = Polynomial.X - Polynomial.C (MvPolynomial.X 0) := by
  rw [singleLabelPolynomial_eq_sum]
  simp [sub_eq_add_neg]

/-- At rank `N = 2`, the universal circle polynomial is `X^2 - e₁ X + e₂`. -/
theorem singleLabelPolynomial_two :
    singleLabelPolynomial R 2 =
      Polynomial.X ^ 2 - Polynomial.C (MvPolynomial.X 0) * Polynomial.X +
        Polynomial.C (MvPolynomial.X 1) := by
  rw [singleLabelPolynomial_eq_sum, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub, pow_one, neg_one_sq,
    one_mul, neg_mul, map_neg]
  ring

private theorem unique_decorationRelation (hN : 0 < N) :
    uniqueAlgEquiv (MvPolynomial (Fin N) R) (Fin 1) (decorationRelation R N 1 0) =
      Polynomial.C ((-1) ^ (N + 1)) * singleLabelPolynomial R N := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hrel : decorationRelation R (n + 1) 1 0 =
      -complementaryCoefficient R (n + 1) 1 (n + 1) := by
    have hc : chernPolynomial (X : Fin 1 → DecorationPolynomial R (n + 1) 1) =
        1 + Polynomial.C (X 0) * Polynomial.X := chernPolynomial_fin_one _
    have hb : (chernPolynomial (fun j : Fin n ↦
        complementaryCoefficient R (n + 1) 1 (j.val + 1))).coeff n =
        complementaryCoefficient R (n + 1) 1 n := by
      cases n with
      | zero => simp
      | succ n => exact chernPolynomial_coeff_succ _ ⟨n, by omega⟩
    rw [decorationRelation_def]
    simp only [Nat.succ_sub_one, Fin.val_zero, Nat.add_zero]
    rw [hc, add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hb,
      chernPolynomial_coeff_eq_zero _ (by omega : n < n + 1), zero_add,
      complementaryCoefficient_single_succ]
    ring
  rw [hrel, map_neg, unique_complementaryCoefficient]
  simp only [singleLabelPolynomial, pow_succ, map_mul, map_neg, map_one]
  ring

private theorem map_decorationIdeal_single (hN : 0 < N) :
    Ideal.map (uniqueAlgEquiv (MvPolynomial (Fin N) R) (Fin 1)).toRingEquiv.toRingHom
      (decorationIdeal R N 1) = Ideal.span {singleLabelPolynomial R N} := by
  have hi : decorationIdeal R N 1 = Ideal.span {decorationRelation R N 1 0} := by
    apply le_antisymm
    · apply (decorationIdeal_le_iff R N 1 _).mpr
      intro r
      have : r = 0 := Subsingleton.elim _ _
      subst r
      exact Ideal.subset_span (Set.mem_singleton _)
    · apply Ideal.span_le.mpr
      rw [Set.singleton_subset_iff]
      exact (decorationIdeal_le_iff R N 1 _).mp le_rfl 0
  rw [hi, Ideal.map_span, Set.image_singleton]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toRingEquiv]
  rw [unique_decorationRelation R N hN]
  exact Ideal.span_singleton_mul_left_unit
    ((isUnit_one.neg.pow (N + 1)).map Polynomial.C) _

/-- The one-labelled Chern presentation is the monic characteristic-polynomial quotient,
with its full equivariant coefficient action. -/
def singleLabelEquiv (hN : 0 < N) :
    CircleAlgebra R N 1 ≃ₐ[MvPolynomial (Fin N) R] AdjoinRoot (singleLabelPolynomial R N) :=
  (decorationEquiv R N 1 (by omega)).symm.trans
    (Ideal.quotientEquivAlg (decorationIdeal R N 1) _
      (uniqueAlgEquiv (MvPolynomial (Fin N) R) (Fin 1))
      (map_decorationIdeal_single R N hN).symm)

/-- The first Chern class maps to the distinguished root of the characteristic polynomial. -/
@[simp] theorem singleLabelEquiv_c (hN : 0 < N) :
    singleLabelEquiv R N hN (c 0) = AdjoinRoot.root (singleLabelPolynomial R N) := by
  -- Normalize the coefficient-ring coercions in the two quotient presentations.
  dsimp only [singleLabelEquiv]
  erw [AlgEquiv.trans_apply, decorationEquiv_symm_c,
    Ideal.quotientEquivAlg_mk]
  simp only [uniqueAlgEquiv_apply, eval₂_X]
  exact AdjoinRoot.mk_X

/-- The inverse quotient comparison sends its distinguished root to the first Chern class. -/
@[simp] theorem singleLabelEquiv_symm_root (hN : 0 < N) :
    (singleLabelEquiv R N hN).symm (AdjoinRoot.root (singleLabelPolynomial R N)) = c 0 := by
  apply (singleLabelEquiv R N hN).injective
  simp

/-- For `N > 0`, the specialized `1`-labelled circle algebra is canonically isomorphic to
`AdjoinRoot` of the specialized circle polynomial, sending `c 0` to `AdjoinRoot.root`. -/
def Specialization.singleLabelEquiv (S : Type*) [CommRing S] (hN : 0 < N)
    [Algebra (MvPolynomial (Fin N) R) S] :
    Specialization 1
        (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (MvPolynomial.X i)) ≃ₐ[S]
      AdjoinRoot ((singleLabelPolynomial R N).map (algebraMap (MvPolynomial (Fin N) R) S)) :=
  (baseChangeEquiv (R := R) (S := S) (N := N) (a := 1)).symm.trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl (CircleAlgebra.singleLabelEquiv R N hN)).trans <|
      AdjoinRoot.algebraTensorAlgEquiv S (singleLabelPolynomial R N)

/-- `Specialization.singleLabelEquiv` sends the Chern class `c 0` to the root of the specialized
circle polynomial. -/
@[simp] theorem Specialization.singleLabelEquiv_c (S : Type*) [CommRing S] (hN : 0 < N)
    [Algebra (MvPolynomial (Fin N) R) S] :
    Specialization.singleLabelEquiv R N S hN
        (Specialization.c 1
          (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (MvPolynomial.X i)) 0) =
      AdjoinRoot.root
        ((singleLabelPolynomial R N).map (algebraMap (MvPolynomial (Fin N) R) S)) := by
  rw [← baseChangeEquiv_tmul_c (R := R) (S := S) (N := N) (a := 1) 0,
    Specialization.singleLabelEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply]
  simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq, CircleAlgebra.singleLabelEquiv_c,
    AdjoinRoot.algebraTensorAlgEquiv_one_tmul_root]

/-- At rank `N = 1`, the universal `1`-labelled circle algebra is canonically isomorphic to the
coefficient ring `Λ₁ = R[e₁]`, sending `c 0` to `e₁`. -/
def rankOneEquiv :
    CircleAlgebra R 1 1 ≃ₐ[MvPolynomial (Fin 1) R] MvPolynomial (Fin 1) R :=
  (Algebra.TensorProduct.lid (MvPolynomial (Fin 1) R) (CircleAlgebra R 1 1)).symm.trans <|
    (baseChangeEquiv (R := R) (S := MvPolynomial (Fin 1) R) (N := 1) (a := 1)).trans
      (Specialization.rankOneEquiv
        (fun i : Fin 1 ↦ algebraMap (MvPolynomial (Fin 1) R) (MvPolynomial (Fin 1) R) (X i)))

/-- `rankOneEquiv` sends `c 0` to `e₁`. -/
@[simp] theorem rankOneEquiv_c :
    rankOneEquiv R (c 0) = MvPolynomial.X 0 := by
  rw [rankOneEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    Algebra.TensorProduct.lid_symm_apply, baseChangeEquiv_tmul_c,
    Specialization.rankOneEquiv_c]
  simp

private def singleLabelPowerBasis [Nontrivial R] (hN : 0 < N) :
    Module.Basis (Fin N) (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
  ((AdjoinRoot.powerBasis' (singleLabelPolynomial_monic R N)).basis.reindex
    (finCongr (singleLabelPolynomial_natDegree R N))).map
      (singleLabelEquiv R N hN).symm.toLinearEquiv

private theorem singleLabelPowerBasis_apply [Nontrivial R] (hN : 0 < N) (i : Fin N) :
    singleLabelPowerBasis R N hN i = (c (R := R) (N := N) (a := 1) 0) ^ i.val := by
  simp [singleLabelPowerBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    (AdjoinRoot.powerBasis' (singleLabelPolynomial_monic R N)).basis_eq_pow]
  -- Reindexing by equality of the bounds preserves the natural-number exponent.
  rfl

private theorem singleLabel_linearIndependent (hN : 0 < N) :
    LinearIndependent (MvPolynomial (Fin N) R)
      (fun i : Fin N ↦ (c (R := R) (N := N) (a := 1) 0) ^ i.val) := by
  nontriviality R
  exact (funext (singleLabelPowerBasis_apply R N hN)) ▸
    (singleLabelPowerBasis R N hN).linearIndependent

private theorem singleLabel_span (hN : 0 < N) :
    Submodule.span (MvPolynomial (Fin N) R)
      (Set.range fun i : Fin N ↦ (c (R := R) (N := N) (a := 1) 0) ^ i.val) = ⊤ := by
  nontriviality R
  exact (funext (singleLabelPowerBasis_apply R N hN)) ▸
    (singleLabelPowerBasis R N hN).span_eq

/-- The basis `1, c₁, …, c₁^(N-1)` of the one-labelled circle, valid over every
commutative base ring. -/
def singleLabelBasis (hN : 0 < N) :
    Module.Basis (Fin N) (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
  Module.Basis.mk (singleLabel_linearIndependent R N hN) (singleLabel_span R N hN).ge

@[simp] theorem singleLabelBasis_apply (hN : 0 < N) (i : Fin N) :
    singleLabelBasis R N hN i = (c (R := R) (N := N) (a := 1) 0) ^ i.val := by
  simp [singleLabelBasis]

/-- On a one-labelled circle, a Schur class in the rectangle is the corresponding power
of the first Chern class. -/
theorem schur_singleLabel_eq_pow (μ : YoungDiagram) (hrow : μ.colLen 0 ≤ 1)
    (hcol : μ.rowLen 0 ≤ N - 1) :
    schur R N 1 μ = (c (R := R) (N := N) (a := 1) 0) ^ μ.card := by
  have hp : diagramSchurPoly 1 R μ = (X (0 : Fin 1)) ^ μ.card := by
    simpa only [Fin.prod_univ_one, diagramSchurPoly_bot, mul_one] using
      (diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add (R := R) (N := 1)
        (μ := ⊥) (ν := μ) (c := μ.card) (by simp) hrow (by
          intro j hj
          have : j = 0 := by omega
          subst j
          simp [YoungDiagram.card_eq_rowLen_of_colLen_le_one hrow]))
  have hi : aeval (fun i : Fin 1 ↦ esymm (Fin 1) R (i.val + 1)) =
      AlgHom.id R (MvPolynomial (Fin 1) R) := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp [esymm_one]
  have h := aeval_circleSchurPolynomial (R := R) N 1 μ hcol (fun _ ↦ 0)
  rw [circleSchurPolynomial_eq_rename, aeval_rename] at h
  simp only [Function.comp_def, Sum.elim_inl, hi, AlgHom.id_apply] at h
  apply (polynomialEquiv R N 1).injective
  rw [polynomialEquiv_schur, circleSchurPolynomial_eq_rename, h, hp, map_pow,
    rename_X, map_pow, polynomialEquiv_c]

/-- The prescribed rectangular Schur classes form a basis for the one-labelled circle
at every positive rank, over the full equivariant coefficient ring. -/
def singleLabelSchurBasis (hN : 0 < N) :
    Module.Basis (Set.Iic (YoungDiagram.rect 1 (N - 1))) (MvPolynomial (Fin N) R)
      (CircleAlgebra R N 1) :=
  (singleLabelBasis R N hN).reindex ((YoungDiagram.rectOneEquivFin (N - 1)).trans
    (finCongr (Nat.sub_add_cancel (by omega : 1 ≤ N)))).symm

@[simp] theorem singleLabelSchurBasis_apply (hN : 0 < N)
    (μ : Set.Iic (YoungDiagram.rect 1 (N - 1))) :
    singleLabelSchurBasis R N hN μ = schur R N 1 μ := by
  rw [singleLabelSchurBasis, Module.Basis.reindex_apply, Equiv.symm_symm,
    singleLabelBasis_apply, schur_singleLabel_eq_pow R N μ
      (YoungDiagram.le_rect_iff.mp μ.property).1 (YoungDiagram.le_rect_iff.mp μ.property).2]
  simp only [Equiv.trans_apply, finCongr_apply_coe, YoungDiagram.rectOneEquivFin_apply_val]

/-- One-labelled equivariant circle algebras are free, including in positive characteristic. -/
instance [hN : Fact (1 ≤ N)] :
    Module.Free (MvPolynomial (Fin N) R) (CircleAlgebra R N 1) :=
  .of_basis (singleLabelBasis R N hN.out)

/-- The normalized sphere trace on a one-labelled circle. It extracts the coefficient of
`c₁^(N-1)` and multiplies it by the normalization unit `σ`. -/
def singleLabelSphereTrace (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ) :
    CircleAlgebra R N 1 →ₗ[MvPolynomial (Fin N) R] MvPolynomial (Fin N) R :=
  (σ : MvPolynomial (Fin N) R) •
    ((AdjoinRoot.lastCoeff (singleLabelPolynomial_monic R N)).comp
      (singleLabelEquiv R N hN).toLinearMap)

/-- Evaluate the normalized trace through the characteristic-polynomial quotient. -/
theorem singleLabelSphereTrace_apply (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ)
    (z : CircleAlgebra R N 1) :
    singleLabelSphereTrace R N hN σ z = (σ : MvPolynomial (Fin N) R) *
      AdjoinRoot.lastCoeff (singleLabelPolynomial_monic R N) (singleLabelEquiv R N hN z) := (rfl)

/-- The sphere trace is `σ` on the top power and zero on all lower basis powers. -/
@[simp] theorem singleLabelSphereTrace_pow (hN : 0 < N)
    (σ : (MvPolynomial (Fin N) R)ˣ) (i : Fin N) :
    singleLabelSphereTrace R N hN σ ((c (R := R) (N := N) (a := 1) 0) ^ i.val) =
      if i.val + 1 = N then (σ : MvPolynomial (Fin N) R) else 0 := by
  nontriviality R
  simp only [singleLabelSphereTrace, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgEquiv.toLinearMap_apply, map_pow, singleLabelEquiv_c]
  rw [AdjoinRoot.lastCoeff_root_pow (singleLabelPolynomial_monic R N)
    (by rw [singleLabelPolynomial_natDegree]; exact i.isLt), singleLabelPolynomial_natDegree]
  split_ifs <;> simp

/-- The sphere trace is determined by its values on the power basis. -/
theorem eq_singleLabelSphereTrace_iff (hN : 0 < N) (σ : (MvPolynomial (Fin N) R)ˣ)
    (f : CircleAlgebra R N 1 →ₗ[MvPolynomial (Fin N) R] MvPolynomial (Fin N) R) :
    f = singleLabelSphereTrace R N hN σ ↔ ∀ i : Fin N,
      f ((c (R := R) (N := N) (a := 1) 0) ^ i.val) =
        if i.val + 1 = N then (σ : MvPolynomial (Fin N) R) else 0 := by
  constructor
  · rintro rfl
    exact singleLabelSphereTrace_pow R N hN σ
  · intro h
    apply (singleLabelBasis R N hN).ext
    simpa only [singleLabelBasis_apply, singleLabelSphereTrace_pow] using h

/-- The normalized sphere pairing on the one-labelled circle is perfect over an arbitrary
commutative base ring. This is stronger than nondegeneracy over the integers. -/
instance singleLabelSphereTrace_isPerfPair (hN : 0 < N)
    (σ : (MvPolynomial (Fin N) R)ˣ) :
    ((LinearMap.mul (MvPolynomial (Fin N) R) (CircleAlgebra R N 1)).compr₂
      (singleLabelSphereTrace R N hN σ)).IsPerfPair := by
  let ε := (AdjoinRoot.lastCoeff (singleLabelPolynomial_monic R N)).comp
    (singleLabelEquiv R N hN).toLinearMap
  let p := (LinearMap.mul (MvPolynomial (Fin N) R) (CircleAlgebra R N 1)).compr₂ ε
  have : p.IsPerfPair :=
    ((AdjoinRoot.lastCoeff (singleLabelPolynomial_monic R N)).isPerfPair_mul_compr₂_comp_iff
      (singleLabelEquiv R N hN)).mpr inferInstance
  have := Module.IsReflexive.of_isPerfPair p
  apply LinearMap.IsPerfPair.of_bijective
  convert (LinearEquiv.smulOfUnit
      (M := Module.Dual (MvPolynomial (Fin N) R) (CircleAlgebra R N 1)) σ).bijective.comp
    (LinearMap.IsPerfPair.bijective_left p) using 1
  ext x y
  -- Scalar multiplication on the dual is pointwise multiplication of the trace value.
  rfl

end TauCeti.CircleAlgebra
