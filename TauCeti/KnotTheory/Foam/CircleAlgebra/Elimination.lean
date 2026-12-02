/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Eliminating the complementary Chern generators

Over the equivariant coefficient ring, the first Chern family generates the circle algebra.
The complementary classes are coefficients of the formal series `e(t)/c(t)`. Keeping its
coefficients through degree `N-a` gives an explicit polynomial expression for each `b_j`.
The remaining coefficients of `c(t)b(t)-e(t)` give a presentation using only the `c_i`.
Using Mathlib's elementary-symmetric coordinate equivalence, `decorationMap` realizes this
presentation as a surjection from the symmetric-polynomial decoration algebra, with its
kernel specified in elementary-symmetric coordinates.

All constructions work over an arbitrary commutative ring, including rings with zero divisors.
The formal inverse uses the constant coefficient one, rather than division by an equivariant
parameter. The two-family presentation follows H. Wu, *Equivariant colored sl(N)-homology
for links*, arXiv:1002.2662v2, §2.3.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial

variable (R : Type*) [CommRing R] (N a : ℕ)

/-- Polynomials in the decoration Chern classes over the full equivariant coefficient ring. -/
abbrev DecorationPolynomial := MvPolynomial (Fin a) (MvPolynomial (Fin N) R)

private def complementarySeries : PowerSeries (DecorationPolynomial R N a) :=
  PowerSeries.invOfUnit (chernPolynomial (X : Fin a → DecorationPolynomial R N a)) 1 *
    (chernPolynomial (fun i : Fin N ↦ (C (X i) : DecorationPolynomial R N a)) :
      PowerSeries (DecorationPolynomial R N a))

/-- Coefficient `n` of `e(t)/c(t)`, as a polynomial in the first Chern family and the
equivariant parameters. Coefficient zero is one. -/
def complementaryCoefficient (n : ℕ) : DecorationPolynomial R N a :=
  PowerSeries.coeff n (complementarySeries R N a)

private theorem chern_mul_complementarySeries :
    (chernPolynomial (X : Fin a → DecorationPolynomial R N a) :
      PowerSeries (DecorationPolynomial R N a)) * complementarySeries R N a =
      chernPolynomial (fun i : Fin N ↦ (C (X i) : DecorationPolynomial R N a)) := by
  simp [complementarySeries, ← mul_assoc, PowerSeries.mul_invOfUnit]

@[simp] theorem complementaryCoefficient_zero : complementaryCoefficient R N a 0 = 1 := by
  simp [complementaryCoefficient, complementarySeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Triangular recurrence for the coefficients of `e(t)/c(t)`. Every complementary
coefficient on the right has index at most `n`. -/
theorem complementaryCoefficient_succ (n : ℕ) :
    complementaryCoefficient R N a (n + 1) =
      (chernPolynomial (fun i : Fin N ↦ (C (X i) : DecorationPolynomial R N a))).coeff
        (n + 1) -
      ∑ ij ∈ Finset.antidiagonal n,
        (chernPolynomial (X : Fin a → DecorationPolynomial R N a)).coeff (ij.1 + 1) *
          complementaryCoefficient R N a ij.2 := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (chern_mul_complementarySeries R N a)
  simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Polynomial.coeff_coe, chernPolynomial_coeff_zero, one_mul] at h
  simpa only [complementaryCoefficient] using eq_sub_of_add_eq h

/-- Evaluating the complementary coefficients at a factorization recovers the coefficients
of its second factor, including its constant and out-of-range coefficients. -/
theorem aeval_complementaryCoefficient {S : Type*} [CommRing S]
    [Algebra (MvPolynomial (Fin N) R) S] (x : Fin a → S) (y : Fin (N - a) → S)
    (h : chernPolynomial x * chernPolynomial y =
      chernPolynomial (fun i : Fin N ↦ algebraMap (MvPolynomial (Fin N) R) S (X i)))
    (n : ℕ) :
    aeval x (complementaryCoefficient R N a n) = (chernPolynomial y).coeff n := by
  let f := (aeval (R := MvPolynomial (Fin N) R) x).toRingHom
  have hu : IsUnit (chernPolynomial x : PowerSeries S) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hs : PowerSeries.map f (complementarySeries R N a) = chernPolynomial y := by
    apply hu.mul_left_cancel
    have hm := congrArg (PowerSeries.map f) (chern_mul_complementarySeries R N a)
    simpa only [map_mul, ← Polynomial.polynomial_map_coe, RingHom.map_chernPolynomial,
      f, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X, aeval_C,
      ← Polynomial.coe_mul, h] using hm
  have hc := congrArg (PowerSeries.coeff n) hs
  simpa only [PowerSeries.coeff_map, Polynomial.coeff_coe, f,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, complementaryCoefficient] using hc

/-- The complementary generators are explicit polynomials in the decoration generators. -/
theorem b_eq_aeval_complementaryCoefficient (j : Fin (N - a)) :
    b (R := R) (a := a) j =
      aeval (c (R := R) (N := N)) (complementaryCoefficient R N a (j.val + 1)) := by
  have ha : a ≤ N := by have := j.isLt; omega
  simpa only [chernPolynomial_coeff_succ] using
    (aeval_complementaryCoefficient R N a c b
      ((chernPolynomial_c_mul_chernPolynomial_b (R := R) ha).trans
        (congrArg chernPolynomial (funext fun i ↦ e_def i)))
      (j.val + 1)).symm

/-- Substitution of the decoration generators onto the circle algebra is surjective.
No field, flatness or characteristic hypothesis is needed. -/
theorem surjective_aeval_c :
    Function.Surjective (aeval (R := MvPolynomial (Fin N) R)
      (c (R := R) (N := N) (a := a))) := by
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, by
      rw [aeval_C, ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by simp [hp', hq']⟩
  | mul_X p i hp =>
    obtain ⟨p', hp'⟩ := hp
    rcases i with i | j
    · exact ⟨p' * X i, by simp [hp', c_eq_mk]⟩
    · exact ⟨p' * complementaryCoefficient R N a (j.val + 1), by
        simp [hp', ← b_eq_aeval_complementaryCoefficient R N a j, b_eq_mk]⟩

/-- Coefficient-algebra maps from the circle algebra are determined by the first Chern
family alone. -/
theorem hom_ext_c {S : Type*} [CommRing S]
    [Algebra (MvPolynomial (Fin N) R) S]
    {f g : CircleAlgebra R N a →ₐ[MvPolynomial (Fin N) R] S}
    (hc : ∀ i, f (c i) = g (c i)) : f = g := by
  apply (AlgHom.cancel_right (surjective_aeval_c R N a)).mp
  ext i
  simpa using hc i

private theorem coeff_chern_complementaryCoefficient {n : ℕ} (hn : n ≤ N - a) :
    (chernPolynomial (fun j : Fin (N - a) ↦
      complementaryCoefficient R N a (j.val + 1))).coeff n =
        complementaryCoefficient R N a n := by
  cases n with
  | zero => simp
  | succ n => exact chernPolynomial_coeff_succ _ ⟨n, by omega⟩

private theorem coeff_mul_complementaryCoefficient {n : ℕ} (hn : n ≤ N - a) :
    (chernPolynomial (X : Fin a → DecorationPolynomial R N a) *
      chernPolynomial (fun j : Fin (N - a) ↦
        complementaryCoefficient R N a (j.val + 1))).coeff n =
      (chernPolynomial (fun i : Fin N ↦ (C (X i) : DecorationPolynomial R N a))).coeff n := by
  have h := congrArg (PowerSeries.coeff n) (chern_mul_complementarySeries R N a)
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe] at h
  rw [← h, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hj : ij.2 ≤ N - a := by have := Finset.mem_antidiagonal.mp hij; omega
  rw [Polynomial.coeff_coe, coeff_chern_complementaryCoefficient R N a hj]
  rfl

/-- The remaining relation in degree `N-a+r+1` after eliminating the complementary Chern
classes. There are `a` relations in the `a` decoration generators. -/
def decorationRelation (r : Fin a) : DecorationPolynomial R N a :=
  (chernPolynomial (X : Fin a → DecorationPolynomial R N a) *
    chernPolynomial (fun j : Fin (N - a) ↦
      complementaryCoefficient R N a (j.val + 1))).coeff (N - a + r.val + 1) -
    (chernPolynomial (fun i : Fin N ↦ (C (X i) : DecorationPolynomial R N a))).coeff
      (N - a + r.val + 1)

/-- The eliminated relation is a high coefficient of `c(t)b(t)-e(t)`, with the second
factor replaced by the finite complementary-coefficient family. -/
theorem decorationRelation_def (r : Fin a) :
    decorationRelation R N a r =
      (chernPolynomial (X : Fin a → DecorationPolynomial R N a) *
        chernPolynomial (fun j : Fin (N - a) ↦
          complementaryCoefficient R N a (j.val + 1))).coeff (N - a + r.val + 1) -
        (chernPolynomial (fun i : Fin N ↦ (C (X i) : DecorationPolynomial R N a))).coeff
          (N - a + r.val + 1) := (rfl)

/-- The ideal of relations for the presentation in the first Chern family alone. -/
def decorationIdeal : Ideal (DecorationPolynomial R N a) :=
  Ideal.span (Set.range (decorationRelation R N a))

/-- Containment of the eliminated ideal is equivalent to containment of its `a` relations. -/
theorem decorationIdeal_le_iff (I : Ideal (DecorationPolynomial R N a)) :
    decorationIdeal R N a ≤ I ↔ ∀ r, decorationRelation R N a r ∈ I := by
  simp only [decorationIdeal, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe]

/-- Every eliminated relation vanishes when the decoration generators are evaluated in the
circle algebra. -/
@[simp] theorem aeval_c_decorationRelation (ha : a ≤ N) (r : Fin a) :
    aeval (c (R := R) (N := N)) (decorationRelation R N a r) = 0 := by
  have hb (j : Fin (N - a)) :
      aeval (c (R := R) (N := N)) (complementaryCoefficient R N a (j.val + 1)) = b j :=
    (b_eq_aeval_complementaryCoefficient R N a j).symm
  rw [decorationRelation, map_sub, ← AlgHom.coe_toRingHom,
    RingHom.map_coeff_mul_chernPolynomial, ← Polynomial.coeff_map,
    RingHom.map_chernPolynomial]
  simp only [AlgHom.coe_toRingHom, aeval_X, hb,
    aeval_C, ← e_def]
  rw [chernPolynomial_c_mul_chernPolynomial_b ha, sub_self]

private def fromDecoration (ha : a ≤ N) :
    (DecorationPolynomial R N a ⧸ decorationIdeal R N a) →ₐ[MvPolynomial (Fin N) R]
      CircleAlgebra R N a :=
  Ideal.Quotient.liftₐ _ (aeval c) (by
    intro p hp
    apply RingHom.mem_ker.mp
    exact (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun r ↦
      RingHom.mem_ker.mpr (aeval_c_decorationRelation R N a ha r))) hp)

@[simp] private theorem fromDecoration_mk (ha : a ≤ N) (p : DecorationPolynomial R N a) :
    fromDecoration R N a ha (Ideal.Quotient.mk (decorationIdeal R N a) p) =
      aeval (c (R := R) (N := N)) p := (rfl)

private theorem decoration_factorization (ha : a ≤ N) :
    chernPolynomial (fun i : Fin a ↦
      Ideal.Quotient.mk (decorationIdeal R N a) (X i)) *
    chernPolynomial (fun j : Fin (N - a) ↦
      Ideal.Quotient.mk (decorationIdeal R N a)
        (complementaryCoefficient R N a (j.val + 1))) =
    chernPolynomial (fun i : Fin N ↦
      algebraMap (MvPolynomial (Fin N) R) _ (X i)) := by
  let q := Ideal.Quotient.mk (decorationIdeal R N a)
  ext n
  have hm := q.map_coeff_mul_chernPolynomial
    (X : Fin a → DecorationPolynomial R N a)
    (fun j : Fin (N - a) ↦ complementaryCoefficient R N a (j.val + 1)) n
  rw [← hm]
  by_cases hn : n ≤ N - a
  · rw [coeff_mul_complementaryCoefficient R N a hn,
      ← Polynomial.coeff_map, q.map_chernPolynomial]
    simp only [q, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
  · by_cases hnN : n ≤ N
    · have hr : n = N - a + (n - (N - a) - 1) + 1 := by omega
      have hrel : q (decorationRelation R N a ⟨n - (N - a) - 1, by omega⟩) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_range_self
          (⟨n - (N - a) - 1, by omega⟩ : Fin a)))
      rw [decorationRelation, ← hr, map_sub, sub_eq_zero] at hrel
      rw [hrel, ← Polynomial.coeff_map, q.map_chernPolynomial]
      simp only [q, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (Polynomial.natDegree_mul_le ..) ?_), map_zero,
        chernPolynomial_coeff_eq_zero _ (by omega)]
      exact lt_of_le_of_lt (Nat.add_le_add (natDegree_chernPolynomial_le _)
        (natDegree_chernPolynomial_le _)) (by omega)

private def toDecoration (ha : a ≤ N) : CircleAlgebra R N a →ₐ[MvPolynomial (Fin N) R]
    (DecorationPolynomial R N a ⧸ decorationIdeal R N a) :=
  lift (fun i ↦ Ideal.Quotient.mk _ (X i))
    (fun j ↦ Ideal.Quotient.mk _ (complementaryCoefficient R N a (j.val + 1)))
    (decoration_factorization R N a ha)

/-- The equivariant circle algebra has a presentation in the first Chern family alone.
The `a` relations are the high coefficients of the factorization after substituting the
coefficients of `e(t)/c(t)` for the complementary classes. -/
def decorationEquiv (ha : a ≤ N) :
    (DecorationPolynomial R N a ⧸ decorationIdeal R N a) ≃ₐ[MvPolynomial (Fin N) R]
      CircleAlgebra R N a :=
  AlgEquiv.ofAlgHom (fromDecoration R N a ha) (toDecoration R N a ha)
    (by
      apply hom_ext_c R N a (S := CircleAlgebra R N a)
        (f := (fromDecoration R N a ha).comp (toDecoration R N a ha))
        (g := AlgHom.id _ _)
      intro i
      simp [toDecoration])
    (by
      apply Ideal.Quotient.algHom_ext
      ext i
      simp [toDecoration])

/-- The presentation equivalence sends a polynomial class to its decoration action. -/
@[simp] theorem decorationEquiv_mk (ha : a ≤ N) (p : DecorationPolynomial R N a) :
    decorationEquiv R N a ha (Ideal.Quotient.mk (decorationIdeal R N a) p) =
      aeval (c (R := R) (N := N)) p := (rfl)

/-- The inverse presentation equivalence sends each first Chern class to its variable. -/
@[simp] theorem decorationEquiv_symm_c (ha : a ≤ N) (i : Fin a) :
    (decorationEquiv R N a ha).symm (c i) =
      Ideal.Quotient.mk (decorationIdeal R N a) (X i) := by
  simp [decorationEquiv, toDecoration]

/-- The inverse equivalence expresses each complementary class as its eliminated polynomial. -/
@[simp] theorem decorationEquiv_symm_b (ha : a ≤ N) (j : Fin (N - a)) :
    (decorationEquiv R N a ha).symm (b j) =
      Ideal.Quotient.mk (decorationIdeal R N a)
        (complementaryCoefficient R N a (j.val + 1)) := by
  apply (decorationEquiv R N a ha).injective
  simp [← b_eq_aeval_complementaryCoefficient R N a j]

/-- The kernel of the decoration map is exactly the eliminated ideal. -/
theorem ker_aeval_c (ha : a ≤ N) :
    RingHom.ker ((aeval (c (R := R) (N := N) (a := a)) :
      DecorationPolynomial R N a →ₐ[MvPolynomial (Fin N) R] CircleAlgebra R N a).toRingHom) =
        decorationIdeal R N a := by
  apply le_antisymm
  · intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (decorationEquiv R N a ha).injective
    simpa only [decorationEquiv_mk, map_zero, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom] using RingHom.mem_ker.mp hp
  · apply Ideal.span_le.mpr
    rintro _ ⟨r, rfl⟩
    exact aeval_c_decorationRelation R N a ha r

/-- A decoration polynomial acts by zero exactly when it belongs to the eliminated ideal. -/
-- Rewrite before descending into the evaluation, avoiding generic nontriviality searches.
@[simp↓]
theorem aeval_c_eq_zero_iff (ha : a ≤ N) (p : DecorationPolynomial R N a) :
    aeval (c (R := R) (N := N)) p = 0 ↔ p ∈ decorationIdeal R N a := by
  rw [← ker_aeval_c R N a ha, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]

/-- The symmetric-polynomial decoration action on the circle algebra. Elementary symmetric
polynomials act as the first Chern classes; equivariant parameters remain coefficients. -/
def decorationMap : symmetricSubalgebra (Fin a) (MvPolynomial (Fin N) R) →ₐ[MvPolynomial (Fin N) R]
    CircleAlgebra R N a :=
  (aeval c).comp (esymmAlgEquiv (Fin a) (MvPolynomial (Fin N) R) (by simp)).symm.toAlgHom

/-- The decoration action first expresses a symmetric polynomial in elementary coordinates. -/
theorem decorationMap_apply (p : symmetricSubalgebra (Fin a) (MvPolynomial (Fin N) R)) :
    decorationMap R N a p = aeval (c (R := R) (N := N))
      ((esymmAlgEquiv (Fin a) (MvPolynomial (Fin N) R) (by simp)).symm p) := (rfl)

/-- Elementary symmetric decorations act as the corresponding Chern generators. -/
@[simp] theorem decorationMap_esymm (i : Fin a) :
    decorationMap R N a ⟨esymm (Fin a) (MvPolynomial (Fin N) R) (i.val + 1),
      esymm_isSymmetric _ _ _⟩ = c i := by
  rw [decorationMap_apply, esymmAlgEquiv_symm_apply, aeval_X]

/-- Every circle-algebra class is represented by a symmetric-polynomial decoration. -/
theorem surjective_decorationMap : Function.Surjective (decorationMap R N a) :=
  (surjective_aeval_c R N a).comp
    (esymmAlgEquiv (Fin a) (MvPolynomial (Fin N) R) (by simp)).symm.surjective

/-- The decoration kernel is the inverse image of the eliminated ideal under
elementary-symmetric coordinates. -/
theorem ker_decorationMap (ha : a ≤ N) :
    RingHom.ker (decorationMap R N a).toRingHom =
      Ideal.comap (esymmAlgEquiv (Fin a) (MvPolynomial (Fin N) R) (by simp)).symm.toRingHom
        (decorationIdeal R N a) := by
  ext p
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    decorationMap_apply, aeval_c_eq_zero_iff R N a ha, Ideal.mem_comap,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]

end TauCeti.CircleAlgebra
