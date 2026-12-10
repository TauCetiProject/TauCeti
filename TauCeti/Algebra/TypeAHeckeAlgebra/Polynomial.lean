/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Finite
public import TauCeti.RingTheory.MvPolynomial.Demazure.Lusztig
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The polynomial representation of the type-A Hecke algebra

The type-A Hecke algebra `TypeAHeckeAlgebra R q n` acts on the polynomial ring
`MvPolynomial (Fin n) R`: its generator `T i` acts by `q⁻¹ • T'`, where `T'` is the
Demazure–Lusztig operator `TauCeti.demazureLusztig R (q ^ 2)` on the strands `i` and `i + 1`.
The rescaling converts the Hecke parameter: with `t = q ^ 2`, the Demazure–Lusztig operators
satisfy `T' ^ 2 = (t - 1) T' + t`, with eigenvalues `t` and `-1`, while the generators of
`TypeAHeckeAlgebra R q n` satisfy `T ^ 2 = (q - q⁻¹) T + 1`, with eigenvalues `q` and `-q⁻¹`.

The representation `TauCeti.TypeAHeckeAlgebra.polynomialRepresentation` is the finite part of
the polynomial representation of the affine Hecke algebra of `GL_n`, in which the variables act
by multiplication. It is linear over every polynomial invariant under the corresponding
transposition. At `q = 1` it is the permutation action of the symmetric group by renaming
variables (`TauCeti.TypeAHeckeAlgebra.polynomialRepresentation_one_T`).

## References

* I. G. Macdonald, *Affine Hecke Algebras and Orthogonal Polynomials*, Cambridge Tracts in
  Mathematics 157, 2003, §4.3, for the action of the finite Hecke algebra on polynomials by
  Demazure–Lusztig operators.
-/

public section

noncomputable section

namespace TauCeti.TypeAHeckeAlgebra

open MvPolynomial BraidGroup

variable (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ)

/-- The polynomial representation of the type-A Hecke algebra: the generator `T i` acts on
`MvPolynomial (Fin n) R` by `q⁻¹` times the Demazure–Lusztig operator with parameter `q ^ 2` on
the strands `i` and `i + 1`. -/
def polynomialRepresentation :
    TypeAHeckeAlgebra R q n →ₐ[R] Module.End R (MvPolynomial (Fin n) R) :=
  lift (fun r ↦ (↑q⁻¹ : R) • demazureLusztig R ((q : R) ^ 2) (strand_ne_strandSucc r))
    (fun r ↦ by
      have hq : (q : R) * ↑q⁻¹ = 1 := q.mul_inv
      have hs : (↑q⁻¹ : R) * ↑q⁻¹ * ((q : R) ^ 2 - 1) = ((q : R) - ↑q⁻¹) * ↑q⁻¹ := by
        linear_combination (↑q * ↑q⁻¹ : R) * hq
      have ho : (↑q⁻¹ : R) * ↑q⁻¹ * (q : R) ^ 2 = 1 := by
        linear_combination ((q : R) * ↑q⁻¹ + 1) * hq
      rw [smul_mul_smul_comm, demazureLusztig_mul_self, smul_add, smul_smul, smul_smul, hs, ho,
        one_smul, smul_smul])
    (fun {r s} h ↦ by
      have he := strand_eq_strandSucc_of_succ h
      simp only [smul_mul_smul_comm]
      congr 1
      simpa only [he] using demazureLusztig_braid (R := R) ((q : R) ^ 2)
        (strand_ne_strandSucc r) (he ▸ strand_ne_strandSucc s) (strand_ne_strandSucc_of_succ h))
    (fun {r s} h ↦ by
      have hd := nodup_strand_strandSucc_strand_strandSucc (Or.inl h)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hd
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (↑q⁻¹ : R) ↑q⁻¹,
        (demazureLusztig_comm (R := R) ((q : R) ^ 2) (strand_ne_strandSucc r)
          (strand_ne_strandSucc s) hd.1.2.1 hd.1.2.2.1 hd.2.1.1 hd.2.1.2.1).eq])

variable {R q n}

/-- The generator `T i` acts by `q⁻¹` times the Demazure–Lusztig operator with parameter
`q ^ 2` on the strands `i` and `i + 1`. -/
@[simp]
theorem polynomialRepresentation_T (r : Fin (n - 1)) :
    polynomialRepresentation R q n (T q r) =
      (↑q⁻¹ : R) • demazureLusztig R ((q : R) ^ 2) (strand_ne_strandSucc r) :=
  lift_T _ _ _ _ r

/-- The Hecke algebra acts linearly over each polynomial invariant under the transposition of
the strands of a generator. -/
theorem polynomialRepresentation_T_mul_of_rename_eq (r : Fin (n - 1))
    {p : MvPolynomial (Fin n) R} (hp : rename (transposition r) p = p)
    (f : MvPolynomial (Fin n) R) :
    polynomialRepresentation R q n (T q r) (p * f) =
      p * polynomialRepresentation R q n (T q r) f := by
  rw [transposition_eq_swap] at hp
  rw [polynomialRepresentation_T, LinearMap.smul_apply, LinearMap.smul_apply,
    demazureLusztig_mul_of_rename_eq _ _ hp, mul_smul_comm]

/-- At `q = 1` the generator `T i` acts by exchanging the variables `X i` and `X (i + 1)`. -/
theorem polynomialRepresentation_one_T (r : Fin (n - 1)) :
    polynomialRepresentation R 1 n (T 1 r) = (rename (R := R) (transposition r)).toLinearMap := by
  simp [demazureLusztig_one, transposition_eq_swap]

end TauCeti.TypeAHeckeAlgebra
