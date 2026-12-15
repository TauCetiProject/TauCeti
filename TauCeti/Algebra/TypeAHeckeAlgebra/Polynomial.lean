/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Finite
public import TauCeti.RingTheory.MvPolynomial.Demazure.Lusztig
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# The polynomial representation of the type-A Hecke algebra

The type-A Hecke algebra `TypeAHeckeAlgebra R q n` acts on the polynomial ring
`MvPolynomial (Fin n) R`: its generator `T i` acts by `q⁻¹ • T'`, where `T'` is the
Demazure–Lusztig operator `TauCeti.demazureLusztig (q ^ 2)` on the strands `i` and `i + 1`.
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
  lift (fun r ↦ (↑q⁻¹ : R) • demazureLusztig ((q : R) ^ 2) (strand_ne_strandSucc r))
    (fun r ↦ inv_smul_demazureLusztig_mul_self q (strand_ne_strandSucc r))
    (fun {r s} h ↦ by
      have hrs : r ≠ s := by
        rintro rfl
        omega
      simp only [smul_mul_smul_comm, strand_eq_strandSucc_of_succ h]
      rw [demazureLusztig_braid (R := R) ((q : R) ^ 2) (strand_ne_strandSucc r)
        (strandSucc_ne_strandSucc hrs) (strand_ne_strandSucc_of_succ h)])
    (fun {r s} h ↦ by
      have hrs : strand r ≠ strand s := by
        simp only [ne_eq, Fin.ext_iff, val_strand]
        omega
      have hrs' : strand r ≠ strandSucc s := by
        simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
        omega
      have hr's : strandSucc r ≠ strand s := by
        simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
        omega
      have hr's' : strandSucc r ≠ strandSucc s := by
        simp only [ne_eq, Fin.ext_iff, val_strandSucc]
        omega
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (↑q⁻¹ : R) ↑q⁻¹,
        (demazureLusztig_comm (R := R) ((q : R) ^ 2) (strand_ne_strandSucc r)
          (strand_ne_strandSucc s) hrs hrs' hr's hr's').eq])

variable {R q n}

/-- The generator `T i` acts by `q⁻¹` times the Demazure–Lusztig operator with parameter
`q ^ 2` on the strands `i` and `i + 1`. -/
@[simp]
theorem polynomialRepresentation_T (r : Fin (n - 1)) :
    polynomialRepresentation R q n (T q r) =
      (↑q⁻¹ : R) • demazureLusztig ((q : R) ^ 2) (strand_ne_strandSucc r) :=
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
  simp [transposition_eq_swap, demazureLusztig_one_eq_rename]

end TauCeti.TypeAHeckeAlgebra
