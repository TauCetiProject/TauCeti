/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Finite
public import TauCeti.RingTheory.MvPolynomial.Demazure.Laurent.Basic
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Algebra.Algebra.Bilinear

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

The representation extends to the Laurent ring `TauCeti.LaurentRing R (Fin n)`, the localization
of the polynomial ring at the product of the variables, through the Laurent Demazure–Lusztig
operators `TauCeti.LaurentRing.demazureLusztig`. This is
`TauCeti.TypeAHeckeAlgebra.laurentRepresentation`, and
`TauCeti.TypeAHeckeAlgebra.laurentRepresentation_toLaurent` says that it restricts to
`polynomialRepresentation` on polynomials. It is linear over every Laurent polynomial invariant
under the corresponding transposition, in particular over the product of all the variables and
its inverse.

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
  lift (fun r ↦ (↑q⁻¹ : R) • adjDemazureLusztig ((q : R) ^ 2) n r)
    (fun r ↦ inv_smul_mul_self_of_mul_self q (by rw [← pow_two, adjDemazureLusztig_sq]))
    (fun h ↦ by
      simp only [smul_mul_smul_comm]
      rw [adjDemazureLusztig_braid _ n h])
    (fun h ↦ by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, (adjDemazureLusztig_comm _ n h).eq])

variable {R q n}

/-- The generator `T i` acts by `q⁻¹` times the Demazure–Lusztig operator with parameter
`q ^ 2` on the strands `i` and `i + 1`. -/
@[simp]
theorem polynomialRepresentation_T (r : Fin (n - 1)) :
    polynomialRepresentation R q n (T q r) =
      (↑q⁻¹ : R) • demazureLusztig ((q : R) ^ 2) (strand_ne_strandSucc r) := by
  rw [polynomialRepresentation, lift_T, adjDemazureLusztig_def]
  congr 1
  exact demazureLusztig_congr _ (Fin.ext (val_strand r).symm) (Fin.ext (val_strandSucc r).symm) _ _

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

variable (R q n)

/-- The Laurent extension of the polynomial representation: the generator `T i` acts on the
Laurent ring `LaurentRing R (Fin n)` by `q⁻¹` times the Laurent Demazure–Lusztig operator with
parameter `q ^ 2` on the strands `i` and `i + 1`. -/
def laurentRepresentation :
    TypeAHeckeAlgebra R q n →ₐ[R] Module.End R (LaurentRing R (Fin n)) :=
  lift (fun r ↦ (↑q⁻¹ : R) • LaurentRing.adjDemazureLusztig ((q : R) ^ 2) n r)
    (fun r ↦ inv_smul_mul_self_of_mul_self q
      (by rw [← pow_two, LaurentRing.adjDemazureLusztig_sq]))
    (fun h ↦ by
      simp only [smul_mul_smul_comm]
      rw [LaurentRing.adjDemazureLusztig_braid _ n h])
    (fun h ↦ by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, (LaurentRing.adjDemazureLusztig_comm _ n h).eq])

variable {R q n}

/-- In the Laurent representation, the generator `T i` acts by `q⁻¹` times the Laurent
Demazure–Lusztig operator with parameter `q ^ 2` on the strands `i` and `i + 1`. -/
@[simp]
theorem laurentRepresentation_T (r : Fin (n - 1)) :
    laurentRepresentation R q n (T q r) =
      (↑q⁻¹ : R) • LaurentRing.demazureLusztig ((q : R) ^ 2) (strand_ne_strandSucc r) := by
  rw [laurentRepresentation, lift_T, LaurentRing.adjDemazureLusztig_def]
  congr 1
  exact LaurentRing.demazureLusztig_congr _ (Fin.ext (val_strand r).symm)
    (Fin.ext (val_strandSucc r).symm) _ _

/-- The Laurent representation extends the polynomial representation along the inclusion of
polynomials in Laurent polynomials. -/
@[simp]
theorem laurentRepresentation_toLaurent (a : TypeAHeckeAlgebra R q n)
    (p : MvPolynomial (Fin n) R) :
    laurentRepresentation R q n a p.toLaurent =
      (polynomialRepresentation R q n a p).toLaurent := by
  have ha : a ∈ Algebra.adjoin R (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  induction ha using Algebra.adjoin_induction generalizing p with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    simp
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [mul_apply_eq_comp, hx, hy]

/-- The Hecke algebra acts on Laurent polynomials linearly over each Laurent polynomial invariant
under the transposition of the strands of a generator, such as the product of all the
variables. -/
theorem laurentRepresentation_T_mul_of_rename_eq (r : Fin (n - 1))
    {p : LaurentRing R (Fin n)} (hp : LaurentRing.rename (transposition r) p = p)
    (f : LaurentRing R (Fin n)) :
    laurentRepresentation R q n (T q r) (p * f) =
      p * laurentRepresentation R q n (T q r) f := by
  rw [transposition_eq_swap] at hp
  rw [laurentRepresentation_T, LinearMap.smul_apply, LinearMap.smul_apply,
    LaurentRing.demazureLusztig_mul_of_rename_eq _ _ hp, mul_smul_comm]

/-- The whole Hecke algebra acts linearly over Laurent polynomials fixed by every
adjacent transposition. -/
theorem laurentRepresentation_mul_of_rename_eq (a : TypeAHeckeAlgebra R q n)
    {p : LaurentRing R (Fin n)} (hp : ∀ i : Fin (n - 1), LaurentRing.rename (transposition i) p = p)
    (f : LaurentRing R (Fin n)) :
    laurentRepresentation R q n a (p * f) = p * laurentRepresentation R q n a f := by
  have ha : laurentRepresentation R q n a ∈ (laurentRepresentation R q n).range := ⟨a, rfl⟩
  rw [← Algebra.adjoin_image_eq_range _ adjoin_range_T, ← Set.range_comp] at ha
  have hc : Commute (LinearMap.mulLeft R p) (laurentRepresentation R q n a) := by
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha ?_
    rintro _ ⟨i, rfl⟩
    exact (LinearMap.ext fun g ↦ (laurentRepresentation_T_mul_of_rename_eq i (hp i) g).symm)
  simpa only [mul_apply_eq_comp, LinearMap.mulLeft_apply] using LinearMap.congr_fun hc.symm.eq f

/-- The whole Hecke algebra acts linearly over polynomials fixed by every adjacent
transposition. -/
theorem polynomialRepresentation_mul_of_rename_eq (a : TypeAHeckeAlgebra R q n)
    {p : MvPolynomial (Fin n) R} (hp : ∀ i : Fin (n - 1), rename (transposition i) p = p)
    (f : MvPolynomial (Fin n) R) :
    polynomialRepresentation R q n a (p * f) = p * polynomialRepresentation R q n a f := by
  apply toLaurent_injective
  simp only [← laurentRepresentation_toLaurent, map_mul]
  exact laurentRepresentation_mul_of_rename_eq a
    (fun i ↦ by rw [LaurentRing.rename_toLaurent, hp]) _

/-- At `q = 1` the generator `T i` acts on Laurent polynomials by exchanging the variables `X i`
and `X (i + 1)`. -/
theorem laurentRepresentation_one_T (r : Fin (n - 1)) :
    laurentRepresentation R 1 n (T 1 r) =
      (LaurentRing.rename (R := R) (transposition r)).toLinearMap := by
  simp [transposition_eq_swap, LaurentRing.demazureLusztig_one_eq_rename]

variable (R q n)

/-- The operators of the finite Hecke algebra and the multiplications by Laurent polynomials
together generate the algebra of operators of the affine Hecke action at `t = q ^ 2`. -/
theorem range_laurentRepresentation_sup_range_lmul :
    (laurentRepresentation R q n).range ⊔ (Algebra.lmul R (LaurentRing R (Fin n))).range =
      LaurentRing.demazureLusztigSubalgebra ((q : R) ^ 2) n := by
  have hT (i : Fin (n - 1)) : laurentRepresentation R q n (T q i) =
      (↑q⁻¹ : R) • LaurentRing.adjDemazureLusztig ((q : R) ^ 2) n i := by
    rw [laurentRepresentation_T, LaurentRing.adjDemazureLusztig_def]
    congr 1
    exact LaurentRing.demazureLusztig_congr _ (Fin.ext (val_strand i))
      (Fin.ext (val_strandSucc i)) _ _
  refine le_antisymm (sup_le ?_ ?_) (LaurentRing.demazureLusztigSubalgebra_le_iff.mpr
    ⟨fun i ↦ Algebra.mem_sup_left ⟨(q : R) • T q i, ?_⟩, fun p ↦
      Algebra.mem_sup_right ⟨p, by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.lmul_eq_mulLeft]⟩⟩)
  · rw [← Algebra.adjoin_image_eq_range _ adjoin_range_T, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, hT]
    exact Subalgebra.smul_mem _ (by simp) _
  · rintro _ ⟨p, rfl⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.lmul_eq_mulLeft]
    exact LaurentRing.mulLeft_mem_demazureLusztigSubalgebra _ p
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, hT, smul_smul, Units.mul_inv,
      one_smul]

end TauCeti.TypeAHeckeAlgebra
