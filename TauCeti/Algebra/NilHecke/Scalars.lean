/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Polynomial
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Tactic.NoncommRing

/-!
# Symmetric scalars in the presented nilHecke algebra

Moving an arbitrary polynomial in dots through a crossing gives its variable transposition
and a Demazure correction. Consequently a polynomial in dots commutes with a crossing exactly
when it is fixed by the corresponding transposition. Symmetric polynomials therefore act
centrally on the presented nilHecke algebra, making it an algebra over the symmetric
polynomial ring. The polynomial representation preserves these scalars.

These results establish the scalar structure needed to compare the presented algebra with
endomorphisms of polynomials over symmetric polynomials. They use the presentation directly;
faithfulness of the polynomial representation is not assumed. Every commutative coefficient
ring and every strand count, including zero, is allowed.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for polynomial commutation and the symmetric scalar structure of the nilHecke algebra.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial BraidGroup

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem d_mul_polynomialMap_X (r : Fin (n - 1)) (i : Fin n) :
    d r * polynomialMap R n (X i) =
      polynomialMap R n (rename (Equiv.swap (strand r) (strandSucc r)) (X i)) * d r +
        polynomialMap R n (demazure R (strand_ne_strandSucc r) (X i)) := by
  by_cases hi : i = strand r
  · subst i
    have hs : strand r = (⟨r, by omega⟩ : Fin n) := Fin.ext (val_strand r)
    have ht : strandSucc r = (⟨r + 1, by omega⟩ : Fin n) := Fin.ext (val_strandSucc r)
    simpa [hs, ht] using d_mul_x (R := R) r
  · by_cases hj : i = strandSucc r
    · subst i
      have h := x_mul_d (R := R) r
      simp only [polynomialMap_X, rename_X, Equiv.swap_apply_right,
        demazure_X_right, map_neg, map_one]
      have hs : strand r = (⟨r, by omega⟩ : Fin n) := Fin.ext (val_strand r)
      have ht : strandSucc r = (⟨r + 1, by omega⟩ : Fin n) := Fin.ext (val_strandSucc r)
      simpa only [hs, ht, sub_eq_add_neg] using eq_sub_of_add_eq h.symm
    · have h₀ : (i : ℕ) ≠ r := by
        intro h
        exact hi (Fin.ext (h.trans (val_strand r).symm))
      have h₁ : (i : ℕ) ≠ r + 1 := by
        intro h
        exact hj (Fin.ext (h.trans (val_strandSucc r).symm))
      simpa [Equiv.swap_apply_of_ne_of_ne hi hj, demazure_X_of_ne _ hi hj] using
        (commute_d_x (R := R) r i h₀ h₁).eq

/-- Move any polynomial in dots through a crossing. The correction term is its polynomial
Demazure divided difference, with the positive nilHecke sign convention. -/
theorem d_mul_polynomialMap (r : Fin (n - 1)) (p : MvPolynomial (Fin n) R) :
    d r * polynomialMap R n p =
      polynomialMap R n (rename (Equiv.swap (strand r) (strandSucc r)) p) * d r +
        polynomialMap R n (demazure R (strand_ne_strandSucc r) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => simp only [map_add, mul_add, add_mul]; rw [hp, hq]; abel
  | mul_X p i hp =>
    simp only [map_mul, demazure_mul, map_add]
    rw [← mul_assoc, hp, add_mul, mul_assoc,
      d_mul_polynomialMap_X, mul_add]
    noncomm_ring

/-- A polynomial in dots commutes with a crossing precisely when the polynomial is fixed
by the crossing's transposition. The reverse implication needs no faithfulness theorem. -/
@[simp]
theorem commute_d_polynomialMap_iff (r : Fin (n - 1)) (p : MvPolynomial (Fin n) R) :
    Commute (d r) (polynomialMap R n p) ↔
      rename (Equiv.swap (strand r) (strandSucc r)) p = p := by
  constructor
  · intro h
    have hs : strand r = (⟨r, by omega⟩ : Fin n) := Fin.ext (val_strand r)
    have ht : strandSucc r = (⟨r + 1, by omega⟩ : Fin n) := Fin.ext (val_strandSucc r)
    have he := congrArg (fun a ↦ polynomialRepresentation R n a 1) h.eq
    have hd : demazure R (strand_ne_strandSucc r) p = 0 := by
      simpa [mul_apply_eq_comp, polynomialRepresentation_d, demazureSymmetric_apply, hs, ht]
        using he
    exact (demazure_eq_zero_iff _).mp hd
  · intro hp
    have hd := (demazure_eq_zero_iff (R := R) (strand_ne_strandSucc r)).mpr hp
    simp [Commute, SemiconjBy, d_mul_polynomialMap, hp, hd]

/-- Every symmetric polynomial in dots is central in the presented nilHecke algebra. -/
theorem polynomialMap_mem_center {p : MvPolynomial (Fin n) R} (hp : p.IsSymmetric) :
    polynomialMap R n p ∈ Subalgebra.center R (NilHeckeAlgebra R n) := by
  apply Subalgebra.mem_center_iff.mpr
  intro a
  have ha : a ∈ Algebra.adjoin R (Set.range (x (R := R) (n := n)) ∪ Set.range d) := by
    rw [adjoin_range_x_union_range_d]
    trivial
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha (by
    rintro b (⟨i, rfl⟩ | ⟨r, rfl⟩)
    · simpa using (Commute.all p (X i)).map (polynomialMap R n)
    · exact ((commute_d_polynomialMap_iff r p).mpr (hp _)).symm)).symm.eq

/-- A polynomial in dots is central exactly when it is symmetric. This characterizes the
intersection of the dot subalgebra with the centre without asserting faithfulness. -/
@[simp]
theorem polynomialMap_mem_center_iff (p : MvPolynomial (Fin n) R) :
    polynomialMap R n p ∈ Subalgebra.center R (NilHeckeAlgebra R n) ↔ p.IsSymmetric := by
  refine ⟨fun hp σ ↦ ?_, polynomialMap_mem_center⟩
  apply (permCoxeterSystem n).simple_induction σ
  · intro r
    rw [permCoxeterSystem_simple, transposition_eq_swap]
    exact (commute_d_polynomialMap_iff r p).mp
      (Subalgebra.mem_center_iff.mp hp (d r))
  · simp
  · intro v w hv hw
    rw [Equiv.Perm.coe_mul, ← rename_rename, hw, hv]

variable (R n)

/-- The central symmetric-polynomial scalar structure on the presented nilHecke algebra. -/
instance symmetricAlgebra : Algebra (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) :=
  ((polynomialMap R n).comp (symmetricSubalgebra (Fin n) R).val).toRingHom.toAlgebra'
    fun p a ↦ (Subalgebra.mem_center_iff.mp (polynomialMap_mem_center p.property) a).symm

/-- Symmetric scalars are evaluated at the dot generators. -/
@[simp]
theorem algebraMap_symmetric (p : symmetricSubalgebra (Fin n) R) :
    algebraMap (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) p =
      polynomialMap R n (p : MvPolynomial (Fin n) R) := (rfl)

/-- Distinct symmetric polynomials act as distinct scalars. -/
instance : FaithfulSMul (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) := by
  apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
  intro p q h
  exact Subtype.ext (polynomialMap_injective R n (by simpa using h))

instance : IsScalarTower R (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by simp

/-- The polynomial representation preserves symmetric scalars. -/
theorem polynomialRepresentation_algebraMap (p : symmetricSubalgebra (Fin n) R) :
    polynomialRepresentation R n
        (algebraMap (symmetricSubalgebra (Fin n) R) (NilHeckeAlgebra R n) p) =
      algebraMap (symmetricSubalgebra (Fin n) R)
        (Module.End (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R)) p := by
  ext f
  simp [Algebra.smul_def]

end TauCeti.NilHeckeAlgebra
