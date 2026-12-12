/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic

/-!
# Conjugation of parabolic symmetrizers

Suppose that `d` conjugates the standard parabolic subgroup `W_J` onto `W_K` and is minimal
in its coset `d W_J`. Then its inverse is minimal in `d⁻¹ W_K`, conjugation preserves the
lengths of elements of `W_J`, and the weighted Hecke sums satisfy
`T_d C_J(a) = C_K(a) T_d`. Since `T_d` is a unit, the two sums generate the same two-sided
ideal. For an arbitrary conjugator, choosing a minimal representative in its parabolic coset
gives the same ideal equality, without a minimality hypothesis on the given conjugator.

These integral identities transport symmetrizer ideal membership when rearranging the
consecutive blocks of a Young subgroup. In particular they supply the ideal transport needed
after a row Garnir shuffle has produced a symmetrizer with reordered blocks. The weight `a`
need not satisfy the Hecke quadratic relation, and no quantum factorial is inverted.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)
variable {J K : Set (Fin (n - 1))} [Finite (cs.parabolic J)] [Finite (cs.parabolic K)]
variable {d : W}

/-- A distinguished parabolic conjugator intertwines the weighted symmetrizers.
The identity holds for every weight, including both roots of the Hecke quadratic. -/
theorem Tw_mul_parabolicEigenSum_of_conj (hd : cs.IsMinimalCosetRep J d)
    (hconj : ∀ w, d * w * d⁻¹ ∈ cs.parabolic K ↔ w ∈ cs.parabolic J) (a : R) :
    Tw q cs d * parabolicEigenSum cs J a =
      parabolicEigenSum cs K a * Tw q cs d := by
  classical
  let _ := Fintype.ofFinite (cs.parabolic J)
  let _ := Fintype.ofFinite (cs.parabolic K)
  let e : cs.parabolic J ≃ cs.parabolic K :=
    Equiv.subtypeEquiv (MulAut.conj d).toEquiv fun w ↦ (hconj w).symm
  have hd' := hd.inv_of_conj cs hconj
  rw [parabolicEigenSum_eq_sum, parabolicEigenSum_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv e _ _ fun w ↦ ?_
  have he : (e w : W) = d * w * d⁻¹ := by simp [e, MulAut.conj_apply]
  have hlen := cs.length_conj_of_isMinimalCosetRep hd hd' w.property ((hconj w).mpr w.property)
  have hright : cs.length ((e w : W) * d) = cs.length (e w) + cs.length d := by
    rw [he, inv_mul_cancel_right, hlen, cs.length_mul_of_isMinimalCosetRep hd w.property,
      Nat.add_comm]
  rw [mul_smul_comm, smul_mul_assoc,
    Tw_mul_Tw cs (cs.length_mul_of_isMinimalCosetRep hd w.property),
    Tw_mul_Tw cs hright, he, inv_mul_cancel_right, hlen]

/-- Weighted symmetrizers for conjugate standard parabolics belong to exactly the
same two-sided ideals, for every weight and any conjugator, with no minimality assumption. -/
theorem parabolicEigenSum_mem_iff_of_conj
    (hconj : ∀ w, d * w * d⁻¹ ∈ cs.parabolic K ↔ w ∈ cs.parabolic J) (a : R)
    (I : TwoSidedIdeal (TypeAHeckeAlgebra R q n)) :
    parabolicEigenSum cs J a ∈ I ↔ parabolicEigenSum cs K a ∈ I := by
  obtain ⟨v, hv, hd⟩ := cs.exists_isMinimalCosetRep J d
  have hc : ∀ w, (d * v) * w * (d * v)⁻¹ ∈ cs.parabolic K ↔ w ∈ cs.parabolic J := by
    intro w
    have heq : (d * v) * w * (d * v)⁻¹ = d * (v * w * v⁻¹) * d⁻¹ := by group
    rw [heq, hconj, (cs.parabolic J).mul_mem_cancel_right (inv_mem hv),
      (cs.parabolic J).mul_mem_cancel_left hv]
  obtain ⟨u, hu⟩ := isUnit_Tw (R := R) (q := q) cs (d * v)
  have h := Tw_mul_parabolicEigenSum_of_conj (q := q) cs hd hc a
  rw [← hu] at h
  constructor
  · intro hJ
    have hm := I.mul_mem_right _ (↑u⁻¹ : TypeAHeckeAlgebra R q n)
      (I.mul_mem_left (u : TypeAHeckeAlgebra R q n) _ hJ)
    simpa only [h, mul_assoc, Units.mul_inv, mul_one] using hm
  · intro hK
    have hm := I.mul_mem_left (↑u⁻¹ : TypeAHeckeAlgebra R q n) _
      (I.mul_mem_right _ (u : TypeAHeckeAlgebra R q n) hK)
    simpa only [← h, ← mul_assoc, Units.inv_mul, one_mul] using hm

/-- Weighted symmetrizers for conjugate standard parabolics generate the same two-sided
ideal, over every commutative ring and at every unit Hecke parameter. -/
theorem span_singleton_parabolicEigenSum_eq_of_conj
    (hconj : ∀ w, d * w * d⁻¹ ∈ cs.parabolic K ↔ w ∈ cs.parabolic J) (a : R) :
    TwoSidedIdeal.span {parabolicEigenSum (q := q) cs J a} =
      TwoSidedIdeal.span {parabolicEigenSum cs K a} := by
  apply le_antisymm
  · apply TwoSidedIdeal.span_le.mpr
    rintro x (rfl : x = _)
    exact (parabolicEigenSum_mem_iff_of_conj cs hconj a _).mpr
      (TwoSidedIdeal.subset_span rfl)
  · apply TwoSidedIdeal.span_le.mpr
    rintro x (rfl : x = _)
    exact (parabolicEigenSum_mem_iff_of_conj cs hconj a _).mp
      (TwoSidedIdeal.subset_span rfl)

end TauCeti.TypeAHeckeAlgebra
