/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlbertAlgebra.Compact.CayleyPlane
public import TauCeti.Algebra.AlbertAlgebra.Compact.Jordan
public import TauCeti.Algebra.Jordan.Symmetry
public import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Order.Ring.Ordering.Semireal

/-!
# Transitivity on the Cayley plane

Over a real closed field the automorphism group of the compact Albert algebra acts transitively
on its trace-one idempotents. In particular the compact group of type `F₄` acts transitively on
the real Cayley plane `𝕆P²`. This is the orbit part of the homogeneous space description of
the plane (see J. C. Baez, *The octonions*, Bull. Amer. Math. Soc. **39** (2002), §4.2).

The linearized cubic equation gives the rank-one identity `Q(A)B = T(A ∘ B) A`. Hence two
points with positive trace pairing are exchanged by a Jordan symmetry. Every point has a
positive diagonal entry, so it can be moved to a diagonal idempotent. The projection with
every entry equal to one third pairs positively with all three diagonal idempotents.
-/

public section

namespace TauCeti.CompactAlbertAlgebra

open Jordan

section Ring

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- The quadratic representation of a point of the Cayley plane is the rank-one projection
onto that point for the trace form. -/
@[simp]
theorem quadratic_apply_of_mem_cayleyPlane {A : CompactAlbertAlgebra R} (hA : A ∈ cayleyPlane R)
    (B : CompactAlbertAlgebra R) : quadratic R A B = trace (A * B) • A := by
  have h := mul_mul_self_add_two_smul_mul_mul A B
  obtain ⟨hp, ht⟩ := mem_cayleyPlane.mp hA
  rw [hp.eq, ht, spur_eq_zero_of_mem_cayleyPlane hA, mul_comm B A] at h
  rw [quadratic_apply, hp.eq]
  linear_combination (norm := module) h

-- The all-ones matrix divided by three is a point meeting every diagonal chart.
private theorem exists_mem_cayleyPlane_diag_eq [Invertible (3 : R)] :
    ∃ A ∈ cayleyPlane R, ∀ i, A.diag i = ⅟(3 : R) := by
  let B : CompactAlbertAlgebra R := ⟨1, 1⟩
  have hB : B * B = (3 : R) • B := by
    refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · rw [mul_self_diag]
      norm_num [B]
    · rw [mul_self_offDiag]
      simp only [B, Pi.one_apply, one_mul, star_one, smul_offDiag, Pi.smul_apply]
      module
  refine ⟨⅟(3 : R) • B, mem_cayleyPlane.mpr ⟨?_, ?_⟩, fun i ↦ by simp [B]⟩
  · rw [IsIdempotentElem, smul_mul_assoc, mul_smul_comm, hB, invOf_smul_smul]
  · have h : trace B = 3 := by norm_num [B, Fin.sum_univ_three]
    rw [map_smul, h, smul_eq_mul, invOf_mul_self]

end Ring

variable {K : Type*} [Field K] [IsRealClosed K]

/-- A single involutive automorphism exchanges any two points with positive trace pairing. -/
theorem exists_mul_self_eq_one_and_smul_eq_of_trace_mul_pos [LinearOrder K] [IsStrictOrderedRing K]
    (A B : cayleyPlane K) (h : 0 < trace (A.val * B.val)) :
    ∃ g : automorphismGroup K (CompactAlbertAlgebra K), g * g = 1 ∧ g • A = B := by
  obtain ⟨b, hb⟩ := IsRealClosed.exists_eq_pow_of_nonneg h.le two_ne_zero
  have ha : 0 < |b| := abs_pos.mpr (by rintro rfl; simp [hb] at h)
  have hab : trace (A.val * B.val) = |b| ^ 2 := by rw [sq_abs, hb]
  obtain ⟨u, hu, hAB⟩ := exists_mul_self_eq_one_and_quadratic_eq
    (isIdempotentElem_of_mem_cayleyPlane A.property)
    (isIdempotentElem_of_mem_cayleyPlane B.property)
    (a := |b|) (by rw [quadratic_apply_of_mem_cayleyPlane A.property, hab])
    (by rw [quadratic_apply_of_mem_cayleyPlane B.property, mul_comm, hab])
    (isUnit_iff_ne_zero.mpr (mul_ne_zero ha.ne' (add_pos zero_lt_one ha).ne'))
  have h₂ := isSMulRegular_two K (CompactAlbertAlgebra K)
  refine ⟨symmetry K h₂ hu, symmetry_mul_self K h₂ hu, Subtype.ext ?_⟩
  rw [coe_smul_cayleyPlane, symmetry_apply, hAB]

/-- **Transitivity on the Cayley plane.** Over the reals this is the transitive action of
the compact group `F₄` on `𝕆P²`. -/
instance : MulAction.IsPretransitive (automorphismGroup K (CompactAlbertAlgebra K))
    (cayleyPlane K) := by
  obtain ⟨_, _⟩ := IsSemireal.exists_linearOrder (K := K)
  obtain ⟨C, hC, hdiag⟩ := exists_mem_cayleyPlane_diag_eq (R := K)
  refine (MulAction.isPretransitive_iff_base (⟨C, hC⟩ : cayleyPlane K)).mpr fun A ↦ ?_
  have hsum : ∑ _i : Fin 3, (0 : K) < ∑ i, A.val.diag i := by
    rw [Finset.sum_const_zero, ← trace_apply, trace_eq_one_of_mem_cayleyPlane A.property]
    exact zero_lt_one
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
  let E : cayleyPlane K := ⟨_, diagIdempotent_mem_cayleyPlane i⟩
  obtain ⟨g, -, hg⟩ := exists_mul_self_eq_one_and_smul_eq_of_trace_mul_pos ⟨C, hC⟩ E
    (by simp [E, hdiag, invOf_eq_inv])
  obtain ⟨f, hff, hf⟩ := exists_mul_self_eq_one_and_smul_eq_of_trace_mul_pos A E
    (by simpa [E] using hi)
  exact ⟨f * g, by rw [mul_smul, hg, ← hf, ← mul_smul, hff, one_smul]⟩

end TauCeti.CompactAlbertAlgebra
