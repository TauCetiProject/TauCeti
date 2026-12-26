/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Stabilizer
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.GroupAction.Stabilizer.Normalizer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.FixedPoints

/-!
# The long-root normalizer in split G₂

The long-root SL₃ fixes precisely the diagonal octonions. Its normalizer is therefore
the setwise stabilizer computed in `TauCeti.Algebra.Octonion.Stabilizer`. Over a domain
this identifies the normalizer with the image of SL₃ ⋊ C₂, where the second factor
acts by the pinned graph automorphism. This describes conjugacy by the normalizer for
parameters valued in the long-root subgroup.

See Gan and Savin, *The local Langlands conjecture for G₂*, Lemma 2.4(i), for
the application to parameters up to duality.
-/

public section

namespace TauCeti.Octonion

open Matrix MulAction Pointwise

variable {R : Type*} [CommRing R]

/-- The diagonal subalgebra is the full fixed set of the long-root SL₃. -/
theorem fixedPoints_range_specialLinearAut :
    fixedPoints (specialLinearAut (R := R)).range (Octonion R) =
      (diagonalSubalgebra R : Set (Octonion R)) := by
  ext x
  constructor
  · intro hx
    have he (A : SpecialLinearGroup (Fin 3) R) :
        (specialLinearAut A : Octonion R ≃ₗ[R] Octonion R) x = x := by
      simpa only [Subgroup.smul_def, LinearEquiv.smul_def] using
        mem_fixedPoints.mp hx ⟨specialLinearAut A, A, rfl⟩
    rw [SetLike.mem_coe, mem_diagonalSubalgebra]
    constructor
    · apply SpecialLinearGroup.eq_zero_of_forall_smul_eq_self
      intro A
      have hv := congrArg Octonion.v (he A)
      rw [specialLinearAut_apply_v] at hv
      simpa only [SpecialLinearGroup.smul_def, smul_eq_mulVec] using hv
    · apply SpecialLinearGroup.eq_zero_of_forall_smul_eq_self
      intro A
      have hw := congrArg Octonion.w (he A.transpose⁻¹)
      rw [specialLinearAut_apply_w, ← SpecialLinearGroup.coe_inv, inv_inv,
        SpecialLinearGroup.coe_transpose, transpose_transpose] at hw
      simpa only [SpecialLinearGroup.smul_def, smul_eq_mulVec] using hw
  · rw [range_specialLinearAut_eq_fixingSubgroup]
    exact fun hx => mem_fixedPoints.mpr fun g => (mem_fixingSubgroup_iff _).mp g.property x hx

/-- Over any commutative ring, the normalizer of the long-root SL₃ is the setwise
stabilizer of the split quadratic subalgebra. -/
theorem normalizer_range_specialLinearAut_eq_stabilizer :
    Subgroup.normalizer (specialLinearAut (R := R)).range =
      stabilizer (automorphismGroup R (Octonion R)) (diagonalSubalgebra R : Set (Octonion R)) := by
  rw [← fixedPoints_range_specialLinearAut]
  apply Subgroup.normalizer_eq_stabilizer_fixedPoints
  rw [fixedPoints_range_specialLinearAut, ← range_specialLinearAut_eq_fixingSubgroup]

/-- Over a ring without zero divisors the long-root SL₃ and the graph involution
generate the entire normalizer. -/
theorem normalizer_range_specialLinearAut_eq_range_specialLinearSemidirectAut
    [NoZeroDivisors R] :
    Subgroup.normalizer (specialLinearAut (R := R)).range =
      (specialLinearSemidirectAut (R := R)).range :=
  normalizer_range_specialLinearAut_eq_stabilizer.trans
    range_specialLinearSemidirectAut_eq_stabilizer.symm

/-- Conjugation by `specialLinearAut A * graphAut` on the long-root SL₃ is the pinned graph
automorphism followed by conjugation by `A`. -/
theorem conj_specialLinearAut_mul_graphAut (A B : SpecialLinearGroup (Fin 3) R) :
    MulAut.conj (specialLinearAut A * graphAut) (specialLinearAut B) =
      specialLinearAut (MulAut.conj A (SpecialLinearGroup.typeAGraphAutomorphism 2 R B)) := by
  rw [map_mul, MulAut.mul_apply, MulAut.conj_apply graphAut, graphAut_inv,
    graphAut_mul_specialLinearAut_mul_graphAut]
  simp [MulAut.conj_apply]

/-- Two families in the long-root SL₃ are simultaneously conjugate by its normalizer
exactly when they are simultaneously conjugate in SL₃, possibly after applying the
pinned graph automorphism to the entire first family. In particular the choice of
duality is uniform across the elements of a parameter. -/
theorem exists_mem_normalizer_conj_specialLinearAut_iff [NoZeroDivisors R] {Γ : Type*}
    (ρ σ : Γ → SpecialLinearGroup (Fin 3) R) :
    (∃ g ∈ Subgroup.normalizer (specialLinearAut (R := R)).range,
      ∀ γ, MulAut.conj g (specialLinearAut (ρ γ)) = specialLinearAut (σ γ)) ↔
    (∃ A, ∀ γ, MulAut.conj A (ρ γ) = σ γ) ∨
    (∃ A, ∀ γ, MulAut.conj A (SpecialLinearGroup.typeAGraphAutomorphism 2 R (ρ γ)) = σ γ) := by
  rw [normalizer_range_specialLinearAut_eq_range_specialLinearSemidirectAut]
  have inner (A B : SpecialLinearGroup (Fin 3) R) :
      MulAut.conj (specialLinearAut A) (specialLinearAut B) =
        specialLinearAut (MulAut.conj A B) := by
    simp [MulAut.conj_apply]
  constructor
  · rintro ⟨_, ⟨⟨A, c⟩, rfl⟩, h⟩
    rcases Multiplicative.eq_one_or_eq_ofAdd_one c with rfl | rfl
    · exact .inl ⟨A, fun γ => specialLinearAut_injective (by
        rw [← inner, ← specialLinearSemidirectAut_mk_one, h])⟩
    · exact .inr ⟨A, fun γ => specialLinearAut_injective (by
        rw [← conj_specialLinearAut_mul_graphAut, ← specialLinearSemidirectAut_mk_ofAdd_one, h])⟩
  · rintro (⟨A, h⟩ | ⟨A, h⟩)
    · exact ⟨_, ⟨⟨A, 1⟩, rfl⟩, fun γ => by
        rw [specialLinearSemidirectAut_mk_one, inner, h]⟩
    · exact ⟨_, ⟨⟨A, .ofAdd 1⟩, rfl⟩, fun γ => by
        rw [specialLinearSemidirectAut_mk_ofAdd_one, conj_specialLinearAut_mul_graphAut, h]⟩

end TauCeti.Octonion
