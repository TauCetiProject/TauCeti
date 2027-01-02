/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Irreducible
public import TauCeti.Analysis.CStarAlgebra.Hom
public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Basic
import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Small

/-!
# Primitive ideals of a C⋆-algebra

A primitive ideal is the kernel of an irreducible representation on a Hilbert space
in the universe of the algebra. Unitary transport gives the same class of kernels
when the Hilbert space is allowed to lie in any universe.

* `NonUnitalStarAlgHom.IsIrreducible.infPrime_ker`: for a star ring, the kernel of an irreducible
  representation is inf-prime (a proper ideal such that `J ⊓ K ≤ ker π` implies `J ≤ ker π` or
  `K ≤ ker π`).
* `TauCeti.CStarAlgebra.IsPrimitive` specializes the kernel description to C⋆-algebras.
* `TauCeti.CStarAlgebra.IsPrimitive.infPrime` shows that primitive ideals are inf-prime in the
  lattice of two-sided ideals.
-/

public section

universe u

/-- The kernel of an irreducible representation is inf-prime: a proper ideal such that
`J ⊓ K ≤ ker π` implies `J ≤ ker π` or `K ≤ ker π`. -/
theorem NonUnitalStarAlgHom.IsIrreducible.infPrime_ker
    {A H : Type*} [NonUnitalNonAssocRing A] [Module ℂ A] [Star A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : π.IsIrreducible) : InfPrime (TwoSidedIdeal.ker π) := by
  refine ⟨fun h ↦ ?_, fun J K h ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hπ.exists_apply_ne_zero
    refine ha ((TwoSidedIdeal.mem_ker π).mp ?_)
    rw [isMax_iff_eq_top.mp h]
    exact TwoSidedIdeal.mem_top A
  refine or_iff_not_imp_left.mpr fun hJ k hk ↦ (TwoSidedIdeal.mem_ker π).mpr ?_
  obtain ⟨j, hj, hjπ⟩ := Set.not_subset.mp hJ
  have hj0 : π j ≠ 0 := fun h0 ↦ hjπ ((TwoSidedIdeal.mem_ker π).mpr h0)
  obtain ⟨η, hη⟩ := ContinuousLinearMap.exists_ne_zero hj0
  by_contra hk0
  obtain ⟨b, hb⟩ := hπ.exists_apply_ne_zero_on_orbit hk0 hη
  have hzero : π (k * (b * j)) = 0 := (TwoSidedIdeal.mem_ker π).mp
    (h ((TwoSidedIdeal.mem_inf _).mpr
      ⟨J.mul_mem_left _ _ (J.mul_mem_left _ _ hj), K.mul_mem_right _ _ hk⟩))
  have hz := congrArg (fun T : H →L[ℂ] H ↦ T η) hzero
  simp only [map_mul, mul_apply_eq_comp, _root_.zero_apply] at hz
  exact hb hz

namespace TauCeti.CStarAlgebra

variable {A : Type u} [NonUnitalCStarAlgebra A]

/-- A two-sided ideal is **primitive** when it is the kernel of an irreducible representation on a
Hilbert space in the universe of the algebra. -/
def IsPrimitive (I : TwoSidedIdeal A) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible ∧ TwoSidedIdeal.ker π = I

theorem isPrimitive_iff {I : TwoSidedIdeal A} :
    IsPrimitive I ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible ∧ TwoSidedIdeal.ker π = I :=
  Iff.rfl

/-- The kernel of an irreducible representation in any universe is primitive. -/
theorem isPrimitive_ker {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : π.IsIrreducible) :
    IsPrimitive (TwoSidedIdeal.ker π) := by
  obtain ⟨K, _, _, _, U, hρ⟩ := hπ.exists_linearIsometryEquiv
  refine ⟨K, _, _, _, _, hρ, ?_⟩
  ext a
  simp only [TwoSidedIdeal.mem_ker, NonUnitalStarAlgHom.comp_apply,
    StarAlgEquiv.toNonUnitalStarAlgHom_apply, EmbeddingLike.map_eq_zero_iff]

/-- Primitive ideals are closed. -/
theorem IsPrimitive.isClosed {I : TwoSidedIdeal A} (hI : IsPrimitive I) : IsClosed (I : Set A) := by
  obtain ⟨H, _, _, _, π, _, rfl⟩ := hI
  exact NonUnitalStarAlgHom.isClosed_ker π

/-- Primitive ideals are prime: they are inf-prime in the lattice of two-sided ideals. -/
theorem IsPrimitive.infPrime {I : TwoSidedIdeal A} (hI : IsPrimitive I) : InfPrime I := by
  obtain ⟨H, _, _, _, π, hπ, rfl⟩ := hI
  exact hπ.infPrime_ker

end TauCeti.CStarAlgebra
