/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Algebra.Lie.SkewAdjoint.Star
public import TauCeti.LinearAlgebra.Projection.ProdEquiv
import TauCeti.Algebra.Star.Basic
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Adjoint parts of a Lie subalgebra

When 2 is invertible in the scalar ring, a star-stable Lie subalgebra is the direct sum
of its skew-adjoint and self-adjoint parts via `Submodule.prodEquivSupOfDisjoint`.
The bracket rules require neither star-stability nor invertibility of 2.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieSubalgebra

variable {R A : Type*} [CommRing R] [StarMul R] [TrivialStar R] [Ring A] [StarRing A]
  [Algebra R A] [StarModule R A]

/-- The skew-adjoint elements of a Lie subalgebra form a Lie subalgebra. -/
def skewAdjointSubalgebra (L : LieSubalgebra R A) : LieSubalgebra R A :=
  L ⊓ TauCeti.skewAdjoint.lieSubalgebra R A

/-- The self-adjoint elements of a Lie subalgebra form a submodule. -/
def selfAdjointSubmodule (L : LieSubalgebra R A) : Submodule R A :=
  L.toSubmodule ⊓ selfAdjoint.submodule R A

variable {L : LieSubalgebra R A} {X Y : A}

@[simp]
theorem mem_skewAdjointSubalgebra :
    X ∈ L.skewAdjointSubalgebra ↔ X ∈ L ∧ star X = -X := by
  rw [skewAdjointSubalgebra, mem_inf, TauCeti.skewAdjoint.mem_lieSubalgebra,
    skewAdjoint.mem_iff]

@[simp]
theorem mem_selfAdjointSubmodule :
    X ∈ L.selfAdjointSubmodule ↔ X ∈ L ∧ IsSelfAdjoint X :=
  Iff.rfl

/-- The commutator of two self-adjoint elements is skew-adjoint. -/
theorem lie_mem_skewAdjointSubalgebra (hX : X ∈ L.selfAdjointSubmodule)
    (hY : Y ∈ L.selfAdjointSubmodule) : ⁅X, Y⁆ ∈ L.skewAdjointSubalgebra := by
  rw [mem_selfAdjointSubmodule] at hX hY
  rw [mem_skewAdjointSubalgebra]
  exact ⟨L.lie_mem hX.1 hY.1, by simp [Ring.lie_def, hX.2.star_eq, hY.2.star_eq]⟩

/-- The skew-adjoint subalgebra acts on the self-adjoint part by commutators. -/
theorem lie_mem_selfAdjointSubmodule (hX : X ∈ L.skewAdjointSubalgebra)
    (hY : Y ∈ L.selfAdjointSubmodule) : ⁅X, Y⁆ ∈ L.selfAdjointSubmodule := by
  rw [mem_skewAdjointSubalgebra, ← skewAdjoint.mem_iff] at hX
  rw [mem_selfAdjointSubmodule] at hY ⊢
  refine ⟨L.lie_mem hX.1 hY.1, ?_⟩
  rw [Ring.lie_def]
  exact hY.2.mul_sub_mul_of_mem_skewAdjoint hX.2

variable [Invertible (2 : R)]

/-- When 2 is invertible in the scalar ring, only zero is both skew-adjoint and self-adjoint. -/
theorem disjoint_skewAdjointSubalgebra_selfAdjointSubmodule (L : LieSubalgebra R A) :
    Disjoint L.skewAdjointSubalgebra.toSubmodule L.selfAdjointSubmodule :=
  Submodule.disjoint_def.mpr fun _ hK hP ↦
    (mem_selfAdjointSubmodule.mp hP).2.eq_zero_of_mem_skewAdjoint R
      (skewAdjoint.mem_iff.mpr (mem_skewAdjointSubalgebra.mp hK).2)

/-- When 2 is invertible in the scalar ring, a star-stable Lie subalgebra is the sum of its
skew-adjoint and self-adjoint parts. -/
theorem skewAdjointSubalgebra_sup_selfAdjointSubmodule (hL : ∀ X ∈ L, star X ∈ L) :
    L.skewAdjointSubalgebra.toSubmodule ⊔ L.selfAdjointSubmodule = L.toSubmodule := by
  refine le_antisymm (sup_le (fun _ h ↦ (mem_skewAdjointSubalgebra.mp h).1)
    (fun _ h ↦ (mem_selfAdjointSubmodule.mp h).1)) fun X hX ↦ ?_
  have hs := hL X hX
  rw [← StarModule.selfAdjointPart_add_skewAdjointPart R X, add_comm]
  refine Submodule.add_mem_sup
    (mem_skewAdjointSubalgebra.mpr ⟨?_, skewAdjoint.mem_iff.mp (skewAdjointPart R X).property⟩)
    (mem_selfAdjointSubmodule.mpr ⟨?_, (selfAdjointPart R X).property⟩)
  · rw [skewAdjointPart_apply_coe]
    exact L.smul_mem _ (L.sub_mem hX hs)
  · rw [selfAdjointPart_apply_coe]
    exact L.smul_mem _ (L.add_mem hX hs)

/-- When 2 is invertible in the scalar ring, addition identifies the product of the
skew-adjoint and self-adjoint parts with the star-stable Lie subalgebra. -/
def skewAdjointProdSelfAdjointEquiv (hL : ∀ X ∈ L, star X ∈ L) :
    (L.skewAdjointSubalgebra.toSubmodule × L.selfAdjointSubmodule) ≃ₗ[R] L.toSubmodule :=
  (Submodule.prodEquivSupOfDisjoint _ _ L.disjoint_skewAdjointSubalgebra_selfAdjointSubmodule).trans
    (LinearEquiv.ofEq _ _ (skewAdjointSubalgebra_sup_selfAdjointSubmodule hL))

@[simp]
theorem coe_skewAdjointProdSelfAdjointEquiv_apply (hL : ∀ X ∈ L, star X ∈ L)
    (p : L.skewAdjointSubalgebra.toSubmodule × L.selfAdjointSubmodule) :
    (skewAdjointProdSelfAdjointEquiv hL p : A) = (p.1 : A) + (p.2 : A) := by
  rw [skewAdjointProdSelfAdjointEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_prodEquivSupOfDisjoint_apply]

@[simp]
theorem coe_skewAdjointProdSelfAdjointEquiv_symm_apply_fst (hL : ∀ X ∈ L, star X ∈ L)
    (X : L.toSubmodule) :
    (((skewAdjointProdSelfAdjointEquiv hL).symm X).1 : A) = (skewAdjointPart R X.val : A) := by
  obtain ⟨⟨K, P⟩, rfl⟩ := (skewAdjointProdSelfAdjointEquiv hL).surjective X
  rw [LinearEquiv.symm_apply_apply, coe_skewAdjointProdSelfAdjointEquiv_apply, map_add,
    (mem_selfAdjointSubmodule.mp P.property).2.skewAdjointPart_apply R, add_zero]
  exact (skewAdjoint.coe_skewAdjointPart_apply R
    (skewAdjoint.mem_iff.mpr (mem_skewAdjointSubalgebra.mp K.property).2)).symm

@[simp]
theorem coe_skewAdjointProdSelfAdjointEquiv_symm_apply_snd (hL : ∀ X ∈ L, star X ∈ L)
    (X : L.toSubmodule) :
    (((skewAdjointProdSelfAdjointEquiv hL).symm X).2 : A) = (selfAdjointPart R X.val : A) := by
  apply add_left_cancel (a := (((skewAdjointProdSelfAdjointEquiv hL).symm X).1 : A))
  rw [← coe_skewAdjointProdSelfAdjointEquiv_apply hL, LinearEquiv.apply_symm_apply,
    coe_skewAdjointProdSelfAdjointEquiv_symm_apply_fst, add_comm,
    StarModule.selfAdjointPart_add_skewAdjointPart]

/-- When 2 is invertible in the scalar ring, every element of a star-stable Lie subalgebra is the
sum of a skew-adjoint and a self-adjoint element of it in exactly one way. -/
theorem existsUnique_add_skewAdjoint_selfAdjoint (hL : ∀ X ∈ L, star X ∈ L) (hX : X ∈ L) :
    ∃! p : A × A, p.1 ∈ L.skewAdjointSubalgebra ∧ p.2 ∈ L.selfAdjointSubmodule ∧
      X = p.1 + p.2 := by
  obtain ⟨⟨K, P⟩, hp, hu⟩ := (skewAdjointProdSelfAdjointEquiv hL).bijective.existsUnique ⟨X, hX⟩
  refine ⟨(K, P), ⟨K.property, P.property, ?_⟩, ?_⟩
  · simpa only [coe_skewAdjointProdSelfAdjointEquiv_apply] using (congrArg Subtype.val hp).symm
  rintro ⟨Y, Z⟩ ⟨hY, hZ, hYZ⟩
  have heq := hu (⟨Y, hY⟩, ⟨Z, hZ⟩) (by
    simpa only [Subtype.ext_iff, coe_skewAdjointProdSelfAdjointEquiv_apply] using hYZ.symm)
  exact congrArg (fun p ↦ (p.1.val, p.2.val)) heq

end LieSubalgebra
