/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Algebra.Lie.SkewAdjoint.Star
public import TauCeti.LinearAlgebra.Projection.ProdEquiv

/-!
# Adjoint parts of a Lie subalgebra

Star-stability gives a direct sum by the two adjoint projections and
`Submodule.prodEquivSupOfDisjoint`. The bracket rules hold even without stability.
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
  rw [mem_skewAdjointSubalgebra] at hX
  rw [mem_selfAdjointSubmodule] at hY ⊢
  refine ⟨L.lie_mem hX.1 hY.1, ?_⟩
  simp [IsSelfAdjoint, Ring.lie_def, hX.2, hY.2.star_eq, sub_eq_add_neg, add_comm]

variable [Invertible (2 : R)]

theorem disjoint_skewAdjointSubalgebra_selfAdjointSubmodule (L : LieSubalgebra R A) :
    Disjoint L.skewAdjointSubalgebra.toSubmodule L.selfAdjointSubmodule := by
  refine Submodule.disjoint_def.mpr fun X hK hP ↦ ?_
  have h := (mem_skewAdjointSubalgebra.mp hK).2.symm.trans
    (mem_selfAdjointSubmodule.mp hP).2.star_eq
  have hx : X + X = 0 := by simpa only [neg_add_cancel] using congrArg (· + X) h.symm
  rw [← invOf_two_smul_add_invOf_two_smul R X, ← smul_add, hx, smul_zero]

theorem skewAdjointSubalgebra_sup_selfAdjointSubmodule (hL : ∀ X ∈ L, star X ∈ L) :
    L.skewAdjointSubalgebra.toSubmodule ⊔ L.selfAdjointSubmodule = L.toSubmodule := by
  refine le_antisymm (sup_le (fun _ h ↦ h.1) (fun _ h ↦ h.1)) fun X hX ↦ ?_
  have hs := hL X hX
  rw [← StarModule.selfAdjointPart_add_skewAdjointPart R X, add_comm]
  refine Submodule.add_mem_sup ⟨?_, TauCeti.skewAdjoint.mem_lieSubalgebra.mpr
    (skewAdjointPart R X).property⟩
    ⟨?_, (selfAdjointPart R X).property⟩
  · rw [skewAdjointPart_apply_coe]
    exact L.smul_mem _ (L.sub_mem hX hs)
  · rw [selfAdjointPart_apply_coe]
    exact L.smul_mem _ (L.add_mem hX hs)

/-- Addition gives the Cartan decomposition of a star-stable Lie subalgebra. -/
def cartanEquiv (hL : ∀ X ∈ L, star X ∈ L) :
    (L.skewAdjointSubalgebra.toSubmodule × L.selfAdjointSubmodule) ≃ₗ[R] L.toSubmodule :=
  (Submodule.prodEquivSupOfDisjoint _ _ L.disjoint_skewAdjointSubalgebra_selfAdjointSubmodule).trans
    (LinearEquiv.ofEq _ _ (skewAdjointSubalgebra_sup_selfAdjointSubmodule hL))

@[simp]
theorem coe_cartanEquiv_apply (hL : ∀ X ∈ L, star X ∈ L)
    (p : L.skewAdjointSubalgebra.toSubmodule × L.selfAdjointSubmodule) :
    (cartanEquiv hL p : A) = (p.1 : A) + (p.2 : A) :=
  Submodule.coe_prodEquivSupOfDisjoint_apply _ _
    L.disjoint_skewAdjointSubalgebra_selfAdjointSubmodule p

/-- The two summands of the Cartan decomposition are unique as ambient elements. -/
theorem existsUnique_add_skewAdjoint_selfAdjoint (hL : ∀ X ∈ L, star X ∈ L) (hX : X ∈ L) :
    ∃! p : A × A, p.1 ∈ L.skewAdjointSubalgebra ∧ p.2 ∈ L.selfAdjointSubmodule ∧
      X = p.1 + p.2 := by
  obtain ⟨⟨K, P⟩, hp⟩ := (cartanEquiv hL).surjective ⟨X, hX⟩
  refine ⟨(K, P), ⟨K.property, P.property, ?_⟩, ?_⟩
  · simpa only [coe_cartanEquiv_apply] using (congrArg Subtype.val hp).symm
  rintro ⟨Y, Z⟩ ⟨hY, hZ, hYZ⟩
  have heq : (⟨Y, hY⟩, ⟨Z, hZ⟩) = (K, P) :=
    (cartanEquiv hL).injective (by rw [hp, Subtype.ext_iff, coe_cartanEquiv_apply]; exact hYZ.symm)
  exact congrArg (fun p ↦ (p.1.val, p.2.val)) heq

end LieSubalgebra
