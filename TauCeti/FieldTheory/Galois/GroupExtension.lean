/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Quotient
import TauCeti.FieldTheory.KrullTopology
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection

/-!
# The exact sequence of Galois groups in a normal tower

Restriction to the intermediate field is the quotient in the exact sequence, and restriction
of scalars gives the inclusion of the relative Galois group. These maps carry the quotient
and induced Krull topologies, respectively.
-/

public section

open Topology
open scoped IsMulCommutative

namespace TauCeti

variable (K L E : Type*) [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]

variable [Normal K L] [Normal K E]

/-- Restriction in a Galois tower gives an exact sequence of Galois groups. -/
noncomputable def galoisGroupExtension : GroupExtension Gal(E/L) Gal(E/K) Gal(L/K) where
  inl := AlgEquiv.restrictScalarsHom K
  rightHom := AlgEquiv.restrictNormalHom L
  inl_injective := AlgEquiv.restrictScalarsHom_injective K
  range_inl_eq_ker_rightHom := AlgEquiv.range_restrictScalarsHom_eq_ker_restrictNormalHom K L E
  rightHom_surjective := AlgEquiv.restrictNormalHom_surjective E

/-- The inclusion of the relative group forgets the intermediate base field. -/
@[simp]
theorem galoisGroupExtension_inl : (galoisGroupExtension K L E).inl =
    AlgEquiv.restrictScalarsHom K := (rfl)

/-- The projection of the exact sequence is restriction to the intermediate field. -/
@[simp]
theorem galoisGroupExtension_rightHom : (galoisGroupExtension K L E).rightHom =
    AlgEquiv.restrictNormalHom L := (rfl)

/-- In the ambient Galois group the action on the relative group is ordinary conjugation. -/
theorem restrictScalarsHom_galoisGroupExtension_conjAct (σ : Gal(E/K)) (x : Gal(E/L)) :
    AlgEquiv.restrictScalarsHom K ((galoisGroupExtension K L E).conjAct σ x) =
      σ * AlgEquiv.restrictScalarsHom K x * σ⁻¹ :=
  (galoisGroupExtension K L E).inl_conjAct_comm

/-- The action on a relative automorphism evaluated at a field element. -/
@[simp]
theorem galoisGroupExtension_conjAct_apply (σ : Gal(E/K)) (x : Gal(E/L)) (e : E) :
    (galoisGroupExtension K L E).conjAct σ x e = σ (x (σ⁻¹ e)) :=
  DFunLike.congr_fun (restrictScalarsHom_galoisGroupExtension_conjAct K L E σ x) e

/-- Inclusion of the relative Galois group induces its Krull topology. -/
theorem isInducing_galoisGroupExtension_inl :
    IsInducing (galoisGroupExtension K L E).inl := by
  rw [galoisGroupExtension_inl]
  exact (AlgEquiv.isEmbedding_restrictScalarsHom K L E).isInducing

/-- The projection of the Galois group extension induces the quotient Krull topology. -/
theorem isQuotientMap_galoisGroupExtension_rightHom :
    IsQuotientMap (galoisGroupExtension K L E).rightHom := by
  simpa only [galoisGroupExtension_rightHom, AlgHom.restrictNormalHom_toAlgHom] using
    (IsScalarTower.toAlgHom K L E).isQuotientMap_restrictNormalHom

/-- When `Gal(E/L)` is abelian, conjugation on the relative Galois group depends only
on the restriction of the conjugating automorphism to `L`. -/
theorem conjugation_lift_independent [IsMulCommutative Gal(E/L)] {σ τ : Gal(E/K)}
    (h : AlgEquiv.restrictNormalHom L σ = AlgEquiv.restrictNormalHom L τ) (x : Gal(E/L)) :
    σ * AlgEquiv.restrictScalarsHom K x * σ⁻¹ =
      τ * AlgEquiv.restrictScalarsHom K x * τ⁻¹ := by
  rw [← restrictScalarsHom_galoisGroupExtension_conjAct K L E σ,
    ← restrictScalarsHom_galoisGroupExtension_conjAct K L E τ,
    TauCeti.GroupExtension.conjAct_eq_of_rightHom_eq (S := galoisGroupExtension K L E)
      (e := σ) (e' := τ) h]

end TauCeti
