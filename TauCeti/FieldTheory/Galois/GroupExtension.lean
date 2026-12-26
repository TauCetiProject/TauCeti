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

/-- Conjugation on the relative group is independent of the lift of the automorphism of
the intermediate field. -/
theorem conjugation_lift_independent [IsMulCommutative Gal(E/L)] {σ τ : Gal(E/K)}
    (h : AlgEquiv.restrictNormalHom L σ = AlgEquiv.restrictNormalHom L τ) (x : Gal(E/L)) :
    σ * AlgEquiv.restrictScalarsHom K x * σ⁻¹ =
      τ * AlgEquiv.restrictScalarsHom K x * τ⁻¹ := by
  let S := galoisGroupExtension K L E
  have h' : S.rightHom σ = S.rightHom τ := by simpa [S] using h
  have he := TauCeti.GroupExtension.conjAct_eq_of_rightHom_eq (S := S) h'
  have hh : S.inl (S.conjAct σ x) = S.inl (S.conjAct τ x) :=
    congrArg (fun e : MulAut Gal(E/L) ↦ S.inl (e x)) he
  rw [S.inl_conjAct_comm, S.inl_conjAct_comm] at hh
  simpa only [S, galoisGroupExtension_inl] using hh

end TauCeti
