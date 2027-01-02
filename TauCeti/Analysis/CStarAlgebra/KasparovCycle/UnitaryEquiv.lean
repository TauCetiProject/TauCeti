/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.KasparovCycle.Basic

/-!
# Unitary equivalences of Kasparov cycles

`TauCeti.KasparovCycle.IsUnitarilyEquivalent` says that some module unitary carries one Kasparov
cycle to another. This file keeps the unitary as data: a *unitary equivalence* of Kasparov cycles
`(E, φ, F)` and `(E', φ', F')`, on possibly different modules, is a module unitary `E ≅ E'` that
intertwines the gradings, the representations and the operators. Unitary equivalences compose, with
identities and inverses, pull back along graded `⋆`-homomorphisms and pass to opposite cycles.

It also records the graded commutator condition of a cycle on homogeneous elements, and the
restriction of the zero-operator cycle of a representation by module-compact operators.

## Main declarations

* `TauCeti.KasparovCycle.commutator_mem_of_mem_even`, `commutator_mem_of_mem_odd`: the graded
  commutator condition on homogeneous elements.
* `TauCeti.KasparovCycle.UnitaryEquiv`: unitary equivalences of cycles, with `refl`, `symm` and
  `trans`, `comap` and `opposite`.
* `TauCeti.KasparovCycle.UnitaryEquiv.map_toUnitary`: transport along the unitary of a unitary
  equivalence gives the other cycle.
* `TauCeti.KasparovCycle.nonempty_unitaryEquiv_iff`: comparison with `IsUnitarilyEquivalent`.
* `TauCeti.KasparovCycle.comap_ofCompact`: the restriction of a zero-operator cycle.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Definitions 17.1.1 and 17.3.1.
-/

public section

open CStarModule TauCeti.AdjointableMap

namespace TauCeti.KasparovCycle

variable {A A' B : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [NonUnitalRing A'] [StarRing A'] [Module ℂ A']
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {α : StarGrading A} {α' : StarGrading A'} {β : StarGrading B} {E E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul B E] [CStarModule B E]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [SMul B E₁] [CStarModule B E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [SMul B E₂] [CStarModule B E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [SMul B E₃] [CStarModule B E₃]

/-- The operator of a cycle commutes with the representation of an even element, modulo
module-compact operators. -/
theorem commutator_mem_of_mem_even (P : KasparovCycle α β E) {a : A} (ha : a ∈ α.even) :
    P.op * P.rep a - P.rep a * P.op ∈ compactOperator B E E :=
  (mul_rep_sub_rep_mul_mem_iff_homogeneous.1 P.op_mul_rep_sub_mem).1 a ha

/-- The operator of a cycle anticommutes with the representation of an odd element, modulo
module-compact operators. -/
theorem commutator_mem_of_mem_odd (P : KasparovCycle α β E) {a : A} (ha : a ∈ α.odd) :
    P.op * P.rep a + P.rep a * P.op ∈ compactOperator B E E :=
  (mul_rep_sub_rep_mul_mem_iff_homogeneous.1 P.op_mul_rep_sub_mem).2 a ha

/-- Restricting the cycle with the zero operator of a representation by module-compact operators
gives the cycle with the zero operator of the restricted representation. -/
@[simp]
theorem comap_ofCompact {S : CStarModuleGrading β E} {φ : A →⋆ₙₐ[ℂ] AdjointableMap B E E}
    (hE : IsCountablyGenerated B E) (hφ : α.IsGradedHom S.operatorGrading φ)
    (hK : ∀ a, φ a ∈ compactOperator B E E) (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) :
    (ofCompact S φ hE hφ hK).comap f hf =
      ofCompact S (φ.comp f) hE (hφ.comp hf) (fun a ↦ by simpa using hK (f a)) :=
  KasparovCycle.ext (by simp) (by simp) (by simp)

/-- A unitary equivalence of Kasparov cycles: a module unitary intertwining the gradings, the
representations and the operators. -/
@[ext]
structure UnitaryEquiv (P : KasparovCycle α β E) (Q : KasparovCycle α β E₁) where
  /-- The underlying module unitary. -/
  toUnitary : CStarModuleUnitary B E E₁
  /-- The unitary intertwines the gradings. -/
  map_grading : ∀ x, toUnitary (P.grading x) = Q.grading (toUnitary x)
  /-- The unitary intertwines the representations. -/
  map_rep : ∀ a x, toUnitary (P.rep a x) = Q.rep a (toUnitary x)
  /-- The unitary intertwines the operators. -/
  map_op : ∀ x, toUnitary (P.op x) = Q.op (toUnitary x)

attribute [simp] UnitaryEquiv.map_grading UnitaryEquiv.map_rep UnitaryEquiv.map_op

namespace UnitaryEquiv

/-- The identity unitary equivalence. -/
noncomputable def refl (P : KasparovCycle α β E) : UnitaryEquiv P P where
  toUnitary := .refl B E
  map_grading _ := by simp
  map_rep _ _ := by simp
  map_op _ := by simp

variable {P : KasparovCycle α β E} {Q : KasparovCycle α β E₁} {R : KasparovCycle α β E₂}

/-- The inverse of a unitary equivalence. -/
noncomputable def symm (U : UnitaryEquiv P Q) : UnitaryEquiv Q P where
  toUnitary := U.toUnitary.symm
  map_grading y := by
    rw [U.toUnitary.symm_apply_eq, U.map_grading, U.toUnitary.apply_symm_apply]
  map_rep a y := by
    rw [U.toUnitary.symm_apply_eq, U.map_rep, U.toUnitary.apply_symm_apply]
  map_op y := by
    rw [U.toUnitary.symm_apply_eq, U.map_op, U.toUnitary.apply_symm_apply]

/-- The composite of two unitary equivalences. -/
noncomputable def trans (U : UnitaryEquiv P Q) (V : UnitaryEquiv Q R) : UnitaryEquiv P R where
  toUnitary := U.toUnitary.trans V.toUnitary
  map_grading x := by simp
  map_rep a x := by simp
  map_op x := by simp

@[simp] theorem refl_toUnitary (P : KasparovCycle α β E) : (refl P).toUnitary = .refl B E :=
  (rfl)

@[simp] theorem symm_toUnitary (U : UnitaryEquiv P Q) : U.symm.toUnitary = U.toUnitary.symm :=
  (rfl)

@[simp] theorem trans_toUnitary (U : UnitaryEquiv P Q) (V : UnitaryEquiv Q R) :
    (U.trans V).toUnitary = U.toUnitary.trans V.toUnitary :=
  (rfl)

@[simp] theorem symm_refl (P : KasparovCycle α β E) : (refl P).symm = refl P :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem symm_symm (U : UnitaryEquiv P Q) : U.symm.symm = U :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem symm_trans (U : UnitaryEquiv P Q) (V : UnitaryEquiv Q R) :
    (U.trans V).symm = V.symm.trans U.symm :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem refl_trans (U : UnitaryEquiv P Q) : (refl P).trans U = U :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem trans_refl (U : UnitaryEquiv P Q) : U.trans (refl Q) = U :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem self_trans_symm (U : UnitaryEquiv P Q) : U.trans U.symm = refl P :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem symm_trans_self (U : UnitaryEquiv P Q) : U.symm.trans U = refl Q :=
  UnitaryEquiv.ext (by simp)

@[simp] theorem trans_assoc {T : KasparovCycle α β E₃} (U : UnitaryEquiv P Q)
    (V : UnitaryEquiv Q R) (W : UnitaryEquiv R T) :
    (U.trans V).trans W = U.trans (V.trans W) :=
  UnitaryEquiv.ext (by simp [CStarModuleUnitary.trans_assoc])

/-- Transport along a unitary equivalence identifies the two module gradings. -/
@[simp] theorem grading_map_toUnitary (U : UnitaryEquiv P Q) :
    P.grading.map U.toUnitary = Q.grading :=
  CStarModuleGrading.ext fun _ ↦ by simp

/-- Conjugation by a unitary equivalence carries one representation to the other. -/
@[simp] theorem conjStarAlgEquiv_rep (U : UnitaryEquiv P Q) (a : A) :
    U.toUnitary.conjStarAlgEquiv (P.rep a) = Q.rep a :=
  AdjointableMap.ext fun y ↦ by simp

/-- Conjugation by a unitary equivalence carries one operator to the other. -/
@[simp] theorem conjStarAlgEquiv_op (U : UnitaryEquiv P Q) :
    U.toUnitary.conjStarAlgEquiv P.op = Q.op :=
  AdjointableMap.ext fun y ↦ by simp

/-- Transport of a cycle along the unitary of a unitary equivalence gives the other cycle. -/
@[simp] theorem map_toUnitary (U : UnitaryEquiv P Q) : P.map U.toUnitary = Q :=
  KasparovCycle.ext (by simp) (NonUnitalStarAlgHom.ext fun a ↦ by simp) (by simp)

/-- The cycles of a unitary equivalence are unitarily equivalent. -/
theorem isUnitarilyEquivalent (U : UnitaryEquiv P Q) : P.IsUnitarilyEquivalent Q :=
  isUnitarilyEquivalent_iff.2 ⟨U.toUnitary, U.map_toUnitary⟩

/-- Unitary equivalence preserves and reflects degeneracy. -/
theorem isDegenerate_iff (U : UnitaryEquiv P Q) : P.IsDegenerate ↔ Q.IsDegenerate :=
  U.isUnitarilyEquivalent.isDegenerate_iff

/-- Pull back a unitary equivalence along a graded `⋆`-homomorphism. -/
noncomputable def comap (U : UnitaryEquiv P Q) (f : A' →⋆ₙₐ[ℂ] A) (hf : α'.IsGradedHom α f) :
    UnitaryEquiv (P.comap f hf) (Q.comap f hf) where
  toUnitary := U.toUnitary
  map_grading x := by simp
  map_rep a x := by simp
  map_op x := by simp

@[simp] theorem comap_toUnitary (U : UnitaryEquiv P Q) (f : A' →⋆ₙₐ[ℂ] A)
    (hf : α'.IsGradedHom α f) : (U.comap f hf).toUnitary = U.toUnitary :=
  (rfl)

/-- A unitary equivalence intertwines the opposite cycles. -/
noncomputable def opposite (U : UnitaryEquiv P Q) : UnitaryEquiv P.opposite Q.opposite where
  toUnitary := U.toUnitary
  map_grading x := by simp
  map_rep a x := by simp
  map_op x := by simp

@[simp] theorem opposite_toUnitary (U : UnitaryEquiv P Q) :
    U.opposite.toUnitary = U.toUnitary :=
  (rfl)

end UnitaryEquiv

/-- Two cycles are unitarily equivalent if and only if there is a unitary equivalence between
them. -/
theorem nonempty_unitaryEquiv_iff {P : KasparovCycle α β E} {Q : KasparovCycle α β E₁} :
    Nonempty (UnitaryEquiv P Q) ↔ P.IsUnitarilyEquivalent Q :=
  ⟨fun ⟨U⟩ ↦ U.isUnitarilyEquivalent, fun h ↦
    let ⟨U, hS, hφ, hF⟩ := isUnitarilyEquivalent_iff_intertwining.1 h
    ⟨⟨U, hS, hφ, hF⟩⟩⟩

end TauCeti.KasparovCycle
