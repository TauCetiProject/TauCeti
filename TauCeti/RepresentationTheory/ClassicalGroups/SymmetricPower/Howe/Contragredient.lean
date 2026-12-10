/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Contragredient
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Howe.Decomposition

import TauCeti.RepresentationTheory.ClassicalGroups.InverseTranspose
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.Rep.DirectSum.Basic

/-!
# Howe duality for inverse-left substitution on rectangular forms

For the compact pair `U(m) × U(n)` acting by `P(Z) ↦ P(g⁻¹ * Z * h)`, the representation
on degree-`d` forms is equivalent to the direct sum of matching-shape summands with the
first Schur factor dualized.
The comparison takes the transpose-left decomposition, pulls it back along inverse transpose
on the first unitary group, and identifies the changed Weyl action with its linear dual.

This is the inverse-left convention in polynomial Howe duality; see R. Howe,
*Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
-/

public section

open Matrix MvPolynomial Representation
open scoped TensorProduct

namespace TauCeti

/-- The compact Howe decomposition for `P(Z) ↦ P(g⁻¹ * Z * h)`: dualize the first Schur
factor, retaining the same partitions of `d` with at most `min m n` rows. -/
theorem nonempty_equiv_rectangularHomogeneousMatrixRepInvLeft_unitary (m n d : ℕ) :
    Nonempty (Representation.Equiv ((rectangularHomogeneousMatrixRepInvLeft d).comp
      ((Unitary.toUnits : unitaryGroup (Fin m) ℂ →* GL (Fin m) ℂ).prodMap
        (Unitary.toUnits : unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ)))
      (directSum fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} ↦
        externalTensor (((weylRepOfShape ℂ m (YoungDiagram.ofPartition μ.val)).dual).comp
          Unitary.toUnits) ((weylRepOfShape ℂ n (YoungDiagram.ofPartition μ.val)).comp
          Unitary.toUnits))) := by
  obtain ⟨e⟩ := nonempty_equiv_rectangularHomogeneousMatrixRep_unitary m n d
  let α := (UnitaryGroup.conj (n := Fin m) (R := ℂ)).toMonoidHom.prodMap
    (MonoidHom.id (unitaryGroup (Fin n) ℂ))
  have he := e.res α
  have hleft : ((rectangularHomogeneousMatrixRep d).comp
      ((Unitary.toUnits : unitaryGroup (Fin m) ℂ →* GL (Fin m) ℂ).prodMap
        (Unitary.toUnits : unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))).comp α =
      (rectangularHomogeneousMatrixRepInvLeft d).comp
        (Unitary.toUnits.prodMap Unitary.toUnits) := by
    ext ⟨u, v⟩ : 1
    simp [α, rectangularHomogeneousMatrixRepInvLeft_def,
      UnitaryGroup.toUnits_conj_eq_inverseTranspose, -UnitaryGroup.toUnits_conj]
  rw [hleft] at he
  refine ⟨he.trans ((directSumCompEquiv α).trans (directSumEquivCongr fun μ ↦ ?_))⟩
  let shape := YoungDiagram.ofPartition μ.val
  let ρ := weylRepOfShape ℂ m shape
  have hρ : IsRationalRep ρ := (isPolynomialRep_weylRepOfShape m shape).isRationalRep
  have := hρ.isSemisimpleRepresentation (W := (weylModuleOfShape ℂ m shape).toSubmodule)
  let f := (nonempty_equiv_comp_inverseTranspose_dual
    (V := (weylModuleOfShape ℂ m shape).toSubmodule) ρ).some
  have hright : (unitaryHoweSummand m n shape).comp α = externalTensor
      ((ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom).comp Unitary.toUnits)
      ((weylRepOfShape ℂ n shape).comp Unitary.toUnits) := by
    ext ⟨u, v⟩ : 1
    simp [α, ρ, unitaryHoweSummand_def, externalTensor_apply,
      UnitaryGroup.toUnits_conj_eq_inverseTranspose, -UnitaryGroup.toUnits_conj]
  rw [hright]
  exact (f.res Unitary.toUnits).externalTensor (.refl _)

end TauCeti
