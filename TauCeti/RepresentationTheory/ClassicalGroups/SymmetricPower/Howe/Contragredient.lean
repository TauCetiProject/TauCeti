/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Homogeneous.Contragredient
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
public import TauCeti.RepresentationTheory.Tensor.External

import TauCeti.RepresentationTheory.ClassicalGroups.InverseTranspose
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Howe.Cauchy.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible

/-!
# Howe duality for inverse-left substitution on rectangular forms

For `GL_m(k) × GL_n(k)` over a field `k` of characteristic zero, the inverse-left action
`P(Z) ↦ P(g⁻¹ * Z * h)` on degree-`d` forms decomposes into matching-shape Schur tensor products
with the first factor dualized. We pull back the Cauchy decomposition along inverse transpose
on the first factor and identify the changed Weyl action with its linear dual. Restriction over
`ℂ` gives the corresponding decomposition for `U(m) × U(n)`.

This is the inverse-left convention in polynomial Howe duality; see R. Howe,
*Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
-/

public section

open Matrix MvPolynomial Representation
open scoped TensorProduct

namespace TauCeti

/-- The inverse-left Cauchy decomposition over a field of characteristic zero: for
`P(Z) ↦ P(g⁻¹ * Z * h)`, the summands are the matching-shape Schur tensor products with the
first factor dualized, indexed by partitions of `d` with at most `min m n` rows. -/
theorem nonempty_equiv_rectangularHomogeneousMatrixRepInvLeft (k : Type*) [Field k] [CharZero k]
    (m n d : ℕ) :
    Nonempty (Representation.Equiv
      (rectangularHomogeneousMatrixRepInvLeft (m := Fin m) (n := Fin n) (R := k) d)
      (directSum fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} ↦
        externalTensor (weylRepOfShape k m (YoungDiagram.ofPartition μ.val)).dual
          (weylRepOfShape k n (YoungDiagram.ofPartition μ.val)))) := by
  let α := (GeneralLinearGroup.inverseTranspose (n := Fin m) (A := k)).toMonoidHom.prodMap
    (MonoidHom.id (GL (Fin n) k))
  rw [rectangularHomogeneousMatrixRepInvLeft_def]
  refine ⟨((cauchyDecomposition k m n d).symm.res α).trans
    ((directSumCompEquiv α).trans (directSumEquivCongr fun μ ↦ ?_))⟩
  let shape := YoungDiagram.ofPartition μ.val
  let ρ := weylRepOfShape k m shape
  let σ := weylRepOfShape k n shape
  have hm : shape.colLen 0 ≤ m := (YoungDiagram.colLen_zero_ofPartition μ.val).trans_le
    (μ.property.trans (min_le_left m n))
  have hsimple := (irreducible_iff_isSimpleModule_asModule
    (V := (weylModuleOfShape k m shape).toSubmodule) ρ).mp
    ((isIrreducible_weylRepOfShape_iff (k := k) shape).mpr hm)
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
    (V := (weylModuleOfShape k m shape).toSubmodule) ρ).mpr inferInstance
  have h : (ρ.externalTensor σ).comp α =
      externalTensor (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom) σ := by
    ext g : 1
    simp [α, externalTensor_apply]
  rw [h]
  exact (nonempty_equiv_comp_inverseTranspose_dual
    (V := (weylModuleOfShape k m shape).toSubmodule) ρ).some.externalTensor (.refl σ)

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
  obtain ⟨e⟩ := nonempty_equiv_rectangularHomogeneousMatrixRepInvLeft ℂ m n d
  let ι := (Unitary.toUnits : unitaryGroup (Fin m) ℂ →* GL (Fin m) ℂ).prodMap
    (Unitary.toUnits : unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ)
  refine ⟨(e.res ι).trans ((directSumCompEquiv ι).trans (directSumEquivCongr fun μ ↦ ?_))⟩
  refine Representation.Equiv.mk (LinearEquiv.refl ℂ _) fun g ↦ ?_
  simp [ι, externalTensor_apply]

end TauCeti
