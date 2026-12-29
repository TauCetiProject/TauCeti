/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Howe.Decomposition
import TauCeti.RepresentationTheory.ClassicalGroups.Rational.ExternalTensor
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Howe.Cauchy.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Rectangular
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.Invariants

/-!
# Polynomial Howe duality for a pair of complex general linear groups

On degree-`d` forms on rectangular matrices, the two-sided transpose action
`P(Z) ↦ P(gᵀ * Z * h)` of `GL_m(ℂ) × GL_n(ℂ)` splits into the external tensor products of
Schur modules of matching shape. The shapes are the partitions of `d` with at most `min m n`
rows; the summands are irreducible and pairwise inequivalent.

The decomposition itself is the case `k = ℂ` of the Cauchy decomposition
`TauCeti.cauchyDecomposition`, which holds over every field of characteristic zero. Irreducibility
and inequivalence of the summands come from the compact group: each factor acts rationally both
on the forms and on the summands, so Weyl's unitarian trick transports these properties of the
compact summands `TauCeti.unitaryHoweSummand` to the full groups.

## References

* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
* The decomposition with irreducible, pairwise inequivalent summands is
  `GlobalTheory.Published.GLHoweDuality`, stated through `GlobalTheory.GLDuality.DualAlong`, in
  Levent Alpöge's Lean formalization of the Riemann hypothesis for Dirichlet L-functions,
  <https://github.com/leanprover-community/riemann-hypothesis>, commit `9c9f665`, in
  `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/`
  `IrreducibleDistinctUnitary.lean`. Here irreducibility and inequivalence are obtained from the
  compact group by Weyl's unitarian trick.
-/

public section

open Matrix MvPolynomial Representation
open scoped TensorProduct

namespace TauCeti

-- Use the same additive-group structure as the compact summand for irreducibility.
attribute [local instance] weylTensorAddCommGroup

/-- The Howe summand of shape `μ` for the full general linear groups: the external tensor
product of the two Schur modules of that shape. -/
noncomputable def generalLinearHoweSummand (m n : ℕ) (μ : YoungDiagram) :
    Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ)
      ((weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n μ).toSubmodule) :=
  (weylRepOfShape ℂ m μ).externalTensor (weylRepOfShape ℂ n μ)

/-- The general linear Howe summand acts by the external tensor of the two Weyl actions. -/
theorem generalLinearHoweSummand_def (m n : ℕ) (μ : YoungDiagram) :
    generalLinearHoweSummand m n μ =
      (weylRepOfShape ℂ m μ).externalTensor (weylRepOfShape ℂ n μ) :=
  (rfl)

/-- The two matrices act on their respective factors of a pure tensor. -/
@[simp] theorem generalLinearHoweSummand_apply_tmul {m n : ℕ} {μ : YoungDiagram}
    (g : GL (Fin m) ℂ × GL (Fin n) ℂ)
    (x : (weylModuleOfShape ℂ m μ).toSubmodule) (y : (weylModuleOfShape ℂ n μ).toSubmodule) :
    generalLinearHoweSummand m n μ g (x ⊗ₜ[ℂ] y) =
      weylRepOfShape ℂ m μ g.1 x ⊗ₜ[ℂ] weylRepOfShape ℂ n μ g.2 y := by
  rw [generalLinearHoweSummand_def, externalTensor_apply_tmul]

/-- Restricting the two general linear factors to the unitary groups gives the compact
Howe summand on the same tensor product. -/
@[simp] theorem generalLinearHoweSummand_comp_prodMap_toUnits (m n : ℕ) (μ : YoungDiagram) :
    (generalLinearHoweSummand m n μ).comp
      ((Unitary.toUnits : unitaryGroup (Fin m) ℂ →* GL (Fin m) ℂ).prodMap
        (Unitary.toUnits : unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ)) =
      unitaryHoweSummand m n μ := by
  ext g : 1
  simp [generalLinearHoweSummand_def, unitaryHoweSummand_def]

private theorem isRationalRep_generalLinearHoweSummand_comp_inl (m n : ℕ) (μ : YoungDiagram) :
    IsRationalRep ((generalLinearHoweSummand m n μ).comp
      (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))) := by
  rw [generalLinearHoweSummand_def]
  exact ((isPolynomialRep_weylRepOfShape m μ).externalTensor_comp_inl
    (weylRepOfShape ℂ n μ)).isRationalRep

private theorem isRationalRep_generalLinearHoweSummand_comp_inr (m n : ℕ) (μ : YoungDiagram) :
    IsRationalRep ((generalLinearHoweSummand m n μ).comp
      (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ))) := by
  rw [generalLinearHoweSummand_def]
  exact ((isPolynomialRep_weylRepOfShape n μ).externalTensor_comp_inr
    (weylRepOfShape ℂ m μ)).isRationalRep

/-- The Howe summand is irreducible exactly when its shape fits in both ranks. -/
@[simp] theorem isIrreducible_generalLinearHoweSummand_iff {m n : ℕ} {μ : YoungDiagram} :
    Representation.IsIrreducible
      (V := (weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n μ).toSubmodule)
      (generalLinearHoweSummand m n μ) ↔ μ.colLen 0 ≤ min m n := by
  rw [← isIrreducible_comp_prodMap_toUnits_iff
    (isRationalRep_generalLinearHoweSummand_comp_inl m n μ)
    (isRationalRep_generalLinearHoweSummand_comp_inr m n μ)]
  simp

/-- When the first shape fits in both ranks, its Howe summand is equivalent to another
summand for the same pair of groups exactly when their shapes agree. -/
@[simp] theorem nonempty_equiv_generalLinearHoweSummand_iff {m n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ min m n) :
    Nonempty ((generalLinearHoweSummand m n μ).Equiv (generalLinearHoweSummand m n ν)) ↔ μ = ν := by
  rw [← nonempty_equiv_comp_prodMap_toUnits_iff
    (isRationalRep_generalLinearHoweSummand_comp_inl m n μ)
    (isRationalRep_generalLinearHoweSummand_comp_inr m n μ)
    (isRationalRep_generalLinearHoweSummand_comp_inl m n ν)
    (isRationalRep_generalLinearHoweSummand_comp_inr m n ν)]
  simp [hμ]

/-- **Polynomial Howe duality for `GL_m(ℂ) × GL_n(ℂ)`.** Under the action
`P(Z) ↦ P(gᵀ * Z * h)`, degree-`d` rectangular forms split as the direct sum of the external
products of the two Schur modules of each shape, indexed by partitions of `d` with at most
`min m n` rows. The decomposition includes the case of rank zero. -/
theorem nonempty_equiv_rectangularHomogeneousMatrixRep (m n d : ℕ) :
    Nonempty (Representation.Equiv
      (rectangularHomogeneousMatrixRep (m := Fin m) (n := Fin n) (R := ℂ) d)
      (directSum fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} ↦
        generalLinearHoweSummand m n (YoungDiagram.ofPartition μ.val))) := by
  simp only [generalLinearHoweSummand_def]
  exact ⟨(cauchyDecomposition ℂ m n d).symm⟩

end TauCeti
