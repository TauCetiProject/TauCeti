/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Howe.Character
public import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Unitary
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Irreducible.ExternalTensor
import TauCeti.RepresentationTheory.Rep.DirectSum.AsModule
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.Topology.Algebra.MvPolynomial.MatrixAction
import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Polynomial Howe duality on the compact pair

The action `P(Z) ↦ P(uᵀ * Z * v)` of `U(m) × U(n)` on homogeneous rectangular forms of degree
`d` is the direct sum of the external tensor products of the two Schur modules of shape `μ`,
once for each partition `μ` of `d` with at most `min m n` parts. These summands are irreducible
and pairwise inequivalent. This is the multiplicity-free decomposition for the compact dual pair.

## Main definitions

* `TauCeti.unitaryHoweSummand`: the external tensor product of the restrictions to `U(m)` and
  `U(n)` of the two Schur modules of a shape.

## Main results

* `TauCeti.nonempty_equiv_rectangularHomogeneousMatrixRep_unitary`: **polynomial Howe duality
  for `U(m) × U(n)`**, the equivariant direct sum decomposition of the forms of degree `d`.
* `TauCeti.isIrreducible_unitaryHoweSummand_iff`: a compact Howe summand is irreducible exactly
  when its shape has at most `min m n` rows.
* `TauCeti.nonempty_equiv_unitaryHoweSummand_iff`: an irreducible compact Howe summand
  determines its shape.
* `TauCeti.char_unitaryHoweSummand`: the character of a compact Howe summand is the product of
  the two Schur characters.

## References

* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
* The decomposition with irreducible, pairwise inequivalent summands is the unitary half of
  `GlobalTheory.Published.GLHoweDuality`, stated through `GlobalTheory.GLDuality.DualAlong`, in
  Levent Alpöge's Lean formalization of the Riemann hypothesis for Dirichlet L-functions,
  <https://github.com/leanprover-community/riemann-hypothesis>, commit `9c9f665`, in
  `src/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/`
  `IrreducibleDistinctUnitary.lean`. Here it is obtained from the character identity
  `TauCeti.char_rectangularHomogeneousMatrixRep_unitary_eq_sum` by
  `Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation`.
-/

public section

open Matrix Module MvPolynomial Representation
open scoped TensorProduct

namespace TauCeti

/-- The canonical tensor-product additive group, with the Weyl carriers supplied explicitly
so that instance search need not recover them from the tensor product's additive monoid. -/
noncomputable local instance weylTensorAddCommGroup (m n : ℕ) (μ ν : YoungDiagram) :
    AddCommGroup ((weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ]
      (weylModuleOfShape ℂ n ν).toSubmodule) :=
  TensorProduct.addCommGroup (R := ℂ) (M := (weylModuleOfShape ℂ m μ).toSubmodule)
    (N := (weylModuleOfShape ℂ n ν).toSubmodule)

/-- The compact Howe summand of shape `μ`: the external product of the restrictions of the two
Schur modules to `U(m)` and `U(n)`. -/
noncomputable def unitaryHoweSummand (m n : ℕ) (μ : YoungDiagram) :
    Representation ℂ (unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ)
      ((weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n μ).toSubmodule) :=
  externalTensor ((weylRepOfShape ℂ m μ).comp Unitary.toUnits)
    ((weylRepOfShape ℂ n μ).comp Unitary.toUnits)

/-- The compact Howe summand is the external tensor product of the restricted Weyl actions. -/
theorem unitaryHoweSummand_def (m n : ℕ) (μ : YoungDiagram) :
    unitaryHoweSummand m n μ =
      externalTensor ((weylRepOfShape ℂ m μ).comp Unitary.toUnits)
        ((weylRepOfShape ℂ n μ).comp Unitary.toUnits) :=
  (rfl)

/-- The compact Howe summand acts on the two tensor factors by their respective Weyl actions. -/
@[simp] theorem unitaryHoweSummand_apply_tmul {m n : ℕ} {μ : YoungDiagram}
    (g : unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ)
    (x : (weylModuleOfShape ℂ m μ).toSubmodule) (y : (weylModuleOfShape ℂ n μ).toSubmodule) :
    unitaryHoweSummand m n μ g (x ⊗ₜ[ℂ] y) =
      weylRepOfShape ℂ m μ (Unitary.toUnits g.1) x ⊗ₜ[ℂ]
        weylRepOfShape ℂ n μ (Unitary.toUnits g.2) y := by
  rw [unitaryHoweSummand_def, externalTensor_apply_tmul, MonoidHom.comp_apply,
    MonoidHom.comp_apply]

/-- **A compact Howe summand is irreducible exactly when its shape has at most `min m n`
rows.** Otherwise one of the two Schur modules vanishes, and so does the summand. -/
@[simp] theorem isIrreducible_unitaryHoweSummand_iff {m n : ℕ} {μ : YoungDiagram} :
    Representation.IsIrreducible
      (V := (weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n μ).toSubmodule)
      (unitaryHoweSummand m n μ) ↔ μ.colLen 0 ≤ min m n := by
  refine ⟨fun h ↦ ?_, fun hμ ↦ ?_⟩
  · have := h.nontrivial
    have hn : Nontrivial (weylModuleOfShape ℂ n μ).toSubmodule :=
      TensorProduct.nontrivial_right (R := ℂ) (M := (weylModuleOfShape ℂ m μ).toSubmodule)
    have := (TensorProduct.comm ℂ (weylModuleOfShape ℂ m μ).toSubmodule
      (weylModuleOfShape ℂ n μ).toSubmodule).symm.toEquiv.nontrivial
    have hm : Nontrivial (weylModuleOfShape ℂ m μ).toSubmodule :=
      TensorProduct.nontrivial_right (R := ℂ) (M := (weylModuleOfShape ℂ n μ).toSubmodule)
    exact le_min ((nontrivial_weylModuleOfShape_iff ℂ m μ).mp hm)
      ((nontrivial_weylModuleOfShape_iff ℂ n μ).mp hn)
  · rw [unitaryHoweSummand_def]
    exact isIrreducible_externalTensor (V := (weylModuleOfShape ℂ m μ).toSubmodule)
      (W := (weylModuleOfShape ℂ n μ).toSubmodule) _ _
      (isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr (le_min_iff.mp hμ).1)
      (isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr (le_min_iff.mp hμ).2)

/-- An admissible compact Howe summand determines its shape up to equivalence, even when the
other shape is not assumed admissible: an equivalence makes the other summand irreducible too
(`TauCeti.isIrreducible_unitaryHoweSummand_iff`). -/
@[simp] theorem nonempty_equiv_unitaryHoweSummand_iff {m n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ min m n) :
    Nonempty ((unitaryHoweSummand m n μ).Equiv (unitaryHoweSummand m n ν)) ↔ μ = ν := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨.refl _⟩⟩
  have hν := isIrreducible_unitaryHoweSummand_iff.mp
    (e.isIrreducible (isIrreducible_unitaryHoweSummand_iff.mpr hμ))
  have := isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr (le_min_iff.mp hμ).1
  have := isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr (le_min_iff.mp hμ).2
  have := isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr (le_min_iff.mp hν).1
  have := isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr (le_min_iff.mp hν).2
  have he : Nonempty ((unitaryHoweSummand m n μ).Equiv (unitaryHoweSummand m n ν)) := ⟨e⟩
  rw [unitaryHoweSummand_def, unitaryHoweSummand_def,
    nonempty_equiv_externalTensor_iff (V := (weylModuleOfShape ℂ m μ).toSubmodule)
      (W := (weylModuleOfShape ℂ n μ).toSubmodule) (V' := (weylModuleOfShape ℂ m ν).toSubmodule)
      (W' := (weylModuleOfShape ℂ n ν).toSubmodule)] at he
  exact (nonempty_equiv_weylRepOfShape_comp_toUnits_iff (le_min_iff.mp hμ).1).mp he.1

/-- The compact Howe summand has the product of the two Schur characters. -/
@[simp] theorem char_unitaryHoweSummand {m n : ℕ} (μ : YoungDiagram)
    (g : unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ) :
    character
      (V := (weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n μ).toSubmodule)
      (unitaryHoweSummand m n μ) g =
      (schurFunctor m μ).character (Unitary.toUnits g.1) *
        (schurFunctor n μ).character (Unitary.toUnits g.2) := by
  -- Instance search does not recover freeness through the tensor power's additive monoid.
  have := Module.Free.of_divisionRing ℂ (weylModuleOfShape ℂ m μ).toSubmodule
  have := Module.Free.of_divisionRing ℂ (weylModuleOfShape ℂ n μ).toSubmodule
  rw [unitaryHoweSummand_def, char_externalTensor (V := (weylModuleOfShape ℂ m μ).toSubmodule)
    (W := (weylModuleOfShape ℂ n μ).toSubmodule), character_comp, character_comp,
    Function.comp_apply, Function.comp_apply, FDRep.character_of, FDRep.character_of]

/-- **Polynomial Howe duality for `U(m) × U(n)`.** Degree-`d` rectangular matrix forms with the
two-sided transpose action decompose as the direct sum of `unitaryHoweSummand`s indexed by the
partitions of `d` with at most `min m n` rows. No positive-rank hypothesis is necessary. -/
theorem nonempty_equiv_rectangularHomogeneousMatrixRep_unitary (m n d : ℕ) :
    Nonempty (Representation.Equiv ((rectangularHomogeneousMatrixRep d).comp
      ((Unitary.toUnits : unitaryGroup (Fin m) ℂ →* GL (Fin m) ℂ).prodMap
        (Unitary.toUnits : unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ)))
      (directSum fun μ : {μ : d.Partition // μ.parts.card ≤ min m n} ↦
        unitaryHoweSummand m n (YoungDiagram.ofPartition μ.val))) := by
  classical
  let ρ : Representation ℂ (unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ)
      (homogeneousSubmodule (Fin m × Fin n) ℂ d) := (rectangularHomogeneousMatrixRep d).comp
    ((Unitary.toUnits : unitaryGroup (Fin m) ℂ →* GL (Fin m) ℂ).prodMap
      (Unitary.toUnits : unitaryGroup (Fin n) ℂ →* GL (Fin n) ℂ))
  let σ (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :=
    unitaryHoweSummand m n (YoungDiagram.ofPartition μ.val)
  have : ρ.IsSemisimpleRepresentation :=
    isSemisimpleRepresentation_of_continuous ρ fun f P ↦
      (continuous_dual_apply_rectangularHomogeneousMatrixRep d f P).comp
        (Unitary.continuous_toUnits.prodMap Unitary.continuous_toUnits)
  have (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :=
    isIrreducible_unitaryHoweSummand_iff (μ := YoungDiagram.ofPartition μ.val) (m := m)
      (n := n) |>.mpr (by simpa only [YoungDiagram.colLen_zero_ofPartition] using μ.property)
  have hchar : ρ.character = (directSum σ).character := by
    funext ⟨u, v⟩
    rw [char_directSum]
    exact (char_rectangularHomogeneousMatrixRep_unitary_eq_sum d u v).trans
      (Finset.sum_congr rfl fun μ _ ↦ (char_unitaryHoweSummand _ (u, v)).symm)
  exact nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρ (directSum σ) hchar

end TauCeti
