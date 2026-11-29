/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Howe.Character
public import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Unitary
import TauCeti.RepresentationTheory.Compact.Semisimple
import TauCeti.RepresentationTheory.Irreducible.ExternalTensor
import TauCeti.RepresentationTheory.Rep.DirectSum.AsModule
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Polynomial Howe duality on the compact pair

The action `P(Z) ↦ P(uᵀ * Z * v)` of `U(m) × U(n)` on homogeneous rectangular forms of degree
`d` is the direct sum of the external tensor products of the two Schur modules of shape `μ`,
once for each partition `μ` of `d` with at most `min m n` parts. These summands are irreducible
and pairwise inequivalent. This is the multiplicity-free decomposition for the compact dual pair.

The character identity in `char_rectangularHomogeneousMatrixRep_unitary_eq_sum` upgrades to a
representation equivalence by compact complete reducibility and character recognition.

## References

* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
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
        weylRepOfShape ℂ n μ (Unitary.toUnits g.2) y :=
  externalTensor_apply_tmul _ _ g x y

/-- A shape admissible for both factors gives an irreducible compact Howe summand. -/
theorem isIrreducible_unitaryHoweSummand {m n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ min m n) :
    Representation.IsIrreducible
      (V := (weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n μ).toSubmodule)
      (unitaryHoweSummand m n μ) := by
  rw [unitaryHoweSummand]
  exact isIrreducible_externalTensor (V := (weylModuleOfShape ℂ m μ).toSubmodule)
    (W := (weylModuleOfShape ℂ n μ).toSubmodule) _ _
    (isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr (le_min_iff.mp hμ).1)
    (isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr (le_min_iff.mp hμ).2)

/-- An admissible compact Howe summand determines its shape up to equivalence, even when the
other shape is not assumed admissible. -/
theorem nonempty_equiv_unitaryHoweSummand_iff {m n : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ min m n) :
    Nonempty ((unitaryHoweSummand m n μ).Equiv (unitaryHoweSummand m n ν)) ↔ μ = ν := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨.refl _⟩⟩
  have := (isIrreducible_unitaryHoweSummand hμ).nontrivial
  have := e.toLinearEquiv.symm.toEquiv.nontrivial
  have hright : Nontrivial (weylModuleOfShape ℂ n ν).toSubmodule :=
    TensorProduct.nontrivial_right (R := ℂ) (M := (weylModuleOfShape ℂ m ν).toSubmodule)
  have hleft' := (TensorProduct.comm ℂ (weylModuleOfShape ℂ m ν).toSubmodule
    (weylModuleOfShape ℂ n ν).toSubmodule).symm.toEquiv.nontrivial
  have hleft : Nontrivial (weylModuleOfShape ℂ m ν).toSubmodule :=
    TensorProduct.nontrivial_right (R := ℂ) (M := (weylModuleOfShape ℂ n ν).toSubmodule)
  have hrows (k : ℕ) (hk : Nontrivial (weylModuleOfShape ℂ k ν).toSubmodule) :
      ν.colLen 0 ≤ k := by
    by_contra! h
    exact (Submodule.nontrivial_iff_ne_bot.mp hk) (by
      rw [(weylModuleOfShape_eq_bot_iff ℂ k ν).mpr h, Subrepresentation.toSubmodule_bot])
  have := isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr ((le_min_iff.mp hμ).1)
  have := isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr ((le_min_iff.mp hμ).2)
  have := isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr (hrows m hleft)
  have := isIrreducible_weylRepOfShape_comp_toUnits_iff.mpr (hrows n hright)
  have he : Nonempty ((unitaryHoweSummand m n μ).Equiv (unitaryHoweSummand m n ν)) := ⟨e⟩
  rw [unitaryHoweSummand, unitaryHoweSummand,
    nonempty_equiv_externalTensor_iff (V := (weylModuleOfShape ℂ m μ).toSubmodule)
      (W := (weylModuleOfShape ℂ n μ).toSubmodule) (V' := (weylModuleOfShape ℂ m ν).toSubmodule)
      (W' := (weylModuleOfShape ℂ n ν).toSubmodule)] at he
  exact (nonempty_equiv_weylRepOfShape_comp_toUnits_iff (le_min_iff.mp hμ).1).mp he.1

/-- The compact Howe summand has the product of the two Schur characters. -/
theorem char_unitaryHoweSummand {m n : ℕ} (μ : YoungDiagram)
    (g : unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ) :
    character
      (V := (weylModuleOfShape ℂ m μ).toSubmodule ⊗[ℂ] (weylModuleOfShape ℂ n μ).toSubmodule)
      (unitaryHoweSummand m n μ) g =
      (schurFunctor m μ).character (Unitary.toUnits g.1) *
        (schurFunctor n μ).character (Unitary.toUnits g.2) := by
  rw [unitaryHoweSummand, char_externalTensor (V := (weylModuleOfShape ℂ m μ).toSubmodule)
    (W := (weylModuleOfShape ℂ n μ).toSubmodule)]
  rfl

private theorem continuous_dual_apply_rectangularHomogeneousMatrixRep_unitary (m n d : ℕ)
    (f : Dual ℂ (homogeneousSubmodule (Fin m × Fin n) ℂ d))
    (P : homogeneousSubmodule (Fin m × Fin n) ℂ d) :
    Continuous fun g : unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ ↦
      f (rectangularHomogeneousMatrixRep d (Unitary.toUnits g.1, Unitary.toUnits g.2) P) := by
  let V := homogeneousSubmodule (Fin m × Fin n) ℂ d
  let ev (Z : Matrix (Fin m) (Fin n) ℂ) : Dual ℂ V :=
    (aeval (Function.uncurry Z)).toLinearMap.comp V.subtype
  -- A functional on the dual vanishing on every evaluation is a form vanishing everywhere.
  have hspan : Submodule.span ℂ (Set.range ev) = ⊤ := by
    by_contra h
    obtain ⟨L, hL, hzero⟩ := (Submodule.span ℂ (Set.range ev)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr h)
    obtain ⟨Q, rfl⟩ := (Module.evalEquiv ℂ V).surjective L
    suffices Q = 0 from hL (by simp [this])
    refine Subtype.ext (MvPolynomial.funext fun z ↦ ?_)
    have hz := LinearMap.mem_ker.mp (hzero (Submodule.subset_span
      (Set.mem_range_self (Function.curry z))))
    simpa [ev, aeval_eq_eval] using hz
  have hf : f ∈ Submodule.span ℂ (Set.range ev) := hspan ▸ Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨Z, rfl⟩ := hl
    simp only [ev, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.subtype_apply,
      aeval_eq_eval, eval_rectangularHomogeneousMatrixRep]
    have hu : Continuous fun g : unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ ↦
        (g.1 : Matrix (Fin m) (Fin m) ℂ) := continuous_subtypeVal.comp continuous_fst
    have hv : Continuous fun g : unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ ↦
        (g.2 : Matrix (Fin n) (Fin n) ℂ) := continuous_subtypeVal.comp continuous_snd
    have hM : Continuous fun g : unitaryGroup (Fin m) ℂ × unitaryGroup (Fin n) ℂ ↦
        (g.1 : Matrix (Fin m) (Fin m) ℂ)ᵀ * Z * (g.2 : Matrix (Fin n) (Fin n) ℂ) :=
      (hu.matrix_transpose.matrix_mul continuous_const).matrix_mul hv
    have hc : Continuous (Function.uncurry : Matrix (Fin m) (Fin n) ℂ → (Fin m × Fin n → ℂ)) :=
      continuous_pi fun ij ↦ continuous_apply_apply ij.1 ij.2
    exact (MvPolynomial.continuous_eval (p := (P : MvPolynomial _ ℂ))).comp (hc.comp hM)
  | zero => simpa only [LinearMap.zero_apply] using (continuous_const (y := (0 : ℂ)))
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul c _ _ h => exact continuous_const.mul h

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
    isSemisimpleRepresentation_of_continuous ρ
      (continuous_dual_apply_rectangularHomogeneousMatrixRep_unitary m n d)
  have (μ : {μ : d.Partition // μ.parts.card ≤ min m n}) :=
    isIrreducible_unitaryHoweSummand (μ := YoungDiagram.ofPartition μ.val)
      (m := m) (n := n) (by simpa only [YoungDiagram.colLen_zero_ofPartition] using μ.property)
  have hchar : ρ.character = (directSum σ).character := by
    funext ⟨u, v⟩
    rw [char_directSum]
    exact (char_rectangularHomogeneousMatrixRep_unitary_eq_sum d u v).trans
      (Finset.sum_congr rfl fun μ _ ↦ (char_unitaryHoweSummand _ (u, v)).symm)
  exact nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation ρ (directSum σ) hchar

end TauCeti
