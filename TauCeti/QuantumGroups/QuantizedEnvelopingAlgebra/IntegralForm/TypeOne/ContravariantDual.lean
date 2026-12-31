/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.ContravariantDual
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne

import TauCeti.LinearAlgebra.Submodule.Vanishing

/-!
# The weight laws for the contravariant dual

Let `U_k` be the specialization of Lusztig's integral form over a field `k`, and let `M` be a left
`U_k`-module which is the sum of subspaces `M_μ` that satisfy the weight laws of a type-1 module.
This file shows that the linear forms that vanish on `M_λ` for every `λ ≠ μ` satisfy the weight laws
for `μ` in the contravariant dual of `M`. In the dual formed with the antipode they do so for `-μ`.
These spaces of linear forms need not span the contravariant dual. They do if `M` is the direct sum
of the `M_μ` and only finitely many `M_μ` are nonzero, and then the contravariant dual is type-1.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.contravariantDual`: if the `M_μ` satisfy
  the weight laws and span `M`, then the spaces `contravariantDualPiece` satisfy the weight laws in
  the contravariant dual.
* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.isTypeOne_contravariantDual`: the
  contravariant dual of a type-1 module with finitely many weights is type-1.
* `TauCeti.QuantizedEnvelopingAlgebra.IsTypeOne.contravariantDual`: the contravariant dual of a
  finite-dimensional type-1 module is type-1.

## Provenance

The proof follows the one for the dual formed with the antipode on Tau Ceti main,
`TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.dual`, with
`TauCeti.BialgebraModule.smul_eq_smul_of_mem_map_dual_piece` and
`TauCeti.BialgebraModule.smul_mem_map_dual_piece`. The two proofs share the lemmas in
`TauCeti.LinearAlgebra.Submodule.Vanishing`.
-/

public section

noncomputable section

open LaurentPolynomial MulOpposite

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] {M : Type*} [AddCommGroup M] [Module k M]
  [Module (IntegralFormBaseChange D k) M] [IsScalarTower k (IntegralFormBaseChange D k) M]

/-- **The weight laws pass to the contravariant dual**: let `M` be the sum of subspaces `M_μ` that
satisfy the weight laws. Then the spaces of the linear forms that vanish on `M_λ` for every `λ ≠ μ`
satisfy the weight laws in the contravariant dual, with the same `μ`. No finiteness is assumed, and
these spaces need not span the contravariant dual. -/
theorem SatisfiesWeightLaws.contravariantDual {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) (hw : ⨆ μ, w μ = ⊤) :
    SatisfiesWeightLaws D (ContravariantDual D k M) (contravariantDualPiece D w) where
  k_smul hφ y := smul_eq_smul_of_mem_contravariantDualPiece hw (specializedTranspose_specializedK y)
    (fun _ hm => h.k_smul hm y) (fun ν _ _ hm => h.k_smul hm y ▸ (w ν).smul_mem _ hm) hφ
  toralBinomial_smul hφ y c n := smul_eq_smul_of_mem_contravariantDualPiece hw
    (specializedTranspose_specializedToralBinomial y c n)
    (fun _ hm => h.toralBinomial_smul hm y c n)
    (fun ν _ _ hm => h.toralBinomial_smul hm y c n ▸ (w ν).smul_mem _ hm) hφ
  simpleToralBinomial_smul hφ i n := smul_eq_smul_of_mem_contravariantDualPiece hw
    (specializedTranspose_specializedSimpleToralBinomial i n)
    (fun _ hm => h.simpleToralBinomial_smul hm i n)
    (fun ν _ _ hm => h.simpleToralBinomial_smul hm i n ▸ (w ν).smul_mem _ hm) hφ
  dividedE_smul_mem {μ φ} hφ i r := mem_contravariantDualPiece.2 fun ν hν m hm => by
    rw [GradedModuleCat.TwistedDual.smul_apply, AlgEquiv.toAlgHom_apply,
      specializedTranspose_specializedDividedE, unop_op]
    refine Submodule.apply_map_eq_zero_of_map_mem_add (T := (specializedDividedF D k i r • ·))
      (d := -(r • D.root i)) (mem_contravariantDualPiece.1 hφ) (fun _ _ hm => ?_)
      (by rwa [sub_neg_eq_add]) hm
    rw [← sub_eq_add_neg]
    exact h.dividedF_smul_mem hm i r
  dividedF_smul_mem {μ φ} hφ i r := mem_contravariantDualPiece.2 fun ν hν m hm => by
    rw [GradedModuleCat.TwistedDual.smul_apply, AlgEquiv.toAlgHom_apply,
      specializedTranspose_specializedDividedF, unop_op]
    exact Submodule.apply_map_eq_zero_of_map_mem_add (T := (specializedDividedE D k i r • ·))
      (d := r • D.root i) (mem_contravariantDualPiece.1 hφ)
      (fun _ _ hm => h.dividedE_smul_mem hm i r) hν hm

/-- The contravariant dual of a type-1 module `M` with finitely many weights is type-1. The weights
are finitely many if only finitely many pieces of the grading of `M` are nonzero. -/
theorem SatisfiesWeightLaws.isTypeOne_contravariantDual [DecidableEq X] {G : InternalGrading k M X}
    (h : SatisfiesWeightLaws D M G.piece) (hG : {μ | G.piece μ ≠ ⊥}.Finite) :
    IsTypeOne D k (ContravariantDual D k M) := by
  have hD := G.finite_dualPiece_ne_bot hG
  refine SatisfiesWeightLaws.isTypeOne (G := contravariantDualGrading D G hD) ?_
  rw [funext (contravariantDualGrading_piece (D := D) G hD)]
  exact h.contravariantDual G.isInternal.submodule_iSup_eq_top

/-- **The contravariant dual of a finite-dimensional type-1 module is type-1.** -/
theorem IsTypeOne.contravariantDual [DecidableEq X] [Module.Finite k M] (hM : IsTypeOne D k M) :
    IsTypeOne D k (ContravariantDual D k M) := by
  obtain ⟨G, hG⟩ := isTypeOne_iff.1 hM
  exact hG.isTypeOne_contravariantDual G.finite_piece_ne_bot

end TauCeti.QuantizedEnvelopingAlgebra
