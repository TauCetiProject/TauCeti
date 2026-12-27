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
These spaces of linear forms need not span the contravariant dual.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.SatisfiesWeightLaws.contravariantDual`: if the `M_μ` satisfy
  the weight laws and span `M`, then the spaces `contravariantDualPiece` satisfy the weight laws in
  the contravariant dual.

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
  {M : Type*} [AddCommGroup M]

section Scalar

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] [Module R M]
  [Module (IntegralFormBaseChange D R) M] [IsScalarTower R (IntegralFormBaseChange D R) M]

/-- If `u` is fixed by `τ`, acts on `M_μ` by the scalar `c` and preserves every `M_λ`, then it acts
by `c` on the linear forms that vanish on `M_λ` for every `λ ≠ μ`, if the `M_λ` span `M`. -/
private theorem smul_eq_smul_of_mem_contravariantDualPiece {w : X → Submodule R M}
    (hw : ⨆ μ, w μ = ⊤) {u : IntegralFormBaseChange D R}
    (hu : specializedTranspose D R u = op u) {μ : X} {c : R} (hc : ∀ m ∈ w μ, u • m = c • m)
    (hp : ∀ ν, ∀ m ∈ w ν, u • m ∈ w ν) {φ : ContravariantDual D R M}
    (hφ : φ ∈ contravariantDualPiece D w μ) : u • φ = c • φ := by
  have h := Submodule.comp_eq_smul_of_iSup_eq_top (T := Algebra.lsmul R R M u)
    (φ := GradedModuleCat.TwistedDual.toDual _ M φ) hw
    (by simpa using mem_contravariantDualPiece.1 hφ) hc fun ν _ => hp ν
  ext m
  simpa [hu] using LinearMap.congr_fun h m

end Scalar

variable {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k] [Module k M]
  [Module (IntegralFormBaseChange D k) M] [IsScalarTower k (IntegralFormBaseChange D k) M]

/-- **The weight laws pass to the contravariant dual**: let `M` be the sum of subspaces `M_μ` that
satisfy the weight laws. Then the spaces of the linear forms that vanish on `M_λ` for every `λ ≠ μ`
satisfy the weight laws in the contravariant dual, with the same `μ`. No finiteness is assumed, and
these spaces need not span the contravariant dual. -/
theorem SatisfiesWeightLaws.contravariantDual {w : X → Submodule k M}
    (h : SatisfiesWeightLaws D M w) (hw : ⨆ μ, w μ = ⊤) :
    SatisfiesWeightLaws D (ContravariantDual D k M) (contravariantDualPiece D w) where
  k_smul hφ y := smul_eq_smul_of_mem_contravariantDualPiece hw (by simp)
    (fun _ hm => h.k_smul hm y)
    (fun ν _ hm => h.k_smul hm y ▸ (w ν).smul_mem _ hm) hφ
  toralBinomial_smul hφ y c n := smul_eq_smul_of_mem_contravariantDualPiece hw (by simp)
    (fun _ hm => h.toralBinomial_smul hm y c n)
    (fun ν _ hm => h.toralBinomial_smul hm y c n ▸ (w ν).smul_mem _ hm) hφ
  simpleToralBinomial_smul hφ i n := smul_eq_smul_of_mem_contravariantDualPiece hw (by simp)
    (fun _ hm => h.simpleToralBinomial_smul hm i n)
    (fun ν _ hm => h.simpleToralBinomial_smul hm i n ▸ (w ν).smul_mem _ hm) hφ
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

end TauCeti.QuantizedEnvelopingAlgebra
