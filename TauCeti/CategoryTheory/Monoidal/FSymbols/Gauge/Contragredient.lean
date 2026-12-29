/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Contragredient
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Relabeling
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose

/-!
# Gauges of the contragredient F-symbols

A change of fusion basis by a normalized gauge `g` changes the dual bases of the splitting spaces by
the inverse transpose `(g⁻¹)ᵀ`. Accordingly the contragredient of `g • P` is the contragredient of
`P`, changed by the inverse transpose of `g`. So the contragredients of gauge equivalent F-symbols
are gauge equivalent.

## Main definitions

* `TauCeti.FusionRules.gaugeGroup.inverseTranspose`: the automorphism `g ↦ (g⁻¹)ᵀ` of the group of
  normalized gauges.

## Main results

* `TauCeti.FusionRules.gaugeGroup.inverseTranspose_inverseTranspose` and
  `TauCeti.FusionRules.gaugeGroup.inverseTranspose_symm`: it is an involution.
* `TauCeti.FusionRules.gaugeGroup.inverseTranspose_reindex`: it commutes with transport of gauges
  along an isomorphism of fusion rules.
* `TauCeti.PreFSymbols.contragredient_smul` and `TauCeti.FSymbols.contragredient_smul`: the
  contragredient of `g • P`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.6.1, eqs. (239)–(242), for the gauge action.
-/

public section

open Matrix

namespace TauCeti

universe u u' v

variable {ι : Type u} {ι' : Type u'} {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {N' : FusionRules ι'}

namespace FusionRules.gaugeGroup

/-- **Inverse transpose of a normalized gauge**: the automorphism `g ↦ (g⁻¹)ᵀ` of the gauge group,
applied to the invertible matrix on each fusion space. -/
def inverseTranspose : N.gaugeGroup R ≃* N.gaugeGroup R where
  toFun g := ⟨fun a b c ↦ GeneralLinearGroup.inverseTranspose (g.val a b c),
    (mem_gaugeGroup _).mpr fun a ↦ by simp⟩
  invFun g := ⟨fun a b c ↦ GeneralLinearGroup.inverseTranspose (g.val a b c),
    (mem_gaugeGroup _).mpr fun a ↦ by simp⟩
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g h := by
    ext1
    funext a b c
    simp only [Subgroup.coe_mul, Pi.mul_apply, map_mul]

/-- The invertible matrices of the inverse transpose of a gauge. -/
@[simp]
theorem inverseTranspose_apply (g : N.gaugeGroup R) (a b c : ι) :
    (inverseTranspose g).val a b c = GeneralLinearGroup.inverseTranspose (g.val a b c) := (rfl)

/-- Inverse transpose of gauges is an involution. -/
@[simp]
theorem inverseTranspose_inverseTranspose (g : N.gaugeGroup R) :
    inverseTranspose (inverseTranspose g) = g := by
  ext1
  funext a b c
  simp only [inverseTranspose_apply, GeneralLinearGroup.inverseTranspose_inverseTranspose]

/-- Inverse transpose of gauges is its own inverse automorphism. -/
@[simp]
theorem inverseTranspose_symm :
    (inverseTranspose : N.gaugeGroup R ≃* N.gaugeGroup R).symm = inverseTranspose :=
  MulEquiv.ext fun g ↦ by rw [MulEquiv.symm_apply_eq, inverseTranspose_inverseTranspose]

/-- Inverse transpose of gauges commutes with transport along an isomorphism of fusion rules. -/
@[simp]
theorem inverseTranspose_reindex (σ : N.Equiv N') (g : N.gaugeGroup R) :
    inverseTranspose (reindex σ g) = reindex σ (inverseTranspose g) := by
  ext1
  funext a b c
  simp only [inverseTranspose_apply, reindex_apply, GeneralLinearGroup.inverseTranspose_reindexGL]

variable [Fintype ι] [DecidableEq ι]

/-- The change of the left composite basis by the inverse transpose of `g` is the inverse
transpose of the change by `g`. -/
@[simp]
theorem left_inverseTranspose (g : N.gaugeGroup R) (a b c d : ι) :
    left (inverseTranspose g) a b c d = GeneralLinearGroup.inverseTranspose (left g a b c d) := by
  ext1
  simp [blockDiagonal'_transpose, kroneckerMap_transpose]

/-- The change of the right composite basis by the inverse transpose of `g` is the inverse
transpose of the change by `g`. -/
@[simp]
theorem right_inverseTranspose (g : N.gaugeGroup R) (a b c d : ι) :
    right (inverseTranspose g) a b c d =
      GeneralLinearGroup.inverseTranspose (right g a b c d) := by
  ext1
  simp [blockDiagonal'_transpose, kroneckerMap_transpose]

end FusionRules.gaugeGroup

variable [Fintype ι] [DecidableEq ι]

open FusionRules

/-- The contragredient of the change of `P` by a gauge `g` is the change of the contragredient of
`P` by the inverse transpose of `g`. -/
@[simp]
theorem PreFSymbols.contragredient_smul (g : N.gaugeGroup R) (P : PreFSymbols R N) :
    (g • P).contragredient = gaugeGroup.inverseTranspose g • P.contragredient := by
  refine PreFSymbols.ext <| funext fun a ↦ funext fun b ↦ funext fun c ↦ funext fun d ↦ ?_
  rw [contragredient_F, gaugeGroup.smul_preFSymbols_Finv, gaugeGroup.smul_preFSymbols_F,
    gaugeGroup.change_def, gaugeGroup.left_inverseTranspose, gaugeGroup.right_inverseTranspose,
    GeneralLinearGroup.coe_inverseTranspose, GeneralLinearGroup.coe_inv_inverseTranspose,
    contragredient_F, transpose_mul, transpose_mul, Matrix.mul_assoc]

/-- The contragredient of the change of `P` by a gauge `g` is the change of the contragredient of
`P` by the inverse transpose of `g`. In particular the contragredients of gauge equivalent
F-symbols are gauge equivalent. -/
@[simp]
theorem FSymbols.contragredient_smul (g : N.gaugeGroup R) (P : FSymbols R N) :
    (g • P).contragredient = gaugeGroup.inverseTranspose g • P.contragredient := by
  apply FSymbols.toPreFSymbols_injective
  simp

end TauCeti
