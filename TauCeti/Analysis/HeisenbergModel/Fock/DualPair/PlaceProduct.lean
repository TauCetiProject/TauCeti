/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor

/-!
# The unitary pair action over a finite family of places

For a finite type `T` of places, a pair `(h, g)` of families `h_τ ∈ U(ε)`, `g_τ ∈ U(ε')` acts on
the Fock space of the signs `(τ, r, c) ↦ ε r * ε' c` by the determinant character
`∏_τ det(h_τ)^{γ_τ} det(g_τ)^{γ'_τ}` times the Weil operator of the block diagonal element
`(x_τ ↦ h_τ x_τ g_τ⁻¹)_τ`. On external products it is the external product of the actions
`TauCeti.Fock.pairWeil` at the single places.

## Main definitions

* `TauCeti.Fock.piPairCharacter`: the determinant character `∏_τ det(h_τ)^{γ_τ} det(g_τ)^{γ'_τ}`.
* `TauCeti.Fock.piPairHom`: the block diagonal element `(x_τ ↦ h_τ x_τ g_τ⁻¹)_τ`.
* `TauCeti.Fock.piPairWeil`: the determinant-twisted Weil action of the pair of families.

## Main results

* `TauCeti.Fock.continuous_piPairWeil`: the action is jointly continuous.
* `TauCeti.Fock.piPairWeil_piTensor`: it acts on external products factor by factor.

## Attribution

Adapted from `New.pairHomInf`, `New.realPairWeil` and `New.continuous_realPairWeil` in
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
commit 72fead102f663d5c7a407964a13dc0cf9d977207, file `grh/src/Lib/Weil/DualPair/WeilAction.lean`:
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/WeilAction.lean
The source fixes `T` to the infinite places of a number field; here `T` is any finite type. The
sign and order conventions differ: the source acts by `(x, y) ↦ det y^γ det x^(-γ')` times
`z ↦ y z x⁻¹`, which is `piPairWeil` at `(y, x)` with weights `(γ, -γ')`.
-/

public noncomputable section

open Matrix

namespace TauCeti.Fock

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  (ε : R → ℤˣ) (ε' : C → ℤˣ) (T : Type*) [Fintype T] (γ γ' : T → ℤ)

/-- The determinant character `∏_τ det(h_τ)^{γ_τ} det(g_τ)^{γ'_τ}` of a pair of families. -/
def piPairCharacter : (T → unitaryGroup ε) × (T → unitaryGroup ε') →* ℂˣ :=
  ∏ τ, (pairCharacter ε ε' (γ τ) (γ' τ)).comp
    ((Pi.evalMonoidHom _ τ).prodMap (Pi.evalMonoidHom _ τ))

/-- The determinant character of a pair of families is the product of the characters at the
places. -/
theorem piPairCharacter_apply (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    piPairCharacter ε ε' T γ γ' p = ∏ τ, pairCharacter ε ε' (γ τ) (γ' τ) (p.1 τ, p.2 τ) := by
  simp [piPairCharacter, Prod.map]

/-- The determinant character of a pair of families is continuous. -/
theorem continuous_piPairCharacter :
    Continuous fun p ↦ (piPairCharacter ε ε' T γ γ' p : ℂ) := by
  simp only [piPairCharacter_apply, Units.coe_prod]
  exact continuous_finsetProd _ fun τ _ ↦ (continuous_pairCharacter ε ε' (γ τ) (γ' τ)).comp
    (by fun_prop)

variable [DecidableEq T]

/-- The block diagonal element `(x_τ ↦ h_τ x_τ g_τ⁻¹)_τ` of a pair of families of unitary
matrices. -/
def piPairHom :
    (T → unitaryGroup ε) × (T → unitaryGroup ε') →* unitaryGroup (blockSign T (pairSigns ε ε')) :=
  (blockDiagonalHom T).comp <| MonoidHom.pi fun τ ↦
    (pairHom ε ε').comp ((Pi.evalMonoidHom _ τ).prodMap (Pi.evalMonoidHom _ τ))

/-- The block diagonal element has the actions `x ↦ h_τ x g_τ⁻¹` as its blocks. -/
theorem piPairHom_apply (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    piPairHom ε ε' T p = blockDiagonalHom T fun τ ↦ pairHom ε ε' (p.1 τ, p.2 τ) := (rfl)

omit [DecidableEq C] in
/-- The block diagonal element of a family of unitary matrices depends continuously on the
family. -/
@[fun_prop]
theorem continuous_blockDiagonalHom {ι : Type*} [Fintype ι] [DecidableEq ι] (η : ι → ℤˣ) :
    Continuous (blockDiagonalHom (ε := η) T) := by
  refine (unitaryGroupOf.isClosedEmbedding_val isUnit_signMatrix).continuous_iff.mpr ?_
  simp only [Function.comp_def, val_blockDiagonalHom]
  exact (continuous_pi fun τ ↦ (Units.continuous_val.comp continuous_subtypeVal).comp
    (continuous_apply τ)).matrix_blockDiagonal.matrix_reindex _ _

/-- The block diagonal element of a pair of families depends continuously on the pair. -/
@[fun_prop]
theorem continuous_piPairHom : Continuous (piPairHom ε ε' T) :=
  (continuous_blockDiagonalHom T _).comp <| continuous_pi fun τ ↦
    (continuous_pairHom ε ε').comp (((continuous_apply τ).comp continuous_fst).prodMk
      ((continuous_apply τ).comp continuous_snd))

/-- The determinant-twisted Weil action of a pair of families of unitary matrices on the Fock
space of the signs `(τ, r, c) ↦ ε r * ε' c`. -/
def piPairWeil : (T → unitaryGroup ε) × (T → unitaryGroup ε') →*
    FockSpace (blockSign T (pairSigns ε ε')) →L[ℂ] FockSpace (blockSign T (pairSigns ε ε')) where
  toFun p := (piPairCharacter ε ε' T γ γ' p : ℂ) • weilRep _ (piPairHom ε ε' T p)
  map_one' := by simp
  map_mul' p q := by
    simp only [map_mul, Units.val_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (piPairCharacter ε ε' T γ γ' q : ℂ)]

/-- Unfold the action of a pair of families into its character and its Weil operator. -/
theorem piPairWeil_def (p : (T → unitaryGroup ε) × (T → unitaryGroup ε')) :
    piPairWeil ε ε' T γ γ' p =
      (piPairCharacter ε ε' T γ γ' p : ℂ) • weilRep _ (piPairHom ε ε' T p) := (rfl)

/-- The action of a pair of families is jointly continuous. -/
@[fun_prop]
theorem continuous_piPairWeil :
    Continuous fun q : ((T → unitaryGroup ε) × (T → unitaryGroup ε')) ×
        FockSpace (blockSign T (pairSigns ε ε')) ↦ piPairWeil ε ε' T γ γ' q.1 q.2 :=
  ((continuous_piPairCharacter ε ε' T γ γ').comp continuous_fst).smul
    ((continuous_weilRep (ε := blockSign T (pairSigns ε ε'))).comp
      (((continuous_piPairHom ε ε' T).comp continuous_fst).prodMk continuous_snd))

/-- The action of a pair of families on an external product is the external product of the
actions `TauCeti.Fock.pairWeil` at the single places. -/
theorem piPairWeil_piTensor (p : (T → unitaryGroup ε) × (T → unitaryGroup ε'))
    (v : T → FockSpace (pairSigns ε ε')) :
    piPairWeil ε ε' T γ γ' p (piTensor _ T v) =
      piTensor _ T fun τ ↦ pairWeil ε ε' (γ τ) (γ' τ) (p.1 τ, p.2 τ) (v τ) := by
  simp only [piPairWeil_def, piPairHom_apply, FunLike.coe_smul, Pi.smul_apply,
    weilRep_piTensor, pairWeil_apply, ContinuousMultilinearMap.map_smul_univ,
    piPairCharacter_apply, Units.coe_prod]

end TauCeti.Fock
