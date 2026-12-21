/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Zero
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Charged Heisenberg modes and their representation

For lattice charges, the tensor carrier models the direct sum of charged Fock modules
underlying a lattice vertex algebra. Its shifts and charged modes are inputs to the vertex
operators on that space.

The weight of a charge is a linear functional on the oscillator space. Zero modes act on
charge coefficients, while nonzero modes act on the oscillator factor. For a symmetric
bilinear form, the Heisenberg relations hold on the whole tensor carrier, including sums
of charge sectors. The associated level-one representation has identity central action.

Every charge vacuum is annihilated by positive modes and has the prescribed zero-mode
weight. Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4, §3.3,
printed page 875-13 gives the highest-weight condition for complex rank-one Fock modules.
-/

public section

noncomputable section

open scoped TensorProduct
open LieAlgebra LieAlgebra.LoopAlgebra LieModule.Cohomology
open LieAlgebra.ofTwoCocycle (centralElement)

namespace TauCeti.HeisenbergFockSpace

variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommMonoid L]

/-- Evaluation of a charge weight at an oscillator vector. -/
def chargeWeightAt (q : L →+ (H →ₗ[R] R)) (h : H) : L →+ R where
  toFun mu := q mu h
  map_zero' := by simp
  map_add' mu nu := by simp

/-- Evaluation of the charge weight at `h` gives `q mu h`. -/
@[simp]
theorem chargeWeightAt_apply (q : L →+ (H →ₗ[R] R)) (h : H) (mu : L) :
    chargeWeightAt q h mu = q mu h := (rfl)

-- Conjugation changes only coefficient coordinates; tensoring changes only the carrier.
private theorem chargeZeroMode_eq_transport (w : L →+ R) :
    chargeZeroMode (H := H) w =
      Module.End.lTensorAlgHom R (L →₀ R) (HeisenbergFockSpace R H)
        ((AddMonoidAlgebra.coeffLinearEquiv R).conjAlgEquiv R
          (AddMonoidAlgebra.weightDerivation w : Module.End R (AddMonoidAlgebra R L))) := by
  apply TensorProduct.ext'
  intro p c
  rw [chargeZeroMode_tmul]
  -- Both algebra maps use coefficient conjugation and the canonical left tensor lift.
  rfl

/-- The zero-mode family is linear in the oscillator vector. -/
def chargedZero (q : L →+ (H →ₗ[R] R)) :
    H →ₗ[R] Module.End R (ChargeCarrier R H L) where
  toFun h := chargeZeroMode (chargeWeightAt q h)
  map_add' h k := by
    have hw : chargeWeightAt q (h + k) = chargeWeightAt q h + chargeWeightAt q k := by
      ext mu
      simp
    simp only [hw, chargeZeroMode_eq_transport, AddMonoidAlgebra.weightDerivation_add,
      Derivation.coe_add_linearMap, map_add]
  map_smul' r h := by
    have hw : chargeWeightAt q (r • h) = r • chargeWeightAt q h := by
      ext mu
      simp
    simp only [hw, chargeZeroMode_eq_transport, AddMonoidAlgebra.weightDerivation_smul,
      Derivation.coe_smul_linearMap, map_smul, RingHom.id_apply]

/-- The charged zero operator is the zero mode for the evaluated charge weight. -/
@[simp]
theorem chargedZero_apply (q : L →+ (H →ₗ[R] R)) (h : H) :
    chargedZero q h = chargeZeroMode (chargeWeightAt q h) := (rfl)

/-- Integer modes with zero-mode weight `q mu h` on the sector of charge `mu`. -/
def chargedMode (B : LinearMap.BilinForm R H) (q : L →+ (H →ₗ[R] R)) (n : ℤ) :
    H →ₗ[R] Module.End R (ChargeCarrier R H L) :=
  if n = 0 then chargedZero q else
    { toFun h := (modeOperator B n h).rTensor (L →₀ R)
      map_add' h k := by simp
      map_smul' r h := by simp }

/-- The integer mode at zero is the charge-dependent zero mode. -/
@[simp]
theorem chargedMode_zero (B : LinearMap.BilinForm R H) (q : L →+ (H →ₗ[R] R)) (h : H) :
    chargedMode B q 0 h = chargeZeroMode (chargeWeightAt q h) := by
  simp [chargedMode]

/-- Nonzero modes retain the canonical oscillator tensor action. -/
@[simp]
theorem chargedMode_of_ne_zero (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) {n : ℤ} (hn : n ≠ 0) (h : H) :
    chargedMode B q n h = (modeOperator B n h).rTensor (L →₀ R) := by
  simp [chargedMode, hn]

/-- Diagonal zero modes commute on every charge state. -/
theorem chargedZero_commutator (q : L →+ (H →ₗ[R] R)) (h k : H) :
    chargedZero q h * chargedZero q k - chargedZero q k * chargedZero q h = 0 := by
  have hc := (AddMonoidAlgebra.commute_weightDerivation
    (chargeWeightAt q h) (chargeWeightAt q k)).map
      ((AddMonoidAlgebra.coeffLinearEquiv R).conjAlgEquiv R)
  have ht := hc.map (Module.End.lTensorAlgHom R (L →₀ R) (HeisenbergFockSpace R H))
  simpa only [chargedZero_apply, chargeZeroMode_eq_transport] using sub_eq_zero.mpr ht.eq

/-- The Heisenberg relations hold for all integer modes on the whole charged carrier. -/
theorem chargedMode_commutator (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (q : L →+ (H →ₗ[R] R)) (m n : ℤ) (h k : H) :
    chargedMode B q m h * chargedMode B q n k -
        chargedMode B q n k * chargedMode B q m h =
      (if m + n = 0 then (m : R) * B h k else 0) • 1 := by
  by_cases hm : m = 0
  · subst m
    by_cases hn : n = 0
    · subst n
      simpa [chargedMode_zero] using chargedZero_commutator q h k
    · rw [chargedMode_zero, chargedMode_of_ne_zero B q hn]
      apply TensorProduct.ext'
      intro p c
      simp [Module.End.mul_eq_comp, LinearMap.comp_apply, chargeZeroMode_tmul,
        LinearMap.rTensor_tmul, hn]
  · by_cases hn : n = 0
    · subst n
      rw [chargedMode_zero, chargedMode_of_ne_zero B q hm]
      apply TensorProduct.ext'
      intro p c
      simp [Module.End.mul_eq_comp, LinearMap.comp_apply, chargeZeroMode_tmul,
        LinearMap.rTensor_tmul, hm]
    · rw [chargedMode_of_ne_zero B q hm, chargedMode_of_ne_zero B q hn]
      have hc := modeOperator_commutator B hB m n h k
      apply TensorProduct.ext'
      intro p c
      have hp := DFunLike.congr_fun hc p
      simpa only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.rTensor_tmul,
        LinearMap.smul_apply, one_apply_eq_self, TensorProduct.sub_tmul,
        TensorProduct.smul_tmul'] using congrArg (fun v ↦ v ⊗ₜ[R] c) hp

/-- Every oscillator state in a fixed sector has the specified zero-mode eigenvalue. -/
theorem chargedMode_zero_tmul_single (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) (mu : L) (h : H) (p : HeisenbergFockSpace R H) (r : R) :
    chargedMode B q 0 h (p ⊗ₜ[R] Finsupp.single mu r) =
      q mu h • (p ⊗ₜ[R] Finsupp.single mu r) := by
  rw [chargedMode_zero, chargeZeroMode_tmul_single, chargeWeightAt_apply]

/-- Positive modes annihilate every charge vacuum; the zero mode acts by its charge weight. -/
theorem chargedMode_vacuum (B : LinearMap.BilinForm R H) (q : L →+ (H →ₗ[R] R))
    (mu : L) {n : ℤ} (hn : 0 ≤ n) (h : H) :
    chargedMode B q n h (1 ⊗ₜ[R] Finsupp.single mu 1) =
      if n = 0 then q mu h • (1 ⊗ₜ[R] Finsupp.single mu 1) else 0 := by
  by_cases hzero : n = 0
  · subst n
    rw [chargedMode_zero_tmul_single]
    simp only [ite_true]
  · rw [chargedMode_of_ne_zero B q hzero, LinearMap.rTensor_tmul,
      modeOperator_one_of_nonneg B hn, TensorProduct.zero_tmul, ite_eq_right hzero]

end TauCeti.HeisenbergFockSpace

namespace TauCeti.HeisenbergAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R H L : Type*} [CommRing R] [HasUniqueDiv R] [LieRing H] [LieAlgebra R H]
  [IsLieAbelian H] [AddCommMonoid L] (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
  (q : L →+ (H →ₗ[R] R))

-- The shared construction adapts HeisenbergAlgebra.fockRepresentation and its private
-- fockAction helpers in TauCeti/Algebra/Lie/Heisenberg/Fock/Basic.lean; see Representation.lean.

/-- The level-one charged representation of the Heisenberg Lie algebra. -/
def chargedRepresentation : HeisenbergAlgebra B hB →ₗ⁅R⁆
    Module.End R (HeisenbergFockSpace.ChargeCarrier R H L) :=
  representationOfModes B hB (HeisenbergFockSpace.chargedMode B q)
    (HeisenbergFockSpace.chargedMode_commutator B hB q)

/-- The charged representation sends a mode to the corresponding charged operator. -/
@[simp]
theorem chargedRepresentation_mode (n : ℤ) (h : H) :
    chargedRepresentation B hB q (mode B hB n h) =
      HeisenbergFockSpace.chargedMode B q n h := representationOfModes_mode B hB _ _ n h

/-- The central element acts as the identity under the charged representation. -/
@[simp]
theorem chargedRepresentation_centralElement :
    chargedRepresentation B hB q (centralElement (heisenbergCocycle B hB)) = 1 :=
  representationOfModes_centralElement B hB _ _

end TauCeti.HeisenbergAlgebra
