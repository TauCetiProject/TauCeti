/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charge.Zero

/-!
# Charged Heisenberg modes and their representation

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

/-- The zero-mode family is linear in the oscillator vector. -/
def chargedZero (q : L →+ (H →ₗ[R] R)) :
    H →ₗ[R] Module.End R (ChargeCarrier R H L) where
  toFun h := chargeZeroMode (chargeWeightAt q h)
  map_add' h k := by
    apply TensorProduct.ext'
    intro p c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp_all only [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
    | single mu r =>
      simp only [LinearMap.add_apply, chargeZeroMode_charge, chargeWeightAt_apply, map_add,
        add_smul]
  map_smul' r h := by
    apply TensorProduct.ext'
    intro p c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      simp_all only [TensorProduct.tmul_add, map_add, LinearMap.smul_apply]
    | single mu s =>
      simp only [LinearMap.smul_apply, RingHom.id_apply, chargeZeroMode_charge,
        chargeWeightAt_apply, map_smul, smul_eq_mul, smul_smul]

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
theorem chargedMode_of_ne_zero (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) {n : ℤ} (hn : n ≠ 0) (h : H) :
    chargedMode B q n h = (modeOperator B n h).rTensor (L →₀ R) := by
  simp [chargedMode, hn]

/-- Diagonal zero modes commute on every charge state. -/
theorem chargedZero_commutator (q : L →+ (H →ₗ[R] R)) (h k : H) :
    chargedZero q h * chargedZero q k - chargedZero q k * chargedZero q h = 0 := by
  apply TensorProduct.ext'
  intro p c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp_all only [TensorProduct.tmul_add, map_add, LinearMap.sub_apply]
  | single mu r =>
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, chargedZero_apply,
      chargeZeroMode_charge, map_smul, smul_smul, mul_comm, sub_self, LinearMap.zero_apply]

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
      have hc := chargeZeroMode_commutes (chargeWeightAt q h) (modeOperator B n k)
      change _ - _ = _ at ⊢
      simpa [Module.End.mul_eq_comp, hn] using sub_eq_zero.mpr hc
  · by_cases hn : n = 0
    · subst n
      rw [chargedMode_zero, chargedMode_of_ne_zero B q hm]
      have hc := chargeZeroMode_commutes (chargeWeightAt q k) (modeOperator B m h)
      simpa [Module.End.mul_eq_comp, hm] using sub_eq_zero.mpr hc.symm
    · rw [chargedMode_of_ne_zero B q hm, chargedMode_of_ne_zero B q hn]
      have hc := modeOperator_commutator B hB m n h k
      apply TensorProduct.ext'
      intro p c
      have hp := DFunLike.congr_fun hc p
      simpa only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.rTensor_tmul,
        LinearMap.smul_apply, one_apply_eq_self, TensorProduct.sub_tmul,
        TensorProduct.smul_tmul'] using congrArg (fun v ↦ v ⊗ₜ[R] c) hp

/-- Every oscillator state in a fixed sector has the specified zero-mode eigenvalue. -/
theorem chargedMode_zero_sector (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) (mu : L) (h : H) (p : HeisenbergFockSpace R H) (r : R) :
    chargedMode B q 0 h (p ⊗ₜ[R] Finsupp.single mu r) =
      q mu h • (p ⊗ₜ[R] Finsupp.single mu r) := by
  rw [chargedMode_zero, chargeZeroMode_charge, chargeWeightAt_apply]

/-- Positive modes annihilate every charge vacuum; the zero mode acts by its charge weight. -/
theorem chargedMode_vacuum (B : LinearMap.BilinForm R H) (q : L →+ (H →ₗ[R] R))
    (mu : L) {n : ℤ} (hn : 0 ≤ n) (h : H) :
    chargedMode B q n h (1 ⊗ₜ[R] Finsupp.single mu 1) =
      if n = 0 then q mu h • (1 ⊗ₜ[R] Finsupp.single mu 1) else 0 := by
  by_cases hzero : n = 0
  · subst n
    rw [chargedMode_zero_sector]
    simp only [ite_true]
  · rw [chargedMode_of_ne_zero B q hzero, LinearMap.rTensor_tmul,
      modeOperator_one_of_nonneg B hn, TensorProduct.zero_tmul, ite_eq_right hzero]

end TauCeti.HeisenbergFockSpace

namespace TauCeti.HeisenbergAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R H L : Type*} [CommRing R] [HasUniqueDiv R] [LieRing H] [LieAlgebra R H]
  [IsLieAbelian H] [AddCommMonoid L] (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
  (q : L →+ (H →ₗ[R] R))

/-- Extend the charged modes and level-one central action using the canonical loop coordinates. -/
def chargedAction : HeisenbergAlgebra B hB →ₗ[R]
    Module.End R (HeisenbergFockSpace.ChargeCarrier R H L) :=
  (Finsupp.lsum R (HeisenbergFockSpace.chargedMode B q) ∘ₗ
      (toFinsupp R ℤ H).toLinearMap) ∘ₗ
      (ofTwoCocycle.proj (heisenbergCocycle B hB)).toLinearMap +
    (LinearMap.smulRight (TrivialLieModule.equiv R (loopAlgebra R ℤ H) R).toLinearMap 1) ∘ₗ
      LinearMap.snd R _ _ ∘ₗ (ofProdLinearEquiv (heisenbergCocycle B hB)).symm.toLinearMap

/-- The charged Heisenberg action sends a mode to the corresponding charged operator. -/
@[simp]
theorem chargedAction_mode (n : ℤ) (h : H) :
    chargedAction B hB q (mode B hB n h) = HeisenbergFockSpace.chargedMode B q n h := by
  simp only [chargedAction, LinearMap.add_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
    ofTwoCocycle.proj_apply, LinearEquiv.coe_toLinearMap, coe_ofProdLinearEquiv_symm, mode_apply,
    Equiv.symm_apply_apply, toFinsupp_single_tmul, Finsupp.lsum_single, LinearMap.snd_apply,
    map_zero, add_zero]

/-- The central element acts by the identity on every charged state. -/
@[simp]
theorem chargedAction_centralElement :
    chargedAction B hB q (centralElement (heisenbergCocycle B hB)) = 1 := by
  simp [chargedAction, ofTwoCocycle.proj_apply, coe_ofProdLinearEquiv_symm]

/-- The charged action preserves Lie brackets. -/
theorem chargedAction_lie (x y : HeisenbergAlgebra B hB) :
    chargedAction B hB q ⁅x, y⁆ =
      chargedAction B hB q x * chargedAction B hB q y -
        chargedAction B hB q y * chargedAction B hB q x := by
  let : AddCommGroup (Module.End R (HeisenbergFockSpace.ChargeCarrier R H L)) :=
    LinearMap.addCommGroup
  let F : HeisenbergAlgebra B hB →ₗ[R] HeisenbergAlgebra B hB →ₗ[R]
      Module.End R (HeisenbergFockSpace.ChargeCarrier R H L) :=
    LinearMap.mk₂ R (fun x y ↦ chargedAction B hB q ⁅x, y⁆ -
        (chargedAction B hB q x * chargedAction B hB q y -
          chargedAction B hB q y * chargedAction B hB q x))
      (fun x x' y ↦ by simp only [add_lie, map_add, add_mul, mul_add]; abel)
      (fun r x y ↦ by
        simp only [smul_lie, map_smul, smul_mul_assoc, mul_smul_comm]
        ext v
        simp [smul_sub])
      (fun x y y' ↦ by simp only [lie_add, map_add, add_mul, mul_add]; abel)
      (fun r x y ↦ by
        simp only [lie_smul, map_smul, smul_mul_assoc, mul_smul_comm]
        ext v
        simp [smul_sub])
  have hK (z : HeisenbergAlgebra B hB) : ⁅z, centralElement (heisenbergCocycle B hB)⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule R _ _ _).mp (ofTwoCocycle.centralElement_mem_center _) z
  have hF : F = 0 := by
    refine linearMap_ext B hB
      (M := HeisenbergAlgebra B hB →ₗ[R]
        Module.End R (HeisenbergFockSpace.ChargeCarrier R H L)) (f := F) (g := 0)
      (fun m h ↦ linearMap_ext B hB
        (M := Module.End R (HeisenbergFockSpace.ChargeCarrier R H L)) (fun n k ↦ ?_) ?_)
      (linearMap_ext B hB
        (M := Module.End R (HeisenbergFockSpace.ChargeCarrier R H L)) (fun n k ↦ ?_) ?_)
    · simp only [F, LinearMap.mk₂_apply, lie_mode_mode, chargedAction_mode, map_smul,
        chargedAction_centralElement, HeisenbergFockSpace.chargedMode_commutator B hB,
        sub_self, LinearMap.zero_apply]
    · simp [F, hK, chargedAction_centralElement]
    · rw [LinearMap.mk₂_apply, ← lie_skew, hK]
      simp [chargedAction_centralElement]
    · simp [F]
  have hz := congrArg (fun f ↦ f x y) hF
  exact sub_eq_zero.mp (by simpa only [F, LinearMap.mk₂_apply, LinearMap.zero_apply] using hz)

/-- The level-one charged representation of the Heisenberg Lie algebra. -/
def chargedRepresentation : HeisenbergAlgebra B hB →ₗ⁅R⁆
    Module.End R (HeisenbergFockSpace.ChargeCarrier R H L) where
  __ := chargedAction B hB q
  map_lie' {x y} := by
    rw [LieRing.of_associative_ring_bracket]
    exact chargedAction_lie B hB q x y

/-- The charged representation sends a mode to the corresponding charged operator. -/
@[simp]
theorem chargedRepresentation_mode (n : ℤ) (h : H) :
    chargedRepresentation B hB q (mode B hB n h) =
      HeisenbergFockSpace.chargedMode B q n h := chargedAction_mode B hB q n h

/-- The central element acts as the identity under the charged representation. -/
@[simp]
theorem chargedRepresentation_centralElement :
    chargedRepresentation B hB q (centralElement (heisenbergCocycle B hB)) = 1 :=
  chargedAction_centralElement B hB q

end TauCeti.HeisenbergAlgebra
