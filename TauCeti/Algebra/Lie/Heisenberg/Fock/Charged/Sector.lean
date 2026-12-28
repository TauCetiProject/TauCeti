/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Mode

/-!
# Charge sectors of the canonical Fock tensor carrier

For lattice charges, the tensor carrier models the direct sum of charged Fock modules `π_μ`
underlying the lattice vertex algebra; sector maps, shifts and charged modes are inputs
to its vertex operators.
Mathlib’s `TensorProduct.finsuppScalarRight` identifies each fixed charge sector with the
oscillator Fock space. The inclusion is split injective over any commutative ring;
no field, nontriviality or finite rank assumption is needed. The sector projectors are
idempotent, and projectors onto distinct charges are orthogonal. Every integer charged mode
preserves the sectors and commutes with the projectors.

Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4, Bourbaki exposé 875,
§3.3, printed page 875-13 defines the complex rank-one modules `π_μ` by
`b_n 1_μ = μ δ_(n,0) 1_μ` for `n ≥ 0`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.HeisenbergFockSpace

variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H]

open Classical in
/-- Extract the oscillator coefficient at a charge through the finite-support tensor equivalence. -/
def chargeComponent (mu : L) : ChargeCarrier R H L →ₗ[R] HeisenbergFockSpace R H :=
  FunLike.evalLinearMap R (L →₀ HeisenbergFockSpace R H) mu ∘ₗ
    (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L).toLinearMap

open Classical in
/-- Include an arbitrary oscillator state at a fixed charge through the tensor equivalence. -/
def chargeSector (mu : L) : HeisenbergFockSpace R H →ₗ[R] ChargeCarrier R H L :=
  (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L).symm.toLinearMap ∘ₗ
    Finsupp.lsingle mu

/-- On a simple tensor, extract its charge coefficient as a scalar on the oscillator state. -/
@[simp]
theorem chargeComponent_tmul (mu : L) (p : HeisenbergFockSpace R H) (c : L →₀ R) :
    chargeComponent mu (p ⊗ₜ[R] c) = c mu • p := by
  classical
  simp only [chargeComponent, LinearMap.comp_apply, FunLike.evalLinearMap_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.finsuppScalarRight_apply_tmul_apply]

/-- The included oscillator state has coefficient one at its chosen charge. -/
@[simp]
theorem chargeSector_apply (mu : L) (p : HeisenbergFockSpace R H) :
    chargeSector mu p = p ⊗ₜ[R] Finsupp.single mu 1 := by
  classical
  simp only [chargeSector, LinearMap.comp_apply, Finsupp.lsingle_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.finsuppScalarRight_symm_apply_single]

/-- Extracting the included charge recovers the entire oscillator state. -/
@[simp↓]
theorem chargeComponent_chargeSector_self (mu : L) (p : HeisenbergFockSpace R H) :
    chargeComponent mu (chargeSector mu p) = p := by
  classical
  simp only [chargeComponent, chargeSector, LinearMap.comp_apply, Finsupp.lsingle_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, FunLike.evalLinearMap_apply,
    Finsupp.single_eq_same]

/-- A different charge component of a pure sector is zero. -/
@[simp↓]
theorem chargeComponent_chargeSector_of_ne {mu nu : L} (hne : mu ≠ nu)
    (p : HeisenbergFockSpace R H) :
    chargeComponent mu (chargeSector nu p) = 0 := by
  classical
  simp only [chargeComponent, chargeSector, LinearMap.comp_apply, Finsupp.lsingle_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, FunLike.evalLinearMap_apply,
    Finsupp.single_eq_of_ne hne]

/-- The sector inclusion has coefficient evaluation as a left inverse. -/
theorem chargeComponent_comp_chargeSector (mu : L) :
    (chargeComponent (R := R) (H := H) mu).comp (chargeSector mu) = LinearMap.id := by
  classical
  ext p
  exact chargeComponent_chargeSector_self mu p

/-- The inclusion of oscillator Fock space as the charge-`mu` sector is injective;
`chargeComponent mu` is a left inverse. -/
theorem chargeSector_injective (mu : L) :
    Function.Injective (chargeSector (R := R) (H := H) mu) := by
  classical
  exact (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L).symm.injective.comp
    (Finsupp.single_injective mu)

/-- The charge components jointly determine every state of the charged carrier. -/
theorem injective_pi_chargeComponent :
    Function.Injective (fun x : ChargeCarrier R H L => fun mu => chargeComponent mu x) := by
  classical
  intro x y hxy
  apply (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L).injective
  ext mu
  exact congrFun hxy mu

/-- Two charged carrier states agree if all their charge components agree. -/
@[ext]
theorem chargeCarrier_ext {x y : ChargeCarrier R H L}
    (h : ∀ mu, chargeComponent mu x = chargeComponent mu y) : x = y :=
  injective_pi_chargeComponent (funext h)

/-- Linear maps out of the charged carrier agree if they agree on every sector inclusion. -/
theorem chargeCarrier_linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : ChargeCarrier R H L →ₗ[R] M}
    (h : ∀ mu p, f (chargeSector mu p) = g (chargeSector mu p)) : f = g := by
  classical
  let e := TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L
  have he : f.comp e.symm.toLinearMap = g.comp e.symm.toLinearMap := by
    apply Finsupp.lhom_ext
    intro mu p
    simpa only [chargeSector, LinearMap.comp_apply, Finsupp.lsingle_apply] using h mu p
  simpa only [LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id] using
    (e.comp_toLinearMap_symm_eq (g.comp e.symm.toLinearMap) f).mp he

open Classical in
/-- Every linear map of a mixed state is the finite sum of its charge-sector values. -/
theorem map_eq_sum_chargeSector {M : Type*} [AddCommMonoid M] [Module R M]
    (f : ChargeCarrier R H L →ₗ[R] M) (x : ChargeCarrier R H L) :
    f x = (TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L x).sum
      (fun mu p => f (chargeSector mu p)) := by
  symm
  classical
  rw [← map_finsuppSum]
  congr 1
  let e : ChargeCarrier R H L ≃ₗ[R] (L →₀ HeisenbergFockSpace R H) :=
    TensorProduct.finsuppScalarRight R R (HeisenbergFockSpace R H) L
  -- Use the local name e for the canonical tensor-coordinate equivalence.
  change (e x).sum (fun mu p => chargeSector mu p) = x
  calc
    (e x).sum (fun mu p => chargeSector mu p) =
        (e x).sum (fun mu p => e.symm (Finsupp.single mu p)) := by
      apply Finsupp.sum_congr
      intro mu _
      simp only [e, chargeSector_apply, TensorProduct.finsuppScalarRight_symm_apply_single]
    _ = e.symm ((e x).sum (fun mu p => Finsupp.single mu p)) :=
      (map_finsuppSum e.symm _ _).symm
    _ = x := by rw [Finsupp.sum_single, e.symm_apply_apply]

/-- Project onto the copy of oscillator Fock space at a given charge. -/
def chargeProjector (mu : L) : Module.End R (ChargeCarrier R H L) :=
  (chargeSector mu).comp (chargeComponent mu)

/-- The projector includes the extracted component in its fixed charge sector. -/
theorem chargeProjector_apply (mu : L) (x : ChargeCarrier R H L) :
    chargeProjector mu x = chargeSector mu (chargeComponent mu x) := by
  classical
  simp only [chargeProjector, LinearMap.comp_apply]

/-- Projection preserves the entire oscillator state included in the chosen charge sector.
Simplify before expanding the sector inclusion to its pure tensor. -/
@[simp↓]
theorem chargeProjector_chargeSector_self (mu : L) (p : HeisenbergFockSpace R H) :
    chargeProjector mu (chargeSector mu p) = chargeSector mu p := by
  classical
  simp [chargeProjector]

/-- Projection onto a different charge sector vanishes on every oscillator state. -/
@[simp↓]
theorem chargeProjector_chargeSector_of_ne {mu nu : L} (hne : mu ≠ nu)
    (p : HeisenbergFockSpace R H) :
    chargeProjector mu (chargeSector nu p) = 0 := by
  rw [chargeProjector_apply, chargeComponent_chargeSector_of_ne hne, map_zero]

/-- Repeated projection onto one charge sector is idempotent on arbitrary carrier states. -/
@[simp]
theorem chargeProjector_chargeProjector (mu : L) (x : ChargeCarrier R H L) :
    chargeProjector mu (chargeProjector mu x) = chargeProjector mu x := by
  classical
  simp [chargeProjector]

/-- Projections onto distinct charges are orthogonal on arbitrary carrier states. -/
@[simp]
theorem chargeProjector_chargeProjector_of_ne {mu nu : L} (hne : mu ≠ nu)
    (x : ChargeCarrier R H L) :
    chargeProjector mu (chargeProjector nu x) = 0 := by
  classical
  simp only [chargeProjector, LinearMap.comp_apply,
    chargeComponent_chargeSector_of_ne hne, map_zero]

section Shift
variable [AddGroup L]

/-- A charge shift carries an included sector to the sector at the translated charge. -/
@[simp↓]
theorem carrierShift_chargeSector (lam mu : L) (p : HeisenbergFockSpace R H) :
    carrierShift lam (chargeSector mu p) = chargeSector (mu + lam) p := by
  classical
  simp only [chargeSector_apply, carrierShift_tmul, Finsupp.domLCongr_single,
    Equiv.coe_addRight]

/-- Extracting the translated component after a shift recovers the original component. -/
theorem chargeComponent_add_carrierShift (lam mu : L) (x : ChargeCarrier R H L) :
    chargeComponent (mu + lam) (carrierShift lam x) = chargeComponent mu x := by
  classical
  have hm : (chargeComponent (R := R) (H := H) (mu + lam)).comp
      (carrierShift lam).toLinearMap = chargeComponent mu := by
    classical
    apply chargeCarrier_linearMap_ext
    intro nu p
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [carrierShift_chargeSector, chargeSector_apply, chargeSector_apply,
      chargeComponent_tmul, chargeComponent_tmul]
    simp only [Finsupp.single_apply, add_left_inj]
  exact LinearMap.congr_fun hm x

/-- Extracting an arbitrary component after a shift subtracts the shift from its charge. -/
@[simp]
theorem chargeComponent_carrierShift (lam mu : L) (x : ChargeCarrier R H L) :
    chargeComponent mu (carrierShift lam x) = chargeComponent (mu - lam) x := by
  simpa only [sub_add_cancel] using chargeComponent_add_carrierShift lam (mu - lam) x

end Shift

variable [AddCommMonoid L]

/-- Every oscillator state in a fixed charge sector has the prescribed zero-mode weight. -/
@[simp↓]
theorem chargeZeroMode_chargeSector (q : L →+ R) (mu : L) (p : HeisenbergFockSpace R H) :
    chargeZeroMode q (chargeSector mu p) = q mu • chargeSector mu p := by
  classical
  rw [chargeSector_apply]
  exact chargeZeroMode_tmul_single q mu p 1

omit [AddCommMonoid L] in
/-- Extracting a component intertwines every canonical oscillator tensor operator. -/
@[simp]
theorem chargeComponent_rTensor (mu : L) (A : Module.End R (HeisenbergFockSpace R H))
    (x : ChargeCarrier R H L) :
    chargeComponent mu (A.rTensor (L →₀ R) x) = A (chargeComponent mu x) := by
  classical
  have hm : (chargeComponent (R := R) (H := H) mu).comp (A.rTensor (L →₀ R)) =
      A.comp (chargeComponent mu) := by
    apply chargeCarrier_linearMap_ext
    intro nu p
    simp only [LinearMap.comp_apply, chargeSector_apply, LinearMap.rTensor_tmul,
      chargeComponent_tmul, map_smul]
  exact LinearMap.congr_fun hm x


/-- Component extraction intertwines the zero mode with its scalar charge weight. -/
@[simp]
theorem chargeComponent_chargeZeroMode (q : L →+ R) (mu : L)
    (x : ChargeCarrier R H L) :
    chargeComponent mu (chargeZeroMode q x) = q mu • chargeComponent mu x := by
  classical
  have hm : (chargeComponent (R := R) (H := H) mu).comp (chargeZeroMode q) =
      q mu • chargeComponent mu := by
    apply chargeCarrier_linearMap_ext
    intro nu p
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, chargeZeroMode_chargeSector, map_smul]
    by_cases hmu : mu = nu
    · subst nu
      simp only [chargeComponent_chargeSector_self]
    · simp only [chargeComponent_chargeSector_of_ne hmu, smul_zero]
  exact LinearMap.congr_fun hm x

/-- Component extraction intertwines the zero charged mode with its prescribed eigenvalue. -/
theorem chargeComponent_chargedMode_zero (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) (h : H) (mu : L) (x : ChargeCarrier R H L) :
    chargeComponent mu (chargedMode B q 0 h x) = q mu h • chargeComponent mu x := by
  rw [chargedMode_zero, chargeComponent_chargeZeroMode, chargeWeightAt_apply]

/-- Nonzero charged modes act inside each included sector. -/
@[simp↓]
theorem chargedMode_chargeSector_of_ne_zero (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) {n : ℤ} (hn : n ≠ 0) (h : H) (mu : L)
    (p : HeisenbergFockSpace R H) :
    chargedMode B q n h (chargeSector mu p) = chargeSector mu (modeOperator B n h p) := by
  classical
  rw [chargedMode_of_ne_zero B q hn, chargeSector_apply, LinearMap.rTensor_tmul,
    chargeSector_apply]

/-- Sector extraction also intertwines nonzero charged modes on arbitrary carrier states. -/
theorem chargeComponent_chargedMode_of_ne_zero (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) {n : ℤ} (hn : n ≠ 0) (h : H) (mu : L)
    (x : ChargeCarrier R H L) :
    chargeComponent mu (chargedMode B q n h x) = modeOperator B n h (chargeComponent mu x) := by
  classical
  rw [chargedMode_of_ne_zero B q hn, chargeComponent_rTensor]

/-- Every integer charged mode commutes with the sector projectors. -/
theorem chargeProjector_chargedMode (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) (n : ℤ) (h : H) (mu : L)
    (x : ChargeCarrier R H L) :
    chargeProjector mu (chargedMode B q n h x) = chargedMode B q n h (chargeProjector mu x) := by
  classical
  by_cases hn : n = 0
  · subst n
    rw [chargeProjector_apply, chargeComponent_chargedMode_zero, map_smul,
      chargedMode_zero, chargeProjector_apply, chargeZeroMode_chargeSector,
      chargeWeightAt_apply]
  · simp only [chargeProjector_apply, chargeComponent_chargedMode_of_ne_zero B q hn,
      chargedMode_chargeSector_of_ne_zero B q hn]



end TauCeti.HeisenbergFockSpace
