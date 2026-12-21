/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Mode

/-!
# Charge sectors of the canonical Fock tensor carrier

Coefficient evaluation and the tensor unit identify each fixed charge sector with the
oscillator Fock space. The inclusion is split injective over any commutative ring;
no field, nontriviality or finite rank assumption is needed. The sector projectors are
idempotent, and projectors onto distinct charges are orthogonal. Every integer charged mode
preserves the sectors and commute with the projectors.

Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4, Bourbaki exposé 875,
§3.3, printed page 875-13 defines the complex rank-one modules `π_μ` by
`b_n 1_μ = μ δ_(n,0) 1_μ` for `n ≥ 0`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.HeisenbergFockSpace

variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- Extract the oscillator coefficient at a charge using evaluation and the tensor unit. -/
def chargeComponent (mu : L) : ChargeCarrier R H L →ₗ[R] HeisenbergFockSpace R H :=
  (TensorProduct.rid R (HeisenbergFockSpace R H)).toLinearMap.comp
    ((FunLike.evalLinearMap R (L →₀ R) mu : (L →₀ R) →ₗ[R] R).lTensor (HeisenbergFockSpace R H))

/-- Include an arbitrary oscillator state at a fixed charge. -/
def chargeSector (mu : L) : HeisenbergFockSpace R H →ₗ[R] ChargeCarrier R H L :=
  (TensorProduct.mk R (HeisenbergFockSpace R H) (L →₀ R)).flip (Finsupp.single mu 1)

/-- On a simple tensor, extract its charge coefficient as a scalar on the oscillator state. -/
@[simp]
theorem chargeComponent_tmul (mu : L) (p : HeisenbergFockSpace R H) (c : L →₀ R) :
    chargeComponent mu (p ⊗ₜ[R] c) = c mu • p := by
  simp [chargeComponent, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- The included oscillator state has coefficient one at its chosen charge. -/
@[simp]
theorem chargeSector_apply (mu : L) (p : HeisenbergFockSpace R H) :
    chargeSector mu p = p ⊗ₜ[R] Finsupp.single mu 1 := by
  simp [chargeSector]

/-- Extracting the included charge recovers the entire oscillator state. -/
theorem chargeComponent_sector_self (mu : L) (p : HeisenbergFockSpace R H) :
    chargeComponent mu (chargeSector mu p) = p := by
  simp

/-- A different charge component of a pure sector is zero. -/
theorem chargeComponent_sector_of_ne {mu nu : L} (hne : mu ≠ nu)
    (p : HeisenbergFockSpace R H) :
    chargeComponent mu (chargeSector nu p) = 0 := by
  simp [Finsupp.single_eq_of_ne hne]

/-- The sector inclusion has coefficient evaluation as a left inverse. -/
theorem chargeComponent_comp_sector (mu : L) :
    (chargeComponent (R := R) (H := H) mu).comp (chargeSector mu) = LinearMap.id := by
  ext p
  simp

/-- Split injectivity needs no nontriviality assumption on the coefficient ring. -/
theorem chargeSector_injective (mu : L) :
    Function.Injective (chargeSector (R := R) (H := H) mu) := by
  intro p v hpv
  have := congrArg (chargeComponent (R := R) (H := H) mu) hpv
  simpa only [chargeComponent_sector_self] using this

/-- Project onto the copy of oscillator Fock space at a given charge. -/
def chargeProjector (mu : L) : Module.End R (ChargeCarrier R H L) :=
  (chargeSector mu).comp (chargeComponent mu)

/-- The projector includes the extracted component in its fixed charge sector. -/
theorem chargeProjector_apply (mu : L) (x : ChargeCarrier R H L) :
    chargeProjector mu x = chargeSector mu (chargeComponent mu x) := by
  simp only [chargeProjector, LinearMap.comp_apply]

/-- Projection preserves the entire oscillator state included in the chosen charge sector.
Simplify before expanding the sector inclusion to its pure tensor. -/
@[simp↓]
theorem chargeProjector_sector_self (mu : L) (p : HeisenbergFockSpace R H) :
    chargeProjector mu (chargeSector mu p) = chargeSector mu p := by
  simp [chargeProjector]

/-- Repeated projection onto one charge sector is idempotent on arbitrary carrier states. -/
@[simp]
theorem chargeProjector_idempotent (mu : L) (x : ChargeCarrier R H L) :
    chargeProjector mu (chargeProjector mu x) = chargeProjector mu x := by
  simp [chargeProjector]

/-- Projections onto distinct charges are orthogonal on arbitrary carrier states. -/
@[simp]
theorem chargeProjector_orthogonal {mu nu : L} (hne : mu ≠ nu)
    (x : ChargeCarrier R H L) :
    chargeProjector mu (chargeProjector nu x) = 0 := by
  simp only [chargeProjector, LinearMap.comp_apply, chargeComponent_sector_of_ne hne, map_zero]

variable [AddCommMonoid L]

/-- Every oscillator state in a fixed charge sector has the prescribed zero-mode weight. -/
theorem chargeZeroMode_sector (q : L →+ R) (mu : L) (p : HeisenbergFockSpace R H) :
    chargeZeroMode q (chargeSector mu p) = q mu • chargeSector mu p := by
  rw [chargeSector_apply]
  exact chargeZeroMode_charge q mu p 1

omit [AddCommMonoid L] in
/-- Extracting a component intertwines every canonical oscillator tensor operator. -/
theorem chargeComponent_rTensor (mu : L) (A : Module.End R (HeisenbergFockSpace R H))
    (x : ChargeCarrier R H L) :
    chargeComponent mu (A.rTensor (L →₀ R) x) = A (chargeComponent mu x) := by
  induction x using TensorProduct.inductionOn with
  | tmul p c => simp only [LinearMap.rTensor_tmul, chargeComponent_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Nonzero charged modes act inside each included sector. -/
theorem chargedMode_sector_of_ne_zero (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) {n : ℤ} (hn : n ≠ 0) (h : H) (mu : L)
    (p : HeisenbergFockSpace R H) :
    chargedMode B q n h (chargeSector mu p) = chargeSector mu (modeOperator B n h p) := by
  rw [chargedMode_of_ne_zero B q hn, chargeSector_apply, LinearMap.rTensor_tmul,
    chargeSector_apply]

/-- Sector extraction also intertwines nonzero charged modes on arbitrary carrier states. -/
theorem chargeComponent_chargedMode_of_ne_zero (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) {n : ℤ} (hn : n ≠ 0) (h : H) (mu : L)
    (x : ChargeCarrier R H L) :
    chargeComponent mu (chargedMode B q n h x) = modeOperator B n h (chargeComponent mu x) := by
  rw [chargedMode_of_ne_zero B q hn, chargeComponent_rTensor]

/-- Every integer charged mode commutes with the sector projectors. -/
theorem chargeProjector_chargedMode (B : LinearMap.BilinForm R H)
    (q : L →+ (H →ₗ[R] R)) (n : ℤ) (h : H) (mu : L)
    (x : ChargeCarrier R H L) :
    chargeProjector mu (chargedMode B q n h x) = chargedMode B q n h (chargeProjector mu x) := by
  by_cases hn : n = 0
  · subst n
    induction x using TensorProduct.inductionOn with
    | tmul p c =>
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd]
      | single nu r =>
        rw [chargedMode_zero_sector]
        by_cases hmu : mu = nu
        · subst nu
          simp only [chargeProjector_apply, chargeComponent_tmul, Finsupp.single_eq_same,
            map_smul, chargeSector_apply, chargedMode_zero_sector]
          rw [smul_comm]
        · simp only [chargeProjector_apply, map_smul, chargeComponent_tmul,
            Finsupp.single_eq_of_ne hmu, zero_smul, map_zero, smul_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
  · simp only [chargeProjector_apply, chargeComponent_chargedMode_of_ne_zero B q hn,
      chargedMode_sector_of_ne_zero B q hn]

end TauCeti.HeisenbergFockSpace
