/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Linear charge shifts on the canonical Fock tensor carrier

The charged carrier is the Heisenberg Fock space tensored with finitely supported charge
coefficients. Translation of the charge index uses `Finsupp.mapDomain.linearEquiv`;
its tensor lift uses `LinearEquiv.lTensor` and acts as the identity on the oscillator factor.

The shift sends charge `mu` to `mu + lam`, sends each charge vacuum to the corresponding
shifted vacuum, and commutes with nonzero oscillator modes. This is the linear shift
convention in E. Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4,
Bourbaki exposé 875, §3.3, printed page 875-13, for complex rank-one Fock modules.

Coefficient shifts are defined over a semiring with an additive commutative charge group.
Their tensor lifts are defined over a commutative ring.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.HeisenbergFockSpace

/-- The tensor product of oscillator Fock space with finitely supported charge coefficients. -/
abbrev ChargeCarrier (R H L : Type*) [CommRing R] [AddCommGroup H] [Module R H] :=
  HeisenbergFockSpace R H ⊗[R] (L →₀ R)

section
variable {R L : Type*} [Semiring R] [AddCommGroup L]

/-- Translation sends the coefficient at charge `mu` to charge `mu + lam`. -/
def chargeShift (lam : L) : (L →₀ R) ≃ₗ[R] (L →₀ R) :=
  Finsupp.mapDomain.linearEquiv R R (Equiv.addRight lam)

/-- A coefficient concentrated at `mu` shifts to a coefficient at `mu + lam`. -/
@[simp]
theorem chargeShift_single (lam mu : L) (r : R) :
    chargeShift lam (Finsupp.single mu r) = Finsupp.single (mu + lam) r := by
  change Finsupp.mapDomain (Equiv.addRight lam) (Finsupp.single mu r) = _
  rw [Finsupp.mapDomain_single]
  rfl

/-- Composition of shifts by `kap` and `lam` is the shift by `kap + lam`. -/
theorem chargeShift_add (lam kap : L) (c : L →₀ R) :
    chargeShift lam (chargeShift kap c) = chargeShift (kap + lam) c := by
  change Finsupp.mapDomain (fun mu ↦ mu + lam)
      (Finsupp.mapDomain (fun mu ↦ mu + kap) c) =
    Finsupp.mapDomain (fun mu ↦ mu + (kap + lam)) c
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext mu
  exact add_assoc mu kap lam

/-- The shift by zero fixes every coefficient vector. -/
@[simp]
theorem chargeShift_zero (c : L →₀ R) : chargeShift (0 : L) c = c := by
  change Finsupp.mapDomain (fun mu : L ↦ mu + 0) c = c
  rw [show (fun mu : L ↦ mu + 0) = id by funext mu; exact add_zero mu]
  exact Finsupp.mapDomain_id

/-- The shift by `-lam` is inverse to the shift by `lam`. -/
@[simp]
theorem chargeShift_neg (lam : L) (c : L →₀ R) :
    chargeShift (-lam) (chargeShift lam c) = c := by
  rw [chargeShift_add, add_neg_cancel, chargeShift_zero]

/-- Bundled charge shifts compose in the same order as their action on coefficients. -/
@[simp]
theorem chargeShift_trans (lam kap : L) :
    (chargeShift (R := R) kap).trans (chargeShift lam) = chargeShift (kap + lam) := by
  apply LinearEquiv.ext
  intro c
  exact chargeShift_add lam kap c

/-- The zero charge shift is the identity linear equivalence. -/
@[simp]
theorem chargeShift_zero_eq_refl :
    chargeShift (R := R) (0 : L) = LinearEquiv.refl R (L →₀ R) := by
  apply LinearEquiv.ext
  intro c
  exact chargeShift_zero c

/-- The inverse charge shift translates coefficients by the negative charge. -/
@[simp]
theorem chargeShift_symm (lam : L) :
    (chargeShift (R := R) lam).symm = chargeShift (-lam) := by
  apply LinearEquiv.ext
  intro c
  apply (chargeShift (R := R) lam).injective
  simp only [LinearEquiv.apply_symm_apply, chargeShift_add, neg_add_cancel, chargeShift_zero]

end

variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommGroup L]

/-- The oscillator factor is unchanged by a linear charge shift. -/
def carrierShift (lam : L) : ChargeCarrier R H L ≃ₗ[R] ChargeCarrier R H L :=
  (chargeShift (R := R) lam).lTensor (HeisenbergFockSpace R H)

/-- A carrier shift acts only on the charge factor of a pure tensor. -/
@[simp]
theorem carrierShift_tmul (lam : L) (p : HeisenbergFockSpace R H) (c : L →₀ R) :
    carrierShift lam (p ⊗ₜ[R] c) = p ⊗ₜ[R] chargeShift lam c := by
  exact LinearEquiv.lTensor_tmul (HeisenbergFockSpace R H)
    (chargeShift lam) p c

/-- The shift by `lam` sends the vacuum at charge `mu` to the vacuum at `mu + lam`. -/
theorem carrierShift_vacuum (lam mu : L) :
    carrierShift (R := R) (H := H) lam (1 ⊗ₜ[R] Finsupp.single mu 1) =
      1 ⊗ₜ[R] Finsupp.single (mu + lam) 1 := by
  rw [carrierShift_tmul, chargeShift_single]

/-- The tensor shift composition law holds on the entire carrier. -/
theorem carrierShift_add (lam kap : L) (x : ChargeCarrier R H L) :
    carrierShift lam (carrierShift kap x) = carrierShift (kap + lam) x := by
  induction x using TensorProduct.inductionOn with
  | tmul p c => simp only [carrierShift_tmul, chargeShift_add]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The carrier shift by zero fixes every state. -/
@[simp]
theorem carrierShift_zero (x : ChargeCarrier R H L) : carrierShift (0 : L) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul p c => simp only [carrierShift_tmul, chargeShift_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The carrier shift by `-lam` is inverse to the shift by `lam`. -/
@[simp]
theorem carrierShift_neg (lam : L) (x : ChargeCarrier R H L) :
    carrierShift (-lam) (carrierShift lam x) = x := by
  rw [carrierShift_add, add_neg_cancel, carrierShift_zero]

/-- Bundled tensor shifts compose in the same order as their action on charged states. -/
@[simp]
theorem carrierShift_trans (lam kap : L) :
    (carrierShift (R := R) (H := H) kap).trans (carrierShift lam) =
      carrierShift (kap + lam) := by
  unfold carrierShift
  rw [← LinearEquiv.lTensor_trans, chargeShift_trans]

/-- The zero tensor shift is the identity linear equivalence of the charged carrier. -/
@[simp]
theorem carrierShift_zero_eq_refl :
    carrierShift (R := R) (H := H) (0 : L) = LinearEquiv.refl R (ChargeCarrier R H L) := by
  unfold carrierShift
  rw [chargeShift_zero_eq_refl, LinearEquiv.lTensor_refl]

/-- The inverse tensor shift translates the charge factor by the negative charge. -/
@[simp]
theorem carrierShift_symm (lam : L) :
    (carrierShift (R := R) (H := H) lam).symm = carrierShift (-lam) := by
  unfold carrierShift
  rw [LinearEquiv.symm_lTensor, chargeShift_symm]

/-- Charge shifts commute with every operator acting only on the oscillator factor. -/
theorem carrierShift_commutes (lam : L) (A : Module.End R (HeisenbergFockSpace R H)) :
    (carrierShift (R := R) (H := H) lam).toLinearMap.comp (A.rTensor (L →₀ R)) =
      (A.rTensor (L →₀ R)).comp (carrierShift lam).toLinearMap := by
  change ((chargeShift lam).toLinearMap.lTensor _).comp (A.rTensor _) =
    (A.rTensor _).comp ((chargeShift lam).toLinearMap.lTensor _)
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- Nonzero modes act on the oscillator factor and commute with charge shifts. -/
theorem carrierShift_modeOperator (B : LinearMap.BilinForm R H) (lam : L)
    (n : {n : ℤ // n ≠ 0}) (h : H) (x : ChargeCarrier R H L) :
    carrierShift lam ((modeOperator B n h).rTensor (L →₀ R) x) =
      (modeOperator B n h).rTensor (L →₀ R) (carrierShift lam x) :=
  DFunLike.congr_fun (carrierShift_commutes lam (modeOperator B n h)) x

end TauCeti.HeisenbergFockSpace
