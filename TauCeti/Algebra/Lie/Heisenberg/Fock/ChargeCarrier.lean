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

The underlying charged vector space is the existing Heisenberg Fock space tensored with
finitely supported charge coefficients. Translation of the charge index uses
`Finsupp.mapDomain.linearEquiv`; its tensor lift uses `LinearEquiv.lTensor`.

This realizes the linear shift convention in E. Frenkel, *Vertex algebras and algebraic
curves*, arXiv:math/0007054v4, Bourbaki exposé 875, §3.3, printed page 875-13:
`S_λ : π_μ → π_(μ+λ)`, `S_λ 1_μ = 1_(μ+λ)` and commutation with nonzero modes.
The source is complex and rank one. The linear construction below needs only a commutative
ring and an additive commutative charge group; pure coefficient shifts only need a semiring.
No integral pairing enters these identities.

The coefficient carrier has no new multiplication. Cocycle-weighted charge operators are
separate: the existing `TauCeti.twistedTranslation` supplies that construction. This module
neither replaces that supplier nor constructs charged zero modes, lattice fields or a
lattice vertex algebra.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.HeisenbergFockSpace

/-- The underlying linear carrier, with the oscillator and charge factors kept separate. -/
abbrev ChargeCarrier (R H L : Type*) [CommRing R] [AddCommGroup H] [Module R H] :=
  HeisenbergFockSpace R H ⊗[R] (L →₀ R)

section
variable {R L : Type*} [Semiring R] [AddCommGroup L]

/-- Translation sends the coefficient at charge `mu` to charge `mu + lam`. -/
def chargeShift (lam : L) : (L →₀ R) ≃ₗ[R] (L →₀ R) :=
  Finsupp.mapDomain.linearEquiv R R (Equiv.addRight lam)

@[simp]
theorem chargeShift_single (lam mu : L) (r : R) :
    chargeShift lam (Finsupp.single mu r) = Finsupp.single (mu + lam) r := by
  change Finsupp.mapDomain (Equiv.addRight lam) (Finsupp.single mu r) = _
  rw [Finsupp.mapDomain_single]
  rfl

/-- Composition has the source's positive charge direction on every finitely supported state. -/
theorem chargeShift_add (lam kap : L) (c : L →₀ R) :
    chargeShift lam (chargeShift kap c) = chargeShift (kap + lam) c := by
  change Finsupp.mapDomain (fun mu ↦ mu + lam)
      (Finsupp.mapDomain (fun mu ↦ mu + kap) c) =
    Finsupp.mapDomain (fun mu ↦ mu + (kap + lam)) c
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext mu
  exact add_assoc mu kap lam

@[simp]
theorem chargeShift_zero (c : L →₀ R) : chargeShift (0 : L) c = c := by
  change Finsupp.mapDomain (fun mu : L ↦ mu + 0) c = c
  rw [show (fun mu : L ↦ mu + 0) = id by funext mu; exact add_zero mu]
  exact Finsupp.mapDomain_id

@[simp]
theorem chargeShift_neg (lam : L) (c : L →₀ R) :
    chargeShift (-lam) (chargeShift lam c) = c := by
  rw [chargeShift_add, add_neg_cancel, chargeShift_zero]

end

variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommGroup L]

/-- The oscillator factor is unchanged by a linear charge shift. -/
def carrierShift (lam : L) : ChargeCarrier R H L ≃ₗ[R] ChargeCarrier R H L :=
  (chargeShift (R := R) lam).lTensor (HeisenbergFockSpace R H)

@[simp]
theorem carrierShift_tmul (lam : L) (p : HeisenbergFockSpace R H) (c : L →₀ R) :
    carrierShift lam (p ⊗ₜ[R] c) = p ⊗ₜ[R] chargeShift lam c := by
  exact LinearEquiv.lTensor_tmul (HeisenbergFockSpace R H)
    (chargeShift lam) p c

/-- All charge vacua shift, rather than just the uncharged vacuum. -/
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

@[simp]
theorem carrierShift_zero (x : ChargeCarrier R H L) : carrierShift (0 : L) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul p c => simp only [carrierShift_tmul, chargeShift_zero]
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
theorem carrierShift_neg (lam : L) (x : ChargeCarrier R H L) :
    carrierShift (-lam) (carrierShift lam x) = x := by
  rw [carrierShift_add, add_neg_cancel, carrierShift_zero]

/-- Charge shifts commute with every operator acting only on the oscillator factor. -/
theorem carrierShift_commutes (lam : L) (A : Module.End R (HeisenbergFockSpace R H)) :
    (carrierShift (R := R) (H := H) lam).toLinearMap.comp (A.rTensor (L →₀ R)) =
      (A.rTensor (L →₀ R)).comp (carrierShift lam).toLinearMap := by
  change ((chargeShift lam).toLinearMap.lTensor _).comp (A.rTensor _) =
    (A.rTensor _).comp ((chargeShift lam).toLinearMap.lTensor _)
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- The source's nonzero modes act on the oscillator factor and commute with charge shifts.
No assertion about the charge-dependent zero mode is made. -/
theorem carrierShift_modeOperator (B : LinearMap.BilinForm R H) (lam : L)
    (n : {n : ℤ // n ≠ 0}) (h : H) (x : ChargeCarrier R H L) :
    carrierShift lam ((modeOperator B n h).rTensor (L →₀ R) x) =
      (modeOperator B n h).rTensor (L →₀ R) (carrierShift lam x) :=
  DFunLike.congr_fun (carrierShift_commutes lam (modeOperator B n h)) x

end TauCeti.HeisenbergFockSpace
