/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.LinearAlgebra.Finsupp.LMapDomain

/-!
# Linear charge shifts on the canonical Fock tensor carrier

The charged carrier is the Heisenberg Fock space tensored with finitely supported charge
coefficients. Translation of the charge index uses `Finsupp.mapDomain.linearEquiv`;
its tensor lift uses `LinearEquiv.lTensor` and acts as the identity on the oscillator factor.

The shift sends charge `mu` to `mu + lam`, sends each charge vacuum to the corresponding
shifted vacuum, and commutes with every integer oscillator mode. This is the linear shift
convention in E. Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4,
Bourbaki exposé 875, §3.3, printed page 875-13, for complex rank-one Fock modules.

For complex rank-one Fock modules with the lattice data of the cited construction, this
carrier models the direct sum of the charge sectors underlying the lattice vertex algebra;
charge shifts and charged modes are inputs to its vertex operators.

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


variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H] [AddCommGroup L]

/-- The charge shift by `lam` on the charged carrier, acting as `Finsupp.translateDomain lam`
on the charge factor and as the identity on the oscillator factor. -/
def carrierShift (lam : L) : ChargeCarrier R H L ≃ₗ[R] ChargeCarrier R H L :=
  (Finsupp.translateDomain (R := R) lam).lTensor (HeisenbergFockSpace R H)

/-- A carrier shift acts only on the charge factor of a pure tensor. -/
@[simp]
theorem carrierShift_tmul (lam : L) (p : HeisenbergFockSpace R H) (c : L →₀ R) :
    carrierShift lam (p ⊗ₜ[R] c) = p ⊗ₜ[R] Finsupp.translateDomain lam c := by
  unfold carrierShift
  exact LinearEquiv.lTensor_tmul (HeisenbergFockSpace R H)
    (Finsupp.translateDomain lam) p c

/-- The shift by `lam` sends the vacuum at charge `mu` to the vacuum at `mu + lam`. -/
theorem carrierShift_vacuum (lam mu : L) :
    carrierShift (R := R) (H := H) lam (1 ⊗ₜ[R] Finsupp.single mu 1) =
      1 ⊗ₜ[R] Finsupp.single (mu + lam) 1 := by
  rw [carrierShift_tmul, Finsupp.translateDomain_single]

/-- The tensor shift composition law holds on the entire carrier. -/
theorem carrierShift_carrierShift (lam kap : L) (x : ChargeCarrier R H L) :
    carrierShift lam (carrierShift kap x) = carrierShift (kap + lam) x := by
  induction x using TensorProduct.inductionOn with
  | tmul p c => simp only [carrierShift_tmul, Finsupp.translateDomain_translateDomain]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The zero tensor shift is the identity linear equivalence of the charged carrier. -/
@[simp]
theorem carrierShift_zero_eq_refl :
    carrierShift (R := R) (H := H) (0 : L) = LinearEquiv.refl R (ChargeCarrier R H L) := by
  unfold carrierShift
  rw [Finsupp.translateDomain_zero_eq_refl, LinearEquiv.lTensor_refl]

/-- The carrier shift by `-lam` is inverse to the shift by `lam`. -/
@[simp]
theorem carrierShift_neg_carrierShift (lam : L) (x : ChargeCarrier R H L) :
    carrierShift (-lam) (carrierShift lam x) = x := by
  rw [carrierShift_carrierShift, add_neg_cancel, carrierShift_zero_eq_refl, LinearEquiv.refl_apply]

/-- Bundled tensor shifts compose in the same order as their action on charged states. -/
@[simp]
theorem carrierShift_trans (lam kap : L) :
    (carrierShift (R := R) (H := H) kap).trans (carrierShift lam) =
      carrierShift (kap + lam) := by
  unfold carrierShift
  rw [← LinearEquiv.lTensor_trans, Finsupp.translateDomain_trans]

/-- The inverse tensor shift translates the charge factor by the negative charge. -/
@[simp]
theorem carrierShift_symm (lam : L) :
    (carrierShift (R := R) (H := H) lam).symm = carrierShift (-lam) := by
  unfold carrierShift
  rw [LinearEquiv.symm_lTensor, Finsupp.translateDomain_symm]

/-- Charge shifts commute with every operator acting only on the oscillator factor. -/
theorem carrierShift_commutes (lam : L) (A : Module.End R (HeisenbergFockSpace R H)) :
    (carrierShift (R := R) (H := H) lam).toLinearMap.comp (A.rTensor (L →₀ R)) =
      (A.rTensor (L →₀ R)).comp (carrierShift lam).toLinearMap := by
  rw [carrierShift, LinearEquiv.coe_lTensor, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- Every integer oscillator mode commutes with charge shifts, including the zero operator. -/
theorem carrierShift_modeOperator (B : LinearMap.BilinForm R H) (lam : L)
    (n : ℤ) (h : H) (x : ChargeCarrier R H L) :
    carrierShift lam ((modeOperator B n h).rTensor (L →₀ R) x) =
      (modeOperator B n h).rTensor (L →₀ R) (carrierShift lam x) :=
  DFunLike.congr_fun (carrierShift_commutes lam (modeOperator B n h)) x

end TauCeti.HeisenbergFockSpace
