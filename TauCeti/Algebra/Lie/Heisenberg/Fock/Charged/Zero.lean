/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Charged.Carrier
public import TauCeti.Algebra.MonoidAlgebra.WeightDerivation

/-!
# Charge-dependent zero modes on the Fock tensor carrier

For lattice charges, the tensor carrier models the direct sum of charged Fock modules
underlying a lattice vertex algebra. Its shifts and charged modes are inputs to the vertex
operators on that space.

The monoid-algebra weight derivation is transported through its coefficient linear
equivalence and lifted to the Fock tensor carrier. An additive charge functional suffices;
no finite rank or integral lattice assumption is needed. The tensor lift acts only on the
charge factor and commutes with operators acting on the oscillator factor.

Every state of charge `mu` has zero-mode eigenvalue `q mu`. A shift by `lam` increases
this eigenvalue by `q lam`, giving the commutator
`chargeZeroMode q (carrierShift lam x) - carrierShift lam (chargeZeroMode q x) =
q lam • carrierShift lam x` on every tensor state.

Frenkel, *Vertex algebras and algebraic curves*, arXiv:math/0007054v4, §3.3, printed
page 875-13 defines the complex rank-one highest-weight condition `b₀ 1_μ = μ 1_μ`
and the shift direction `S_λ : π_μ → π_(μ+λ)`.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.HeisenbergFockSpace

variable {R H L : Type*} [CommRing R] [AddCommGroup H] [Module R H]

section
variable [AddCommMonoid L]

/-- The zero mode is the weight derivation in charge-coefficient coordinates,
lifted to the Fock tensor carrier. -/
def chargeZeroMode (q : L →+ R) : Module.End R (ChargeCarrier R H L) :=
  Module.End.lTensorAlgHom R (L →₀ R) (HeisenbergFockSpace R H)
    ((AddMonoidAlgebra.coeffLinearEquiv R).conjAlgEquiv R
      (AddMonoidAlgebra.weightDerivation q : Module.End R (AddMonoidAlgebra R L)))

/-- Addition of charge functionals gives addition of zero-mode operators. -/
theorem chargeZeroMode_add (q q' : L →+ R) :
    chargeZeroMode (H := H) (q + q') = chargeZeroMode q + chargeZeroMode q' := by
  simp only [chargeZeroMode, AddMonoidAlgebra.weightDerivation_add,
    Derivation.coe_add_linearMap, map_add]

/-- Scalar multiplication of charge functionals scales the zero-mode operator. -/
theorem chargeZeroMode_smul (r : R) (q : L →+ R) :
    chargeZeroMode (H := H) (r • q) = r • chargeZeroMode q := by
  simp only [chargeZeroMode, AddMonoidAlgebra.weightDerivation_smul,
    Derivation.coe_smul_linearMap, map_smul]

/-- Zero modes for any two additive charge functionals commute on all states. -/
theorem commute_chargeZeroMode (q q' : L →+ R) :
    Commute (chargeZeroMode (H := H) q) (chargeZeroMode q') := by
  exact ((AddMonoidAlgebra.commute_weightDerivation q q').map
    ((AddMonoidAlgebra.coeffLinearEquiv R).conjAlgEquiv R)).map
      (Module.End.lTensorAlgHom R (L →₀ R) (HeisenbergFockSpace R H))

/-- On a simple tensor the zero mode applies the canonical weight derivation
to the charge coefficients. -/
theorem chargeZeroMode_tmul (q : L →+ R) (p : HeisenbergFockSpace R H) (c : L →₀ R) :
    chargeZeroMode q (p ⊗ₜ[R] c) =
      p ⊗ₜ[R] (AddMonoidAlgebra.weightDerivation q (AddMonoidAlgebra.ofCoeff c)).coeff := by
  -- Expose only the AlgHom.ofLinearMap coercion to the public lTensor bridge.
  change (((AddMonoidAlgebra.coeffLinearEquiv R).conjAlgEquiv R
    (AddMonoidAlgebra.weightDerivation q : Module.End R (AddMonoidAlgebra R L))).lTensor
      (HeisenbergFockSpace R H)) (p ⊗ₜ[R] c) = _
  simp only [LinearMap.lTensor_tmul, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, AddMonoidAlgebra.coeffLinearEquiv_apply,
    AddMonoidAlgebra.coeffLinearEquiv_symm_apply, Derivation.coeFn_coe]


/-- Every oscillator state of charge `mu` has zero-mode eigenvalue `q mu`. -/
@[simp]
theorem chargeZeroMode_tmul_single (q : L →+ R) (mu : L) (p : HeisenbergFockSpace R H)
    (r : R) :
    chargeZeroMode q (p ⊗ₜ[R] Finsupp.single mu r) =
      q mu • (p ⊗ₜ[R] Finsupp.single mu r) := by
  rw [chargeZeroMode_tmul]
  rw [AddMonoidAlgebra.ofCoeff_single, AddMonoidAlgebra.weightDerivation_single,
    AddMonoidAlgebra.coeff_single]
  rw [← smul_eq_mul, ← Finsupp.smul_single, TensorProduct.tmul_smul]

/-- The zero charge functional gives the zero operator. -/
@[simp]
theorem chargeZeroMode_zero : chargeZeroMode (R := R) (H := H) (0 : L →+ R) = 0 := by
  simpa only [zero_smul] using chargeZeroMode_smul (H := H) (0 : R) (0 : L →+ R)

/-- Charge zero modes commute with every operator acting on the oscillator factor. -/
theorem commute_chargeZeroMode_rTensor (q : L →+ R)
    (A : Module.End R (HeisenbergFockSpace R H)) :
    Commute (chargeZeroMode q) (A.rTensor (L →₀ R)) := by
  apply TensorProduct.ext'
  intro p c
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, chargeZeroMode_tmul,
    LinearMap.rTensor_tmul]

end

section
variable [AddCommGroup L]

/-- The shift increases the zero-mode eigenvalue by the charge of the shift. -/
theorem chargeZeroMode_carrierShift (q : L →+ R) (lam : L) (x : ChargeCarrier R H L) :
    chargeZeroMode q (carrierShift lam x) =
      carrierShift lam (chargeZeroMode q x) + q lam • carrierShift lam x := by
  have h :
      (chargeZeroMode (H := H) q).comp (carrierShift (R := R) (H := H) lam).toLinearMap =
        (carrierShift (R := R) (H := H) lam).toLinearMap.comp (chargeZeroMode (H := H) q) +
          q lam • (carrierShift (R := R) (H := H) lam).toLinearMap := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro p
    apply Finsupp.lhom_ext
    intro mu r
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, carrierShift_tmul,
      Finsupp.domLCongr_single,
      Equiv.coe_addRight, chargeZeroMode_tmul_single, map_add, map_smul, add_smul]
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap] using LinearMap.congr_fun h x

/-- The all-state commutator has the positive sign dictated by `mu ↦ mu + lam`. -/
theorem chargeZeroMode_carrierShift_commutator (q : L →+ R) (lam : L)
    (x : ChargeCarrier R H L) :
    chargeZeroMode q (carrierShift lam x) - carrierShift lam (chargeZeroMode q x) =
      q lam • carrierShift lam x := by
  rw [chargeZeroMode_carrierShift, add_sub_cancel_left]

end

end TauCeti.HeisenbergFockSpace
