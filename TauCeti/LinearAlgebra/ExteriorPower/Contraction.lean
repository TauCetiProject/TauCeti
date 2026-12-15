/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Decomposable
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Contraction by a volume element in rank two

For a free module `M` of rank two, a generator `σ` of `⋀² M` identifies `M*` with `M` by
contraction. In cotangent coordinates `σ = dx ∧ dy`, this sends the dual coordinate vectors
to `dy` and `-dx`. The construction works over commutative rings, including characteristic two.
It is the local algebra underlying the identification of tangent and cotangent bundles on a
surface with a nowhere vanishing two-form.

We use `exteriorPower.contract`, whose sign convention is characterized by evaluation against
the exterior-power dual pairing.

## References

* D. Huybrechts, *Lectures on K3 Surfaces*, Chapter 1, §1.1, for contraction with a two-form.
-/

public section

open Module

namespace exteriorPower

section Reflexive

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [IsReflexive R M]

/-- In degree two, contraction has the coordinate formula
`ι_f (x ∧ y) = f(x) y - f(y) x`. -/
@[simp]
theorem contract_oneEquiv_symm_ιMulti_two (f : Dual R M) (v : Fin 2 → M) :
    contract R M 1 ((oneEquiv R (Dual R M)).symm f) (ιMulti R 2 v) =
      f (v 0) • v 1 - f (v 1) • v 0 := by
  rw [contract_ιMulti]
  simp only [pairingDual_one, LinearEquiv.apply_symm_apply,
    oneEquiv_ιMulti]
  simp [sub_eq_add_neg, add_comm]

/-- Contraction commutes with linear maps, pulling back the exterior form. -/
theorem _root_.LinearMap.map_contract [AddCommGroup N] [Module R N] [IsReflexive R N]
    (n : ℕ) (g : M →ₗ[R] N)
    (η : ⋀[R]^n (Dual R N)) (σ : ⋀[R]^(n + 1) M) :
    g (contract R M n (map n g.dualMap η) σ) =
      contract R N n η (map (n + 1) g σ) := by
  apply (Module.evalEquiv R N).injective
  ext ξ
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply]
  rw [← LinearMap.dualMap_apply]
  rw [apply_contract, apply_contract]
  have ho : map 1 g.dualMap ((oneEquiv R (Dual R N)).symm ξ) =
      (oneEquiv R (Dual R M)).symm (g.dualMap ξ) := by
    apply (oneEquiv R (Dual R M)).injective
    have h := LinearMap.congr_fun (oneEquiv_naturality g.dualMap)
      ((oneEquiv R (Dual R N)).symm ξ)
    simpa using h
  rw [← ho, wedge_map_apply]
  have h := LinearMap.congr_fun (pairingDual_comp_map_dualMap (n + 1) g)
    (wedge R (Dual R N) n 1 η ((oneEquiv R (Dual R N)).symm ξ))
  exact LinearMap.congr_fun h σ


/-- In a two-element basis, contraction by any two-vector is the standard coordinate
rotation multiplied by its volume coordinate. -/
private theorem _root_.Module.Basis.contract_two_eq (b : Basis (Fin 2) R M)
    (σ : ⋀[R]^2 M) (f : Dual R M) :
    contract R M 1 ((oneEquiv R (Dual R M)).symm f) σ =
      b.exteriorPowerTopEquiv σ • (f (b 0) • b 1 - f (b 1) • b 0) := by
  conv_lhs => rw [← b.exteriorPowerTopEquiv.symm_apply_apply σ]
  rw [b.exteriorPowerTopEquiv_symm_apply, map_smul,
    contract_oneEquiv_symm_ιMulti_two]


end Reflexive

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

private noncomputable def wpEquiv (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) : M ≃ₗ[R] Dual R M :=
  (oneEquiv R M).symm.trans <| ((wedgePairing vol hkl).flip.toPerfPair).trans
    (oneEquiv R M).symm.dualMap

private theorem wpEquiv_apply (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (x v : M) :
    wpEquiv hkl vol x v = wedgePairing vol hkl ((oneEquiv R M).symm v)
      ((oneEquiv R M).symm x) := by
  rfl

private theorem contraction_pairing_coordinate (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R)
    (f : Dual R M) (v : M) :
    vol (wedge R M 1 1 ((oneEquiv R M).symm v)
      ((oneEquiv R M).symm (contract R M 1 ((oneEquiv R (Dual R M)).symm f)
        (vol.symm 1)))) = f v := by
  nontriviality R
  let b := Module.finBasisOfFinrankEq R M hM
  have hc : b.exteriorPowerTopEquiv (vol.symm 1) * vol (ιMulti R 2 b) = 1 := by
    rw [← smul_eq_mul, ← map_smul, ← b.exteriorPowerTopEquiv_symm_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  rw [b.contract_two_eq]
  have hv : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
    have h := (b.sum_repr v).symm
    rw [Fin.sum_univ_two] at h
    exact h
  have hw (x y : M) : wedge R M 1 1 ((oneEquiv R M).symm x) ((oneEquiv R M).symm y) =
      ιMulti R 2 ![x, y] := by
    rw [oneEquiv_symm_apply, oneEquiv_symm_apply, wedge_ιMulti]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hb : (fun i : Fin 2 ↦ b i) = ![b 0, b 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp only [hw, ιMulti_two_self, map_zero, ιMulti_two_swap (b 0) (b 1), map_neg]
  rw [← hb]
  linear_combination ((b.repr v) 0 * f (b 0) + (b.repr v) 1 * f (b 1)) * hc

private noncomputable def volTwo (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) : ⋀[R]^2 M ≃ₗ[R] R :=
  (LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[R]^n M) hkl)).trans vol

private theorem contraction_pairing_identity (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (f : Dual R M) :
    wpEquiv hkl vol (contract R M 1 ((oneEquiv R (Dual R M)).symm f)
      ((volTwo hkl vol).symm 1)) = f := by
  ext v
  rw [wpEquiv_apply]
  convert contraction_pairing_coordinate hkl.symm (volTwo hkl vol) f v using 1
  simpa only [volTwo, LinearEquiv.trans_apply] using
    wedgePairing_apply_eq_of_coe_mul_eq vol hkl _ _
      ((LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[R]^n M) hkl))
        (wedge R M 1 1 ((oneEquiv R M).symm v)
          ((oneEquiv R M).symm (contract R M 1 ((oneEquiv R (Dual R M)).symm f)
            ((volTwo hkl vol).symm 1))))) (by simp [volTwo])

/-- Contraction with the volume element identifies the dual of a free rank-two module with
the module, using the perfect exterior-power wedge pairing. -/
noncomputable def contractTwoEquiv (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) : Dual R M ≃ₗ[R] M :=
  (wpEquiv hkl vol).symm

/-- The volume contraction equivalence is contraction by the volume element. -/
@[simp]
theorem contractTwoEquiv_apply (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (f : Dual R M) :
    contractTwoEquiv hkl vol f = contract R M 1 ((oneEquiv R (Dual R M)).symm f)
      (((LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[R]^n M) hkl)).trans vol).symm 1) := by
  apply (wpEquiv hkl vol).injective
  rw [contractTwoEquiv, LinearEquiv.apply_symm_apply]
  exact (contraction_pairing_identity hkl vol f).symm

/-- Inverse contraction pairs a vector with another vector by their wedge. -/
theorem contractTwoEquiv_symm_apply (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (x v : M) :
    (contractTwoEquiv hkl vol).symm x v =
      wedgePairing vol hkl ((oneEquiv R M).symm v) ((oneEquiv R M).symm x) := by
  rw [contractTwoEquiv]
  exact wpEquiv_apply hkl vol x v

/-- Multiplying the volume element multiplies contraction by the same scalar. -/
theorem contractTwoEquiv_apply_of_volume_eq_smul (hkl : 1 + 1 = finrank R M)
    (vol vol' : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (c : R)
    (hc : vol'.symm 1 = c • vol.symm 1) (f : Dual R M) :
    contractTwoEquiv hkl vol' f = c • contractTwoEquiv hkl vol f := by
  simp [contractTwoEquiv_apply, hc]

/-- Multiplying the volume element by a unit multiplies inverse contraction by its inverse. -/
theorem contractTwoEquiv_symm_apply_of_volume_eq_smul (hkl : 1 + 1 = finrank R M)
    (vol vol' : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (c : Rˣ)
    (hc : vol'.symm 1 = (c : R) • vol.symm 1) (x : M) :
    (contractTwoEquiv hkl vol').symm x = (↑c⁻¹ : R) • (contractTwoEquiv hkl vol).symm x := by
  have h₁ : vol.symm 1 = (↑c⁻¹ : R) • vol'.symm 1 := by
    rw [hc, smul_smul]
    simp
  have hvol (z : ⋀[R]^(finrank R M) M) : vol' z = (↑c⁻¹ : R) * vol z := by
    have hz : z = vol z • vol.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    conv_lhs => rw [hz, h₁]
    simp [smul_smul, mul_comm]
  ext v
  rw [contractTwoEquiv_symm_apply, LinearMap.smul_apply, contractTwoEquiv_symm_apply]
  simpa only [LinearMap.smul_apply, smul_eq_mul] using
    wedgePairing_apply_of_apply_eq_mul hkl hvol ((oneEquiv R M).symm v)
      ((oneEquiv R M).symm x)

end exteriorPower
