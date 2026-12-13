/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Decomposable
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual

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
theorem contract_oneEquiv_symm_ιMulti_two (f : Dual R M) (v : Fin 2 → M) :
    contract R M 1 ((oneEquiv R (Dual R M)).symm f) (ιMulti R 2 v) =
      f (v 0) • v 1 - f (v 1) • v 0 := by
  rw [contract_ιMulti]
  simp only [pairingDual_one, LinearEquiv.apply_symm_apply,
    oneEquiv_ιMulti]
  simp [sub_eq_add_neg, add_comm]

/-- Contraction by a two-vector commutes with a linear map, provided the functional is
pulled back along that map. -/
theorem _root_.LinearMap.map_contract_two [AddCommGroup N] [Module R N] [IsReflexive R N]
    (g : M →ₗ[R] N) (f : Dual R N) (σ : ⋀[R]^2 M) :
    g (contract R M 1 ((oneEquiv R (Dual R M)).symm (f.comp g)) σ) =
      contract R N 1 ((oneEquiv R (Dual R N)).symm f) (map 2 g σ) := by
  suffices g.comp (contract R M 1 ((oneEquiv R (Dual R M)).symm (f.comp g))) =
      (contract R N 1 ((oneEquiv R (Dual R N)).symm f)).comp (map 2 g) from
    LinearMap.congr_fun this σ
  apply linearMap_ext
  apply AlternatingMap.ext
  intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, map_apply_ιMulti]
  rw [contract_oneEquiv_symm_ιMulti_two (f.comp g), contract_oneEquiv_symm_ιMulti_two]
  simp only [map_sub, map_smul, LinearMap.comp_apply, Function.comp_apply]

/-- In a two-element basis, contraction by any two-vector is the standard coordinate
rotation multiplied by its volume coordinate. -/
theorem _root_.Module.Basis.contract_two_eq (b : Basis (Fin 2) R M)
    (σ : ⋀[R]^2 M) (f : Dual R M) :
    contract R M 1 ((oneEquiv R (Dual R M)).symm f) σ =
      b.exteriorPowerTopEquiv σ • (f (b 0) • b 1 - f (b 1) • b 0) := by
  conv_lhs => rw [← b.exteriorPowerTopEquiv.symm_apply_apply σ]
  rw [b.exteriorPowerTopEquiv_symm_apply, map_smul,
    contract_oneEquiv_symm_ιMulti_two]

/-- The wedge of a two-element basis gives a bijective contraction map. -/
theorem _root_.Module.Basis.bijective_contract_two (b : Basis (Fin 2) R M) :
    Function.Bijective (fun f : Dual R M ↦
      contract R M 1 ((oneEquiv R (Dual R M)).symm f) (ιMulti R 2 b)) := by
  constructor
  · intro f g h
    dsimp only at h
    apply b.ext
    intro i
    rw [contract_oneEquiv_symm_ιMulti_two, contract_oneEquiv_symm_ιMulti_two] at h
    have h₀ := congrArg (b.coord 0) h
    have h₁ := congrArg (b.coord 1) h
    fin_cases i
    · simpa using h₁
    · simpa using h₀
  · intro x
    refine ⟨b.repr x 1 • b.coord 0 - b.repr x 0 • b.coord 1, ?_⟩
    dsimp only
    rw [contract_oneEquiv_symm_ιMulti_two]
    apply b.repr.injective
    ext i
    fin_cases i <;> simp [Basis.coord_apply]

end Reflexive

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- A volume element in a rank-two free module gives a bijective contraction map. -/
theorem bijective_contract_two
    (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) :
    Function.Bijective (fun f : Dual R M ↦
      contract R M 1 ((oneEquiv R (Dual R M)).symm f) (vol.symm 1)) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := hR
    simp at hM
  let := hR
  let b := Module.finBasisOfFinrankEq R M hM
  obtain ⟨c, hc⟩ := b.exists_smul_ιMulti_eq (vol.symm 1)
  have hu : IsUnit c := .of_mul_eq_one_right (vol (ιMulti R 2 b)) (by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, hc, LinearEquiv.apply_symm_apply])
  convert (LinearEquiv.smulOfUnit (M := M) hu.unit).bijective.comp
    b.bijective_contract_two using 1
  funext f
  simp [← hc, LinearEquiv.smulOfUnit]

/-- Contraction by the volume element `vol.symm 1` identifies the dual of a rank-two free
module with the module. -/
noncomputable def contractTwoEquiv
    (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) : Dual R M ≃ₗ[R] M :=
  .ofBijective (((contract R M 1).flip (vol.symm 1)).comp
    (oneEquiv R (Dual R M)).symm.toLinearMap) (bijective_contract_two hM vol)

/-- The volume contraction equivalence is the contraction map. -/
@[simp]
theorem contractTwoEquiv_apply
    (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) (f : Dual R M) :
    contractTwoEquiv hM vol f =
      contract R M 1 ((oneEquiv R (Dual R M)).symm f) (vol.symm 1) :=
  (rfl)

/-- In a two-element basis, the inverse contraction has the opposite coordinate rotation,
multiplied by the volume of the basis wedge. -/
theorem contractTwoEquiv_symm_apply_basis
    (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) (b : Basis (Fin 2) R M) (x : M) :
    (contractTwoEquiv hM vol).symm x =
      vol (ιMulti R 2 b) • (b.repr x 1 • b.coord 0 - b.repr x 0 • b.coord 1) := by
  apply (contractTwoEquiv hM vol).injective
  rw [LinearEquiv.apply_symm_apply, contractTwoEquiv_apply, b.contract_two_eq]
  have hc : b.exteriorPowerTopEquiv (vol.symm 1) * vol (ιMulti R 2 b) = 1 := by
    rw [← smul_eq_mul, ← map_smul, ← b.exteriorPowerTopEquiv_symm_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  apply b.repr.injective
  ext i
  fin_cases i <;> simp [Basis.coord_apply, ← mul_assoc, hc]

/-- Multiplying the volume element by a scalar multiplies contraction by that scalar. -/
theorem contractTwoEquiv_apply_of_volume_eq_smul
    (hM : finrank R M = 2) (vol vol' : ⋀[R]^2 M ≃ₗ[R] R) (c : R)
    (hc : vol'.symm 1 = c • vol.symm 1) (f : Dual R M) :
    contractTwoEquiv hM vol' f = c • contractTwoEquiv hM vol f := by
  simp [contractTwoEquiv_apply, hc]

/-- Multiplying the volume element by a unit multiplies inverse contraction by the inverse
unit. -/
theorem contractTwoEquiv_symm_apply_of_volume_eq_smul
    (hM : finrank R M = 2) (vol vol' : ⋀[R]^2 M ≃ₗ[R] R) (c : Rˣ)
    (hc : vol'.symm 1 = (c : R) • vol.symm 1) (x : M) :
    (contractTwoEquiv hM vol').symm x =
      (↑c⁻¹ : R) • (contractTwoEquiv hM vol).symm x := by
  apply (contractTwoEquiv hM vol').injective
  rw [LinearEquiv.apply_symm_apply, map_smul,
    contractTwoEquiv_apply_of_volume_eq_smul hM vol vol' (c : R) hc,
    LinearEquiv.apply_symm_apply]
  simp [smul_smul]

end exteriorPower
