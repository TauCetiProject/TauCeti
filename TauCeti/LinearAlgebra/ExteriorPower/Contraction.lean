/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Decomposable
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.ExteriorPower.Basic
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

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- The volume `vol` in degree two, read in the degree `finrank R M` of `wedgePairing`. -/
private noncomputable def topVolume (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) :
    ⋀[R]^(finrank R M) M ≃ₗ[R] R :=
  (LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[R]^n M) hM)).trans vol

omit [Module.Free R M] [Module.Finite R M] in
private theorem wedgePairing_topVolume (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) (v x : M) :
    wedgePairing (topVolume hM vol) hM.symm ((oneEquiv R M).symm v) ((oneEquiv R M).symm x) =
      vol (ιMulti R 2 ![v, x]) := by
  rw [wedgePairing_apply_eq_apply_ofEq, wedge_oneEquiv_symm_oneEquiv_symm, topVolume,
    LinearEquiv.trans_apply]
  exact congrArg vol (Subtype.ext rfl)

private noncomputable def wpEquiv (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) :
    M ≃ₗ[R] Dual R M :=
  (oneEquiv R M).symm.trans <|
    ((wedgePairing (k := 1) (l := 1) (topVolume hM vol) hM.symm).flip.toPerfPair).trans
      (oneEquiv R M).symm.dualMap

private theorem wpEquiv_apply (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) (x v : M) :
    wpEquiv hM vol x v = vol (ιMulti R 2 ![v, x]) :=
  -- The composite, dual map, flipped pairing and `toPerfPair` evaluate definitionally.
  wedgePairing_topVolume hM vol v x

private theorem volume_ιMulti_contract (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R)
    (f : Dual R M) (v : M) :
    vol (ιMulti R 2 ![v, contract R M 1 ((oneEquiv R (Dual R M)).symm f) (vol.symm 1)]) =
      f v := by
  nontriviality R
  let b := Module.finBasisOfFinrankEq R M hM
  have hc : b.exteriorPowerTopEquiv (vol.symm 1) * vol (ιMulti R 2 b) = 1 := by
    rw [← smul_eq_mul, ← map_smul, ← b.exteriorPowerTopEquiv_symm_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  rw [← wedge_oneEquiv_symm_oneEquiv_symm, b.contract_two_eq]
  have hv : v = b.repr v 0 • b 0 + b.repr v 1 • b 1 := by
    have h := (b.sum_repr v).symm
    rw [Fin.sum_univ_two] at h
    exact h
  have hb : (fun i : Fin 2 ↦ b i) = ![b 0, b 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp only [wedge_oneEquiv_symm_oneEquiv_symm, ιMulti_two_self, map_zero,
    ιMulti_two_swap (b 0) (b 1), map_neg]
  rw [← hb]
  linear_combination ((b.repr v) 0 * f (b 0) + (b.repr v) 1 * f (b 1)) * hc

/-- Contraction with the volume element `vol.symm 1` identifies the dual of a free rank-two
module with the module. It is the inverse of the perfect exterior-power wedge pairing. -/
noncomputable def contractTwoEquiv (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) :
    Dual R M ≃ₗ[R] M :=
  (wpEquiv hM vol).symm

/-- The volume contraction equivalence is contraction by the volume element. -/
theorem contractTwoEquiv_apply (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) (f : Dual R M) :
    contractTwoEquiv hM vol f =
      contract R M 1 ((oneEquiv R (Dual R M)).symm f) (vol.symm 1) := by
  apply (wpEquiv hM vol).injective
  rw [contractTwoEquiv, LinearEquiv.apply_symm_apply]
  ext v
  rw [wpEquiv_apply, volume_ιMulti_contract hM]

/-- **Coordinates of the volume contraction.** For the volume of a basis `b₀, b₁`, contraction sends
a covector `f` to `f(b₀) b₁ - f(b₁) b₀`. In particular it sends the dual basis to `b₁` and
`-b₀`. -/
theorem contractTwoEquiv_exteriorPowerTopEquiv (hM : finrank R M = 2) (b : Basis (Fin 2) R M)
    (f : Dual R M) :
    contractTwoEquiv hM b.exteriorPowerTopEquiv f = f (b 0) • b 1 - f (b 1) • b 0 := by
  rw [contractTwoEquiv_apply, b.contract_two_eq, LinearEquiv.apply_symm_apply, one_smul]

/-- **Coordinates of the inverse volume contraction.** For the volume of a basis `b₀, b₁`, the
vector `x₀ b₀ + x₁ b₁` is the contraction of the covector `x₁ b₀* - x₀ b₁*`. -/
theorem contractTwoEquiv_symm_exteriorPowerTopEquiv (hM : finrank R M = 2)
    (b : Basis (Fin 2) R M) (x : M) :
    (contractTwoEquiv hM b.exteriorPowerTopEquiv).symm x =
      b.repr x 1 • b.coord 0 - b.repr x 0 • b.coord 1 := by
  rw [LinearEquiv.symm_apply_eq, contractTwoEquiv_exteriorPowerTopEquiv]
  conv_lhs => rw [← b.sum_repr x, Fin.sum_univ_two]
  simp [add_comm]

/-- Inverse contraction pairs a vector with another vector by the volume of their wedge. -/
@[simp]
theorem contractTwoEquiv_symm_apply (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) (x v : M) :
    (contractTwoEquiv hM vol).symm x v = vol (ιMulti R 2 ![v, x]) := by
  rw [contractTwoEquiv]
  exact wpEquiv_apply hM vol x v

/-- The volume of the wedge of a vector with the contraction of a covector evaluates that
covector. -/
@[simp]
theorem apply_ιMulti_contractTwoEquiv (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R)
    (f : Dual R M) (v : M) :
    vol (ιMulti R 2 ![v, contractTwoEquiv hM vol f]) = f v := by
  rw [← contractTwoEquiv_symm_apply hM, LinearEquiv.symm_apply_apply]

section Naturality

variable {N : Type*} [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- Volume contraction is natural for linear equivalences that preserve the volume element:
contracting after pulling a covector back along `g` agrees with contracting first and then
applying `g`. -/
theorem map_contractTwoEquiv_dualMap (g : M ≃ₗ[R] N) (hM : finrank R M = 2)
    (hN : finrank R N = 2) (volM : ⋀[R]^2 M ≃ₗ[R] R) (volN : ⋀[R]^2 N ≃ₗ[R] R)
    (hvol : map 2 (g : M →ₗ[R] N) (volM.symm 1) = volN.symm 1) (f : Dual R N) :
    g (contractTwoEquiv hM volM (g.dualMap f)) = contractTwoEquiv hN volN f := by
  have hf : (oneEquiv R (Dual R M)).symm (g.dualMap f) =
      map 1 (g : M →ₗ[R] N).dualMap ((oneEquiv R (Dual R N)).symm f) :=
    (map_oneEquiv_symm (g : M →ₗ[R] N).dualMap f).symm
  rw [contractTwoEquiv_apply, contractTwoEquiv_apply, hf, ← hvol]
  exact (g : M →ₗ[R] N).map_contract 1 _ _

/-- Inverse volume contraction is natural for linear equivalences that preserve the volume
element. -/
theorem dualMap_contractTwoEquiv_symm (g : M ≃ₗ[R] N) (hM : finrank R M = 2)
    (hN : finrank R N = 2) (volM : ⋀[R]^2 M ≃ₗ[R] R) (volN : ⋀[R]^2 N ≃ₗ[R] R)
    (hvol : map 2 (g : M →ₗ[R] N) (volM.symm 1) = volN.symm 1) (x : M) :
    g.dualMap ((contractTwoEquiv hN volN).symm (g x)) = (contractTwoEquiv hM volM).symm x := by
  rw [LinearEquiv.eq_symm_apply]
  apply g.injective
  rw [map_contractTwoEquiv_dualMap g hM hN volM volN hvol, LinearEquiv.apply_symm_apply]

end Naturality

/-- Multiplying the volume element multiplies contraction by the same scalar. -/
theorem contractTwoEquiv_apply_of_volume_eq_smul (hM : finrank R M = 2)
    (vol vol' : ⋀[R]^2 M ≃ₗ[R] R) (c : R) (hc : vol'.symm 1 = c • vol.symm 1) (f : Dual R M) :
    contractTwoEquiv hM vol' f = c • contractTwoEquiv hM vol f := by
  simp [contractTwoEquiv_apply, hc]

/-- Multiplying the volume element by a unit multiplies inverse contraction by its inverse. -/
theorem contractTwoEquiv_symm_apply_of_volume_eq_smul (hM : finrank R M = 2)
    (vol vol' : ⋀[R]^2 M ≃ₗ[R] R) (c : Rˣ) (hc : vol'.symm 1 = (c : R) • vol.symm 1) (x : M) :
    (contractTwoEquiv hM vol').symm x = (↑c⁻¹ : R) • (contractTwoEquiv hM vol).symm x := by
  rw [LinearEquiv.symm_apply_eq, contractTwoEquiv_apply_of_volume_eq_smul hM vol vol' c hc,
    map_smul, LinearEquiv.apply_symm_apply, smul_smul, Units.mul_inv, one_smul]

end exteriorPower
