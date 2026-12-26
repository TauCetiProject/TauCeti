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

private noncomputable def wpEquiv (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) : M ≃ₗ[R] Dual R M :=
  (oneEquiv R M).symm.trans <| ((wedgePairing vol hkl).flip.toPerfPair).trans
    (oneEquiv R M).symm.dualMap

private theorem wpEquiv_apply (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (x v : M) :
    wpEquiv hkl vol x v = wedgePairing vol hkl ((oneEquiv R M).symm v)
      ((oneEquiv R M).symm x) := by
  -- The composite, dual map, flipped pairing and `toPerfPair` evaluate definitionally.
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

private noncomputable def volTwo (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) : ⋀[R]^2 M ≃ₗ[R] R :=
  (LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[R]^n M) hkl)).trans vol

private theorem contraction_pairing_identity (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (f : Dual R M) :
    wpEquiv hkl vol (contract R M 1 ((oneEquiv R (Dual R M)).symm f)
      ((volTwo hkl vol).symm 1)) = f := by
  ext v
  rw [wpEquiv_apply, wedgePairing_apply_eq_apply_ofEq]
  exact contraction_pairing_coordinate hkl.symm (volTwo hkl vol) f v

/-- Contraction with the volume element identifies the dual of a free rank-two module with
the module, using the perfect exterior-power wedge pairing. -/
noncomputable def contractTwoEquiv (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) : Dual R M ≃ₗ[R] M :=
  (wpEquiv hkl vol).symm

/-- The volume contraction equivalence is contraction by the volume element. -/
theorem contractTwoEquiv_apply (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (f : Dual R M) :
    contractTwoEquiv hkl vol f = contract R M 1 ((oneEquiv R (Dual R M)).symm f)
      (((LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[R]^n M) hkl)).trans vol).symm 1) := by
  apply (wpEquiv hkl vol).injective
  rw [contractTwoEquiv, LinearEquiv.apply_symm_apply]
  simpa only [volTwo] using (contraction_pairing_identity hkl vol f).symm

/-- **Coordinates of the volume contraction.** For the volume of a basis `b₀, b₁`, contraction sends
a covector `f` to `f(b₀) b₁ - f(b₁) b₀`. In particular it sends the dual basis to `b₁` and
`-b₀`. -/
theorem contractTwoEquiv_exteriorPowerFinrankEquiv (hkl : 1 + 1 = finrank R M)
    (b : Basis (Fin 2) R M) (f : Dual R M) :
    contractTwoEquiv hkl b.exteriorPowerFinrankEquiv f = f (b 0) • b 1 - f (b 1) • b 0 := by
  -- In the transported top degree, `b₀ ∧ b₁` is the exterior-power basis vector.
  have key {n : ℕ} (hn : 1 + 1 = n) : ∃ s : Set.powersetCard (Fin 2) n,
      LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[R]^n M) hn) (ιMulti R 2 b) =
        ιMulti_family R n b s := by
    subst hn
    exact ⟨⟨Finset.univ, by simp⟩, (ιMulti_family_eq_ιMulti _ _).symm⟩
  obtain ⟨s, hs⟩ := key hkl
  have hvol : ((LinearEquiv.ofEq _ _ (congrArg (fun n ↦ ⋀[R]^n M) hkl)).trans
      b.exteriorPowerFinrankEquiv).symm 1 = ιMulti R 2 b := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.trans_apply, hs,
      b.exteriorPowerFinrankEquiv_apply_ιMulti_family]
  rw [contractTwoEquiv_apply, hvol, contract_oneEquiv_symm_ιMulti_two]

/-- **Coordinates of the inverse volume contraction.** For the volume of a basis `b₀, b₁`, the
vector `x₀ b₀ + x₁ b₁` is the contraction of the covector `x₁ b₀* - x₀ b₁*`. -/
theorem contractTwoEquiv_symm_exteriorPowerFinrankEquiv (hkl : 1 + 1 = finrank R M)
    (b : Basis (Fin 2) R M) (x : M) :
    (contractTwoEquiv hkl b.exteriorPowerFinrankEquiv).symm x =
      b.repr x 1 • b.coord 0 - b.repr x 0 • b.coord 1 := by
  rw [LinearEquiv.symm_apply_eq, contractTwoEquiv_exteriorPowerFinrankEquiv]
  conv_lhs => rw [← b.sum_repr x, Fin.sum_univ_two]
  simp [add_comm]

/-- Inverse contraction pairs a vector with another vector by their wedge. -/
@[simp]
theorem contractTwoEquiv_symm_apply (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (x v : M) :
    (contractTwoEquiv hkl vol).symm x v =
      wedgePairing vol hkl ((oneEquiv R M).symm v) ((oneEquiv R M).symm x) := by
  rw [contractTwoEquiv]
  exact wpEquiv_apply hkl vol x v

/-- Pairing a vector with the contraction of a covector evaluates that covector. -/
@[simp high]
theorem wedgePairing_contractTwoEquiv (hkl : 1 + 1 = finrank R M)
    (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (f : Dual R M) (v : M) :
    wedgePairing vol hkl ((oneEquiv R M).symm v)
      ((oneEquiv R M).symm (contractTwoEquiv hkl vol f)) = f v := by
  simpa only [contractTwoEquiv_symm_apply] using
    congrArg (fun g : Dual R M ↦ g v) ((contractTwoEquiv hkl vol).symm_apply_apply f)

section Naturality

variable {N : Type*} [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]

/-- Inverse volume contraction is natural for linear equivalences that preserve the volume.
The hypothesis compares the volumes inside the exterior algebras, because the top degrees
`finrank R M` and `finrank R N` are equal only propositionally. -/
theorem dualMap_contractTwoEquiv_symm (g : M ≃ₗ[R] N) (hM : 1 + 1 = finrank R M)
    (hN : 1 + 1 = finrank R N) (volM : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (volN : ⋀[R]^(finrank R N) N ≃ₗ[R] R)
    (hvol : ∀ (x : ⋀[R]^(finrank R M) M) (y : ⋀[R]^(finrank R N) N),
      (y : ExteriorAlgebra R N) = ExteriorAlgebra.map (g : M →ₗ[R] N) x → volN y = volM x)
    (x : M) :
    g.dualMap ((contractTwoEquiv hN volN).symm (g x)) = (contractTwoEquiv hM volM).symm x := by
  have hone (w : M) : (oneEquiv R N).symm (g w) = map 1 (g : M →ₗ[R] N) ((oneEquiv R M).symm w) :=
    (map_oneEquiv_symm (g : M →ₗ[R] N) w).symm
  ext v
  rw [LinearEquiv.dualMap_apply, contractTwoEquiv_symm_apply, contractTwoEquiv_symm_apply,
    wedgePairing_apply_eq_apply_ofEq, wedgePairing_apply_eq_apply_ofEq, hone, hone,
    wedge_map_apply]
  exact hvol _ _ (by simp only [LinearEquiv.coe_ofEq_apply, coe_map])

/-- Volume contraction is natural for linear equivalences that preserve the volume: contracting
after pulling a covector back along `g` agrees with contracting first and then applying `g`. -/
theorem map_contractTwoEquiv_dualMap (g : M ≃ₗ[R] N) (hM : 1 + 1 = finrank R M)
    (hN : 1 + 1 = finrank R N) (volM : ⋀[R]^(finrank R M) M ≃ₗ[R] R)
    (volN : ⋀[R]^(finrank R N) N ≃ₗ[R] R)
    (hvol : ∀ (x : ⋀[R]^(finrank R M) M) (y : ⋀[R]^(finrank R N) N),
      (y : ExteriorAlgebra R N) = ExteriorAlgebra.map (g : M →ₗ[R] N) x → volN y = volM x)
    (f : Dual R N) :
    g (contractTwoEquiv hM volM (g.dualMap f)) = contractTwoEquiv hN volN f := by
  apply (contractTwoEquiv hN volN).symm.injective
  apply g.dualMap.injective
  rw [dualMap_contractTwoEquiv_symm g hM hN volM volN hvol, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

end Naturality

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
