/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Decomposable
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.Alternating.TopDegree
import TauCeti.LinearAlgebra.Dimension.Free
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
  [Module.Free R M]

private theorem volume_ιMulti_contract [Module.IsReflexive R M]
    (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R)
    (f : Dual R M) (v : M) :
    vol (ιMulti R 2 ![v, contract R M 1 ((oneEquiv R (Dual R M)).symm f) (vol.symm 1)]) =
      f v := by
  nontriviality R
  have : Module.Finite R M := finite_of_free_of_finrank_pos (by simp [hM])
  let b := Module.finBasisOfFinrankEq R M hM
  have hc : b.exteriorPowerTopEquiv (vol.symm 1) * vol (ιMulti R 2 b) = 1 := by
    rw [← smul_eq_mul, ← map_smul, ← b.exteriorPowerTopEquiv_symm_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  rw [← wedge_oneEquiv_symm_oneEquiv_symm, b.contract_two_eq]
  have hb : ιMulti R 2 b = ιMulti R 2 ![b 0, b 1] := congrArg _ (FinVec.etaExpand_eq (⇑b)).symm
  have h := congrArg f (AlternatingMap.smul_add_smul_eq_smul_of_finrank_eq_two
    (vol.toLinearMap.compAlternatingMap (ιMulti R 2)) hM (b 0) (b 1) v)
  simp only [LinearMap.compAlternatingMap_apply, LinearEquiv.coe_toLinearMap, map_add, map_smul,
    smul_eq_mul, ← hb] at h
  simp only [map_smul, map_sub,
    wedge_oneEquiv_symm_oneEquiv_symm, ιMulti_two_swap (b 0) v, map_neg, smul_eq_mul]
  linear_combination b.exteriorPowerTopEquiv (vol.symm 1) * h + f v * hc

/-- Contraction with `vol.symm 1` is the inverse of `x ↦ (v ↦ vol (v ∧ x))`. -/
noncomputable def contractTwoEquiv (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) :
    Dual R M ≃ₗ[R] M := by
  have : Module.Finite R M := finite_of_free_of_finrank_pos (by simp [hM])
  let ω := -(vol.toLinearMap.compAlternatingMap (ιMulti R 2))
  have hu : ∃ b : Fin 2 → M, IsUnit (ω ![b 0, b 1]) := by
    rcases subsingleton_or_nontrivial R with h | h
    · exact ⟨0, Subsingleton.elim (ω ![0, 0]) 1 ▸ isUnit_one⟩
    let b := Module.finBasisOfFinrankEq R M hM
    refine ⟨b, ?_⟩
    have hb : ⇑b = ![b 0, b 1] := (FinVec.etaExpand_eq (⇑b)).symm
    rw [← hb]
    exact (b.isUnit_apply_ιMulti vol).neg
  exact (AlternatingMap.dualEquivOfIsUnit ω hM hu.choose_spec).symm

/-- Inverse contraction sends `x` to the covector `v ↦ vol (v ∧ x)`. -/
@[simp]
theorem contractTwoEquiv_symm_apply (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) (x v : M) :
    (contractTwoEquiv hM vol).symm x v = vol (ιMulti R 2 ![v, x]) := by
  have : Module.Finite R M := finite_of_free_of_finrank_pos (by simp [hM])
  rw [contractTwoEquiv, LinearEquiv.symm_symm, AlternatingMap.dualEquivOfIsUnit_apply_apply,
    neg_apply, LinearMap.compAlternatingMap_apply, LinearEquiv.coe_toLinearMap,
    ιMulti_two_swap v x, map_neg, neg_neg]

/-- The volume contraction equivalence is contraction by the volume element. -/
theorem contractTwoEquiv_apply [Module.IsReflexive R M]
    (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R) (f : Dual R M) :
    contractTwoEquiv hM vol f =
      contract R M 1 ((oneEquiv R (Dual R M)).symm f) (vol.symm 1) := by
  apply (contractTwoEquiv hM vol).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext v
  rw [contractTwoEquiv_symm_apply, volume_ιMulti_contract hM]

/-- **Coordinates of the volume contraction.** For the volume of a basis `b₀, b₁`, contraction sends
a covector `f` to `f(b₀) b₁ - f(b₁) b₀`. In particular it sends the dual basis to `b₁` and
`-b₀`. -/
theorem contractTwoEquiv_exteriorPowerTopEquiv (hM : finrank R M = 2) (b : Basis (Fin 2) R M)
    (f : Dual R M) :
    contractTwoEquiv hM b.exteriorPowerTopEquiv f = f (b 0) • b 1 - f (b 1) • b 0 := by
  have : Module.Finite R M := finite_of_free_of_finrank_pos (by simp [hM])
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

/-- The volume of the wedge of a vector with the contraction of a covector evaluates that
covector. -/
@[simp]
theorem apply_ιMulti_contractTwoEquiv (hM : finrank R M = 2) (vol : ⋀[R]^2 M ≃ₗ[R] R)
    (f : Dual R M) (v : M) :
    vol (ιMulti R 2 ![v, contractTwoEquiv hM vol f]) = f v := by
  rw [← contractTwoEquiv_symm_apply hM, LinearEquiv.symm_apply_apply]

section Naturality

variable {N : Type*} [AddCommGroup N] [Module R N] [Module.Free R N]

/-- Volume contraction is natural up to the factor by which a linear map multiplies the volume
element: if `g` sends the volume element of `M` to `c` times that of `N`, then pulling a covector
on `N` back along `g`, contracting in `M`, and applying `g` is `c` times contracting in `N`. -/
theorem map_contractTwoEquiv_dualMap_of_map_eq_smul (g : M →ₗ[R] N) (hM : finrank R M = 2)
    (hN : finrank R N = 2) (volM : ⋀[R]^2 M ≃ₗ[R] R) (volN : ⋀[R]^2 N ≃ₗ[R] R)
    {c : R} (hvol : map 2 g (volM.symm 1) = c • volN.symm 1) (f : Dual R N) :
    g (contractTwoEquiv hM volM (g.dualMap f)) = c • contractTwoEquiv hN volN f := by
  have : Module.Finite R M := finite_of_free_of_finrank_pos (by simp [hM])
  have : Module.Finite R N := finite_of_free_of_finrank_pos (by simp [hN])
  rw [contractTwoEquiv_apply, contractTwoEquiv_apply, ← map_oneEquiv_symm, ← map_smul, ← hvol]
  exact g.map_contract 1 _ _

/-- Volume contraction is natural for linear maps that preserve the volume element. -/
theorem map_contractTwoEquiv_dualMap (g : M →ₗ[R] N) (hM : finrank R M = 2)
    (hN : finrank R N = 2) (volM : ⋀[R]^2 M ≃ₗ[R] R) (volN : ⋀[R]^2 N ≃ₗ[R] R)
    (hvol : map 2 g (volM.symm 1) = volN.symm 1) (f : Dual R N) :
    g (contractTwoEquiv hM volM (g.dualMap f)) = contractTwoEquiv hN volN f := by
  simpa using map_contractTwoEquiv_dualMap_of_map_eq_smul g hM hN volM volN (c := 1)
    (by simpa using hvol) f

/-- Inverse volume contraction is natural up to the factor `c` by which a linear map multiplies
the volume element. -/
theorem dualMap_contractTwoEquiv_symm_of_map_eq_smul (g : M →ₗ[R] N) (hM : finrank R M = 2)
    (hN : finrank R N = 2) (volM : ⋀[R]^2 M ≃ₗ[R] R) (volN : ⋀[R]^2 N ≃ₗ[R] R)
    {c : R} (hvol : map 2 g (volM.symm 1) = c • volN.symm 1) (x : M) :
    g.dualMap ((contractTwoEquiv hN volN).symm (g x)) =
      c • (contractTwoEquiv hM volM).symm x := by
  have hvol' (z : ⋀[R]^2 M) : volN (map 2 g z) = c * volM z := by
    have hz : z = volM z • volM.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, LinearEquiv.symm_apply_apply]
    calc
      volN (map 2 g z) = volN (map 2 g (volM z • volM.symm 1)) := by rw [← hz]
      _ = c * volM z := by simp [hvol, mul_comm]
  ext v
  rw [LinearMap.dualMap_apply, LinearMap.smul_apply, contractTwoEquiv_symm_apply,
    contractTwoEquiv_symm_apply, smul_eq_mul, ← hvol']
  simp only [map_apply_ιMulti, EmbeddingLike.apply_eq_iff_eq]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Inverse volume contraction is natural for linear maps that preserve the volume element. -/
theorem dualMap_contractTwoEquiv_symm (g : M →ₗ[R] N) (hM : finrank R M = 2)
    (hN : finrank R N = 2) (volM : ⋀[R]^2 M ≃ₗ[R] R) (volN : ⋀[R]^2 N ≃ₗ[R] R)
    (hvol : map 2 g (volM.symm 1) = volN.symm 1) (x : M) :
    g.dualMap ((contractTwoEquiv hN volN).symm (g x)) = (contractTwoEquiv hM volM).symm x := by
  simpa using dualMap_contractTwoEquiv_symm_of_map_eq_smul g hM hN volM volN (c := 1)
    (by simpa using hvol) x

end Naturality

/-- Multiplying the volume element multiplies contraction by the same scalar. -/
theorem contractTwoEquiv_apply_of_volume_eq_smul (hM : finrank R M = 2)
    (vol vol' : ⋀[R]^2 M ≃ₗ[R] R) (c : R) (hc : vol'.symm 1 = c • vol.symm 1) (f : Dual R M) :
    contractTwoEquiv hM vol' f = c • contractTwoEquiv hM vol f := by
  simpa using map_contractTwoEquiv_dualMap_of_map_eq_smul .id hM hM vol' vol (by simpa using hc) f

/-- Multiplying the volume element by a unit multiplies inverse contraction by its inverse. -/
theorem contractTwoEquiv_symm_apply_of_volume_eq_smul (hM : finrank R M = 2)
    (vol vol' : ⋀[R]^2 M ≃ₗ[R] R) (c : Rˣ) (hc : vol'.symm 1 = (c : R) • vol.symm 1) (x : M) :
    (contractTwoEquiv hM vol').symm x = (↑c⁻¹ : R) • (contractTwoEquiv hM vol).symm x := by
  have h := dualMap_contractTwoEquiv_symm_of_map_eq_smul .id hM hM vol' vol (by simpa using hc) x
  rw [LinearMap.dualMap_id, LinearMap.id_apply, LinearMap.id_apply] at h
  rw [h, smul_smul, Units.inv_mul, one_smul]

end exteriorPower
