/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Congruence
public import TauCeti.RepresentationTheory.Automorphic.Bessel.FiniteCorrelation

/-!
# The finite Bessel function of a congruence subgroup

Let `G` be the unitary group of the split form `splitGram ϱ T` over a commutative ring `R` with an
involution, `U = besselU ϱ T` its Bessel unipotent group and `σ` the sum of the entries just above
the diagonal of the frame block (`TauCeti.besselSimpleRootSum`), which is additive on `U`. For an
additive character `ψ` of `R`, a subring `𝒪` on which `ψ` is trivial and a unit `g`, let
`K(g) = besselCongruenceSubgroup ϱ T 𝒪 g` be the principal congruence subgroup of level `g`.

The character `u ↦ ψ(σ(u)/g)` of `U` (`TauCeti.besselUChar` of `ψ.mulShift g⁻¹`) is trivial on
`U ∩ K(g)`, because `σ(u)/g ∈ 𝒪` for `u ∈ K(g)`. So it extends to the **finite Bessel function**
`χ_g` (`TauCeti.finiteBesselFunction`): `χ_g(y) = ψ(σ(u)/g)` for `y ∈ u K(g)` with `u ∈ U`, a value
that does not depend on `u`, and `χ_g = 0` off `U K(g)`. It is right invariant under `K(g)` and
left equivariant under `U`; `K(g)` lies in the group `K = K(1)` of integral isometries
(`TauCeti.besselCongruenceSubgroup_le_besselCongruenceSubgroup_one`). Its
translates by the cosets of `K(g)` in a group between `K(g)` and `K` form the finite Bessel vector
(`MonoidHom.finiteBesselVector`), whose correlations are computed in
`TauCeti.RepresentationTheory.Automorphic.Bessel.FiniteCorrelation`.

## Main definitions

* `TauCeti.besselUChar`: the character `u ↦ ψ(σ(u))` of `U`.
* `TauCeti.finiteBesselFunction`: the finite Bessel function `χ_g`.

## Main results

* `TauCeti.subgroupOf_besselU_le_ker_besselUChar`: `ψ(σ(u)/g) = 1` on `U ∩ K(g)`.
* `TauCeti.finiteBesselFunction_eq`: `χ_g(y) = ψ(σ(u)/g)` for `u ∈ U` with `u⁻¹ y ∈ K(g)`.
* `TauCeti.finiteBesselFunction_mul_right`: `χ_g(y k) = χ_g(y)` for `k ∈ K(g)`.
* `TauCeti.finiteBesselFunction_besselU_mul`: `χ_g(u y) = ψ(σ(u)/g) χ_g(y)` for `u ∈ U`.
* `TauCeti.finiteBesselFunction_eq_zero`,
  `TauCeti.exists_mem_besselU_of_finiteBesselFunction_ne_zero`: `χ_g` vanishes off `U K(g)`.
* `TauCeti.norm_finiteBesselFunction_le_one`: `‖χ_g(y)‖ ≤ 1`.

## Attribution

Adapted from `New.Floors.IntegralPlace.extendedBesselChar`, `extendedBesselChar_eq_zero`,
`exists_besselU_of_extendedBesselChar_ne_zero`, `norm_extendedBesselChar_le_one`,
`extendedBesselChar_eq`, `extendedBesselChar_mul_of_mem_unitaryLevel`,
and `extendedBesselChar_besselU_mul` in
`src/New/Spanning/Frames/BesselVector.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean). There the
character of the place and its integers are fixed; here `ψ` is any additive character trivial on
`𝒪`, and the extension is Tau Ceti's `MonoidHom.besselCharacter`.
-/

public section
noncomputable section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R] [StarRing R] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}

variable (ϱ T) in
/-- The character `u ↦ ψ(σ(u))` of the Bessel unipotent group `U`, for an additive character `ψ`
of `R` and the simple-root sum `σ`. -/
def besselUChar (ψ : AddChar R Circle) : besselU ϱ T →* Circle where
  toFun u := ψ (besselSimpleRootSum u.val)
  map_one' := by simp
  map_mul' u v := by
    rw [Subgroup.coe_mul, besselSimpleRootSum_mul (besselU_le_partialUnitriangularSubgroup _ u.prop)
      (besselU_le_partialUnitriangularSubgroup _ v.prop), AddChar.map_add_eq_mul]

@[simp]
theorem besselUChar_apply (ψ : AddChar R Circle) (u : besselU ϱ T) :
    besselUChar ϱ T ψ u = ψ (besselSimpleRootSum u.val) :=
  (rfl)

/-- Let `ψ` be trivial on `𝒪`. Then `u ↦ ψ(σ(u)/g)` is trivial on `U ∩ K(g)`. -/
theorem subgroupOf_besselU_le_ker_besselUChar {ψ : AddChar R Circle} {𝒪 : Subring R} (g : Rˣ)
    (hψ : ∀ x ∈ 𝒪, ψ x = 1) :
    (besselCongruenceSubgroup ϱ T 𝒪 g).subgroupOf (besselU ϱ T) ≤
      (besselUChar ϱ T (ψ.mulShift ↑g⁻¹)).ker := fun u hu ↦ by
  rw [MonoidHom.mem_ker, besselUChar_apply, AddChar.mulShift_apply]
  exact hψ _ (inv_mul_besselSimpleRootSum_mem_of_mem_besselCongruenceSubgroup
    (Subgroup.mem_subgroupOf.1 hu))

variable (ϱ T) in
/-- The **finite Bessel function** `χ_g` of level `g`: `ψ(σ(u)/g)` on `u K(g)` for `u` in the
Bessel unipotent group `U`, and `0` off `U K(g)`, where `K(g)` is the principal congruence subgroup
of level `g` over `𝒪`. It is well defined when `ψ` is trivial on `𝒪`
(`TauCeti.finiteBesselFunction_eq`). -/
def finiteBesselFunction (ψ : AddChar R Circle) (𝒪 : Subring R) (g : Rˣ) :
    unitaryGroupOf (splitGram ϱ T) → ℂ :=
  (besselUChar ϱ T (ψ.mulShift ↑g⁻¹)).besselCharacter (besselCongruenceSubgroup ϱ T 𝒪 g)

/-- `χ_g` is the Bessel character of `u ↦ ψ(σ(u)/g)` for `K(g)`. -/
theorem finiteBesselFunction_def (ψ : AddChar R Circle) (𝒪 : Subring R) (g : Rˣ) :
    finiteBesselFunction ϱ T ψ 𝒪 g =
      (besselUChar ϱ T (ψ.mulShift ↑g⁻¹)).besselCharacter (besselCongruenceSubgroup ϱ T 𝒪 g) :=
  (rfl)

variable {ψ : AddChar R Circle} {𝒪 : Subring R} {g : Rˣ} {y : unitaryGroupOf (splitGram ϱ T)}

/-- `χ_g` is invariant under right translation by `K(g)`. -/
@[simp]
theorem finiteBesselFunction_mul_right {k : unitaryGroupOf (splitGram ϱ T)}
    (hk : k ∈ besselCongruenceSubgroup ϱ T 𝒪 g) :
    finiteBesselFunction ϱ T ψ 𝒪 g (y * k) = finiteBesselFunction ϱ T ψ 𝒪 g y :=
  MonoidHom.besselCharacter_mul_right _ y hk

/-- Let `ψ` be trivial on `𝒪`. Then left translation by `u ∈ U` multiplies `χ_g` by
`ψ(σ(u)/g)`. -/
theorem finiteBesselFunction_besselU_mul (hψ : ∀ x ∈ 𝒪, ψ x = 1)
    {u : unitaryGroupOf (splitGram ϱ T)} (hu : u ∈ besselU ϱ T) :
    finiteBesselFunction ϱ T ψ 𝒪 g (u * y) =
      ψ (↑g⁻¹ * besselSimpleRootSum u) * finiteBesselFunction ϱ T ψ 𝒪 g y := by
  have h := MonoidHom.besselCharacter_mul_left _ (subgroupOf_besselU_le_ker_besselUChar g hψ)
    ⟨u, hu⟩ y
  rw [besselUChar_apply, AddChar.mulShift_apply] at h
  rwa [finiteBesselFunction_def]

/-- Let `ψ` be trivial on `𝒪`. Then `χ_g(1) = 1`. -/
theorem finiteBesselFunction_one (hψ : ∀ x ∈ 𝒪, ψ x = 1) :
    finiteBesselFunction ϱ T ψ 𝒪 g 1 = 1 := by
  rw [finiteBesselFunction]
  simpa using MonoidHom.besselCharacter_apply_coe _ (subgroupOf_besselU_le_ker_besselUChar g hψ)
    (1 : besselU ϱ T)

/-- Let `ψ` be trivial on `𝒪`. If `y ∈ u K(g)` with `u ∈ U`, then `χ_g(y) = ψ(σ(u)/g)`. -/
theorem finiteBesselFunction_eq (hψ : ∀ x ∈ 𝒪, ψ x = 1) {u : unitaryGroupOf (splitGram ϱ T)}
    (hu : u ∈ besselU ϱ T) (huy : u⁻¹ * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g) :
    finiteBesselFunction ϱ T ψ 𝒪 g y = ψ (↑g⁻¹ * besselSimpleRootSum u) := by
  rw [finiteBesselFunction_def, MonoidHom.besselCharacter_eq_of_inv_mul_mem _
    (subgroupOf_besselU_le_ker_besselUChar g hψ) (u := ⟨u, hu⟩) huy, besselUChar_apply,
    AddChar.mulShift_apply]

/-- `χ_g` vanishes off `U K(g)`. -/
theorem finiteBesselFunction_eq_zero
    (hy : ¬∃ u ∈ besselU ϱ T, u⁻¹ * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g) :
    finiteBesselFunction ϱ T ψ 𝒪 g y = 0 := by
  refine MonoidHom.besselCharacter_eq_zero_of_notMem _ fun h ↦ hy ?_
  obtain ⟨u, hu, k, hk, rfl⟩ := Set.mem_mul.1 h
  exact ⟨u, hu, by simpa using hk⟩

/-- A point where `χ_g` does not vanish lies in `U K(g)`. -/
theorem exists_mem_besselU_of_finiteBesselFunction_ne_zero
    (hy : finiteBesselFunction ϱ T ψ 𝒪 g y ≠ 0) :
    ∃ u ∈ besselU ϱ T, u⁻¹ * y ∈ besselCongruenceSubgroup ϱ T 𝒪 g :=
  by_contra fun h ↦ hy (finiteBesselFunction_eq_zero h)

/-- The values of `χ_g` have norm at most `1`. -/
theorem norm_finiteBesselFunction_le_one : ‖finiteBesselFunction ϱ T ψ 𝒪 g y‖ ≤ 1 :=
  MonoidHom.norm_besselCharacter_le_one _ _ _

end TauCeti
