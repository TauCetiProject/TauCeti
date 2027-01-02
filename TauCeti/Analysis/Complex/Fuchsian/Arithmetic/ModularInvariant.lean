/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.ModularInvariant
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Sphere

/-!
# The modular invariant on a modular curve

Let `H ≤ SL(2, ℤ)` be a subgroup. The modular invariant `j` is invariant under `SL(2, ℤ)`, so it
defines a function `Subgroup.jQuotient` on the coarse quotient `Y(H) = H \ ℍ`: the pullback of the
level-one function `TauCeti.ModularGroup.jQuotient` along the projection `Y(H) → Y(1)`.

When `H` has finite index, this function is proper (`Subgroup.isProperMap_jQuotient`): the
preimage of every compact subset of `ℂ` is compact. It factors through three proper maps. First,
`Y(H)` is homeomorphic to the coarse quotient of `ℍ` by the effective image of `H` in `PSL(2, ℝ)`
(`Subgroup.orbitRelQuotientHomeomorphMap`). Second, the projection from that quotient to `Y(1)` is
proper, since the compactified quotient `X(H)` is compact (`Subgroup.isProperMap_map_of_le`).
Third, the level-one function is proper, since the only pole of `j` on `X(1)` is the cusp
(`TauCeti.ModularGroup.isProperMap_jQuotient`).

## Main definitions

* `Subgroup.jQuotient`: the modular invariant on the coarse quotient `H \ ℍ`.
* `Subgroup.compactifiedModularJMap`: the finite holomorphic map `X_H → X(1) → ℙ¹(ℂ)` given by `j`.

## Main results

* `Subgroup.jQuotient_mk`: `Subgroup.jQuotient` takes the value `j z` at the orbit of `z`.
* `Subgroup.isProperMap_jQuotient`: for `H` of finite index, the modular invariant is a proper map
  `H \ ℍ → ℂ`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, §§2.4 and 3.1 for the
  compactified modular curve, and §3.2, p. 73, for the behaviour of `j` at the cusp.
-/

public noncomputable section

open MulAction UpperHalfPlane
open scoped MatrixGroups

namespace Subgroup

variable (H : Subgroup SL(2, ℤ))

/-- **The modular invariant on `H \ ℍ`.** For a subgroup `H ≤ SL(2, ℤ)`, the modular invariant
`j`, which is invariant under `SL(2, ℤ)`, as a function on the coarse quotient of `ℍ` by `H`. -/
def jQuotient : orbitRel.Quotient H ℍ → ℂ :=
  Quotient.lift TauCeti.ModularForm.j fun z w h ↦ by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
    rw [smul_def]
    exact TauCeti.ModularForm.j_smul_SL2Z g w

/-- `Subgroup.jQuotient` takes the value `j z` at the orbit of `z`. -/
@[simp]
theorem jQuotient_mk (z : ℍ) : H.jQuotient (Quotient.mk _ z) = TauCeti.ModularForm.j z :=
  (rfl)

/-- **The modular invariant is proper on `H \ ℍ`.** For a finite-index subgroup `H ≤ SL(2, ℤ)`,
the modular invariant is a proper map `H \ ℍ → ℂ`: the preimage of every compact set is compact.
It is the homeomorphism onto the coarse quotient by the effective image of `H` in `PSL(2, ℝ)`,
followed by the proper projection to `Y(1)` and the proper level-one modular invariant. -/
theorem isProperMap_jQuotient [H.FiniteIndex] : IsProperMap H.jQuotient := by
  have h := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hj : H.jQuotient = TauCeti.ModularGroup.jQuotient ∘
      Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := ℍ) h) ∘
      H.orbitRelQuotientHomeomorphMap sl2zToPSL2R_smul rfl := by
    funext q
    induction q using Quotient.inductionOn with
    | h z => simp
  rw [hj]
  exact TauCeti.ModularGroup.isProperMap_jQuotient.comp
    ((isProperMap_map_of_le h).comp
      (H.orbitRelQuotientHomeomorphMap sl2zToPSL2R_smul rfl).isProperMap)

open TauCeti TauCeti.ModularGroup TauCeti.ModularForm TauCeti.RiemannSurface
open Subgroup.CompactifiedQuotient

/-- For a finite-index subgroup `H` of `SL(2, ℤ)`, the finite holomorphic map
`X_H → X(1) → ℙ¹(ℂ)` from the compactified modular curve to the sphere of values of `j`. -/
abbrev compactifiedModularJMap [H.FiniteIndex] :=
  jFiniteHolomorphicMap.comp
    (Fuchsian.compactifiedQuotientFiniteHolomorphicMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R)

variable [H.FiniteIndex]

/-- Passing from X(1) to the j-line preserves every ramification index. -/
theorem localMultiplicity_compactifiedModularJMap
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    localMultiplicity H.compactifiedModularJMap x =
      localMultiplicity (compactifiedQuotientMap H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) x := by
  have hj (y) : localMultiplicity jSphere y = 1 := by
    rw [← coe_jBiholomorph]
    exact jBiholomorph.localMultiplicity_eq_one (by simp) y
  simp only [compactifiedModularJMap, localMultiplicity_comp, coe_jFiniteHolomorphicMap,
    hj, one_mul, Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]

/-- The stabilizer order on the source times the multiplicity of the j-map is
the elliptic order on X(1), expressed in terms of the j-value. -/
theorem card_stabilizer_mul_localMultiplicity_compactifiedModularJMap (z : ℍ) :
    Nat.card (stabilizer (H.map sl2zToPSL2R) z) *
      localMultiplicity H.compactifiedModularJMap (ofQuotient (Quotient.mk _ z)) =
        if j z = 0 then 3 else if j z = 1728 then 2 else 1 := by
  rw [localMultiplicity_compactifiedModularJMap,
    localMultiplicity_compactifiedQuotientMap_ofQuotient_eq_ellipticRamificationIndex,
    card_stabilizer_mul_ellipticRamificationIndex, ← localMultiplicity_j]
  split_ifs with h₀ h₁
  · exact (localMultiplicity_j_eq_of_j_eq (h₀.trans j_ρ.symm)).trans localMultiplicity_j_ρ
  · exact (localMultiplicity_j_eq_of_j_eq (h₁.trans j_I.symm)).trans localMultiplicity_j_I
  · exact localMultiplicity_j_eq_one h₀ h₁

/-- Points of a finite j-fibre are precisely the orbits of upper half-plane points
with the prescribed modular invariant. -/
theorem compactifiedModularJMap_eq_coe_iff
    {x : (H.map sl2zToPSL2R).CompactifiedQuotient} {a : ℂ} :
    H.compactifiedModularJMap x = (a : OnePoint ℂ) ↔
      ∃ z : ℍ, x = ofQuotient (Quotient.mk _ z) ∧ j z = a := by
  constructor
  · cases x with
    | ofCusp C => simp
    | ofQuotient p =>
      induction p using Quotient.inductionOn with | h z => ?_
      intro hx
      exact ⟨z, rfl, by simpa [Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap] using hx⟩
  · rintro ⟨z, rfl, rfl⟩
    simp [Fuchsian.coe_compactifiedQuotientFiniteHolomorphicMap]

end Subgroup
