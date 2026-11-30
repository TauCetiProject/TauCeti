/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.MomentMap
public import TauCeti.Geometry.Symplectic.Cotangent.Rotation.SpecialOrthogonal
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares

/-!
# The equivariance defect of a shifted angular momentum

The rotation group `SO(3)` acts on `T*ℝ³` by the cotangent lift of its action on `ℝ³`. Its
moment map `μ` is the angular momentum, `μ(q, p) = ν_(q ⨯₃ p)`
(`TauCeti.CotangentBundle.momentMap_specialOrthogonalGroup_eq`), where `ν_m` is the functional on
the Lie algebra of `SO(3)` given by the vector `m` through the dot product
(`TauCeti.specialOrthogonalThreeDualEquiv`). In these coordinates the coadjoint action of `SO(3)`
is the rotation of `ℝ³`, `Ad*_g ν_m = ν_(g m)`
(`TauCeti.coadjointRepresentation_specialOrthogonalThreeDualEquiv`), and `μ` is
coadjoint-equivariant (`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`).

This file computes the equivariance defect `θ(g) = μ'(g · z) - Ad*_g μ'(z)`
(`TauCeti.momentDefect`) of the shifted moment map `μ' = μ + ν_m` for a constant `m ∈ ℝ³`; its
results are in the namespace `TauCeti.CotangentBundle`. The defect is the coboundary

`θ(g) = ν_m - Ad*_g ν_m = ν_(m - g m)`,

independent of the point `z` (`momentDefect_momentMap_specialOrthogonalGroup_add_const`). So
`μ + ν_m` is coadjoint-equivariant exactly when `m = 0`
(`isEquivariantMomentMap_momentMap_specialOrthogonalGroup_add_const_iff_eq_zero`), although it is
a moment map for every `m`.

The defect satisfies the cocycle law `θ(g h) = θ(g) + Ad*_g θ(h)` (`TauCeti.momentDefect_mul`), and
not the additive law `θ(g h) = θ(g) + θ(h)` of a homomorphism to `𝔤*`. There is a rotation `g`
with `g² = 1` reversing `m`, `g m = -m`, for instance the rotation by `π` about an axis orthogonal
to `m` (`TauCeti.Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg`). For
it the defect is
`θ(g) = ν_(2 m)` (`momentDefect_momentMap_specialOrthogonalGroup_add_const_of_mulVec_eq_neg`), so
the cocycle law gives `θ(g²) = ν_(2 m) + ν_(-2 m) = 0 = θ(1)`
(`momentDefect_momentMap_specialOrthogonalGroup_add_const_mul_self_of_mulVec_eq_neg`), while for
`m ≠ 0` the additive law would give `θ(g) + θ(g) = ν_(4 m) ≠ 0`
(`exists_mul_self_eq_one_and_momentDefect_momentMap_specialOrthogonalGroup_add_const_add_ne`).

## Main results

* `momentDefect_momentMap_specialOrthogonalGroup_add_const`: the defect of the shifted angular
  momentum `μ + ν_m` is `θ(g) = ν_(m - g m)`.
* `isEquivariantMomentMap_momentMap_specialOrthogonalGroup_add_const_iff_eq_zero`: the shifted
  angular momentum is coadjoint-equivariant exactly when `m = 0`.
* `exists_mul_self_eq_one_and_momentDefect_momentMap_specialOrthogonalGroup_add_const_add_ne`: for
  `m ≠ 0`, a half-turn `g` has `θ(g²) = 0 ≠ θ(g) + θ(g)`.

## References

* E. Meinrenken, *Symplectic Geometry*, lecture notes, University of Toronto, 2000, Remark 7.13
  (the equivariance defect of a moment map and its cocycle law).
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 11.4 and 12.3 (angular momentum and the
  nonequivariance cocycle of shifted momentum maps).
-/

public section

noncomputable section

open Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti.CotangentBundle

/-- The rotation group `SO(3)`. -/
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model of the rotation group `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The cotangent bundle `T*ℝ³`. -/
local notation "T*ℝ³" => CotangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)

/-- **The equivariance defect of a shifted angular momentum.** For the cotangent lift of the
rotations of `ℝ³` to `T*ℝ³`, with moment map the angular momentum `μ(q, p) = ν_(q ⨯₃ p)`, the
shift `μ + ν_m` by a constant `m ∈ ℝ³` has defect `θ(g) = ν_m - Ad*_g ν_m = ν_(m - g m)` at every
point. -/
theorem momentDefect_momentMap_specialOrthogonalGroup_add_const (m : Fin 3 → ℝ) (g : SO₃)
    (z : T*ℝ³) :
    momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) g z =
      specialOrthogonalThreeDualEquiv (m - (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m) := by
  rw [momentDefect_add_const, momentDefect_eq_zero_iff.2 (momentMap_smul g z), zero_add,
    coadjointRepresentation_specialOrthogonalThreeDualEquiv, map_sub]

/-- **A shifted angular momentum is equivariant only without shift.** The shift `μ + ν_m` of the
angular momentum of `T*ℝ³` by a constant `m ∈ ℝ³` is a coadjoint-equivariant moment map of the
cotangent-lifted rotations exactly when `m = 0`: for `m ≠ 0` a half-turn reverses `m`, so `ν_m`
is not coadjoint-invariant. -/
theorem isEquivariantMomentMap_momentMap_specialOrthogonalGroup_add_const_iff_eq_zero
    (m : Fin 3 → ℝ) :
    (symplecticForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).IsEquivariantMomentMap
        (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) ↔ m = 0 := by
  have : Nonempty T*ℝ³ := ⟨⟨(0 : Fin 3 → ℝ), 0⟩⟩
  rw [isEquivariantMomentMap_momentMap.add_const_iff]
  simp only [coadjointRepresentation_specialOrthogonalThreeDualEquiv,
    specialOrthogonalThreeDualEquiv.injective.eq_iff]
  refine ⟨fun h ↦ ?_, fun h g ↦ by rw [h, mulVec_zero]⟩
  obtain ⟨g, -, hg⟩ :=
    Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg (by simp) m
  rw [h g] at hg
  exact self_eq_neg.1 hg

/-- **The defect of a shifted angular momentum at a rotation reversing the shift.** If the rotation
`g` reverses `m`, `g m = -m`, the shifted angular momentum `μ + ν_m` has defect
`θ(g) = ν_(2 m)`. -/
theorem momentDefect_momentMap_specialOrthogonalGroup_add_const_of_mulVec_eq_neg {m : Fin 3 → ℝ}
    {g : SO₃} (hg : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = -m) (z : T*ℝ³) :
    momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) g z =
      specialOrthogonalThreeDualEquiv ((2 : ℝ) • m) := by
  rw [momentDefect_momentMap_specialOrthogonalGroup_add_const, hg, sub_neg_eq_add, two_smul]

/-- **The defect of a shifted angular momentum at the square of a rotation reversing the shift.**
If the rotation `g` reverses `m`, then `g²` fixes `m`, and the shifted angular momentum
`μ + ν_m` has defect `θ(g²) = 0`, in accordance with the cocycle law
`θ(g²) = θ(g) + Ad*_g θ(g) = ν_(2 m) + ν_(-2 m)`. -/
theorem momentDefect_momentMap_specialOrthogonalGroup_add_const_mul_self_of_mulVec_eq_neg
    {m : Fin 3 → ℝ} {g : SO₃} (hg : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = -m) (z : T*ℝ³) :
    momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) (g * g) z =
      0 := by
  rw [momentDefect_momentMap_specialOrthogonalGroup_add_const, Submonoid.coe_mul, ← mulVec_mulVec,
    hg, mulVec_neg, hg, neg_neg, sub_self, map_zero]

/-- **The defect of a shifted angular momentum is not additive.** For `m ≠ 0`, there is a rotation
`g` with `g² = 1` for which the shifted angular momentum `μ + ν_m` has `θ(g) + θ(g) ≠ θ(g²)`: the
defect obeys the cocycle law `θ(g h) = θ(g) + Ad*_g θ(h)` and not the additive law
`θ(g h) = θ(g) + θ(h)`. The witness is a rotation reversing `m`, such as the half-turn about an
axis orthogonal to `m`, for which `θ(g) + θ(g) = ν_(4 m) ≠ 0 = θ(g²)`. -/
theorem exists_mul_self_eq_one_and_momentDefect_momentMap_specialOrthogonalGroup_add_const_add_ne
    {m : Fin 3 → ℝ} (hm : m ≠ 0) (z : T*ℝ³) :
    ∃ g : SO₃, g * g = 1 ∧
      momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) g z +
          momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) g z ≠
        momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m)
          (g * g) z := by
  obtain ⟨g, hgg, hg⟩ :=
    Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg (by simp) m
  refine ⟨g, hgg, ?_⟩
  rw [momentDefect_momentMap_specialOrthogonalGroup_add_const_mul_self_of_mulVec_eq_neg hg,
    momentDefect_momentMap_specialOrthogonalGroup_add_const_of_mulVec_eq_neg hg, ← map_add,
    Ne, specialOrthogonalThreeDualEquiv.map_eq_zero_iff, ← add_smul, smul_eq_zero]
  norm_num [hm]

end TauCeti.CotangentBundle
