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
(`TauCeti.momentDefect`) of the shifted moment map `μ' = μ + ν_m` for a constant `m ∈ ℝ³`. The
computation only uses that `μ` is coadjoint-equivariant, so it is done first for any
coadjoint-equivariant moment map `μ` of an action of `SO(3)` on a manifold with a two-form, in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`, and then specialised to the angular
momentum of `T*ℝ³`, in the namespace `TauCeti.CotangentBundle`. The defect is the coboundary

`θ(g) = ν_m - Ad*_g ν_m = ν_(m - g m)`,

independent of the point `z` (`momentDefect_add_specialOrthogonalThreeDualEquiv`, and
`momentDefect_momentMap_specialOrthogonalGroup_add_const` on `T*ℝ³`). So `μ + ν_m` is
coadjoint-equivariant exactly when `m = 0` (`add_specialOrthogonalThreeDualEquiv_iff_eq_zero`, and
`isEquivariantMomentMap_momentMap_specialOrthogonalGroup_add_const_iff_eq_zero` on `T*ℝ³`),
although it is a moment map for every `m`.

The defect satisfies the cocycle law `θ(g h) = θ(g) + Ad*_g θ(h)` (`TauCeti.momentDefect_mul`), and
not the additive law `θ(g h) = θ(g) + θ(h)` of a homomorphism to `𝔤*`. There is a rotation `g`
with `g² = 1` reversing `m`, `g m = -m`, for instance the rotation by `π` about an axis orthogonal
to `m` (`TauCeti.Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg`). For
it the defect is `θ(g) = ν_(2 m)`
(`momentDefect_add_specialOrthogonalThreeDualEquiv_of_mulVec_eq_neg`), so the cocycle law gives
`θ(g²) = ν_(2 m) + ν_(-2 m) = 0 = θ(1)`
(`momentDefect_add_specialOrthogonalThreeDualEquiv_mul_self_of_mulVec_eq_neg`), while for `m ≠ 0`
the additive law would give `θ(g) + θ(g) = ν_(4 m) ≠ 0`
(`exists_mul_self_eq_one_and_momentDefect_add_specialOrthogonalThreeDualEquiv_add_ne`). The
`T*ℝ³` forms of these three statements are the corresponding `TauCeti.CotangentBundle` lemmas
named with `momentMap_specialOrthogonalGroup_add_const`.

## Main results

* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentDefect_add_specialOrthogonalThreeDualEquiv`:
  for an equivariant `SO(3)` moment map `μ`, the defect of `μ + ν_m` is `θ(g) = ν_(m - g m)`.
* `TauCeti.SmoothTwoForm.IsEquivariantMomentMap.add_specialOrthogonalThreeDualEquiv_iff_eq_zero`:
  for an equivariant `SO(3)` moment map `μ`, the shift `μ + ν_m` is equivariant exactly when
  `m = 0`.
* `momentDefect_momentMap_specialOrthogonalGroup_add_const`: the defect of the shifted angular
  momentum `μ + ν_m` of `T*ℝ³` is `θ(g) = ν_(m - g m)`.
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

namespace TauCeti

/-- The rotation group `SO(3)`. -/
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model of the rotation group `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

namespace SmoothTwoForm.IsEquivariantMomentMap

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction SO₃ M] [ContMDiffSMul I₃ I' ∞ SO₃ M]
  {σ : SmoothTwoForm I' M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I₃ SO₃)}

/-- **The equivariance defect of a shifted `SO(3)` moment map.** For a coadjoint-equivariant
moment map `μ` of an action of `SO(3)`, the shift `μ + ν_m` by a constant `m ∈ ℝ³` has defect
`θ(g) = ν_m - Ad*_g ν_m = ν_(m - g m)` at every point. -/
theorem momentDefect_add_specialOrthogonalThreeDualEquiv (h : σ.IsEquivariantMomentMap μ)
    (m : Fin 3 → ℝ) (g : SO₃) (x : M) :
    momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) g x =
      specialOrthogonalThreeDualEquiv (m - (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m) := by
  rw [momentDefect_add_const, momentDefect_eq_zero_iff.2 (h.apply_smul g x), zero_add,
    coadjointRepresentation_specialOrthogonalThreeDualEquiv, map_sub]

/-- **A shifted `SO(3)` moment map is equivariant only without shift.** For a coadjoint-equivariant
moment map `μ` of an action of `SO(3)` on a nonempty manifold, the shift `μ + ν_m` by a constant
`m ∈ ℝ³` is coadjoint-equivariant exactly when `m = 0`: for `m ≠ 0` a half-turn reverses `m`, so
`ν_m` is not coadjoint-invariant. -/
theorem add_specialOrthogonalThreeDualEquiv_iff_eq_zero [Nonempty M]
    (h : σ.IsEquivariantMomentMap μ) (m : Fin 3 → ℝ) :
    σ.IsEquivariantMomentMap (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) ↔ m = 0 := by
  rw [h.add_const_iff]
  simp only [coadjointRepresentation_specialOrthogonalThreeDualEquiv,
    specialOrthogonalThreeDualEquiv.injective.eq_iff]
  refine ⟨fun hm ↦ ?_, fun hm g ↦ by rw [hm, mulVec_zero]⟩
  obtain ⟨g, -, hg⟩ :=
    Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg (by simp) m
  rw [hm g] at hg
  exact self_eq_neg.1 hg

/-- **The defect of a shifted `SO(3)` moment map at a rotation reversing the shift.** For a
coadjoint-equivariant moment map `μ` of an action of `SO(3)` and a rotation `g` reversing `m`,
`g m = -m`, the shift `μ + ν_m` has defect `θ(g) = ν_(2 m)`. -/
theorem momentDefect_add_specialOrthogonalThreeDualEquiv_of_mulVec_eq_neg
    (h : σ.IsEquivariantMomentMap μ) {m : Fin 3 → ℝ} {g : SO₃}
    (hg : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = -m) (x : M) :
    momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) g x =
      specialOrthogonalThreeDualEquiv ((2 : ℝ) • m) := by
  rw [h.momentDefect_add_specialOrthogonalThreeDualEquiv, hg, sub_neg_eq_add, two_smul]

/-- **The defect of a shifted `SO(3)` moment map at the square of a rotation reversing the shift.**
For a coadjoint-equivariant moment map `μ` of an action of `SO(3)` and a rotation `g` reversing
`m`, `g²` fixes `m`, and the shift `μ + ν_m` has defect `θ(g²) = 0`, in accordance with the
cocycle law `θ(g²) = θ(g) + Ad*_g θ(g) = ν_(2 m) + ν_(-2 m)`. -/
theorem momentDefect_add_specialOrthogonalThreeDualEquiv_mul_self_of_mulVec_eq_neg
    (h : σ.IsEquivariantMomentMap μ) {m : Fin 3 → ℝ} {g : SO₃}
    (hg : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = -m) (x : M) :
    momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) (g * g) x = 0 := by
  rw [h.momentDefect_add_specialOrthogonalThreeDualEquiv, Submonoid.coe_mul, ← mulVec_mulVec,
    hg, mulVec_neg, hg, neg_neg, sub_self, map_zero]

/-- **The defect of a shifted `SO(3)` moment map is not additive.** For a coadjoint-equivariant
moment map `μ` of an action of `SO(3)` and `m ≠ 0`, there is a rotation `g` with `g² = 1` for
which the shift `μ + ν_m` has `θ(g) + θ(g) ≠ θ(g²)`: the defect obeys the cocycle law
`θ(g h) = θ(g) + Ad*_g θ(h)` and not the additive law `θ(g h) = θ(g) + θ(h)`. The witness is a
rotation reversing `m`, such as the half-turn about an axis orthogonal to `m`, for which
`θ(g) + θ(g) = ν_(4 m) ≠ 0 = θ(g²)`. -/
theorem exists_mul_self_eq_one_and_momentDefect_add_specialOrthogonalThreeDualEquiv_add_ne
    (h : σ.IsEquivariantMomentMap μ) {m : Fin 3 → ℝ} (hm : m ≠ 0) (x : M) :
    ∃ g : SO₃, g * g = 1 ∧
      momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) g x +
          momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) g x ≠
        momentDefect (fun x ↦ μ x + specialOrthogonalThreeDualEquiv m) (g * g) x := by
  obtain ⟨g, hgg, hg⟩ :=
    Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg (by simp) m
  refine ⟨g, hgg, ?_⟩
  rw [h.momentDefect_add_specialOrthogonalThreeDualEquiv_mul_self_of_mulVec_eq_neg hg,
    h.momentDefect_add_specialOrthogonalThreeDualEquiv_of_mulVec_eq_neg hg, ← map_add, Ne,
    specialOrthogonalThreeDualEquiv.map_eq_zero_iff, ← add_smul, smul_eq_zero]
  norm_num [hm]

end SmoothTwoForm.IsEquivariantMomentMap

namespace CotangentBundle

/-- The cotangent bundle `T*ℝ³`. -/
local notation "T*ℝ³" => CotangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)

/-- **The equivariance defect of a shifted angular momentum.** For the cotangent lift of the
rotations of `ℝ³` to `T*ℝ³`, with moment map the angular momentum `μ(q, p) = ν_(q ⨯₃ p)`, the
shift `μ + ν_m` by a constant `m ∈ ℝ³` has defect `θ(g) = ν_m - Ad*_g ν_m = ν_(m - g m)` at every
point. This is
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentDefect_add_specialOrthogonalThreeDualEquiv`
applied to `TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`. -/
theorem momentDefect_momentMap_specialOrthogonalGroup_add_const (m : Fin 3 → ℝ) (g : SO₃)
    (z : T*ℝ³) :
    momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) g z =
      specialOrthogonalThreeDualEquiv (m - (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m) :=
  isEquivariantMomentMap_momentMap.momentDefect_add_specialOrthogonalThreeDualEquiv m g z

/-- **A shifted angular momentum is equivariant only without shift.** The shift `μ + ν_m` of the
angular momentum of `T*ℝ³` by a constant `m ∈ ℝ³` is a coadjoint-equivariant moment map of the
cotangent-lifted rotations exactly when `m = 0`: for `m ≠ 0` a half-turn reverses `m`, so `ν_m`
is not coadjoint-invariant. -/
theorem isEquivariantMomentMap_momentMap_specialOrthogonalGroup_add_const_iff_eq_zero
    (m : Fin 3 → ℝ) :
    (symplecticForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).IsEquivariantMomentMap
        (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) ↔ m = 0 :=
  have : Nonempty T*ℝ³ := ⟨⟨(0 : Fin 3 → ℝ), 0⟩⟩
  isEquivariantMomentMap_momentMap.add_specialOrthogonalThreeDualEquiv_iff_eq_zero m

/-- **The defect of a shifted angular momentum at a rotation reversing the shift.** If the rotation
`g` reverses `m`, `g m = -m`, the shifted angular momentum `μ + ν_m` has defect
`θ(g) = ν_(2 m)`. -/
theorem momentDefect_momentMap_specialOrthogonalGroup_add_const_of_mulVec_eq_neg {m : Fin 3 → ℝ}
    {g : SO₃} (hg : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = -m) (z : T*ℝ³) :
    momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) g z =
      specialOrthogonalThreeDualEquiv ((2 : ℝ) • m) :=
  isEquivariantMomentMap_momentMap.momentDefect_add_specialOrthogonalThreeDualEquiv_of_mulVec_eq_neg
    hg z

/-- **The defect of a shifted angular momentum at the square of a rotation reversing the shift.**
If the rotation `g` reverses `m`, then `g²` fixes `m`, and the shifted angular momentum
`μ + ν_m` has defect `θ(g²) = 0`, in accordance with the cocycle law
`θ(g²) = θ(g) + Ad*_g θ(g) = ν_(2 m) + ν_(-2 m)`. -/
theorem momentDefect_momentMap_specialOrthogonalGroup_add_const_mul_self_of_mulVec_eq_neg
    {m : Fin 3 → ℝ} {g : SO₃} (hg : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = -m) (z : T*ℝ³) :
    momentDefect (fun z ↦ momentMap I₃ SO₃ z + specialOrthogonalThreeDualEquiv m) (g * g) z =
      0 :=
  isEquivariantMomentMap_momentMap
    |>.momentDefect_add_specialOrthogonalThreeDualEquiv_mul_self_of_mulVec_eq_neg hg z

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
          (g * g) z :=
  isEquivariantMomentMap_momentMap
    |>.exists_mul_self_eq_one_and_momentDefect_add_specialOrthogonalThreeDualEquiv_add_ne hm z

end CotangentBundle

end TauCeti
