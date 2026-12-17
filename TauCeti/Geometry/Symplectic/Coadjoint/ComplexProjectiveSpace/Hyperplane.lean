/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.ComplexProjectiveSpace
public import TauCeti.Geometry.Symplectic.Coadjoint.Grassmannian
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.Stabilizer

/-!
# Hyperplanes of `ℂⁿ⁺¹` as a coadjoint orbit of `U(n + 1)`

Identify `𝔲(n + 1)*` with the Hermitian matrices by the trace pairing `⟨H, X⟩ = -i tr(H X)`
(`TauCeti.unitaryTracePairing`). The coadjoint orbit of rank-`n` projectors, through
`⟨diag(0, 1, …, 1), ·⟩`, consists of the covectors `⟨Π_W, ·⟩` of the hyperplanes `W` of `ℂⁿ⁺¹`.
For `n = 2` these are the planes of `ℂ³`, the orbit of rank-two projectors of `U(3)`. This file
identifies this orbit, with its Kirillov–Kostant–Souriau form, with complex projective space
`CPⁿ` carrying the form `+2π ω_FS`, through the passage from a line `L` to the hyperplane `L^⊥`.

The covector `⟨1, ·⟩ = ⟨diag(1, …, 1), ·⟩` is fixed by the coadjoint action
(`TauCeti.unitaryCoadjointRepresentation_unitaryTorusDualInclusion_one`), and
`Π_(L^⊥) = 1 - Π_L`. So the **orthogonal moment map**

`μ^⊥(L) = ⟨1, ·⟩ - μ(L) = ⟨Π_(L^⊥), ·⟩`

(`TauCeti.ComplexProjectiveSpace.unitaryOrthogonalMomentMap`), where `μ(L) = ⟨Π_L, ·⟩` is the
moment map of the unitary action on `CPⁿ` for `+2π ω_FS`
(`TauCeti.ComplexProjectiveSpace.unitaryMomentMap`), is again coadjoint equivariant and injective.

* **The orbit.** `μ^⊥` sends the base point `[e₀]` to `⟨diag(0, 1, …, 1), ·⟩`
  (`TauCeti.ComplexProjectiveSpace.unitaryOrthogonalMomentMap_basePoint`), and its image is the
  coadjoint orbit of that covector
  (`TauCeti.ComplexProjectiveSpace.range_unitaryOrthogonalMomentMap`). The coadjoint stabilizer of
  `μ^⊥(L)` is the stabilizer of `L`.
* **The Grassmannian.** A line `L` is a point `Π_L` of the Grassmannian `G(ℂⁿ⁺¹, 1)` in
  projection form, and this identifies `CPⁿ` with `G(ℂⁿ⁺¹, 1)`
  (`TauCeti.ComplexProjectiveSpace.homeomorphGrassmannian`), unitarily equivariantly. Composing with
  the passage `P ↦ 1 - P` to orthogonal complements (`Euclidean.grassmannianOrthogonalHomeomorph`)
  identifies `CPⁿ` with the Grassmannian `G(ℂⁿ⁺¹, n)` of hyperplanes, and under this
  identification `μ^⊥` is the inclusion `W ↦ ⟨Π_W, ·⟩` of the orbit of rank-`n`
  projectors (`Euclidean.grassmannian.unitaryCovector`):
  `μ^⊥(L) = ⟨Π_(L^⊥), ·⟩`
  (`unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`, in the namespace
  `TauCeti.ComplexProjectiveSpace`).
* **The symplectic form.** Since `μ` is a moment map for `+2π ω_FS`, its negative shifted by the
  invariant covector `⟨1, ·⟩` is a moment map for `-2π ω_FS`. Read on the Lie algebra of the Lie
  group `U(n + 1)` (`TauCeti.ComplexProjectiveSpace.unitaryGroupOrthogonalMomentMap`), it is a
  coadjoint-equivariant moment map
  (`TauCeti.ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap`). By
  the general theorem on homogeneous Hamiltonian spaces with injective moment map
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.coadjointOrbitDiffeomorph`), the map
  `[g] ↦ g • [e₀]` is a diffeomorphism from the homogeneous coadjoint orbit through
  `⟨diag(0, 1, …, 1), ·⟩` onto `CPⁿ` which pulls `+2π ω_FS` back to the Kirillov–Kostant–Souriau
  form, of which the inclusion of the orbit is minus a moment map
  (`exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm`, in the namespace
  `TauCeti.ComplexProjectiveSpace`).

The sign is opposite to that of the line orbit through `⟨diag(1, 0, …, 0), ·⟩`, which is `CPⁿ`
with `-2π ω_FS`
(`TauCeti.ComplexProjectiveSpace.exists_diffeomorph_mpullback_eq_coadjointOrbitForm`): the two
covectors differ by the invariant `⟨1, ·⟩` and a sign.

## Main results

* `TauCeti.ComplexProjectiveSpace.range_unitaryOrthogonalMomentMap`: the image of `μ^⊥` is the
  coadjoint orbit of `⟨diag(0, 1, …, 1), ·⟩`.
* `unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`: `μ^⊥(L)` is the
  covector of the hyperplane `L^⊥`.
* `TauCeti.ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap`: `μ^⊥` is
  a coadjoint-equivariant moment map of the Lie group `U(n + 1)` for `-2π ω_FS`.
* `exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm`: `CPⁿ` with `+2π ω_FS` is the
  coadjoint orbit through `diag(0, 1, …, 1)` with its KKS form.

The two declarations named without a namespace are in `TauCeti.ComplexProjectiveSpace`.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2 (coadjoint orbits of `U(n)` and the Kirillov–Kostant–Souriau form).
* V. Guillemin and S. Sternberg, *Convexity properties of the moment mapping*, Invent. Math. 67
  (1982), 491–513 (the projector as the moment map on coadjoint orbits of `U(n)`).
-/

public section

noncomputable section

open Function Matrix Module Set TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The orthogonal moment map -/

variable (n) in
/-- The **orthogonal moment map** on `CPⁿ`: the line `L` goes to `⟨1, ·⟩ - ⟨Π_L, ·⟩` on
`𝔲(n + 1)`. It is the covector `⟨Π_(L^⊥), ·⟩ = -i tr(Π_(L^⊥) ·)` of the orthogonal hyperplane
`L^⊥`, by `unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian`. -/
def unitaryOrthogonalMomentMap (x : ComplexProjectiveSpace n) :
    Dual ℝ (unitaryLieAlgebra (Fin (n + 1))) :=
  unitaryTorusDualInclusion (Fin (n + 1)) 1 - unitaryMomentMap n x

theorem unitaryOrthogonalMomentMap_def (x : ComplexProjectiveSpace n) :
    unitaryOrthogonalMomentMap n x =
      unitaryTorusDualInclusion (Fin (n + 1)) 1 - unitaryMomentMap n x :=
  (rfl)

/-- **The orthogonal moment map is coadjoint equivariant**: `μ^⊥(A • L) = Ad*_A μ^⊥(L)`, since
`⟨1, ·⟩` is fixed by the coadjoint action. -/
theorem unitaryOrthogonalMomentMap_smul (A : unitaryGroup (Fin (n + 1)) ℂ)
    (x : ComplexProjectiveSpace n) :
    unitaryOrthogonalMomentMap n (A • x) =
      unitaryCoadjointRepresentation (Fin (n + 1)) A (unitaryOrthogonalMomentMap n x) := by
  rw [unitaryOrthogonalMomentMap_def, unitaryOrthogonalMomentMap_def, map_sub,
    unitaryCoadjointRepresentation_unitaryTorusDualInclusion_one, unitaryMomentMap_smul]

/-- **The orthogonal moment map is injective**, since the moment map `μ` is. -/
theorem unitaryOrthogonalMomentMap_injective : Injective (unitaryOrthogonalMomentMap n) :=
  fun _ _ h ↦ unitaryMomentMap_injective (sub_right_injective h)

/-- Two lines have the same orthogonal moment covector exactly when they are equal. -/
@[simp]
theorem unitaryOrthogonalMomentMap_inj {x y : ComplexProjectiveSpace n} :
    unitaryOrthogonalMomentMap n x = unitaryOrthogonalMomentMap n y ↔ x = y :=
  unitaryOrthogonalMomentMap_injective.eq_iff

variable (n) in
/-- The orthogonal moment map sends the base point `[e₀]` to `⟨diag(0, 1, …, 1), ·⟩`, the
covector of the coordinate hyperplane `e₀^⊥`. -/
@[simp]
theorem unitaryOrthogonalMomentMap_basePoint :
    unitaryOrthogonalMomentMap n (basePoint n) =
      unitaryTorusDualInclusion (Fin (n + 1)) (1 - Pi.single 0 1) := by
  rw [unitaryOrthogonalMomentMap_def, unitaryMomentMap_basePoint, map_sub]

/-- **The hyperplane orbit**: the image of the orthogonal moment map is the orbit of
`⟨diag(0, 1, …, 1), ·⟩` under the coadjoint representation of `U(n + 1)`. With
`TauCeti.ComplexProjectiveSpace.unitaryOrthogonalMomentMap_injective`, `μ^⊥` is a bijection of
`CPⁿ` onto this orbit. -/
theorem range_unitaryOrthogonalMomentMap :
    range (unitaryOrthogonalMomentMap n) =
      range fun A : unitaryGroup (Fin (n + 1)) ℂ ↦ unitaryCoadjointRepresentation (Fin (n + 1)) A
        (unitaryTorusDualInclusion (Fin (n + 1)) (1 - Pi.single 0 1)) := by
  ext ν
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨A, rfl⟩ := MulAction.exists_smul_eq (unitaryGroup (Fin (n + 1)) ℂ) (basePoint n) x
    exact ⟨A, by rw [unitaryOrthogonalMomentMap_smul, unitaryOrthogonalMomentMap_basePoint]⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A • basePoint n, by
      rw [unitaryOrthogonalMomentMap_smul, unitaryOrthogonalMomentMap_basePoint]⟩

/-- **The coadjoint stabilizer of `μ^⊥(L)` is the stabilizer of `L`**, since `μ^⊥` is injective
and equivariant. -/
theorem stabilizer_unitaryCoadjointRepresentation_unitaryOrthogonalMomentMap
    (x : ComplexProjectiveSpace n) :
    (unitaryCoadjointRepresentation (Fin (n + 1))).stabilizer (unitaryOrthogonalMomentMap n x) =
      MulAction.stabilizer (unitaryGroup (Fin (n + 1)) ℂ) x := by
  ext A
  rw [Representation.mem_stabilizer, MulAction.mem_stabilizer_iff,
    ← unitaryOrthogonalMomentMap_smul, unitaryOrthogonalMomentMap_inj]

/-! ### Lines and hyperplanes as points of Grassmannians -/

/-- **The moment map is the inclusion of the line orbit**: the moment covector
`μ(L) = ⟨Π_L, ·⟩` of a line is the covector of the point `Π_L` of `G(ℂⁿ⁺¹, 1)`. -/
@[simp]
theorem unitaryCovector_homeomorphGrassmannian (x : ComplexProjectiveSpace n) :
    Euclidean.grassmannian.unitaryCovector (homeomorphGrassmannian n x) = unitaryMomentMap n x := by
  rw [Euclidean.grassmannian.unitaryCovector_def, unitaryMomentMap_def]
  congr 1
  exact Subtype.ext <| by simp only [coe_homeomorphGrassmannian, StarAlgEquiv.symm_apply_apply]

/-- **The orthogonal moment covector of `L` is the covector of the hyperplane `L^⊥`**: passing
from the point `Π_L` of `G(ℂⁿ⁺¹, 1)` to the orthogonal complement `Π_(L^⊥) = 1 - Π_L` in
`G(ℂⁿ⁺¹, n)`, the inclusion of the orbit of rank-`n` projectors gives
`⟨Π_(L^⊥), ·⟩ = μ^⊥(L)`. So `L ↦ L^⊥`, a homeomorphism `CPⁿ ≃ₜ G(ℂⁿ⁺¹, n)`, intertwines `μ^⊥`
with the inclusion of the Grassmannian of hyperplanes. -/
theorem unitaryCovector_grassmannianOrthogonalHomeomorph_homeomorphGrassmannian
    (h : 1 + n = finrank ℂ (EuclideanSpace ℂ (Fin (n + 1)))) (x : ComplexProjectiveSpace n) :
    Euclidean.grassmannian.unitaryCovector
        (Euclidean.grassmannianOrthogonalHomeomorph h (homeomorphGrassmannian n x)) =
      unitaryOrthogonalMomentMap n x := by
  rw [Euclidean.grassmannian.unitaryCovector_grassmannianOrthogonalHomeomorph,
    unitaryCovector_homeomorphGrassmannian, unitaryOrthogonalMomentMap_def]

/-- **The torus moment map of a line is its projector diagonal**: restricted to the Lie algebra of
the diagonal torus, `μ(L) = ⟨Π_L, ·⟩` is the diagonal of `Π_L`, the projector diagonal of the line
`L` read in Euclidean space. -/
@[simp]
theorem unitaryTorusRestriction_unitaryMomentMap (x : ComplexProjectiveSpace n) :
    unitaryTorusRestriction (Fin (n + 1)) (unitaryMomentMap n x) =
      (homeomorphFiniteGrassmannian n x).toEuclidean.projectorDiagonal := by
  rw [← unitaryCovector_homeomorphGrassmannian,
    Euclidean.grassmannian.unitaryTorusRestriction_unitaryCovector, range_homeomorphGrassmannian]

/-- **The torus moment map of a hyperplane is its projector diagonal**: restricted to the Lie
algebra of the diagonal torus, `μ^⊥(L) = ⟨Π_(L^⊥), ·⟩` is the diagonal of `Π_(L^⊥)`, the projector
diagonal of the hyperplane `L^⊥`. -/
@[simp]
theorem unitaryTorusRestriction_unitaryOrthogonalMomentMap (x : ComplexProjectiveSpace n) :
    unitaryTorusRestriction (Fin (n + 1)) (unitaryOrthogonalMomentMap n x) =
      (homeomorphFiniteGrassmannian n x).toEuclideanᗮ.projectorDiagonal := by
  rw [unitaryOrthogonalMomentMap_def, map_sub, unitaryTorusRestriction_unitaryTorusDualInclusion,
    unitaryTorusRestriction_unitaryMomentMap, Submodule.projectorDiagonal_orthogonal]

/-! ### The action of the Lie group `U(n + 1)` -/

section LieGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

variable (n) in
/-- **The orthogonal moment map of the Lie group `U(n + 1)` on `CPⁿ`**: the orthogonal moment map
`μ^⊥(L) = ⟨Π_(L^⊥), ·⟩` (`TauCeti.ComplexProjectiveSpace.unitaryOrthogonalMomentMap`), read on the
Lie algebra of the Lie group `U(n + 1)` through its identification
`TauCeti.unitaryLieAlgebraEquiv` with the skew-Hermitian matrices. It is a coadjoint-equivariant
moment map of the action `A • [y] = [A y]` for `-2π ω_FS`
(`TauCeti.ComplexProjectiveSpace.isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap`). -/
def unitaryGroupOrthogonalMomentMap (x : ComplexProjectiveSpace n) :
    Dual ℝ (GroupLieAlgebra (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      (unitaryGroup (Fin (n + 1)) ℂ)) :=
  (unitaryOrthogonalMomentMap n x).comp
    (LinearMap.ofClass (unitaryLieAlgebraEquiv (Fin (n + 1))))

/-- The orthogonal moment map of the Lie group `U(n + 1)` pairs `ξ` with `L` as the orthogonal
moment map pairs the skew-Hermitian matrix of `ξ` with `L`. -/
@[simp]
theorem unitaryGroupOrthogonalMomentMap_apply (x : ComplexProjectiveSpace n)
    (ξ : GroupLieAlgebra (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      (unitaryGroup (Fin (n + 1)) ℂ)) :
    unitaryGroupOrthogonalMomentMap n x ξ =
      unitaryOrthogonalMomentMap n x (unitaryLieAlgebraEquiv (Fin (n + 1)) ξ) :=
  (rfl)

/-- **The orthogonal moment map of the Lie group `U(n + 1)` on `CPⁿ` is injective**. -/
theorem unitaryGroupOrthogonalMomentMap_injective :
    Injective (unitaryGroupOrthogonalMomentMap n) := fun x y h ↦
  unitaryOrthogonalMomentMap_injective <| LinearMap.ext fun X ↦ by
    simpa using LinearMap.congr_fun h ((unitaryLieAlgebraEquiv (Fin (n + 1))).symm X)

/-- **The group-level orthogonal moment map of `U(n + 1)` on `CPⁿ`.** The orthogonal moment map
`μ^⊥ = ⟨1, ·⟩ - μ`, read on the Lie algebra of the Lie group `U(n + 1)`, is a coadjoint-equivariant
moment map of the action `A • [y] = [A y]` for the symplectic form `-2π ω_FS`: the negative of the
moment map `μ` for `+2π ω_FS`, shifted by the coadjoint-invariant covector `⟨1, ·⟩`. -/
theorem isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap :
    ((-(2 * Real.pi)) • fubiniStudyForm n).IsEquivariantMomentMap
      (unitaryGroupOrthogonalMomentMap n) := by
  -- The covector `⟨1, ·⟩`, read on the Lie algebra of the Lie group, is coadjoint invariant.
  have hν (g : unitaryGroup (Fin (n + 1)) ℂ) :=
    mem_stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_iff (s := 1) (U := g) |>.2
      (by simp)
  convert (isEquivariantMomentMap_unitaryGroupMomentMap (n := n)).neg.add_const hν using 1
  · exact neg_smul (R := ℝ) (2 * Real.pi) (fubiniStudyForm n)
  · ext x ξ
    simp [unitaryOrthogonalMomentMap_def, neg_add_eq_sub]

/-- **The hyperplane orbit of `U(n + 1)` is `CPⁿ` with `+2π ω_FS`, as a symplectic manifold.**
Let `ν = μ^⊥([e₀])`, the covector `⟨diag(0, 1, …, 1), ·⟩` of the coordinate hyperplane `e₀^⊥`,
read on the Lie algebra of the Lie group `U(n + 1)`. The map `[g] ↦ g • [e₀]` is a diffeomorphism
from the homogeneous coadjoint orbit `U(n + 1) ⧸ U(n + 1)_ν` onto `CPⁿ`, which pulls `+2π ω_FS`
back to the Kirillov–Kostant–Souriau form of `ν` and carries the orbit map `[g] ↦ Ad*_g ν` to the
orthogonal moment map `μ^⊥`. For `n = 2` this is the orbit of rank-two projectors of `U(3)`, the
Grassmannian of planes of `ℂ³`. -/
theorem exists_diffeomorph_mpullback_two_pi_smul_eq_coadjointOrbitForm :
    ∃ Φ : Diffeomorph
        𝓘(ℝ, Subgroup.QuotientModelSpace (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          ((coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
            (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer
              (unitaryGroupOrthogonalMomentMap n (basePoint n))))
        𝓘(ℝ, Fin n → ℂ)
        (unitaryGroup (Fin (n + 1)) ℂ ⧸
          (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
            (unitaryGroup (Fin (n + 1)) ℂ)).stabilizer
              (unitaryGroupOrthogonalMomentMap n (basePoint n)))
        (ComplexProjectiveSpace n) ∞,
      (∀ g : unitaryGroup (Fin (n + 1)) ℂ, Φ g = g • basePoint n) ∧
      SmoothForm.mpullback Φ Φ.contMDiff ((2 * Real.pi) • fubiniStudyForm n) =
        (unitaryGroupOrthogonalMomentMap n (basePoint n)).coadjointOrbitForm ∧
      ∀ y, unitaryGroupOrthogonalMomentMap n (Φ y) =
        (coadjointRepresentation ℝ (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
          (unitaryGroup (Fin (n + 1)) ℂ)).orbitMap
            (unitaryGroupOrthogonalMomentMap n (basePoint n)) y :=
  ⟨isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap.coadjointOrbitDiffeomorph
      unitaryGroupOrthogonalMomentMap_injective (basePoint n)
      (orbitTangent_fundamental_unitaryGroup _),
    isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap.coadjointOrbitDiffeomorph_mk _ _ _,
    by rw [show (2 * Real.pi) • fubiniStudyForm n = -((-(2 * Real.pi)) • fubiniStudyForm n) from
        (neg_eq_iff_eq_neg.2 (neg_smul (R := ℝ) (2 * Real.pi) (fubiniStudyForm n))).symm, map_neg,
      SmoothTwoForm.IsEquivariantMomentMap.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm
        isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap, neg_neg],
    isEquivariantMomentMap_unitaryGroupOrthogonalMomentMap.apply_coadjointOrbitDiffeomorph _ _ _⟩

end LieGroup

end ComplexProjectiveSpace

end TauCeti
