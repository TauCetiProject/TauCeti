/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Isotropy
public import TauCeti.Geometry.Lie.FundamentalVectorField.OrbitMap
public import TauCeti.Geometry.Lie.Subgroup.Unitary.SpecialOrthogonal
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Instances.Unitary.Sphere.Action

/-!
# Fundamental vector fields and orbit maps of the rotations of `ℝⁿ` and of the sphere

The special orthogonal group `SO(n) = Matrix.specialOrthogonalGroup n ℝ`, with its native Lie
group structure, acts smoothly on column vectors `n → ℝ` by `g • v = g *ᵥ v`, and on the unit
sphere of `EuclideanSpace ℝ n` (`Matrix.specialUnitaryGroup.instContMDiffSMulUnitSphere`). Its Lie
algebra is identified with the skew-symmetric matrices `so(n)` by the differential of the inclusion
into the matrices (`TauCeti.specialOrthogonalLieAlgebraEquiv`), and the fundamental vector field of
`ξ` on `n → ℝ` is the linear vector field `ξ_V(v) = X_ξ *ᵥ v`, where `X_ξ ∈ so(n)` is the matrix of
`ξ` (`TauCeti.fundamentalVectorField_specialOrthogonalGroup`). The origin is fixed by every
rotation, so its orbit map has rank `0`
(`TauCeti.finrank_range_mfderiv_smul_specialOrthogonalGroup_zero`). The coordinates of the sphere
are an equivariant immersion into `n → ℝ`, so the isotropy algebra of a point of the sphere is its
isotropy algebra in `n → ℝ` (`TauCeti.isotropy_fundamental_specialOrthogonalGroup_unitSphere`).

For `n = 3`, write `X_ξ = û_ξ` for the hat map `u ↦ (v ↦ u ⨯₃ v)` (`TauCeti.soThreeEquiv`). Then
`ξ_V(v) = u_ξ ⨯₃ v` is the infinitesimal rotation about the axis `u_ξ`
(`TauCeti.fundamentalVectorField_specialOrthogonalGroup_fin_three`), and it vanishes at `m`
exactly when `u_ξ` is parallel to `m`. So the isotropy algebra of `m`, the kernel of
`ξ ↦ ξ_V(m)`, is the coadjoint stabilizer of the functional `ν_m : ξ ↦ m ⬝ᵥ u_ξ`
(`TauCeti.isotropy_fundamental_specialOrthogonalGroup_fin_three`): under the identification
`ℝ³ ≅ so(3)*` of `TauCeti.specialOrthogonalThreeDualEquiv`, which intertwines the rotation of
`ℝ³` with the coadjoint action, the two infinitesimal stabilizers agree. It is the line of
infinitesimal rotations about `m` for `m ≠ 0`, and all of the Lie algebra for `m = 0`.

By the rank formula `rank d(h ↦ h • x)_g + dim 𝔤_x = dim 𝔤`
(`TauCeti.finrank_range_mfderiv_smul_const_add_finrank_isotropy`), the orbit map `h ↦ h • m` of
`SO(3)` on `ℝ³` has rank `2` at every point of `SO(3)` when `m ≠ 0`
(`TauCeti.finrank_range_mfderiv_smul_specialOrthogonalGroup_fin_three`) and rank `0` when `m = 0`:
the rank of the orbit maps is constant along each orbit, as it must be, but not on `ℝ³`. On the unit
sphere `S² ⊂ ℝ³` every orbit map has rank `2` at every point of `SO(3)`
(`TauCeti.finrank_range_mfderiv_smul_specialOrthogonalGroup_unitSphere`), the dimension of `S²`, so
every orbit map of `SO(3)` on `S²` is a submersion
(`TauCeti.surjective_mfderiv_smul_specialOrthogonalGroup_unitSphere`).

## Main results

* `TauCeti.fundamentalVectorField_specialOrthogonalGroup`: `ξ_V(v) = X_ξ *ᵥ v`.
* `TauCeti.finrank_range_mfderiv_smul_specialOrthogonalGroup_zero`: the orbit map of the origin
  has rank `0`.
* `TauCeti.isotropy_fundamental_specialOrthogonalGroup_unitSphere`: the isotropy algebra of a point
  of the sphere is its isotropy algebra in `n → ℝ`.
* `TauCeti.fundamentalVectorField_specialOrthogonalGroup_fin_three`: `ξ_V(v) = u_ξ ⨯₃ v` on `ℝ³`.
* `TauCeti.isotropy_fundamental_specialOrthogonalGroup_fin_three`: the isotropy algebra of `m` is
  the coadjoint stabilizer of `ν_m`; it is a line for `m ≠ 0`
  (`TauCeti.finrank_isotropy_fundamental_specialOrthogonalGroup_fin_three`) and everything only at
  the origin (`TauCeti.isotropy_fundamental_specialOrthogonalGroup_fin_three_eq_top_iff`).
* `TauCeti.finrank_range_mfderiv_smul_specialOrthogonalGroup_fin_three`: the orbit maps of
  nonzero vectors of `ℝ³` have rank `2`.
* `TauCeti.finrank_range_mfderiv_smul_specialOrthogonalGroup_unitSphere`,
  `TauCeti.surjective_mfderiv_smul_specialOrthogonalGroup_unitSphere`: the orbit maps of `SO(3)` on
  `S²` have rank `2` and are submersions.

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, §23.2 (stabilizers, orbits and the orbit map).
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Section 9.3 (the infinitesimal generators of the rotations of
  `ℝ³`).
-/

public section

noncomputable section

open Module Matrix Metric WithLp
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

section SpecialOrthogonal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The infinitesimal rotations of `ℝⁿ`.** The fundamental vector field of an element `ξ` of the
Lie algebra of `SO(n)`, acting on column vectors by `g • v = g *ᵥ v`, is the linear vector field
`v ↦ X_ξ *ᵥ v`, where `X_ξ ∈ so(n)` is the image of `ξ` under the differential of the inclusion
`SO(n) → Matrix n n ℝ` (`TauCeti.specialOrthogonalLieAlgebraEquiv`). -/
theorem fundamentalVectorField_specialOrthogonalGroup
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) (v : n → ℝ) :
    fundamentalVectorField 𝓘(ℝ, n → ℝ) ξ v =
      (specialOrthogonalLieAlgebraEquiv n ξ : Matrix n n ℝ) *ᵥ v := by
  -- The orbit map of `v` is the inclusion into the matrices followed by the linear map
  -- `L : A ↦ A *ᵥ v`.
  let L : Matrix n n ℝ →L[ℝ] n → ℝ :=
    LinearMap.toContinuousLinearMap ((Matrix.mulVecBilin ℝ ℝ).flip v)
  have h : (fun g : Matrix.specialOrthogonalGroup n ℝ ↦ g • v) = L ∘ Subtype.val :=
    funext fun _ ↦ (rfl)
  rw [fundamentalVectorField_apply, h,
    mfderiv_comp 1 L.mdifferentiableAt
      (Matrix.specialUnitaryGroup.contMDiff_val.mdifferentiableAt (by simp)),
    L.mfderiv_eq, coe_specialOrthogonalLieAlgebraEquiv_apply]
  -- Both sides apply `A ↦ A *ᵥ v` to the differential of the inclusion at `1`; the
  -- tangent-space casts are identities.
  rfl

/-- **The orbit map of the origin has rank zero.** Every rotation fixes the origin, so its isotropy
algebra is the whole Lie algebra of `SO(n)` and the differential of the orbit map `h ↦ h • 0`
vanishes at every point. -/
theorem finrank_range_mfderiv_smul_specialOrthogonalGroup_zero
    (g : Matrix.specialOrthogonalGroup n ℝ) :
    finrank ℝ (LinearMap.range (mfderiv (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, n → ℝ)
      (fun h : Matrix.specialOrthogonalGroup n ℝ ↦ h • (0 : n → ℝ)) g).toLinearMap) = 0 := by
  have h := finrank_range_mfderiv_smul_const_add_finrank_isotropy
    (I := Matrix.specialUnitaryGroup.model n ℝ) (I' := 𝓘(ℝ, n → ℝ)) (0 : n → ℝ) g
  rw [isotropy_fundamental_eq_top_of_forall_smul_eq
      fun h : Matrix.specialOrthogonalGroup n ℝ ↦ Matrix.mulVec_zero (h : Matrix n n ℝ),
    LieSubalgebra.topEquiv.toLinearEquiv.finrank_eq] at h
  omega

section Sphere

variable {m : ℕ} [Fact (finrank ℝ (EuclideanSpace ℝ n) = m + 1)]

/-- **The isotropy algebra of a point of the unit sphere is its isotropy algebra in `ℝⁿ`.** The
coordinates `x ↦ ofLp x` of the sphere are an `SO(n)`-equivariant immersion into the column vectors
`n → ℝ`, so they identify the infinitesimal stabilizers. -/
theorem isotropy_fundamental_specialOrthogonalGroup_unitSphere
    (x : sphere (0 : EuclideanSpace ℝ n) 1) :
    (InfinitesimalAction.fundamental (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ) (𝓡 m) (sphere (0 : EuclideanSpace ℝ n) 1)).isotropy x =
      (InfinitesimalAction.fundamental (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ) 𝓘(ℝ, n → ℝ) (n → ℝ)).isotropy
          (ofLp (x : EuclideanSpace ℝ n)) := by
  -- The coordinates are the inclusion `ι` of the sphere followed by the linear equivalence
  -- `ofLp` of `EuclideanSpace ℝ n` with the column vectors.
  have hφ : (fun y : sphere (0 : EuclideanSpace ℝ n) 1 ↦ ofLp (y : EuclideanSpace ℝ n)) =
      EuclideanSpace.equiv n ℝ ∘ (↑) := by
    rw [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]
    rfl
  have hι : MDifferentiableAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ n)
      ((↑) : sphere (0 : EuclideanSpace ℝ n) 1 → EuclideanSpace ℝ n) x :=
    (contMDiff_coe_sphere (m := 1) x).mdifferentiableAt one_ne_zero
  -- The differential of `ι` is injective: `mvfderiv` is `mfderiv` read in
  -- `EuclideanSpace ℝ n` rather than in its tangent space.
  have hinj : Function.Injective (mfderiv (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ n)
      ((↑) : sphere (0 : EuclideanSpace ℝ n) 1 → EuclideanSpace ℝ n) x) := fun v w hvw ↦
    injective_mvfderiv_subtypeVal_sphere x <| by
      rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply, hvw]
  refine isotropy_fundamental_eq_of_map_smul
    (φ := fun y : sphere (0 : EuclideanSpace ℝ n) 1 ↦ ofLp (y : EuclideanSpace ℝ n))
    (hφ ▸ (EuclideanSpace.equiv n ℝ).mdifferentiableAt.comp x hι) (fun g ↦ ?_) ?_
  · rw [coe_specialUnitaryGroup_smul_unitSphere, ofLp_toLp, Submonoid.smul_def,
      Matrix.smul_eq_mulVec]
  · rw [hφ, mfderiv_comp x (EuclideanSpace.equiv n ℝ).mdifferentiableAt hι,
      ContinuousLinearEquiv.mfderiv_eq]
    exact (EuclideanSpace.equiv n ℝ).injective.comp hinj

end Sphere

end SpecialOrthogonal

section Three

/-- The Lie algebra of the rotation group `SO(3)`. -/
local notation "𝔰𝔬₃" => GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
  (Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- **The infinitesimal rotations of `ℝ³` are cross products.** If `ξ` in the Lie algebra of
`SO(3)` corresponds to the infinitesimal rotation `û` about the axis `u` under
`TauCeti.specialOrthogonalLieAlgebraEquiv` and the hat map `TauCeti.soThreeEquiv`, its fundamental
vector field on `ℝ³` is `v ↦ u ⨯₃ v`. -/
theorem fundamentalVectorField_specialOrthogonalGroup_fin_three (ξ : 𝔰𝔬₃) (v : Fin 3 → ℝ) :
    fundamentalVectorField 𝓘(ℝ, Fin 3 → ℝ) ξ v =
      (soThreeEquiv ℝ).symm (specialOrthogonalLieAlgebraEquiv (Fin 3) ξ) ⨯₃ v := by
  rw [fundamentalVectorField_specialOrthogonalGroup, ← crossProductMatrix_mulVec,
    ← coe_soThreeEquiv, LinearEquiv.apply_symm_apply]

/-- **The isotropy algebra of a vector under the rotations of `ℝ³` is a coadjoint stabilizer.**
The elements `ξ` of the Lie algebra of `SO(3)` whose fundamental vector field vanishes at `m` are
those fixing the functional `ν_m` (`TauCeti.specialOrthogonalThreeDualEquiv`) under the coadjoint
action: both conditions say that the axis `u_ξ` of `ξ` satisfies `u_ξ ⨯₃ m = 0`. -/
theorem isotropy_fundamental_specialOrthogonalGroup_fin_three (m : Fin 3 → ℝ) :
    (InfinitesimalAction.fundamental (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).isotropy m =
      lieAnnihilator ℝ 𝔰𝔬₃ (specialOrthogonalThreeDualEquiv m) := by
  ext ξ
  rw [InfinitesimalAction.mem_isotropy_iff, InfinitesimalAction.fundamental_apply,
    fundamentalVectorField_specialOrthogonalGroup_fin_three,
    lieAnnihilator_specialOrthogonalThreeDualEquiv, LieSubalgebra.mem_comap,
    LieEquiv.coe_toLieHom]
  have h := soThreeEquiv_mem_lieAnnihilator_iff
    ((soThreeEquiv ℝ).symm (specialOrthogonalLieAlgebraEquiv (Fin 3) ξ)) m
  rw [LinearEquiv.apply_symm_apply] at h
  -- The vanishing of `ξ_V(m)` is read in the tangent space at `m`, which is `ℝ³`.
  exact h.symm

/-- **The isotropy algebra of a nonzero vector of `ℝ³` is a line**, the infinitesimal rotations
about it. -/
theorem finrank_isotropy_fundamental_specialOrthogonalGroup_fin_three {m : Fin 3 → ℝ}
    (hm : m ≠ 0) :
    finrank ℝ ((InfinitesimalAction.fundamental (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).isotropy m) = 1 := by
  rw [isotropy_fundamental_specialOrthogonalGroup_fin_three,
    finrank_lieAnnihilator_specialOrthogonalThreeDualEquiv hm]

/-- **Only the origin is fixed by every infinitesimal rotation of `ℝ³`.** -/
theorem isotropy_fundamental_specialOrthogonalGroup_fin_three_eq_top_iff {m : Fin 3 → ℝ} :
    (InfinitesimalAction.fundamental (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).isotropy m = ⊤ ↔
      m = 0 := by
  rw [isotropy_fundamental_specialOrthogonalGroup_fin_three,
    lieAnnihilator_specialOrthogonalThreeDualEquiv_eq_top_iff]

/-- **The orbit maps of the rotations of `ℝ³` through nonzero vectors have rank two.** For
`m ≠ 0` the differential of `h ↦ h • m` has rank `dim 𝔰𝔬(3) - dim 𝔰𝔬(3)_m = 3 - 1 = 2` at every
point of `SO(3)`. -/
theorem finrank_range_mfderiv_smul_specialOrthogonalGroup_fin_three {m : Fin 3 → ℝ} (hm : m ≠ 0)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    finrank ℝ (LinearMap.range (mfderiv (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
      𝓘(ℝ, Fin 3 → ℝ) (fun h : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ h • m) g).toLinearMap) =
        2 := by
  have h := finrank_range_mfderiv_smul_const_add_finrank_isotropy
    (I := Matrix.specialUnitaryGroup.model (Fin 3) ℝ) (I' := 𝓘(ℝ, Fin 3 → ℝ)) m g
  rw [finrank_isotropy_fundamental_specialOrthogonalGroup_fin_three hm,
    finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three] at h
  omega

/-! ### The rotations of the unit sphere `S² ⊂ ℝ³` -/

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- **The orbit maps of the rotations of the sphere have rank two.** For every point `x` of the
unit sphere `S²` of `ℝ³`, the differential of `h ↦ h • x` has rank
`dim 𝔰𝔬(3) - dim 𝔰𝔬(3)_x = 3 - 1 = 2` at every point of `SO(3)`. -/
theorem finrank_range_mfderiv_smul_specialOrthogonalGroup_unitSphere
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    finrank ℝ (LinearMap.range (mfderiv (Matrix.specialUnitaryGroup.model (Fin 3) ℝ) (𝓡 2)
      (fun h : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ h • x) g).toLinearMap) = 2 := by
  have hx : ofLp (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    fun h ↦ ne_zero_of_mem_unit_sphere x ((ofLp_eq_zero 2).1 h)
  have h := finrank_range_mfderiv_smul_const_add_finrank_isotropy
    (I := Matrix.specialUnitaryGroup.model (Fin 3) ℝ) (I' := 𝓡 2) x g
  rw [isotropy_fundamental_specialOrthogonalGroup_unitSphere,
    finrank_isotropy_fundamental_specialOrthogonalGroup_fin_three hx,
    finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three] at h
  omega

/-- **The orbit maps of the rotations of the sphere are submersions**: for every point `x` of
`S²`, the differential of `h ↦ h • x` at every point of `SO(3)` is onto the two-dimensional tangent
space of `S²`. -/
theorem surjective_mfderiv_smul_specialOrthogonalGroup_unitSphere
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Function.Surjective (mfderiv (Matrix.specialUnitaryGroup.model (Fin 3) ℝ) (𝓡 2)
      (fun h : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦ h • x) g) := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top]
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_range_mfderiv_smul_specialOrthogonalGroup_unitSphere]
  exact finrank_euclideanSpace_fin.symm

end Three

end TauCeti
