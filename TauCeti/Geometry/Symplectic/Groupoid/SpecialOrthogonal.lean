/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Groupoid.Reduction
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Cotangent.SpecialOrthogonal
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Groupoid reduction of `T*ℝ³` by the rotations at a nonzero angular momentum

The rotation group `SO(3)` acts on `T*ℝ³` by the cotangent lift of its action on `ℝ³`, with the
angular momentum `μ(q, p) = ν_(q ⨯₃ p)` as coadjoint-equivariant moment map
(`TauCeti.CotangentBundle.momentMap_specialOrthogonalGroup_eq`), so the cotangent groupoid
`T*SO(3) ⇉ 𝔰𝔬(3)*`, the action groupoid of the coadjoint action, acts on `T*ℝ³` along `μ`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isLieGroupoidAction`). This file works out
groupoid reduction of this action at a value `c = ν_ℓ` with `ℓ ≠ 0`, a value that is not fixed by
the coadjoint action.

* **The isotropy is the group of rotations about `ℓ`.** The labels of the arrows of the cotangent
  groupoid from `ν_ℓ` to itself are exactly the rotations `g` with `g ℓ = ℓ`
  (`TauCeti.CotangentGroupoid.range_isotropy_label_objOf_specialOrthogonalThreeDualEquiv`). It is
  this group, not `SO(3)`, that acts on the fibre of the anchor over `ν_ℓ`, the level
  `μ⁻¹(ν_ℓ)`.
* **The level is not invariant under the whole group.** Every level is nonempty
  (`TauCeti.CotangentBundle.momentMap_specialOrthogonalGroup_surjective`), and every point of a
  level of nonzero angular momentum leaves the level under some rotation
  (`TauCeti.CotangentBundle.exists_momentMap_specialOrthogonalGroup_smul_ne`). So the naive
  quotient of `μ⁻¹(ν_ℓ)` by `SO(3)` is not defined.
* **The groupoid reduced space is a surface.** The groupoid reduced space `Z_c / Γ_c` is
  diffeomorphic to the Marsden–Weinstein–Meyer reduced space `μ⁻¹(c) / G_c`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isotropyQuotientDiffeomorphOrbitRelQuotient`),
  so their model spaces have the same dimension
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finrank_quotientModelSpace_isotropy_eq`), and the
  latter has dimension `6 - 3 - 1 = 2`
  (`TauCeti.CotangentBundle.finrank_quotientModelSpace_specialOrthogonalGroup`). So the model space
  of the groupoid reduced space has dimension `2`
  (`TauCeti.CotangentBundle.finrank_quotientModelSpace_isotropy_specialOrthogonalGroup`), and the
  anchor of the cotangent groupoid has rank `2` at `c`
  (`TauCeti.CotangentBundle.anchorRank_objOf_specialOrthogonalGroup`), the dimension of the
  coadjoint orbit of `c`, a sphere of radius `|ℓ|`
  (`TauCeti.CotangentBundle.range_coadjointRepresentation_momentMap_specialOrthogonalGroup`).

## References

* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 11.4 and 12.1 (the angular momentum as the momentum
  map of cotangent-lifted rotations).
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator TauCeti.ActionGroupoid

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField

namespace TauCeti

/-- The rotation group `SO(3)`. -/
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The model of the rotation group `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The Lie algebra of the rotation group `SO(3)`. -/
local notation "𝔰𝔬₃" => GroupLieAlgebra I₃ SO₃

/-- The model vector space of the rotation group `SO(3)`. -/
local notation "E₃" => LieSubalgebra.toSubmodule (Lie.lieSubalgebraOfSubgroup
  (I := 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)) (GLSpecialUnitary (Fin 3) ℝ))

namespace CotangentGroupoid

/-- **The isotropy of the cotangent groupoid of `SO(3)` at `ν_m` is the group of rotations about
`m`**: the labels of the arrows of `T*SO(3) ⇉ 𝔰𝔬(3)*` from `ν_m` to itself are exactly the
rotations `g` with `g m = m`. -/
theorem range_isotropy_label_objOf_specialOrthogonalThreeDualEquiv (m : Fin 3 → ℝ) :
    Set.range (fun a : Isotropy (ActionCategory SO₃ (Lie.CoadjointModule I₃ SO₃))
        (objOf I₃ SO₃ (specialOrthogonalThreeDualEquiv m)) ↦ a.arrow.hom.hom) =
      {g : SO₃ | (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = m} := by
  rw [range_isotropy_label_objOf]
  ext g
  exact mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff

end CotangentGroupoid

namespace CotangentBundle

/-- The cotangent bundle `T*ℝ³`. -/
local notation "T*ℝ³" => CotangentBundle 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)

/-- **A level of nonzero angular momentum is not invariant under the rotations**: every point `z`
with `μ(z) ≠ 0` is carried off its level by some rotation. So the level `μ⁻¹(c)` of a nonzero
value `c` is not `SO(3)`-invariant, and only the stabilizer of `c` acts on it. By coadjoint
equivariance, a rotation keeping `z` on its level fixes `μ(z)`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.mem_stabilizer_coadjointRepresentation_of_apply_eq`),
and a half-turn about an axis orthogonal to the angular momentum does not. -/
theorem exists_momentMap_specialOrthogonalGroup_smul_ne {z : T*ℝ³} (hz : momentMap I₃ SO₃ z ≠ 0) :
    ∃ g : SO₃, momentMap I₃ SO₃ (g • z) ≠ momentMap I₃ SO₃ z := by
  have h : (symplecticForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).IsEquivariantMomentMap
      (momentMap I₃ SO₃) := isEquivariantMomentMap_momentMap
  obtain ⟨ℓ, hμ⟩ : ∃ ℓ, momentMap I₃ SO₃ z = specialOrthogonalThreeDualEquiv ℓ :=
    ⟨_, momentMap_specialOrthogonalGroup_eq z⟩
  have hℓ : ℓ ≠ 0 := fun h0 ↦ hz (by rw [hμ, h0, map_zero])
  obtain ⟨g, -, hg⟩ :=
    TauCeti.Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg (by simp) ℓ
  refine ⟨g, fun hgz ↦ hℓ (self_eq_neg.1 ?_)⟩
  have hmem := h.mem_stabilizer_coadjointRepresentation_of_apply_eq rfl hgz
  rw [hμ, mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff, hg] at hmem
  exact hmem.symm

/-- **The groupoid reduced space of a nonzero value is a surface.** For a nonzero value `c` of
the angular momentum, the reduced space `Z_c / Γ_c` of the action of the cotangent groupoid of
`SO(3)` on `T*ℝ³`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.isManifold_isotropyQuotient`) is modelled on a
space of dimension `2`, the dimension of the Marsden–Weinstein–Meyer reduced space
`μ⁻¹(c) / G_c` to which it is diffeomorphic. -/
theorem finrank_quotientModelSpace_isotropy_specialOrthogonalGroup {c : Module.Dual ℝ 𝔰𝔬₃}
    (hc : c ≠ 0) :
    finrank ℝ (ProperSMul.QuotientModelSpace
        (Fin (finrank ℝ (Fin (finrank ℝ (E₃ × Lie.CoadjointModule I₃ SO₃) -
          finrank ℝ (Lie.CoadjointModule I₃ SO₃)) → ℝ) -
            IsLieGroupoid.anchorRank 𝓘(ℝ, Lie.CoadjointModule I₃ SO₃)
              ((I₃).prod 𝓘(ℝ, Lie.CoadjointModule I₃ SO₃)) (CotangentGroupoid.objOf I₃ SO₃ c)) → ℝ)
        (Fin (finrank ℝ ((Fin 3 → ℝ) × ((Fin 3 → ℝ) →L[ℝ] ℝ)) -
          finrank ℝ (Lie.CoadjointModule I₃ SO₃)) → ℝ)) = 2 := by
  have h : (symplecticForm 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ)).IsEquivariantMomentMap
      (momentMap I₃ SO₃) := isEquivariantMomentMap_momentMap
  have : ContinuousSMul SO₃ T*ℝ³ := ContMDiffSMul.continuousSMul (I := I₃)
    (I' := 𝓘(ℝ, Fin 3 → ℝ).prod 𝓘(ℝ, (Fin 3 → ℝ) →L[ℝ] ℝ)) ∞
  have : ProperSMul SO₃ T*ℝ³ := properSMul_of_compactSpace _ _
  have := isCancelSMul_levelSubMulAction_specialOrthogonalGroup h hc
  have hreg := forall_differential_surjective_momentMap_specialOrthogonalGroup h hc
  let _ : T2Space SO₃ := (I₃).t2Space_of_lieGroup ∞
  obtain ⟨d⟩ := Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
    (I := I₃) (Lie.isClosed_stabilizer_coadjointRepresentation I₃ c)
  obtain ⟨z, hz⟩ := momentMap_specialOrthogonalGroup_surjective c
  let z' : h.levelSubMulAction c := ⟨z, h.mem_levelSubMulAction.2 hz⟩
  exact (h.finrank_quotientModelSpace_isotropy_eq hreg rfl d z').trans
    (finrank_quotientModelSpace_specialOrthogonalGroup h hc rfl d z')

/-- **The anchor of the cotangent groupoid of `SO(3)` has rank two at a nonzero value**: the
groupoid orbit of a nonzero `c ∈ 𝔰𝔬(3)*`, the coadjoint orbit of `c`, which is a sphere
(`TauCeti.CotangentBundle.range_coadjointRepresentation_momentMap_specialOrthogonalGroup`), is
two-dimensional. -/
theorem anchorRank_objOf_specialOrthogonalGroup {c : Module.Dual ℝ 𝔰𝔬₃} (hc : c ≠ 0) :
    IsLieGroupoid.anchorRank 𝓘(ℝ, Lie.CoadjointModule I₃ SO₃)
      ((I₃).prod 𝓘(ℝ, Lie.CoadjointModule I₃ SO₃)) (CotangentGroupoid.objOf I₃ SO₃ c) = 2 := by
  have h := finrank_quotientModelSpace_isotropy_specialOrthogonalGroup hc
  have h3 : finrank ℝ E₃ = 3 := finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three
  have hC : finrank ℝ (Lie.CoadjointModule I₃ SO₃) = 3 :=
    ContinuousLinearMap.dual_finrank_eq.trans h3
  have h6 : finrank ℝ ((Fin 3 → ℝ) →L[ℝ] ℝ) = 3 := by simp [ContinuousLinearMap.dual_finrank_eq]
  simp only [ProperSMul.finrank_quotientModelSpace, finrank_fin_fun, finrank_prod, h3, hC, h6] at h
  omega

end CotangentBundle

end TauCeti
