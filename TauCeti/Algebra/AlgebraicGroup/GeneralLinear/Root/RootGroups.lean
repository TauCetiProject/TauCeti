/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Coroot
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Differential
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Differential
import TauCeti.LinearAlgebra.Matrix.Transvection.Opposite

/-!
# The root groups of the general linear group

The elementary matrices `a ↦ 1 + a e_ij`, `i ≠ j`, form a system of root groups for the diagonal
torus of `GL_n` over any commutative ring.

## Main definitions

* `TauCeti.GeneralLinear.rootGroups`: the system of root groups of `GL_n`.

## Main results

* `TauCeti.GeneralLinear.rootGroups_rootPoints`: the root groups of `GL_n` on points.
* `TauCeti.GeneralLinear.rootSubgroupPoints_mul_opposite`: the relation between opposite root
  subgroups of `GL_n`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII,
  Théorème 1.1 and Notations 1.3.
-/

public section

open WithConv TauCeti.AdditiveGroup

universe u v

namespace TauCeti.GeneralLinear

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The opposite root subgroups of `GL_n` satisfy the relation of `SL₂`: if `i ≠ j` and `1 + ab` is
a unit `c`, then `x_ij(a) x_ji(b) = x_ji(b / c) h x_ij(a / c)`, where `h` is the diagonal matrix
with `c` at `i`, `c⁻¹` at `j` and `1` elsewhere. -/
theorem rootSubgroupPoints_mul_opposite {A : Type v} [CommRing A] [Algebra R A]
    {i j : Fin n} (hij : i ≠ j) (a b : A) (c : Aˣ) (hc : (c : A) = 1 + a * b) :
    rootSubgroupPoints (R := R) hij (gaPointsMulEquiv.symm (.ofAdd a)) *
        rootSubgroupPoints hij.symm (gaPointsMulEquiv.symm (.ofAdd b)) =
      rootSubgroupPoints hij.symm (gaPointsMulEquiv.symm (.ofAdd (↑c⁻¹ * b))) *
        diagonalPoint (fun k ↦ c ^ diagonalCoroot.{u} i j (ULift.up k)) *
        rootSubgroupPoints hij (gaPointsMulEquiv.symm (.ofAdd (↑c⁻¹ * a))) := by
  apply (pointsMulEquiv (R := R) (A := A) n).injective
  simp only [map_mul, pointsMulEquiv_diagonalPoint, pointsMulEquiv_rootSubgroupPoints hij,
    pointsMulEquiv_rootSubgroupPoints hij.symm, MulEquiv.apply_symm_apply, toAdd_ofAdd]
  ext1
  simp only [Units.val_mul, coe_transvectionUnit, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  have hi : c ^ diagonalCoroot.{u} i j (ULift.up i) = c := by simp [hij]
  have hj : c ^ diagonalCoroot.{u} i j (ULift.up j) = c⁻¹ := by simp [hij.symm]
  exact Matrix.transvection_mul_transvection_eq_mul_diagonal_mul hij a b c ↑c⁻¹ hc c.mul_inv _
    (congrArg Units.val hi) (congrArg Units.val hj) fun k hki hkj ↦ by simp [hki, hkj]

variable (R)

/-- The system of root groups of `GL_n` for its diagonal torus: `x_ij(a) = 1 + a e_ij`. -/
noncomputable def rootGroups (n : ℕ) :
    (splitMaximalTorus R n).RootGroups (diagonalRootDatum.{u} n) where
  rootHom p := rootSubgroupCoordinateMap (R := R) (N := n) (i := p.val.1.down)
    (j := p.val.2.down) fun h ↦ p.property (ULift.down_injective h)
  rootHom_surjective _ := rootSubgroupCoordinateMap_surjective _
  hasConjugationWeight p := by
    have h := hasConjugationWeight_rootSubgroupCoordinateMap (R := R) (N := n)
      (i := p.val.1.down) (j := p.val.2.down) (fun h ↦ p.property (ULift.down_injective h))
    rw [← ofAdd_diagonalRoot.{u}] at h
    rw [splitMaximalTorus_coordinateMap, diagonalRootDatum_root]
    exact h
  range_sup_iSup_range_eq_top := by
    rw [splitMaximalTorus_coordinateMap, eq_top_iff]
    intro x _
    rw [eq_sum_smul_matrixUnitTangent x]
    refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ Submodule.smul_mem _ _ ?_
    obtain rfl | hij := eq_or_ne i j
    · exact Submodule.mem_sup_left (matrixUnitTangent_self_mem_range_dualCotangentMap i)
    refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem
      (⟨(ULift.up i, ULift.up j), fun h ↦ hij (congrArg ULift.down h)⟩ :
        DiagonalRootIndex.{u} n)
      ⟨(Derivation.cotangentLinearEquiv (R := R) (B := R)).symm
        ((AdditiveGroup.gaTangentLinearEquiv (R := R) (B := R)).symm 1), ?_⟩)
    rw [Derivation.dualCotangentMap_cotangentLinearEquiv_symm]
    exact cotangentDual_rootSubgroup_unit hij
  mapDomain_mul_opposite p A _ _ a b c hc := by
    have hp : p.val.1.down ≠ p.val.2.down := fun h ↦ p.property (ULift.down_injective h)
    have key (q : DiagonalRootIndex.{u} n) (h₁ : q.val.1 = p.val.2) (h₂ : q.val.2 = p.val.1)
        (x : WithConv (AdditiveGroup.coordinateHopfAlgebra R →ₐ[R] A)) :
        (rootSubgroupCoordinateMap (R := R) (N := n) (i := q.val.1.down) (j := q.val.2.down)
          fun h ↦ q.property (ULift.down_injective h)).hom.mapDomain x =
          rootSubgroupPoints hp.symm x := by
      rw [mapDomain_rootSubgroupCoordinateMap]
      -- The two index pairs agree by `h₁` and `h₂`.
      congr
    have h₁ : ((diagonalRootDatum.{u} n).reflectionPerm p p).val.1 = p.val.2 := by simp
    have h₂ : ((diagonalRootDatum.{u} n).reflectionPerm p p).val.2 = p.val.1 := by simp
    rw [key _ h₁ h₂, key _ h₁ h₂, mapDomain_rootSubgroupCoordinateMap,
      mapDomain_rootSubgroupCoordinateMap, corootPoints_splitMaximalTorus]
    exact rootSubgroupPoints_mul_opposite hp a b c hc

/-- The root group of `GL_n` for the root `e_i - e_j` is `a ↦ 1 + a e_ij`. -/
@[simp]
theorem rootGroups_rootHom (n : ℕ) (p : DiagonalRootIndex.{u} n) :
    (rootGroups R n).rootHom p =
      rootSubgroupCoordinateMap (R := R) (N := n) (i := p.val.1.down) (j := p.val.2.down)
        fun h ↦ p.property (ULift.down_injective h) :=
  (rfl)

/-- On points, the root group of `GL_n` for the root `e_i - e_j` sends `a` to `1 + a e_ij`. -/
@[simp]
theorem rootGroups_rootPoints (n : ℕ) (p : DiagonalRootIndex.{u} n) {A : Type v} [CommRing A]
    [Algebra R A] (a : A) :
    (rootGroups R n).rootPoints p (.ofAdd a) =
      rootSubgroupPoints (fun h ↦ p.property (ULift.down_injective h))
        (gaPointsMulEquiv.symm (.ofAdd a)) := by
  rw [SplitMaximalTorus.RootGroups.rootPoints_ofAdd, rootGroups_rootHom,
    mapDomain_rootSubgroupCoordinateMap]

end TauCeti.GeneralLinear
