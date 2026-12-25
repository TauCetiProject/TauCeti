/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.Algebra.Module.ZLattice.Quotient.LinearAction
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# The integral linear action on the first homology of a real torus

The identification of first integral homology with the period lattice gives a homology
basis from any lattice basis. The smooth action of an invertible integral matrix on the
torus induces the same matrix on first homology in that basis. Every integral first
homology automorphism is therefore induced by a pointed smooth diffeomorphism.

## Main declarations

* `Module.Basis.singularHomologyMap_torusLinearDiffeomorphHom_basis` computes the action
  on each basis class.
* `Module.Basis.exists_torusLinearDiffeomorphHom_singularHomologyMap_eq` realizes an
  arbitrary first homology automorphism by an invertible integral matrix.
-/

public section

noncomputable section

open Matrix TauCeti
open scoped Manifold ContDiff

namespace Module.Basis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L)

/-- The action on each first homology basis class is given by the corresponding column
of the integral matrix. -/
@[simp]
theorem singularHomologyMap_torusLinearDiffeomorphHom_basis (A : GL ι ℤ) (i : ι) :
    ContinuousMap.singularHomologyMap ℤ 1
        (b.torusLinearDiffeomorphHom A).val.toHomeomorph.toContinuousMap
        (L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm (b i)) =
      ∑ j, A j i • L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm (b j) := by
  let e := L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
  let f := (b.torusLinearLift A).toLinearMap.toAddMonoidHom
  let φ := (b.torusLinearDiffeomorphHom A).val.toHomeomorph.toContinuousMap
  have hf : Continuous f := (b.torusLinearLift A).toContinuousLinearEquiv.continuous
  have hφ (z : E) : φ (_root_.Quotient.mk _ z) = _root_.Quotient.mk _ (f z) :=
    b.torusLinearDiffeomorphHom_mk A z
  calc
    _ = e.symm (∑ j, A j i • b j) := by
      have hcolumn : f (b i : E) = L.subtype (∑ j, A j i • b j) := by
        simpa only [f, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
          map_sum, map_zsmul, Submodule.subtype_apply, Int.cast_smul_eq_zsmul] using
          b.torusLinearLift_apply_basis A i
      exact (L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv_symm_singularHomologyMap
        L.toAddSubgroup f hf φ hφ (b i)).trans (congrArg e.symm (Subtype.ext hcolumn))
    _ = _ := by simp only [e, map_sum, map_zsmul]

/-- Every first integral homology automorphism of the torus is induced by the action of some
invertible integral matrix in the chosen lattice basis. -/
theorem exists_torusLinearDiffeomorphHom_singularHomologyMap_eq
    (e : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology 1 ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L E))).homology 1) :
    ∃ A : GL ι ℤ,
      ContinuousMap.singularHomologyMap ℤ 1
        (b.torusLinearDiffeomorphHom A).val.toHomeomorph.toContinuousMap = e.toLinearMap := by
  let c := b.map L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv.symm
  refine ⟨c.toGL e, c.ext fun i ↦ ?_⟩
  have h := Matrix.toLin_self c c (LinearMap.toMatrix c c e.toLinearMap) i
  rw [Matrix.toLin_toMatrix, ← c.coe_toGL e] at h
  rw [h]
  calc
    _ = ∑ j, (c.toGL e) j i • c j := by
      simpa only [c, Basis.map_apply] using
        b.singularHomologyMap_torusLinearDiffeomorphHom_basis (c.toGL e) i
    _ = _ := Finset.sum_congr rfl fun j _ ↦ (int_smul_eq_zsmul _ _ _).symm

end Module.Basis
