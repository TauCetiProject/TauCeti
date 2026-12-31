/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Algebra.Lie.SkewAdjoint.Decomposition
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Lie.Exponential.Unitary

/-!
# Infinitesimal stabilizers of vectors and sets

Exponential lines describe the Lie algebra of the stabilizer of a set. In a real Hilbert space,
when the stabilizer of a vector consists exactly of the isometries in the group, the generators
annihilating that vector are precisely the skew-adjoint ones. In finite dimension this identifies
the kernel of evaluation in the Lie algebra.
-/

public section

noncomputable section

open scoped Pointwise Manifold ContDiff
open Manifold MulAction NormedSpace TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Set

variable {V : Type*} [NormedAddCommGroup V] {C : Set V}

section Normed

variable [NormedSpace ℝ V] [CompleteSpace V]

/-- Infinitesimal symmetries are precisely the generators of exponential lines
whose images of the set equal the set for all real times. -/
theorem mem_linearLieAlgebra_stabilizer_iff {X : V →L[ℝ] V} :
    X ∈ (stabilizer (V →L[ℝ] V)ˣ C).linearLieAlgebra ↔
      ∀ t : ℝ, (exp (t • X) : V →L[ℝ] V) '' C = C := by
  rw [Subgroup.mem_linearLieAlgebra_iff]
  refine forall_congr' fun t ↦ ?_
  rw [mem_stabilizer_iff, ← image_smul]
  simp only [Units.smul_def, ContinuousLinearMap.smul_def, expUnit_coe]

/-- Positive dilation invariance puts the identity in the infinitesimal stabilizer. -/
theorem one_mem_linearLieAlgebra_stabilizer
    (hC : ∀ t : ℝ, 0 < t → ∀ x ∈ C, t • x ∈ C) :
    1 ∈ (stabilizer (V →L[ℝ] V)ˣ C).linearLieAlgebra := by
  rw [mem_linearLieAlgebra_stabilizer_iff]
  intro t
  rw [exp_real_smul_one]
  have hs (a : ℝ) (ha : 0 < a) : a • C ⊆ C :=
    smul_set_subset_iff.mpr fun x hx ↦ hC a ha x hx
  exact Set.Subset.antisymm (hs _ (Real.exp_pos t))
    ((subset_smul_set_iff₀ (Real.exp_pos t).ne').mpr (hs _ (inv_pos.mpr (Real.exp_pos t))))

end Normed

end Set

namespace Subgroup

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : Subgroup (V →L[ℝ] V)ˣ} {e : V} {X : V →L[ℝ] V}

/-! ### The kernel of evaluation -/

section Complete

variable [CompleteSpace V]

/-- A skew-adjoint infinitesimal automorphism vanishes at any common fixed point of
the orthogonal elements. -/
theorem apply_eq_zero_of_mem_linearLieAlgebra_of_star_eq_neg
    (hfix : ∀ g ∈ G, Isometry (g : V →L[ℝ] V) → (g : V →L[ℝ] V) e = e)
    (hX : X ∈ G.linearLieAlgebra) (hs : star X = -X) : X e = 0 := by
  have h : (fun t : ℝ ↦ exp (t • X) e) = fun _ ↦ e := by
    funext t
    have hg := mem_linearLieAlgebra_iff.mp hX t
    have hu := (forall_exp_smul_mem_unitary_iff_mem_skewAdjoint X).mpr
      (skewAdjoint.mem_iff.mpr hs) t
    have hf := hfix _ hg
    rw [expUnit_coe, ContinuousLinearMap.isometry_iff_adjoint_comp_self] at hf
    apply hf
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using hu.1
  have hd := X.hasDerivAt_exp_smul_apply 0 e
  rw [h, zero_smul, exp_zero, one_apply_eq_self] at hd
  exact hd.unique (hasDerivAt_const 0 e)

/-- If every group element fixing the point is orthogonal, the infinitesimal
stabilizer is skew-adjoint. -/
theorem star_eq_neg_of_mem_linearLieAlgebra_of_apply_eq_zero
    (hstab : ∀ g ∈ G, (g : V →L[ℝ] V) e = e → Isometry (g : V →L[ℝ] V))
    (hX : X ∈ G.linearLieAlgebra) (h : X e = 0) : star X = -X := by
  rw [← skewAdjoint.mem_iff, ← forall_exp_smul_mem_unitary_iff_mem_skewAdjoint]
  intro t
  have hg := mem_linearLieAlgebra_iff.mp hX t
  have hu := (expUnit (t • X)).isUnit.mem_unitary_iff_star_mul_self
  have hs := hstab _ hg
  rw [expUnit_coe, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] at hu
  rw [expUnit_coe, ContinuousLinearMap.isometry_iff_adjoint_comp_self] at hs
  exact hu.mpr (hs (ContinuousLinearMap.exp_apply_of_apply_eq_zero (B := t • X) (by simp [h])))

/-- If the isometries in the group are exactly the elements fixing `e`, a generator
is skew-adjoint exactly when it annihilates `e`. -/
theorem star_eq_neg_iff_apply_eq_zero_of_isometry
    (hstab : ∀ g ∈ G, (g : V →L[ℝ] V) e = e ↔ Isometry (g : V →L[ℝ] V))
    (hX : X ∈ G.linearLieAlgebra) : star X = -X ↔ X e = 0 :=
  ⟨apply_eq_zero_of_mem_linearLieAlgebra_of_star_eq_neg (fun g hg ↦ (hstab g hg).mpr) hX,
    star_eq_neg_of_mem_linearLieAlgebra_of_apply_eq_zero (fun g hg ↦ (hstab g hg).mp) hX⟩

end Complete

variable [FiniteDimensional ℝ V]

local notation "𝔤" => Subgroup.linearLieSubalgebra G
local notation "𝔨" => LieSubalgebra.skewAdjointSubalgebra 𝔤
local notation "𝔭" => LieSubalgebra.selfAdjointSubmodule 𝔤

/-- A skew-adjoint infinitesimal automorphism vanishes at any common fixed point of
the orthogonal elements. -/
theorem apply_eq_zero_of_mem_skewAdjointSubalgebra
    (hfix : ∀ g ∈ G, Isometry (g : V →L[ℝ] V) → (g : V →L[ℝ] V) e = e)
    (hX : X ∈ 𝔨) : X e = 0 := by
  rw [LieSubalgebra.mem_skewAdjointSubalgebra] at hX
  exact apply_eq_zero_of_mem_linearLieAlgebra_of_star_eq_neg hfix
    (mem_linearLieSubalgebra_iff.mp hX.1) hX.2

/-- If every group element fixing the point is orthogonal, the infinitesimal
stabilizer is skew-adjoint. -/
theorem mem_skewAdjointSubalgebra_of_apply_eq_zero
    (hstab : ∀ g ∈ G, (g : V →L[ℝ] V) e = e → Isometry (g : V →L[ℝ] V))
    (hX : X ∈ 𝔤) (h : X e = 0) : X ∈ 𝔨 :=
  LieSubalgebra.mem_skewAdjointSubalgebra.mpr
    ⟨hX, star_eq_neg_of_mem_linearLieAlgebra_of_apply_eq_zero hstab
      (mem_linearLieSubalgebra_iff.mp hX) h⟩

/-- When the stabilizer of the base point is the orthogonal subgroup, its Lie algebra
is the kernel of evaluation. This requires no regularity of the group. -/
theorem mem_skewAdjointSubalgebra_iff_apply_eq_zero_of_isometry
    (hstab : ∀ g ∈ G, (g : V →L[ℝ] V) e = e ↔ Isometry (g : V →L[ℝ] V))
    (hX : X ∈ 𝔤) : X ∈ 𝔨 ↔ X e = 0 := by
  rw [LieSubalgebra.mem_skewAdjointSubalgebra, and_iff_right hX]
  exact star_eq_neg_iff_apply_eq_zero_of_isometry hstab (mem_linearLieSubalgebra_iff.mp hX)

/-- If every element of the group fixing `e` is an isometry, then evaluation at `e` is injective on
the self-adjoint part of the Lie algebra. -/
theorem injective_eval_selfAdjointSubmodule_of_isometry
    (hstab : ∀ g ∈ G, (g : V →L[ℝ] V) e = e → Isometry (g : V →L[ℝ] V)) :
    Function.Injective
      ((ContinuousLinearMap.apply ℝ V e).toLinearMap.domRestrict 𝔭) := by
  rw [injective_iff_map_eq_zero]
  intro P hP
  rw [LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.apply_apply] at hP
  exact Subtype.ext (Submodule.disjoint_def.mp
    (𝔤).disjoint_skewAdjointSubalgebra_selfAdjointSubmodule _
    (mem_skewAdjointSubalgebra_of_apply_eq_zero hstab
      (LieSubalgebra.mem_selfAdjointSubmodule.mp P.property).1 hP)
    P.property)

end Subgroup
