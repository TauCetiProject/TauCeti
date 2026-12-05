/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.InformationTheory.Coding.Elementary.Basic

/-!
# The Euclidean tangent space of the probability simplex

For a finite index type `ι`, the tangent space of the probability simplex on `ι` is the kernel
of the coordinate sum, with the Euclidean structure induced from the coordinate space. Its
vectors are those of `TauCeti.singleParityCheckCode ℝ ι`. A permutation `σ` of `ι` permutes the
coordinates of this space by a linear isometry equivalence (`TauCeti.permSimplexTangent σ`).
-/

public noncomputable section

open Module

namespace TauCeti

variable (ι : Type*) [Fintype ι]

/-- The sum-zero hyperplane with the Euclidean structure of the coordinate space. -/
def simplexTangent : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (singleParityCheckCode ℝ ι).comap (EuclideanSpace.equiv ι ℝ).toLinearMap

variable {ι} in
@[simp]
theorem mem_simplexTangent {z : EuclideanSpace ℝ ι} :
    z ∈ simplexTangent ι ↔ ∑ i, z i = 0 :=
  mem_singleParityCheckCode ℝ ι

/-- The simplex tangent hyperplane has dimension one less than the number of coordinates. -/
theorem finrank_simplexTangent :
    finrank ℝ (simplexTangent ι) = Fintype.card ι - 1 := by
  rw [simplexTangent, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    finrank_singleParityCheckCode]

variable {ι} in
/-- With at least three coordinates, the simplex tangent hyperplane has dimension at least two. -/
theorem two_le_finrank_simplexTangent (h : 3 ≤ Fintype.card ι) :
    2 ≤ finrank ℝ (simplexTangent ι) := by
  rw [finrank_simplexTangent]
  omega

variable {ι}

/-- The permutation of coordinates `z ↦ z ∘ σ⁻¹` by a permutation `σ` of the labels, as a linear
isometry equivalence of the simplex tangent space `simplexTangent ι`: Mathlib's coordinate
permutation `LinearIsometryEquiv.piLpCongrLeft` restricted to the sum-zero hyperplane, which it
maps onto itself. -/
def permSimplexTangent (σ : Equiv.Perm ι) : simplexTangent ι ≃ₗᵢ[ℝ] simplexTangent ι :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).submoduleMap (simplexTangent ι)).trans
    (LinearIsometryEquiv.ofEq _ _ <| by
      ext z
      simp [Submodule.mem_map_equiv, Equiv.sum_comp])

/-- As a vector of the coordinate space, the permuted vector is the image of `z` under Mathlib's
coordinate permutation `LinearIsometryEquiv.piLpCongrLeft`. Not `@[simp]`: the coordinate form
`permSimplexTangent_apply` is the simp normal form. -/
theorem coe_permSimplexTangent (σ : Equiv.Perm ι) (z : simplexTangent ι) :
    (permSimplexTangent σ z : EuclideanSpace ℝ ι) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ (z : EuclideanSpace ℝ ι) := by
  -- The body of `permSimplexTangent` is not exposed, so this unfolds it inside the module
  -- rather than as a term-mode `rfl` lemma that importers would have to check.
  rfl

/-- The coordinates of the permuted vector: `(σ · z)_k = z_{σ⁻¹ k}`. -/
@[simp]
theorem permSimplexTangent_apply (σ : Equiv.Perm ι) (z : simplexTangent ι) (k : ι) :
    (permSimplexTangent σ z).val k = z.val (σ.symm k) := by
  rw [coe_permSimplexTangent, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- The inverse of the permutation isometry of `σ` is the permutation isometry of `σ⁻¹`. -/
@[simp]
theorem permSimplexTangent_symm (σ : Equiv.Perm ι) :
    (permSimplexTangent σ).symm = permSimplexTangent σ.symm :=
  LinearIsometryEquiv.ext fun z => (permSimplexTangent σ).injective <| by
    ext k
    simp

/-- The identity permutation acts as the identity isometry. -/
@[simp]
theorem permSimplexTangent_refl :
    permSimplexTangent (Equiv.refl ι) = LinearIsometryEquiv.refl ℝ (simplexTangent ι) :=
  LinearIsometryEquiv.ext fun z => by
    ext k
    simp

/-- Permuting by `σ` and then by `τ` is permuting by the composite `σ.trans τ`. -/
theorem permSimplexTangent_trans (σ τ : Equiv.Perm ι) :
    permSimplexTangent (σ.trans τ) = (permSimplexTangent σ).trans (permSimplexTangent τ) :=
  LinearIsometryEquiv.ext fun z => by
    ext k
    simp

end TauCeti
