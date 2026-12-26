/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.NumberTheory.Bianchi.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# The general linear Bianchi homomorphism

`bianchiGLMap` takes a matrix over an embedded field `K` to its class in `PSL(2, ℂ)`
without choosing a square root of the determinant. On determinant-one matrices it sends
each matrix to the projective class of its image in `SL(2, ℂ)`, and on integral special
linear matrices it agrees with `bianchiMap`.
-/

public section

open Matrix NumberField
open scoped MatrixGroups

namespace TauCeti

variable {K : Type*} [Field K] (ι : K →+* ℂ)

/-- The projective action homomorphism `GL₂(K) → PSL₂(ℂ)` for the embedding `ι`. -/
noncomputable def bianchiGLMap : GL (Fin 2) K →* PSL(2, ℂ) :=
  ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed.toMonoidHom.comp
    ((ProjGenLinGroup.map ι).comp ProjGenLinGroup.mk)

/-- The image in `PSL₂(ℂ)` is the projective class of the entrywise complex matrix. -/
theorem bianchiGLMap_apply (g : GL (Fin 2) K) :
    bianchiGLMap ι g = ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed
      (ProjGenLinGroup.mk (GeneralLinearGroup.map ι g)) := by
  rw [bianchiGLMap, MonoidHom.comp_apply, MonoidHom.comp_apply, ProjGenLinGroup.map_mk,
    MulEquiv.coe_toMonoidHom]

/-- Exactly the scalar matrices act trivially. -/
@[simp]
theorem ker_bianchiGLMap : (bianchiGLMap ι).ker = Subgroup.center (GL (Fin 2) K) := by
  rw [bianchiGLMap, MonoidHom.ker_comp_of_injective _ _
    ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed.injective,
    MonoidHom.ker_comp_of_injective _ _ (ProjGenLinGroup.map_injective ι.injective),
    ProjGenLinGroup.ker_mk]

/-- Restricting the general linear map to determinant-one matrices sends each matrix to the
projective class of its image in `SL₂(ℂ)`. -/
@[simp]
theorem bianchiGLMap_toGL (g : SL(2, K)) :
    bianchiGLMap ι (SpecialLinearGroup.toGL g) = (SpecialLinearGroup.map ι g : PSL(2, ℂ)) := by
  rw [bianchiGLMap_apply, ← MulEquiv.eq_symm_apply,
    ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed_symm_apply,
    ProjectiveSpecialLinearGroup.toPGL_mk, SpecialLinearGroup.toGL_map]

/-- Restricting the general linear map to integral determinant-one matrices recovers the
Bianchi homomorphism. -/
@[simp]
theorem bianchiGLMap_map_toGL (g : SL(2, 𝓞 K)) :
    bianchiGLMap ι (GeneralLinearGroup.map (algebraMap (𝓞 K) K) (SpecialLinearGroup.toGL g)) =
      bianchiMap K ι g := by
  rw [← SpecialLinearGroup.toGL_map, bianchiGLMap_toGL, bianchiMap_apply, ← MonoidHom.comp_apply,
    SpecialLinearGroup.map_comp_map]

end TauCeti
