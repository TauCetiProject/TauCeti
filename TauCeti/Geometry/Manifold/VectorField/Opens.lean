/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# The Lie bracket of vector fields restricted to an open subset

Let `U` be an open subset of a manifold `M`. A vector field `X` on `M` restricts to the vector
field `X|_U : y ↦ X y` on `U`, read through the canonical identification
`TauCeti.Manifold.tangentSpaceOpenEquiv` of the tangent spaces of `U` and `M`. The Lie bracket is
local, so restriction commutes with it: `[X|_U, Y|_U] = [X, Y]|_U` at every point of `U` where `X`
and `Y` are `C¹` (`TauCeti.Manifold.mlieBracket_restrictOpen_vectorField`).

This is the naturality of the Lie bracket (`TauCeti.mfderiv_mlieBracket_of_eventually_related`)
for the inclusion `U → M`, whose differential is the identity of the common tangent space. So
restriction of smooth vector fields, as sections of the tangent Lie algebroids of `M` and `U`, is a
morphism of Lie algebras (`TopologicalSpace.Opens.restrictVectorFieldLieHom`). This is what lets
constructions defined from Lie brackets, such as the vector fields preserving a distribution, be
restricted to open subsets.

## Main definitions

* `TopologicalSpace.Opens.restrictVectorFieldLieHom`: restriction of smooth vector fields to an
  open subset, as a morphism of Lie algebras.

## Main results

* `TauCeti.Manifold.mlieBracket_restrictOpen_vectorField`: `[X|_U, Y|_U] = [X, Y]|_U`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013), Chapter 8
  (restrictions of vector fields and naturality of the Lie bracket).
-/

public section

open TopologicalSpace VectorField
open scoped Manifold ContDiff Topology

namespace TauCeti.Manifold

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (minSmoothness 𝕜 2) M]

/-- **Restriction to an open subset commutes with the Lie bracket.** For vector fields `X` and `Y`
on `M` which are `C¹` at a point `x` of an open subset `U`, the Lie bracket of their restrictions
to `U` at `x` is the Lie bracket of `X` and `Y` at `x`, read in the tangent space of `U`. -/
theorem mlieBracket_restrictOpen_vectorField {X Y : Π x : M, TangentSpace I x} {U : Opens M}
    {x : U} (hX : ContMDiffAt I I.tangent 1 (T% X) (x : M))
    (hY : ContMDiffAt I I.tangent 1 (T% Y) (x : M)) :
    mlieBracket I (fun y : U ↦ (tangentSpaceOpenEquiv (I := I) y).symm (X y))
        (fun y : U ↦ (tangentSpaceOpenEquiv (I := I) y).symm (Y y)) x =
      (tangentSpaceOpenEquiv (I := I) x).symm (mlieBracket I X Y x) := by
  have : IsManifold I 1 M :=
    .of_le ((show (1 : ℕ∞ω) ≤ 2 by norm_num).trans (le_minSmoothness (𝕜 := 𝕜)))
  -- The differential of the inclusion is injective, and it relates each restriction to its field.
  refine mfderiv_subtype_val_injective x ((mfderiv_mlieBracket_of_eventually_related
    (contMDiff_subtypeVal (n := minSmoothness 𝕜 2) x) le_rfl
    ((contMDiffAt_restrictOpen_vectorField hX).mdifferentiableAt one_ne_zero)
    ((contMDiffAt_restrictOpen_vectorField hY).mdifferentiableAt one_ne_zero)
    (hX.mdifferentiableAt one_ne_zero) (hY.mdifferentiableAt one_ne_zero)
    (.of_forall fun z ↦ ?_) (.of_forall fun z ↦ ?_)).trans ?_) <;>
  rw [mfderiv_subtype_val_apply, tangentSpaceOpenEquiv_symm_apply]

end TauCeti.Manifold

namespace TopologicalSpace.Opens

open TauCeti TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (U : Opens M)

/-- **Restriction of smooth vector fields to an open subset is a morphism of Lie algebras.** It
sends a smooth vector field `X` on `M`, as a section of the tangent Lie algebroid of `M`, to its
restriction `X|_U : y ↦ X y` (`TopologicalSpace.Opens.restrictVectorField`), a section of the
tangent Lie algebroid of `U`; restriction commutes with the Lie bracket. -/
noncomputable def restrictVectorFieldLieHom :
    (LieAlgebroid.tangent I M).Sections →ₗ⁅ℝ⁆ (LieAlgebroid.tangent I U).Sections where
  toFun X := (LieAlgebroid.tangent I U).sectionsEquiv.symm
    (U.restrictVectorField ((LieAlgebroid.tangent I M).sectionsEquiv X))
  map_add' X Y := by simp only [map_add]
  map_smul' c X := by
    rw [RingHom.id_apply, LinearMapClass.map_smul_of_tower (LieAlgebroid.tangent I M).sectionsEquiv,
      map_smul, LinearMapClass.map_smul_of_tower (LieAlgebroid.tangent I U).sectionsEquiv.symm]
  map_lie' {X Y} := by
    have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
    apply (LieAlgebroid.tangent I U).sectionsEquiv.injective
    ext x
    have hres (Z : (LieAlgebroid.tangent I M).Sections) :
        ⇑(U.restrictVectorField ((LieAlgebroid.tangent I M).sectionsEquiv Z)) =
          fun y : U ↦ (tangentSpaceOpenEquiv (I := I) y).symm
            ((LieAlgebroid.tangent I M).sectionsEquiv Z y) :=
      funext (restrictVectorField_apply U _)
    rw [LieAlgebroid.coe_tangent_sectionsEquiv_lie, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, restrictVectorField_apply,
      LieAlgebroid.coe_tangent_sectionsEquiv_lie, hres, hres]
    exact (mlieBracket_restrictOpen_vectorField
      (((LieAlgebroid.tangent I M).sectionsEquiv X).contMDiff.of_le (by simp) _)
      (((LieAlgebroid.tangent I M).sectionsEquiv Y).contMDiff.of_le (by simp) _)).symm

/-- The restriction of a smooth vector field to an open subset `U` takes the value of the field at
each point of `U`. -/
@[simp]
theorem sectionsEquiv_restrictVectorFieldLieHom_apply (X : (LieAlgebroid.tangent I M).Sections)
    (x : U) :
    (LieAlgebroid.tangent I U).sectionsEquiv (U.restrictVectorFieldLieHom X) x =
      (tangentSpaceOpenEquiv (I := I) x).symm ((LieAlgebroid.tangent I M).sectionsEquiv X x) := by
  simp only [restrictVectorFieldLieHom, LieHom.coe_mk, LinearEquiv.apply_symm_apply,
    restrictVectorField_apply]

end TopologicalSpace.Opens
