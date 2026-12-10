/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Preserving.LieSubalgebra
public import TauCeti.Geometry.Manifold.VectorField.Opens

/-!
# Restricting vector fields that preserve a distribution to an open subset

Let `D` be a distribution on a manifold `M` and `U` an open subset of `M`, with inclusion
`ι : U → M`. The restriction of `D` to `U` is its pullback `D|_U : x ↦ (dι_x)⁻¹ (D x)`, which is
`D x` read in the tangent space of `U`. A vector field `X` preserving `D` and `C¹` on `U`
(`TauCeti.PreservesDistribution`) restricts to a vector field `X|_U` preserving `D|_U`
(`TauCeti.PreservesDistribution.comap_mfderiv_subtypeVal`).

The test fields of `D|_U` live on open subsets `W` of `U` only. Such a field `V`, smooth and tangent
to `D|_U` on `W`, is read as a field `V'` on `M` by extending it by zero off `U`. The extension is
smooth and tangent to `D` on the open subset `W` of `M`, since `U` is open, so `[X, V']` is tangent
to `D` on `W`; and `[X|_U, V] = [X, V']|_U` because the Lie bracket commutes with restriction to
open subsets (`TauCeti.Manifold.mlieBracket_restrictOpen_vectorField`).

So restriction of smooth vector fields, a morphism of Lie algebras
(`TopologicalSpace.Opens.restrictVectorFieldLieHom`), maps the Lie algebra of vector fields
preserving `D` into the Lie algebra of vector fields preserving `D|_U`
(`TopologicalSpace.Opens.restrictVectorFieldLieHom_mem_preservesDistributionLieSubalgebra`,
`TopologicalSpace.Opens.restrictPreservesDistributionLieHom`). For a
contact structure these are the contact vector fields, and this is how the contact vector fields,
and the Lie algebra of sections of the contact line built from them, restrict to open subsets.

## Main definitions

* `TopologicalSpace.Opens.restrictPreservesDistributionLieHom`: restriction from the Lie algebra
  of smooth vector fields preserving `D` to that of smooth vector fields preserving `D|_U`.

## Main results

* `TauCeti.PreservesDistribution.comap_mfderiv_subtypeVal`: a vector field preserving `D`, `C¹` on
  `U`, restricts to one preserving `D|_U`.
* `TopologicalSpace.Opens.restrictVectorFieldLieHom_mem_preservesDistributionLieSubalgebra`: the
  restriction of a smooth vector field preserving `D` preserves `D|_U`.

## References

* P. Libermann, C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, D. Reidel, 1987,
  Chapter V, Section 13 (infinitesimal automorphisms of a contact structure).
-/

public section

open Bundle Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I (minSmoothness 𝕜 2) M]
  {D : Π x : M, Submodule 𝕜 (TangentSpace I x)} {X : Π x : M, TangentSpace I x}

open _root_.TauCeti.Manifold in
/-- **Restriction of a vector field preserving a distribution.** If a vector field `X` preserves
the distribution `D` and is `C¹` on an open subset `U`, then its restriction `X|_U` preserves the
restriction `D|_U : x ↦ (dι_x)⁻¹ (D x)` of `D` along the inclusion `ι : U → M`. -/
theorem PreservesDistribution.comap_mfderiv_subtypeVal (hX : PreservesDistribution I D X)
    {U : Opens M} (hX₁ : ContMDiffOn I I.tangent 1 (T% X) U) :
    PreservesDistribution I
      (fun x : U ↦ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap)
      (fun y : U ↦ (tangentSpaceOpenEquiv (I := I) y).symm (X y)) := by
  rw [preservesDistribution_iff]
  intro W hW V hV hVD y hy
  -- Extend `V` by zero off `U`, to a field `V'` on `M` restricting to `V`.
  classical
  let V' : Π x : M, TangentSpace I x := fun x ↦ if h : x ∈ U then V ⟨x, h⟩ else 0
  have hV'U (z : U) : V' z = V z := dite_eq_left z.property
  have hV'V : (fun z : U ↦ (tangentSpaceOpenEquiv (I := I) z).symm (V' z)) = V :=
    funext fun z ↦ by rw [tangentSpaceOpenEquiv_symm_apply, hV'U]
  -- The extension is smooth on the image `W'` of `W`, an open subset of `M`.
  have hW' : IsOpen (Subtype.val '' W : Set M) := U.isOpen.isOpenMap_subtypeVal W hW
  have hV'W (w : U) (hw : w ∈ W) : ContMDiffAt I I.tangent ∞ (T% V') (w : M) := by
    refine contMDiffAt_subtype_iff.1 ((contMDiffAt_tangentBundle_opens_iff (g := id)
      (V := fun x : U ↦ V' x)).1 ?_)
    refine (hV.contMDiffAt (hW.mem_nhds hw)).congr_of_eventuallyEq (.of_forall fun z ↦ ?_)
    simp only [id_eq, hV'U]
  have hV'D : ∀ x ∈ (Subtype.val '' W : Set M), V' x ∈ D x := by
    rintro _ ⟨w, hw, rfl⟩
    have h := hVD w hw
    rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe, mfderiv_subtype_val_apply,
      ← hV'U] at h
  have h := preservesDistribution_iff.1 hX hW' (fun x hx ↦ by
      obtain ⟨w, hw, rfl⟩ := hx
      exact (hV'W w hw).contMDiffWithinAt) hV'D (y : M) ⟨y, hy, rfl⟩
  -- The bracket of the restrictions is the restriction of the bracket.
  rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, mfderiv_subtype_val_apply, ← hV'V,
    mlieBracket_restrictOpen_vectorField (hX₁.contMDiffAt (U.isOpen.mem_nhds y.property))
      ((hV'W y hy).of_le (by simp)),
    tangentSpaceOpenEquiv_symm_apply]
  exact h

end TauCeti

namespace TopologicalSpace.Opens

open TauCeti TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {D : Π x : M, Submodule ℝ (TangentSpace I x)} (U : Opens M)

/-- **Restriction of the vector fields preserving a distribution.** The restriction to an open
subset `U` of a smooth vector field preserving a distribution `D` preserves the restriction
`D|_U : x ↦ (dι_x)⁻¹ (D x)` of `D` along the inclusion `ι : U → M`. -/
theorem restrictVectorFieldLieHom_mem_preservesDistributionLieSubalgebra
    {X : (LieAlgebroid.tangent I M).Sections} (hX : X ∈ preservesDistributionLieSubalgebra I D) :
    U.restrictVectorFieldLieHom X ∈ preservesDistributionLieSubalgebra I
      (fun x : U ↦ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  rw [mem_preservesDistributionLieSubalgebra_iff] at hX ⊢
  have h := hX.comap_mfderiv_subtypeVal (U := U)
    (((LieAlgebroid.tangent I M).sectionsEquiv X).contMDiff.of_le (by simp)).contMDiffOn
  convert h using 1
  exact funext (sectionsEquiv_restrictVectorFieldLieHom_apply U X)

/-- **Restriction of the Lie algebra of vector fields preserving a distribution.** Restriction to an
open subset `U` maps the smooth vector fields preserving `D` to the smooth vector fields preserving
the restriction `D|_U : x ↦ (dι_x)⁻¹ (D x)`, as a morphism of Lie algebras. -/
noncomputable def restrictPreservesDistributionLieHom :
    preservesDistributionLieSubalgebra I D →ₗ⁅ℝ⁆ preservesDistributionLieSubalgebra I
      (fun x : U ↦ (D x).comap (mfderiv I I (Subtype.val : U → M) x).toLinearMap) where
  toFun X := ⟨U.restrictVectorFieldLieHom X,
    U.restrictVectorFieldLieHom_mem_preservesDistributionLieSubalgebra X.property⟩
  map_add' X Y := Subtype.ext (by simp only [AddMemClass.coe_add, map_add])
  map_smul' c X := Subtype.ext (by simp only [SetLike.val_smul, map_smul, RingHom.id_apply])
  map_lie' {X Y} := Subtype.ext (by simp only [LieSubalgebra.coe_bracket, LieHom.map_lie])

/-- The restriction of a vector field preserving `D` is its restriction as a vector field. -/
@[simp]
theorem coe_restrictPreservesDistributionLieHom_apply (X : preservesDistributionLieSubalgebra I D) :
    (U.restrictPreservesDistributionLieHom X : (LieAlgebroid.tangent I U).Sections) =
      U.restrictVectorFieldLieHom X :=
  (rfl)

end TopologicalSpace.Opens
