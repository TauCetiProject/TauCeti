/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Morphism
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus.BaseChange
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Descent of finite morphisms étale over an open

Let `L / K` be a field extension and `E₀ ≤ E` intermediate fields. For schemes `A` and `B` over
`Spec E₀`, write `A_E`, `B_E` and `A_L`, `B_L` for their base changes to `E` and to `L`. Since
`Spec L ⟶ Spec E` is surjective, flat and quasi-compact, a morphism `v : A_E ⟶ B_E` over `Spec E`
inherits from its base change `u : A_L ⟶ B_L` every property of morphisms that is stable under base
change and satisfies fpqc descent
(`CategoryTheory.MorphismProperty.iff_of_overPullback_map_comp_eq`, in
`TauCeti.AlgebraicGeometry.Limits.FieldExtension.Morphism`): being finite, étale, smooth or proper
holds for `v` exactly when it holds for `u`. This module shows the same for étaleness over
an open `U` of `B`, expressed by the disjointness of the preimage of `U` from the non-étale locus
(`AlgebraicGeometry.disjoint_preimage_nonEtaleLocus_iff_of_overPullback_map_comp_eq`). This
rests on the descent of étaleness over an open along a faithfully flat quasi-compact base change,
`CategoryTheory.IsPullback.disjoint_preimage_nonEtaleLocus_iff`.

Combined with the descent of morphisms to finitely generated intermediate fields
(`AlgebraicGeometry.exists_fg_forall_le_overPullback_map_comp_eq`), for schemes `Aₘ` quasi-compact
and `Bₘ` locally of finite type over `Spec E₀`, finitely many finite morphisms
`uₘ : (Aₘ)_L ⟶ (Bₘ)_L`, each étale over an open `Uₘ` of `Bₘ`, are base changes of finite
morphisms étale over the same opens, defined over every intermediate field containing both `E₀`
and some intermediate field `E₁` finitely generated over `K`
(`AlgebraicGeometry.exists_fg_forall_le_forall_isFinite_disjoint_preimage_nonEtaleLocus`).
For a finite cover of a curve étale away from finitely many sections, such as a cover of the
projective line étale away from `0`, `1` and `∞`, take for `Uₘ` the complement of the images of
the sections. One may take for the intermediate field the elements of `L` algebraic over
`E₀ ⊔ E₁`, `IntermediateField.algebraicClosureAdjoin K (E₀ ⊔ E₁)`, which is algebraically closed
when `L` is. The geometric integrality of `A` over `E₀` is likewise reflected by that of `A_L`
over `L` (`AlgebraicGeometry.GeometricallyIntegral.descendsAlong_surjective`), and extending the
constants creates no new branch points (`CategoryTheory.IsPullback.branchLocus_eq_preimage`).

## Main results

* `AlgebraicGeometry.disjoint_preimage_nonEtaleLocus_iff_of_overPullback_map_comp_eq`: a morphism
  over an intermediate field is étale over an open exactly when its base change to `L` is.
* `AlgebraicGeometry.exists_fg_forall_le_forall_isFinite_disjoint_preimage_nonEtaleLocus`:
  finitely many finite morphisms étale over opens descend to finite morphisms étale over the same
  opens, over every intermediate field containing `E₀` and a fixed finitely generated one.

## References

* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)), for
  the descent of morphisms, and Chapter *Descent*, Section 35.23 (properties of morphisms local
  in the fpqc topology on the target), for the descent of étaleness and finiteness.
* Mathlib's descent of morphism properties, `Mathlib.CategoryTheory.MorphismProperty.Descent`
  (`CategoryTheory.MorphismProperty.iff_of_isPullback`), and fpqc descent of étaleness,
  `Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent`, both by Christian Merten.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

variable {K : Type*} {L : Type u} [Field K] [Field L] [Algebra K L] {E₀ : IntermediateField K L}

section Reflection

variable {E : IntermediateField K L} {A B : Over (Spec (.of E₀))} {h : E₀ ≤ E}
  {u : (Over.pullback (Spec.algebraMap E₀ L)).obj A ⟶
    (Over.pullback (Spec.algebraMap E₀ L)).obj B}
  {v : (Over.pullback (Spec.map (CommRingCat.ofHom
      (IntermediateField.inclusion h).toRingHom))).obj A ⟶
    (Over.pullback (Spec.map (CommRingCat.ofHom
      (IntermediateField.inclusion h).toRingHom))).obj B}

/-- **Field extension reflects étaleness over an open.** Let `E₀ ≤ E` be intermediate fields of
`L / K`, `A` and `B` schemes over `E₀`, `U` an open of `B`, and `v : A_E ⟶ B_E` a morphism over `E`
whose base change to `L` is `u : A_L ⟶ B_L`, under the comparison isomorphisms
`Over.pullbackCompIsoOfEq`. Then `v` is étale at every point over the preimage of `U` in `B_E`
exactly when `u` is étale at every point over the preimage of `U` in `B_L`. -/
theorem disjoint_preimage_nonEtaleLocus_iff_of_overPullback_map_comp_eq (U : B.left.Opens)
    (heq : (Over.pullback (Spec.algebraMap E L)).map v ≫
        (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app B =
      (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app A ≫ u) :
    Disjoint (v.left ⁻¹ᵁ (pullback.fst B.hom (Spec.map (CommRingCat.ofHom
        (IntermediateField.inclusion h).toRingHom)) ⁻¹ᵁ U) : Set _) v.left.nonEtaleLocus ↔
      Disjoint (u.left ⁻¹ᵁ (pullback.fst B.hom (Spec.algebraMap E₀ L) ⁻¹ᵁ U) : Set _)
        u.left.nonEtaleLocus := by
  have hpre : ((Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app B).left ⁻¹ᵁ
        (pullback.fst B.hom (Spec.algebraMap E₀ L) ⁻¹ᵁ U) =
      pullback.fst _ (Spec.algebraMap E L) ⁻¹ᵁ (pullback.fst B.hom _ ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
      Over.pullbackCompIsoOfEq_hom_app_left_fst]
    simp only [Over.pullback_obj_hom]
  -- The base change `v_L` of `v` to `L` is a common base change of `v` and `u`, along the fpqc
  -- projection `Spec L ⟶ Spec E` and along the comparison isomorphisms respectively.
  rw [← (Over.isPullback_of_pullback_map_comp_eq _ heq).disjoint_preimage_nonEtaleLocus_iff, hpre,
    (Over.isPullback_pullback_map_left (Spec.algebraMap E L)
      v).flip.disjoint_preimage_nonEtaleLocus_iff]

end Reflection

/-- **Finite morphisms étale over opens descend to finitely generated intermediate fields.** Let
`L / K` be a field extension, `E₀` an intermediate field and `Aₘ`, `Bₘ` schemes over `Spec E₀`,
for `m` in a finite type, with `Aₘ` quasi-compact, `Bₘ` locally of finite type and opens `Uₘ`
of `Bₘ`. Let `uₘ : (Aₘ)_L ⟶ (Bₘ)_L` be finite morphisms over `Spec L`, each étale
at every point over the preimage of `Uₘ`. There is an intermediate field `E₁` finitely generated
over `K` such that for every intermediate field `E` containing `E₀` and `E₁`, each `uₘ` is the
base change of a finite morphism `(Aₘ)_E ⟶ (Bₘ)_E` over `Spec E`, under the comparison
isomorphisms `Over.pullbackCompIsoOfEq`, which is étale at every point over the preimage of `Uₘ`. -/
theorem exists_fg_forall_le_forall_isFinite_disjoint_preimage_nonEtaleLocus {κ : Type*} [Finite κ]
    {A B : κ → Over (Spec (.of E₀))} [∀ m, QuasiCompact (A m).hom]
    [∀ m, LocallyOfFiniteType (B m).hom]
    (u : ∀ m, (Over.pullback (Spec.algebraMap E₀ L)).obj (A m) ⟶
      (Over.pullback (Spec.algebraMap E₀ L)).obj (B m)) (hu : ∀ m, IsFinite (u m).left)
    (U : ∀ m, (B m).left.Opens)
    (hU : ∀ m, Disjoint ((u m).left ⁻¹ᵁ (pullback.fst (B m).hom (Spec.algebraMap E₀ L) ⁻¹ᵁ U m) :
      Set _) (u m).left.nonEtaleLocus) :
    ∃ E₁ : IntermediateField K L, E₁.FG ∧ ∀ (E : IntermediateField K L) (h : E₀ ≤ E), E₁ ≤ E →
      ∀ m, ∃ v : (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj (A m) ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj (B m),
        IsFinite v.left ∧
          Disjoint (v.left ⁻¹ᵁ (pullback.fst (B m).hom (Spec.map (CommRingCat.ofHom
            (IntermediateField.inclusion h).toRingHom)) ⁻¹ᵁ U m) : Set _) v.left.nonEtaleLocus ∧
          (Over.pullback (Spec.algebraMap E L)).map v ≫
              (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app (B m) =
            (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app (A m) ≫
              u m := by
  -- `(Aₘ)_L` is finite over `(Bₘ)_L`, hence locally of finite type over `L`, so `Aₘ` is locally
  -- of finite type over `E₀` by fpqc descent, hence locally Noetherian and quasi-separated.
  have (m : κ) : QuasiSeparated (A m).hom := by
    have : LocallyOfFiniteType (A m).hom := by
      refine MorphismProperty.of_pullback_snd_of_descendsAlong (P := @LocallyOfFiniteType)
        (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := Spec.algebraMap E₀ L)
        ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
      have hw := Over.w (u m)
      simp only [Over.pullback_obj_hom] at hw
      rw [← hw]
      infer_instance
    have : IsLocallyNoetherian (A m).left := LocallyOfFiniteType.isLocallyNoetherian (A m).hom
    exact QuasiSeparated.of_quasiSeparatedSpace (A m).hom
  -- Descend each `uₘ`; finiteness and étaleness over `Uₘ` are then reflected from `L`.
  choose E₁ hE₁ H using fun m ↦ exists_fg_forall_le_overPullback_map_comp_eq (K := K) (u m)
  refine ⟨⨆ m, E₁ m, IntermediateField.fg_iSup hE₁, fun E h hE m ↦ ?_⟩
  obtain ⟨v, heq⟩ := H m E h ((le_iSup E₁ m).trans hE)
  exact ⟨v, (MorphismProperty.iff_of_overPullback_map_comp_eq @IsFinite heq).mpr (hu m),
    (disjoint_preimage_nonEtaleLocus_iff_of_overPullback_map_comp_eq (U m) heq).mpr (hU m), heq⟩

end AlgebraicGeometry
