/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Morphism
public import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus
public import Mathlib.CategoryTheory.MorphismProperty.Descent
import TauCeti.AlgebraicGeometry.Morphisms.RamificationLocus.BaseChange
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Descent of finite morphisms étale over an open

Let `L / K` be a field extension and `E₀ ≤ E` intermediate fields. For schemes `A` and `B` over
`Spec E₀`, write `A_E`, `B_E` and `A_L`, `B_L` for their base changes to `E` and to `L`. Since
`Spec L ⟶ Spec E` is surjective, flat and quasi-compact, a morphism `v : A_E ⟶ B_E` over `Spec E`
inherits from its base change `u : A_L ⟶ B_L` every property of morphisms that satisfies fpqc
descent (`CategoryTheory.MorphismProperty.iff_of_overPullback_map_comp_eq`): being finite, étale,
smooth or proper holds for `v` exactly when it holds for `u`. The same holds for étaleness over
an open `U` of `B`, expressed by the disjointness of the preimage of `U` from the non-étale locus
(`AlgebraicGeometry.disjoint_preimage_nonEtaleLocus_iff_of_overPullback_map_comp_eq`). This
rests on the descent of étaleness over an open along a faithfully flat quasi-compact base change,
`CategoryTheory.IsPullback.disjoint_preimage_nonEtaleLocus_iff`.

Combined with the descent of finite morphisms to finitely generated intermediate fields
(`AlgebraicGeometry.exists_fg_forall_le_forall_overPullback_map_comp_eq`), finitely many finite
morphisms `uₘ : (Aₘ)_L ⟶ (Bₘ)_L`, each étale over an open `Uₘ` of `Bₘ`, are base changes of finite
morphisms over an intermediate field `E₁` finitely generated over `K`, and over every intermediate
field containing `E₀` and `E₁`, which are étale over the same opens
(`AlgebraicGeometry.exists_fg_forall_le_forall_isFinite_disjoint_preimage_nonEtaleLocus`).
For a finite cover of a curve étale away from finitely many sections, such as a cover of the
projective line étale away from `0`, `1` and `∞`, take for `Uₘ` the complement of the images of
the sections. One may take for the intermediate field the elements of `L` algebraic over
`E₀ ⊔ E₁`, `IntermediateField.algebraicClosureAdjoin K (E₀ ⊔ E₁)`, which is algebraically closed
when `L` is. The geometric integrality of `A` over `E₀` is likewise reflected by that of `A_L`
over `L` (`AlgebraicGeometry.GeometricallyIntegral.descendsAlong_surjective`), and extending the
constants creates no new branch points (`CategoryTheory.IsPullback.branchLocus_eq_preimage`).

## Main results

* `CategoryTheory.MorphismProperty.iff_of_overPullback_map_comp_eq`: a morphism over an
  intermediate field has every fpqc-local property of its base change to `L`, and conversely.
* `AlgebraicGeometry.disjoint_preimage_nonEtaleLocus_iff_of_overPullback_map_comp_eq`: it is
  étale over an open exactly when its base change to `L` is.
* `AlgebraicGeometry.exists_fg_forall_le_forall_isFinite_disjoint_preimage_nonEtaleLocus`:
  finitely many finite morphisms étale over opens descend to finite morphisms étale over the same
  opens, over every intermediate field containing a fixed finitely generated one.

## References

* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)), for
  the descent of morphisms, and Chapter *Descent*, Section 35.23 (properties of morphisms local
  in the fpqc topology on the target), for the descent of étaleness and finiteness.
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

/-- If the base change `v_L` of `v` to `L` is `u` up to the comparison isomorphisms, the square
formed by `v_L`, `u` and the comparison isomorphisms of sources and targets is cartesian. -/
private theorem isPullback_of_overPullback_map_comp_eq
    (heq : (Over.pullback (Spec.algebraMap E L)).map v ≫
        (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app B =
      (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app A ≫ u) :
    IsPullback ((Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app A).left
      ((Over.pullback (Spec.algebraMap E L)).map v).left u.left
      ((Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app B).left :=
  IsPullback.of_horiz_isIso ⟨by rw [← Over.comp_left, ← heq, Over.comp_left]⟩

/-- **Field extension reflects properties of morphisms.** Let `E₀ ≤ E` be intermediate fields of
`L / K`, `A` and `B` schemes over `E₀`, and `v : A_E ⟶ B_E` a morphism over `E` whose base change
to `L` is `u : A_L ⟶ B_L`, under the comparison isomorphisms `Over.pullbackCompIsoOfEq`. For a
property `P` of morphisms stable under base change and satisfying fpqc descent, such as being
finite, étale, smooth or proper, `v` has `P` exactly when `u` does. -/
theorem _root_.CategoryTheory.MorphismProperty.iff_of_overPullback_map_comp_eq
    (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (heq : (Over.pullback (Spec.algebraMap E L)).map v ≫
        (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app B =
      (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app A ≫ u) :
    P v.left ↔ P u.left := by
  -- `v` and `u` are both base changes of the base change of `v` to `L`, along fpqc morphisms.
  exact (MorphismProperty.iff_of_isPullback (P := P) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (Over.isPullback_pullback_map_left (Spec.algebraMap E L) v)
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩).symm.trans
    (MorphismProperty.iff_of_isPullback (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (isPullback_of_overPullback_map_comp_eq heq).flip
      ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩)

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
    -- `((Over.pullback ι).obj B).hom` is `pullback.snd B.hom ι` by definition.
    rfl
  -- As above, `v` and `u` are both base changes of the base change of `v` to `L`.
  rw [← (isPullback_of_overPullback_map_comp_eq heq).disjoint_preimage_nonEtaleLocus_iff, hpre,
    (Over.isPullback_pullback_map_left (Spec.algebraMap E L)
      v).flip.disjoint_preimage_nonEtaleLocus_iff]

end Reflection

/-- **Finite morphisms étale over opens descend to finitely generated intermediate fields.** Let
`L / K` be a field extension, `E₀` an intermediate field and `Aₘ`, `Bₘ` quasi-compact schemes
locally of finite type over `Spec E₀`, for `m` in a finite type, with opens `Uₘ` of `Bₘ`. Let
`uₘ : (Aₘ)_L ⟶ (Bₘ)_L` be finite morphisms over `Spec L`, each étale at every point over the
preimage of `Uₘ`. There is an intermediate field `E₁` finitely generated over `K` such that for
every intermediate field `E` containing `E₀` and `E₁`, each `uₘ` is the base change of a finite
morphism `(Aₘ)_E ⟶ (Bₘ)_E` over `Spec E`, under the comparison isomorphisms
`Over.pullbackCompIsoOfEq`, which is étale at every point over the preimage of `Uₘ`. -/
theorem exists_fg_forall_le_forall_isFinite_disjoint_preimage_nonEtaleLocus {κ : Type*} [Finite κ]
    {A B : κ → Over (Spec (.of E₀))} [∀ m, QuasiCompact (A m).hom]
    [∀ m, LocallyOfFiniteType (A m).hom] [∀ m, QuasiCompact (B m).hom]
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
              u m :=
  (exists_fg_forall_le_forall_overPullback_map_comp_eq u).imp fun _ ⟨hfg, H⟩ ↦
    ⟨hfg, fun E h hE m ↦ (H E h hE m).imp fun _ ⟨hv, heq⟩ ↦
      ⟨hv (hu m), (disjoint_preimage_nonEtaleLocus_iff_of_overPullback_map_comp_eq (U m) heq).mpr
        (hU m), heq⟩⟩

end AlgebraicGeometry
