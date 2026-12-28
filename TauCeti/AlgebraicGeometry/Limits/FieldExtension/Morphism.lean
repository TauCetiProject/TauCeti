/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.DirectedUnion
import TauCeti.AlgebraicGeometry.Limits.Finite.Basic
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Descent of morphisms to finitely generated intermediate fields

Let `L / K` be a field extension and `E₀` an intermediate field. For schemes `A` and `B` over
`Spec E₀`, write `A_E` and `B_E` for their base changes to an intermediate field `E ⊇ E₀`, and
`A_L` and `B_L` for their base changes to `L`. If `A` is quasi-compact and quasi-separated and `B`
is locally of finite type, every morphism `u : A_L ⟶ B_L` over `Spec L` is defined over an
intermediate field finitely generated over `E₀`: there is an intermediate field `E₁` finitely
generated over `K` such that for every intermediate field `E` containing `E₀` and `E₁`, some
morphism `v : A_E ⟶ B_E` over `Spec E` has base change `u` to `L`
(`AlgebraicGeometry.exists_fg_forall_le_overPullback_map_comp_eq`). When `A` and `B` are
quasi-compact and locally of finite type and `u` is finite, `v` can be chosen finite
(`AlgebraicGeometry.exists_fg_forall_le_isFinite_overPullback_map_comp_eq`), and finitely many
morphisms descend over one such `E₁`
(`AlgebraicGeometry.exists_fg_forall_le_forall_overPullback_map_comp_eq`).

Together with the descent of schemes (`AlgebraicGeometry.exists_fg_forall_le_isPullback`), this
descends finitely many schemes of finite type over `L` and finite morphisms between them to a
subfield of `L` finitely generated over `K`, and then to every larger subfield, for instance its
relative algebraic closure in `L`. With `K = ℚ` and `L` algebraically closed of characteristic
zero, this defines finite covers of schemes of finite type over `L` over the algebraic closure in
`L` of a finitely generated extension of `ℚ`.

The intermediate fields finitely generated over `E₀` form a directed family exhausting `L`, so
`Spec L` is the limit of their spectra (`AlgebraicGeometry.isLimitIntermediateFieldSpecCone`) and
the descent of morphisms along cofiltered limits
(`CategoryTheory.Limits.IsLimit.exists_overPullback_map_comp_eq` and
`CategoryTheory.Limits.IsLimit.exists_isFinite_overPullback_map_comp_eq`) applies.

Conversely, since `Spec L ⟶ Spec E` is surjective, flat and quasi-compact, a morphism
`v : A_E ⟶ B_E` over `Spec E` whose base change to `L` is `u` has every property of morphisms
satisfying fpqc descent, such as being finite, étale, smooth or proper, exactly when `u` has it
(`CategoryTheory.MorphismProperty.iff_of_overPullback_map_comp_eq`).

## Main results

* `AlgebraicGeometry.exists_fg_forall_le_overPullback_map_comp_eq`: a morphism between base
  changes to `L` is the base change of a morphism over every intermediate field containing `E₀`
  and a fixed finitely generated one.
* `AlgebraicGeometry.exists_fg_forall_le_isFinite_overPullback_map_comp_eq`: the same for finite
  morphisms, with finite descended morphisms.
* `AlgebraicGeometry.exists_fg_forall_le_forall_overPullback_map_comp_eq`: finitely many
  morphisms descend over the same intermediate fields, finite ones to finite ones.
* `CategoryTheory.MorphismProperty.iff_of_overPullback_map_comp_eq`: a morphism over an
  intermediate field has every fpqc-local property of its base change to `L`, and conversely.

## References

* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)) and
  [Tag 01ZO](https://stacks.math.columbia.edu/tag/01ZO).
* The Stacks Project, Chapter *Descent*, Section 35.23 (properties of morphisms local in the fpqc
  topology on the target), for the reflection of properties of morphisms.
* Mathlib's descent of morphism properties, `Mathlib.CategoryTheory.MorphismProperty.Descent`
  (`CategoryTheory.MorphismProperty.iff_of_isPullback`), by Christian Merten.
-/

public section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

universe u

variable {K : Type*} {L : Type u} [Field K] [Field L] [Algebra K L] {E₀ : IntermediateField K L}

section Stage

variable (E₀) in
/-- The intermediate fields of `L / K` containing `E₀` and finitely generated over it, in the sense
that they lie in `E₀ ⊔ E₁` for some `E₁` finitely generated over `K`. -/
private abbrev FGAbove : Type u :=
  {E : IntermediateField K L // E₀ ≤ E ∧ ∃ E₁ : IntermediateField K L, E₁.FG ∧ E ≤ E₀ ⊔ E₁}

/-- The intermediate field `E₀` itself, as the least member of `FGAbove E₀`. -/
private abbrev FGAbove.base : FGAbove E₀ :=
  ⟨E₀, le_rfl, ⊥, IntermediateField.fg_bot, le_sup_left⟩

private instance : IsDirected (FGAbove E₀) (· ≤ ·) where
  directed E E' := by
    obtain ⟨E, hE, E₁, hE₁, hEle⟩ := E
    obtain ⟨E', hE', E₁', hE₁', hEle'⟩ := E'
    refine ⟨⟨E ⊔ E', le_sup_of_le_left hE, E₁ ⊔ E₁', IntermediateField.fg_sup hE₁ hE₁',
      sup_le ?_ ?_⟩,
      le_sup_left (a := E), le_sup_right (a := E)⟩
    · exact hEle.trans (sup_le_sup_left le_sup_left _)
    · exact hEle'.trans (sup_le_sup_left le_sup_right _)

private instance : Nonempty (FGAbove E₀) := ⟨FGAbove.base⟩

/-- The intermediate fields finitely generated over `E₀`, as a monotone family. -/
private def FGAbove.toIntermediateField : FGAbove E₀ →o IntermediateField K L :=
  ⟨Subtype.val, fun _ _ h ↦ h⟩

/-- The intermediate fields finitely generated over `E₀` exhaust `L`. -/
private theorem FGAbove.iSup_toIntermediateField :
    ⨆ E, FGAbove.toIntermediateField (E₀ := E₀) E = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  let E₁ := IntermediateField.adjoin K ((({x} : Finset L)) : Set L)
  have hE₁ : E₁.FG := IntermediateField.fg_adjoin_finset {x}
  exact le_iSup (fun E ↦ FGAbove.toIntermediateField (E₀ := E₀) E)
    ⟨E₀ ⊔ E₁, le_sup_left, E₁, hE₁, le_rfl⟩
    (le_sup_right (a := E₀) (IntermediateField.subset_adjoin K _ (by simp)))

/-- Let `E₂ ⊇ E₀` be an intermediate field contained in `E₀ ⊔ E₁` for some `E₁` finitely generated
over `K`. A morphism over `E₂` with a property `P` stable under base change, whose base change to
`L` is `u`, gives by base change a morphism with `P` over every intermediate field `E ⊇ E₀ ⊔ E₁`
whose base change to `L` is `u`. -/
private theorem exists_fg_forall_le_of_le_sup (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {A B : Over (Spec (.of E₀))}
    {u : (Over.pullback (Spec.algebraMap E₀ L)).obj A ⟶
      (Over.pullback (Spec.algebraMap E₀ L)).obj B}
    {E₂ E₁ : IntermediateField K L} (h₂ : E₀ ≤ E₂) (hE₁ : E₁.FG) (hE₂ : E₂ ≤ E₀ ⊔ E₁)
    (v : (Over.pullback (Spec.map (CommRingCat.ofHom
        (IntermediateField.inclusion h₂).toRingHom))).obj A ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom
        (IntermediateField.inclusion h₂).toRingHom))).obj B) (hP : P v.left)
    (hv : (Over.pullback (Spec.algebraMap E₂ L)).map v ≫
        (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h₂)).hom.app B =
      (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h₂)).hom.app A ≫ u) :
    ∃ E₁ : IntermediateField K L, E₁.FG ∧ ∀ (E : IntermediateField K L) (h : E₀ ≤ E), E₁ ≤ E →
      ∃ w : (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj A ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj B,
        P w.left ∧
          (Over.pullback (Spec.algebraMap E L)).map w ≫
              (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app B =
            (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app A ≫ u := by
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := P)
  refine ⟨E₁, hE₁, fun E h hE ↦ ?_⟩
  have hle : E₂ ≤ E := hE₂.trans (sup_le h hE)
  -- The structure morphisms of `Spec E ⟶ Spec E₂ ⟶ Spec E₀` and of `Spec L` compose.
  have hab : Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hle).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₂).toRingHom) =
        Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  refine ⟨(Over.pullbackCompIsoOfEq hab).inv.app A ≫
      (Over.pullback (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hle).toRingHom))).map
        v ≫ (Over.pullbackCompIsoOfEq hab).hom.app B, ?_,
    Over.pullback_map_comp_pullbackCompIsoOfEq_hom_app (Spec.algebraMap_comp_map_inclusion hle) hab
      (Spec.algebraMap_comp_map_inclusion h₂) (Spec.algebraMap_comp_map_inclusion h) hv⟩
  simp only [Over.comp_left, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]
  exact MorphismProperty.overPullbackMap _ v hP

/-- Let `P` be a property stable under base change and `u : A_L ⟶ B_L`. Suppose that, given that
`Spec L` is the limit of the spectra of the intermediate fields finitely generated over `E₀`, `u`
is the base change of a morphism with `P` over some member of that diagram. Then for some `E₁`
finitely generated over `K`, `u` is the base change of a morphism with `P` over every intermediate
field `E ⊇ E₀ ⊔ E₁`. -/
private theorem exists_fg_forall_le_of_exists_stage (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {A B : Over (Spec (.of E₀))}
    {u : (Over.pullback (Spec.algebraMap E₀ L)).obj A ⟶
      (Over.pullback (Spec.algebraMap E₀ L)).obj B}
    (H : IsLimit (intermediateFieldSpecCone (FGAbove.toIntermediateField (E₀ := E₀))) →
      ∃ (j : (FGAbove E₀)ᵒᵖ) (f : j ⟶ op FGAbove.base)
        (v : (Over.pullback ((intermediateFieldSpecDiagram FGAbove.toIntermediateField).map
            f)).obj A ⟶
          (Over.pullback ((intermediateFieldSpecDiagram FGAbove.toIntermediateField).map
            f)).obj B),
        P v.left ∧
          (Over.pullback ((intermediateFieldSpecCone FGAbove.toIntermediateField).π.app j)).map
                v ≫
              (Over.pullbackCompIsoOfEq
                ((intermediateFieldSpecCone FGAbove.toIntermediateField).w f)).hom.app B =
            (Over.pullbackCompIsoOfEq
              ((intermediateFieldSpecCone FGAbove.toIntermediateField).w f)).hom.app A ≫ u) :
    ∃ E₁ : IntermediateField K L, E₁.FG ∧ ∀ (E : IntermediateField K L) (h : E₀ ≤ E), E₁ ≤ E →
      ∃ w : (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj A ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj B,
        P w.left ∧
          (Over.pullback (Spec.algebraMap E L)).map w ≫
              (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app B =
            (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app A ≫ u := by
  obtain ⟨⟨E₂, h₂, E₁, hE₁, hE₂⟩, _, v, hP, hv⟩ :=
    H (isLimitIntermediateFieldSpecCone _ FGAbove.iSup_toIntermediateField)
  exact exists_fg_forall_le_of_le_sup P h₂ hE₁ hE₂ v hP hv

end Stage

/-- **Morphisms descend to finitely generated intermediate fields.** Let `L / K` be a field
extension, `E₀` an intermediate field and `A`, `B` schemes over `Spec E₀`, with `A` quasi-compact
and quasi-separated and `B` locally of finite type. For every morphism `u : A_L ⟶ B_L` over
`Spec L` between the base changes to `L`, there is an intermediate field `E₁` finitely generated
over `K` such that for every intermediate field `E` containing `E₀` and `E₁`, `u` is the base change
of a morphism `A_E ⟶ B_E` over `Spec E`, under the comparison isomorphisms
`Over.pullbackCompIsoOfEq`. -/
theorem exists_fg_forall_le_overPullback_map_comp_eq {A B : Over (Spec (.of E₀))}
    [QuasiCompact A.hom] [QuasiSeparated A.hom] [LocallyOfFiniteType B.hom]
    (u : (Over.pullback (Spec.algebraMap E₀ L)).obj A ⟶
      (Over.pullback (Spec.algebraMap E₀ L)).obj B) :
    ∃ E₁ : IntermediateField K L, E₁.FG ∧ ∀ (E : IntermediateField K L) (h : E₀ ≤ E), E₁ ≤ E →
      ∃ v : (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj A ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj B,
        (Over.pullback (Spec.algebraMap E L)).map v ≫
            (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app B =
          (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app A ≫ u := by
  have : LocallyOfFinitePresentation B.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  refine (exists_fg_forall_le_of_exists_stage ⊤ fun hc ↦ ?_).imp fun _ ⟨hfg, H⟩ ↦
    ⟨hfg, fun E h hE ↦ (H E h hE).imp fun _ ↦ And.right⟩
  -- The member of the diagram at `E₀` is `Spec E₀`, and its cone leg is `Spec L ⟶ Spec E₀`.
  let A' : Over ((intermediateFieldSpecDiagram FGAbove.toIntermediateField).obj
    (op (FGAbove.base (E₀ := E₀)))) := A
  let B' : Over ((intermediateFieldSpecDiagram FGAbove.toIntermediateField).obj
    (op (FGAbove.base (E₀ := E₀)))) := B
  have : QuasiCompact A'.hom := ‹QuasiCompact A.hom›
  have : QuasiSeparated A'.hom := ‹QuasiSeparated A.hom›
  have : LocallyOfFinitePresentation B'.hom := ‹LocallyOfFinitePresentation B.hom›
  obtain ⟨j, f, hlift⟩ := hc.exists_overPullback_map_comp_eq (A := A') (B := B') u
  obtain ⟨v, hv⟩ := (Cone.liftsAlong_iff _ _).mp hlift
  exact ⟨j, f, v, trivial, hv⟩

/-- **Finite morphisms descend to finitely generated intermediate fields.** Let `L / K` be a field
extension, `E₀` an intermediate field and `A`, `B` quasi-compact schemes locally of finite type over
`Spec E₀`. For every finite morphism `u : A_L ⟶ B_L` over `Spec L` between the base changes to
`L`, there is an intermediate field `E₁` finitely generated over `K` such that for every
intermediate field `E` containing `E₀` and `E₁`, `u` is the base change of a finite morphism
`A_E ⟶ B_E` over `Spec E`, under the comparison isomorphisms `Over.pullbackCompIsoOfEq`. -/
theorem exists_fg_forall_le_isFinite_overPullback_map_comp_eq {A B : Over (Spec (.of E₀))}
    [QuasiCompact A.hom] [LocallyOfFiniteType A.hom] [QuasiCompact B.hom]
    [LocallyOfFiniteType B.hom]
    (u : (Over.pullback (Spec.algebraMap E₀ L)).obj A ⟶
      (Over.pullback (Spec.algebraMap E₀ L)).obj B) (hu : IsFinite u.left) :
    ∃ E₁ : IntermediateField K L, E₁.FG ∧ ∀ (E : IntermediateField K L) (h : E₀ ≤ E), E₁ ≤ E →
      ∃ v : (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj A ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj B,
        IsFinite v.left ∧
          (Over.pullback (Spec.algebraMap E L)).map v ≫
              (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app B =
            (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app A ≫ u := by
  -- Over a field, schemes locally of finite type are locally Noetherian, so `A` and `B` are
  -- quasi-separated and `B` is locally of finite presentation.
  have : IsLocallyNoetherian A.left := LocallyOfFiniteType.isLocallyNoetherian A.hom
  have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
  have : QuasiSeparated A.hom := QuasiSeparated.of_quasiSeparatedSpace A.hom
  have : QuasiSeparated B.hom := QuasiSeparated.of_quasiSeparatedSpace B.hom
  have : LocallyOfFinitePresentation B.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  refine exists_fg_forall_le_of_exists_stage @IsFinite fun hc ↦ ?_
  -- The member of the diagram at `E₀` is `Spec E₀`, and its cone leg is `Spec L ⟶ Spec E₀`.
  let A' : Over ((intermediateFieldSpecDiagram FGAbove.toIntermediateField).obj
    (op (FGAbove.base (E₀ := E₀)))) := A
  let B' : Over ((intermediateFieldSpecDiagram FGAbove.toIntermediateField).obj
    (op (FGAbove.base (E₀ := E₀)))) := B
  have : QuasiCompact A'.hom := ‹QuasiCompact A.hom›
  have : QuasiSeparated A'.hom := ‹QuasiSeparated A.hom›
  have : LocallyOfFiniteType A'.hom := ‹LocallyOfFiniteType A.hom›
  have : QuasiCompact B'.hom := ‹QuasiCompact B.hom›
  have : QuasiSeparated B'.hom := ‹QuasiSeparated B.hom›
  have : LocallyOfFinitePresentation B'.hom := ‹LocallyOfFinitePresentation B.hom›
  exact hc.exists_isFinite_overPullback_map_comp_eq (A := A') (B := B') u hu

/-- **Finitely many morphisms descend to the same finitely generated intermediate fields.** Let
`L / K` be a field extension, `E₀` an intermediate field and `Aₘ`, `Bₘ` quasi-compact schemes
locally of finite type over `Spec E₀`, for `m` in a finite type. For morphisms
`uₘ : (Aₘ)_L ⟶ (Bₘ)_L` over `Spec L` between the base changes to `L`, there is an intermediate field
`E₁` finitely generated over `K` such that for every intermediate field `E` containing `E₀` and
`E₁`, each `uₘ` is the base change of a morphism `(Aₘ)_E ⟶ (Bₘ)_E` over `Spec E`, under the
comparison isomorphisms `Over.pullbackCompIsoOfEq`, which is finite when `uₘ` is. -/
theorem exists_fg_forall_le_forall_overPullback_map_comp_eq {κ : Type*} [Finite κ]
    {A B : κ → Over (Spec (.of E₀))} [∀ m, QuasiCompact (A m).hom]
    [∀ m, LocallyOfFiniteType (A m).hom] [∀ m, QuasiCompact (B m).hom]
    [∀ m, LocallyOfFiniteType (B m).hom]
    (u : ∀ m, (Over.pullback (Spec.algebraMap E₀ L)).obj (A m) ⟶
      (Over.pullback (Spec.algebraMap E₀ L)).obj (B m)) :
    ∃ E₁ : IntermediateField K L, E₁.FG ∧ ∀ (E : IntermediateField K L) (h : E₀ ≤ E), E₁ ≤ E →
      ∀ m, ∃ v : (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj (A m) ⟶
        (Over.pullback (Spec.map (CommRingCat.ofHom
          (IntermediateField.inclusion h).toRingHom))).obj (B m),
        (IsFinite (u m).left → IsFinite v.left) ∧
          (Over.pullback (Spec.algebraMap E L)).map v ≫
              (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app (B m) =
            (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app (A m) ≫
              u m := by
  have hm (m : κ) : ∃ E₁ : IntermediateField K L, E₁.FG ∧
      ∀ (E : IntermediateField K L) (h : E₀ ≤ E), E₁ ≤ E →
        ∃ v : (Over.pullback (Spec.map (CommRingCat.ofHom
            (IntermediateField.inclusion h).toRingHom))).obj (A m) ⟶
          (Over.pullback (Spec.map (CommRingCat.ofHom
            (IntermediateField.inclusion h).toRingHom))).obj (B m),
          (IsFinite (u m).left → IsFinite v.left) ∧
            (Over.pullback (Spec.algebraMap E L)).map v ≫
                (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app (B m) =
              (Over.pullbackCompIsoOfEq (Spec.algebraMap_comp_map_inclusion h)).hom.app (A m) ≫
                u m := by
    by_cases hu : IsFinite (u m).left
    · exact (exists_fg_forall_le_isFinite_overPullback_map_comp_eq (u m) hu).imp
        fun _ ⟨hfg, H⟩ ↦ ⟨hfg, fun E h hE ↦ (H E h hE).imp fun _ hv ↦ ⟨fun _ ↦ hv.1, hv.2⟩⟩
    · have : IsLocallyNoetherian (A m).left := LocallyOfFiniteType.isLocallyNoetherian (A m).hom
      have : QuasiSeparated (A m).hom := QuasiSeparated.of_quasiSeparatedSpace (A m).hom
      exact (exists_fg_forall_le_overPullback_map_comp_eq (u m)).imp
        fun _ ⟨hfg, H⟩ ↦ ⟨hfg, fun E h hE ↦ (H E h hE).imp fun _ hv ↦ ⟨(absurd · hu), hv⟩⟩
  choose E₁ hE₁ H using hm
  exact ⟨⨆ m, E₁ m, IntermediateField.fg_iSup hE₁, fun E h hE m ↦
    H m E h ((le_iSup E₁ m).trans hE)⟩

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
theorem isPullback_of_overPullback_map_comp_eq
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

end Reflection

end AlgebraicGeometry
