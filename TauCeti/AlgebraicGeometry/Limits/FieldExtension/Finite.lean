/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.DirectedUnion
public import TauCeti.AlgebraicGeometry.Limits.Finite.Descent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.FieldTheory.IntermediateField.FG

/-!
# Finite covers over a field descend to a finitely generated subfield

Let `L / K` be a field extension, `E₀` an intermediate field finitely generated over `K`, and `Y` a
quasi-compact quasi-separated scheme over `E₀`, such as the projective line. Let `u : U ⟶ Y` be any
morphism, for instance the inclusion of an open subscheme, such as the complement of finitely many
rational points of the projective line. A
finite morphism of finite presentation `f : X ⟶ Y_L` to the base change of `Y` to `L`, étale over
`U_L`, is the base change of a finite morphism of finite presentation `X' ⟶ Y_E`, étale over
`U_E`, for an intermediate field `E ⊇ E₀` finitely generated over `K`
(`AlgebraicGeometry.Scheme.Hom.exists_fg_isPullback_isFinite_etale_pullback_snd`), and then also for
every intermediate field containing `E`
(`CategoryTheory.IsPullback.exists_isPullback_isFinite_etale_pullback_snd_of_le`).
The finitely generated intermediate fields form a directed family exhausting `L`, so `Spec L` is the
cofiltered limit of their spectra, and `Y_L` that of the `Y_E`. The descent theorem for finite
morphisms along cofiltered limits (`CategoryTheory.Limits.IsLimit.exists_isPullback_isFinite`) gives
the finite model, and étaleness over `U_E` descends from `U_L` along the surjective, flat and
quasi-compact base change `U_L ⟶ U_E` of `Spec L ⟶ Spec E`. Without an étale locus, every finite
morphism of finite presentation to `Y_L` has such a finite model
(`AlgebraicGeometry.Scheme.Hom.exists_fg_isPullback_isFinite`), again over every larger
intermediate field (`CategoryTheory.IsPullback.exists_isPullback_isFinite_of_le`).

With `K = ℚ`, `E₀ = ⊥`, `Y` the projective line over `E₀` and `U` the complement of `0`, `1` and
`∞`, this defines a finite cover of the projective line over an algebraically closed field `L` of
characteristic zero, étale away from three points, over the relative algebraic closure in `L` of a
finitely generated extension of `ℚ`, which is again algebraically closed. Finitely many such covers
are defined over one such field
(`AlgebraicGeometry.exists_fg_forall_le_isPullback_isFinite_etale_pullback_snd`).
Whether the source of the cover is geometrically integral is the same over that field and over `L`:
geometric integrality is stable under base change and descends along the surjection
`Spec L ⟶ Spec E` (`AlgebraicGeometry.GeometricallyIntegral.descendsAlong_surjective`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_fg_isPullback_isFinite`: a finite morphism of finite
  presentation to `Y_L` is the base change of one over a finitely generated intermediate field.
* `CategoryTheory.IsPullback.exists_isPullback_isFinite_of_le`: such a model over an intermediate
  field gives one over every larger intermediate field.
* `AlgebraicGeometry.Scheme.Hom.exists_fg_isPullback_isFinite_etale_pullback_snd`: a finite morphism
  of finite presentation to `Y_L`, étale over `U_L`, is the base change of one over a finitely
  generated intermediate field.
* `CategoryTheory.IsPullback.exists_isPullback_isFinite_etale_pullback_snd_of_le`: such a model over
  an intermediate field gives one over every larger intermediate field.
* `AlgebraicGeometry.exists_fg_forall_le_isPullback_isFinite_etale_pullback_snd`: finitely many such
  morphisms have models over one finitely generated intermediate field and over every larger one.

## References

* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)),
  [Tag 01ZO](https://stacks.math.columbia.edu/tag/01ZO) and Lemma 32.8.10
  ([Tag 07RP](https://stacks.math.columbia.edu/tag/07RP)).
-/

public section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

variable {K : Type*} {L : Type u} [Field K] [Field L] [Algebra K L]

/-- **Finite morphisms descend to a finitely generated subfield.** Let `L / K` be a field
extension, `E₀` an intermediate field finitely generated over `K` and `Y` a quasi-compact
quasi-separated scheme over `Spec E₀`. A finite morphism `f : X ⟶ Y_L` of finite presentation is
the base change of a finite morphism `X' ⟶ Y_E` of finite presentation for some intermediate field
`E ⊇ E₀` finitely generated over `K`. -/
theorem Scheme.Hom.exists_fg_isPullback_isFinite {E₀ : IntermediateField K L} (hE₀ : E₀.FG)
    {X Y : Scheme.{u}} (q : Y ⟶ Spec (.of E₀)) [QuasiCompact q] [QuasiSeparated q]
    (f : X ⟶ pullback (Spec.algebraMap E₀ L) q) [IsFinite f] [LocallyOfFinitePresentation f] :
    ∃ (E : IntermediateField K L) (hE : E₀ ≤ E), E.FG ∧ ∃ (X' : Scheme.{u})
      (g : X' ⟶ pullback
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hE).toRingHom)) q)
      (_ : IsFinite g) (_ : LocallyOfFinitePresentation g) (a : X ⟶ X'),
      IsPullback a f g (pullback.map (Spec.algebraMap E₀ L) q
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hE).toRingHom)) q
        (Spec.algebraMap E L) (𝟙 Y) (𝟙 _)
        (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)) := by
  -- `Spec L` is the limit of the spectra of the finitely generated intermediate fields, so `Y_L`
  -- is the limit of the base changes of `Y` to them.
  let F := OrderHom.Subtype.val fun E : IntermediateField K L ↦ E.FG
  let i₀ : {E : IntermediateField K L // E.FG}ᵒᵖ := op ⟨E₀, hE₀⟩
  let D := intermediateFieldSpecDiagram F
  let q' : Y ⟶ D.obj i₀ := q
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated q
  have : CompactSpace ((D.pullbackOver q').obj (Over.mk (𝟙 i₀))) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map (𝟙 i₀)) q')
  have : QuasiSeparatedSpace ((D.pullbackOver q').obj (Over.mk (𝟙 i₀))) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map (𝟙 i₀)) q')
  let f' : X ⟶ pullback ((intermediateFieldSpecCone F).π.app i₀) q' := f
  let : IsFinite f' := ‹IsFinite f›
  let : LocallyOfFinitePresentation f' := ‹LocallyOfFinitePresentation f›
  obtain ⟨j, _, X', g, _, _, a, sq⟩ :=
    ((isLimitIntermediateFieldSpecCone F TauCeti.IntermediateField.iSup_fg_eq_top).pullbackOver
      q').exists_isPullback_isFinite (Over.mk (𝟙 i₀)) f'
  exact ⟨j.left.unop.val, j.hom.unop.le, j.left.unop.property, X', g, ‹_›, ‹_›, a, sq⟩

/-- Let `E₀ ≤ E` be intermediate fields of `L / K`, `Y` a scheme over `Spec E₀` and
`f : X ⟶ Y_L` the base change of a finite morphism `g : X' ⟶ Y_E` of finite presentation. Then
over every intermediate field `E' ⊇ E`, `f` is the base change of a finite morphism `X'' ⟶ Y_E'`
of finite presentation, namely the base change of `g` along `Y_E' ⟶ Y_E`. -/
theorem _root_.CategoryTheory.IsPullback.exists_isPullback_isFinite_of_le
    {E₀ E : IntermediateField K L} {hE : E₀ ≤ E} {X Y X' : Scheme.{u}} {q : Y ⟶ Spec (.of E₀)}
    {f : X ⟶ pullback (Spec.algebraMap E₀ L) q}
    {g : X' ⟶ pullback (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hE).toRingHom)) q}
    {a : X ⟶ X'} [IsFinite g] [LocallyOfFinitePresentation g]
    (sq : IsPullback a f g (pullback.map (Spec.algebraMap E₀ L) q
      (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hE).toRingHom)) q
      (Spec.algebraMap E L) (𝟙 Y) (𝟙 _)
      (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)))
    {E' : IntermediateField K L} (h : E ≤ E') :
    ∃ (X'' : Scheme.{u}) (g' : X'' ⟶ pullback
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q)
      (_ : IsFinite g') (_ : LocallyOfFinitePresentation g') (a' : X ⟶ X''),
      IsPullback a' f g' (pullback.map (Spec.algebraMap E₀ L) q
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q
        (Spec.algebraMap E' L) (𝟙 Y) (𝟙 _)
        (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)) := by
  -- The base change map `Y_E' ⟶ Y_E`; the map `Y_L ⟶ Y_E` factors through it.
  let m := pullback.map
    (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q
    (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hE).toRingHom)) q
    (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)) (𝟙 Y) (𝟙 _)
    (by rw [Category.comp_id, Spec.map_inclusion_comp_map_inclusion]) (by simp)
  have hm : pullback.map (Spec.algebraMap E₀ L) q
      (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q
      (Spec.algebraMap E' L) (𝟙 Y) (𝟙 _)
      (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp) ≫ m =
      pullback.map (Spec.algebraMap E₀ L) q
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion hE).toRingHom)) q
        (Spec.algebraMap E L) (𝟙 Y) (𝟙 _)
        (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp) := by
    simp only [m, pullback.map_comp, Category.comp_id, Spec.algebraMap_comp_map_inclusion]
  rw [← hm] at sq
  exact ⟨_, pullback.snd g m, inferInstance, inferInstance, _,
    sq.of_right' (IsPullback.of_hasPullback g m)⟩

/-- **Finite covers descend to a finitely generated subfield.** Let `L / K` be a field extension,
`E₀` an intermediate field finitely generated over `K`, `Y` quasi-compact and quasi-separated over
`E₀`, and `u : U ⟶ Y` any morphism. A finite morphism of finite presentation `f : X ⟶ Y_L`, étale
over `U_L`, is the base change of a finite morphism of finite presentation `X' ⟶ Y_E`, étale over
`U_E`, for some intermediate field `E ⊇ E₀` finitely generated over `K`. -/
theorem Scheme.Hom.exists_fg_isPullback_isFinite_etale_pullback_snd {E₀ : IntermediateField K L}
    (hE₀ : E₀.FG) {X Y U : Scheme.{u}} (q : Y ⟶ Spec (.of E₀)) [QuasiCompact q] [QuasiSeparated q]
    (u : U ⟶ Y) (f : X ⟶ pullback (Spec.algebraMap E₀ L) q) [IsFinite f]
    [LocallyOfFinitePresentation f]
    (hf : Etale (pullback.snd f (pullback.mapSnd (Spec.algebraMap E₀ L) q (u ≫ q) u rfl))) :
    ∃ (E : IntermediateField K L) (h : E₀ ≤ E), E.FG ∧ ∃ (X' : Scheme.{u})
      (g : X' ⟶ pullback (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)) q)
      (_ : IsFinite g) (_ : LocallyOfFinitePresentation g)
      (_ : Etale (pullback.snd g (pullback.mapSnd
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)) q (u ≫ q) u rfl)))
      (a : X ⟶ X'), IsPullback a f g (pullback.map (Spec.algebraMap E₀ L) q
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)) q
        (Spec.algebraMap E L) (𝟙 Y) (𝟙 _)
        (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)) := by
  -- The finitely generated intermediate fields form a directed family exhausting `L`.
  let F := OrderHom.Subtype.val fun E : IntermediateField K L ↦ E.FG
  have hF : ⨆ E, F E = ⊤ := TauCeti.IntermediateField.iSup_fg_eq_top
  -- `Spec L` is the limit of their spectra; `Y` lies over the member `Spec E₀`.
  let i₀ : {E : IntermediateField K L // E.FG}ᵒᵖ := op ⟨E₀, hE₀⟩
  let c := intermediateFieldSpecCone F
  -- Read `q` and `f` as maps to the member `Spec E₀` at `i₀` and to its base change `Y_L`.
  let q' : Y ⟶ (intermediateFieldSpecDiagram F).obj i₀ := q
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated q
  let f' : X ⟶ pullback (c.π.app i₀) q' := f
  let : IsFinite f' := ‹IsFinite f›
  let : LocallyOfFinitePresentation f' := ‹LocallyOfFinitePresentation f›
  -- Descend `f` to a finite model `g` over `Y_E` whose restriction to `U_E` is étale after base
  -- change to `U_L`.
  obtain ⟨j, X', g, _, _, b, sq, hp⟩ := (isLimitIntermediateFieldSpecCone F hF
    ).exists_isPullback_isFinite_etale_pullback_snd_pullback_snd q' u f' hf
  -- Étaleness over `U_E` descends along `U_L ⟶ U_E`, a base change of `Spec L ⟶ Spec E`.
  have hψ : IsPullback (pullback.fst _ _) ((c.pullbackOver (u ≫ q')).π.app j)
      (c.π.app j.left) (pullback.fst _ _) :=
    (IsPullback.pullback_map_fst (by rw [Category.comp_id, c.w]) (.id_vert (u ≫ q'))).flip
  have hL : IsFpqcCover (Spec.algebraMap j.left.unop.val L) := inferInstance
  have := IsFpqcCover.descendsAlong @Etale
  have hg : Etale (pullback.snd g (pullback.mapSnd _ q' (u ≫ q') u rfl)) :=
    MorphismProperty.of_pullback_snd_of_descendsAlong (Q := @IsFpqcCover)
      (MorphismProperty.of_isPullback hψ hL) hp
  exact ⟨j.left.unop.val, j.hom.unop.le, j.left.unop.property, X', g, ‹_›, ‹_›, hg, b, sq⟩

/-- Let `E₀ ≤ E₁ ≤ E₂` be intermediate fields of `L / K`. If `X ⟶ Y_L` is the base change of a
finite morphism of finite presentation `X₁ ⟶ Y_E₁` that is étale over `U_E₁`, then it is also the
base change of a finite morphism of finite presentation `X₂ ⟶ Y_E₂` that is étale over `U_E₂`. -/
theorem _root_.CategoryTheory.IsPullback.exists_isPullback_isFinite_etale_pullback_snd_of_le
    {E₀ E₁ E₂ : IntermediateField K L} {h₁ : E₀ ≤ E₁} {X Y U X₁ : Scheme.{u}}
    {q : Y ⟶ Spec (.of E₀)} (u : U ⟶ Y) {f : X ⟶ pullback (Spec.algebraMap E₀ L) q}
    {g : X₁ ⟶ pullback (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom)) q}
    {a : X ⟶ X₁} [IsFinite g] [LocallyOfFinitePresentation g]
    (hg : Etale (pullback.snd g (pullback.mapSnd
      (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom)) q (u ≫ q) u rfl)))
    (sq : IsPullback a f g (pullback.map (Spec.algebraMap E₀ L) q
      (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom)) q
      (Spec.algebraMap E₁ L) (𝟙 Y) (𝟙 _)
      (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)))
    (h₂ : E₁ ≤ E₂) :
    ∃ (X₂ : Scheme.{u}) (g₂ : X₂ ⟶ pullback
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom)) q)
      (_ : IsFinite g₂) (_ : LocallyOfFinitePresentation g₂)
      (_ : Etale (pullback.snd g₂ (pullback.mapSnd
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom)) q
        (u ≫ q) u rfl)))
      (a₂ : X ⟶ X₂), IsPullback a₂ f g₂ (pullback.map (Spec.algebraMap E₀ L) q
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom)) q
        (Spec.algebraMap E₂ L) (𝟙 Y) (𝟙 _)
        (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)) := by
  -- `Spec E₂ ⟶ Spec E₀` factors through `Spec E₂ ⟶ Spec E₁`.
  have hι := Spec.map_inclusion_comp_map_inclusion h₁ h₂
  -- The base change maps `Z_E₂ ⟶ Z_E₁`, for `Z` over `Spec E₀`.
  let m {Z : Scheme.{u}} (r : Z ⟶ Spec (.of E₀)) := pullback.map
    (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom)) r
    (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom)) r
    (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₂).toRingHom)) (𝟙 Z) (𝟙 _)
    (by rw [Category.comp_id, hι]) (by simp)
  have hm : pullback.map (Spec.algebraMap E₀ L) q
      (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom)) q
      (Spec.algebraMap E₂ L) (𝟙 Y) (𝟙 _)
      (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp) ≫ m q =
      pullback.map (Spec.algebraMap E₀ L) q
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom)) q
        (Spec.algebraMap E₁ L) (𝟙 Y) (𝟙 _)
        (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp) := by
    simp only [m, pullback.map_comp, Category.comp_id, Spec.algebraMap_comp_map_inclusion]
  rw [← hm] at sq
  refine ⟨_, pullback.snd g (m q), inferInstance, inferInstance, ?_, _,
    sq.of_right' (IsPullback.of_hasPullback g (m q))⟩
  -- Over `U`, the base change of `g` along `U_E₂ ⟶ Y_E₂ ⟶ Y_E₁` is that along `U_E₂ ⟶ U_E₁ ⟶ Y_E₁`.
  refine MorphismProperty.pullback_snd_pullback_snd g (m q) _ _ (m (u ≫ q)) ?_ hg
  simp only [m, pullback.mapSnd_def, pullback.map_comp, Category.id_comp, Category.comp_id]

/-- **Finitely many finite covers descend to a finitely generated subfield.** Let `L / K` be a
field extension and `E₀` an intermediate field finitely generated over `K`. Take finitely many
quasi-compact quasi-separated schemes `Y j` over `E₀`, morphisms `U j ⟶ Y j`, and
finite morphisms of finite presentation `X j ⟶ (Y j)_L`, étale over `(U j)_L`. There is an
intermediate field `E ⊇ E₀`, finitely generated over `K`, such that over every intermediate field
`E' ⊇ E` each of them is the base change of a finite morphism of finite presentation
`X' ⟶ (Y j)_E'`, étale over `(U j)_E'`. -/
theorem exists_fg_forall_le_isPullback_isFinite_etale_pullback_snd {κ : Type*} [Finite κ]
    {E₀ : IntermediateField K L} (hE₀ : E₀.FG) {X Y U : κ → Scheme.{u}}
    (q : ∀ j, Y j ⟶ Spec (.of E₀)) [∀ j, QuasiCompact (q j)] [∀ j, QuasiSeparated (q j)]
    (u : ∀ j, U j ⟶ Y j) (f : ∀ j, X j ⟶ pullback (Spec.algebraMap E₀ L) (q j))
    [∀ j, IsFinite (f j)] [∀ j, LocallyOfFinitePresentation (f j)]
    (hf : ∀ j, Etale (pullback.snd (f j)
      (pullback.mapSnd (Spec.algebraMap E₀ L) (q j) (u j ≫ q j) (u j) rfl))) :
    ∃ (E : IntermediateField K L) (hE : E₀ ≤ E), E.FG ∧
      ∀ (E' : IntermediateField K L) (h : E ≤ E') (j : κ), ∃ (X' : Scheme.{u})
        (g : X' ⟶ pullback
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) (q j))
        (_ : IsFinite g) (_ : LocallyOfFinitePresentation g)
        (_ : Etale (pullback.snd g (pullback.mapSnd
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom))
          (q j) (u j ≫ q j) (u j) rfl)))
        (a : X j ⟶ X'), IsPullback a (f j) g (pullback.map (Spec.algebraMap E₀ L) (q j)
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) (q j)
          (Spec.algebraMap E' L) (𝟙 (Y j)) (𝟙 _)
          (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)) := by
  choose E hE hFG X' g _ _ hg a sq using
    fun j ↦ Scheme.Hom.exists_fg_isPullback_isFinite_etale_pullback_snd hE₀ (q j) (u j) (f j) (hf j)
  refine ⟨E₀ ⊔ ⨆ j, E j, le_sup_left, IntermediateField.fg_sup hE₀ (IntermediateField.fg_iSup hFG),
    fun E' h j ↦ ?_⟩
  exact (sq j).exists_isPullback_isFinite_etale_pullback_snd_of_le (u j) (hg j)
    ((le_iSup E j).trans (le_sup_right.trans h))

end AlgebraicGeometry
