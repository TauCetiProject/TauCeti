/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.DirectedUnion
import TauCeti.AlgebraicGeometry.Descent.Restrict
import TauCeti.AlgebraicGeometry.Limits.FieldExtension.Finite
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.FieldTheory.IntermediateField.FG

/-!
# Rational points and branch sections descend to a finitely generated subfield

Let `L / K` be a field extension, `E₀` an intermediate field finitely generated over `K`, and `Y`
a scheme locally of finite type over `E₀`. Write `Y_E` for the base change of `Y` to an
intermediate field `E ⊇ E₀`. An `L`-point of `Y` over `E₀` factors through `Spec E` for some
intermediate field `E ⊇ E₀` finitely generated over `K`, and then through `Spec E'` for every
intermediate field `E'` containing `E`
(`AlgebraicGeometry.exists_fg_forall_le_algebraMap_comp_eq`). In terms of sections, finitely many
sections of `Y_L ⟶ Spec L` are base changes of sections of `Y_E' ⟶ Spec E'` over every such `E'`
(`AlgebraicGeometry.exists_fg_forall_le_forall_section`).

These are the branch sections of a cover. Let `Y` be moreover quasi-compact, and let `f : X ⟶ Y_L`
be finite and étale over the complement of the images of finitely many sections `σ` of
`Y_L ⟶ Spec L`. Then
`f`, together with the sections `σ`, is the base change of a finite morphism `X' ⟶ Y_E'` of finite
presentation, étale over the complement of the images of the descended sections `τ`, over every
intermediate field `E'` containing a fixed `E ⊇ E₀` finitely generated over `K`
(`AlgebraicGeometry.exists_fg_forall_le_isPullback_isFinite_etale_of_sections`). With `K = ℚ`,
`E₀ = ⊥`, `Y` the projective line and `L` algebraically closed of characteristic zero, the
algebraic closure of `E` in `L` is such an `E'`: a finite cover of the projective line over `L`
branched only over three points is defined, with its branch points, over the algebraic closure of
a finitely generated extension of `ℚ`.

The descent of points is that of morphisms from `Spec L`, the cofiltered limit of the spectra of
the finitely generated intermediate fields, to a scheme locally of finite presentation
(`CategoryTheory.Limits.IsLimit.exists_π_app_comp_eq_of_locallyOfFinitePresentation`, Stacks, Tag
01ZC). The finite model comes from the descent of finite morphisms along such limits
(`AlgebraicGeometry.Scheme.Hom.exists_fg_isPullback_isFinite`). The image of a section over a field
is closed, so the complement of the descended sections is open, and its preimage in `Y_L` is the
complement of the sections `σ` (`AlgebraicGeometry.Scheme.Pullback.range_section_of_isPullback`).
Finite étaleness over that open descends along the fpqc base change `Y_L ⟶ Y_E'`
(`CategoryTheory.IsPullback.isFinite_and_etale_morphismRestrict_iff_of_sections`).

## Main results

* `AlgebraicGeometry.exists_fg_forall_le_algebraMap_comp_eq`: an `L`-point of a scheme locally of
  finite type over `E₀` is defined over every intermediate field containing a fixed finitely
  generated one.
* `AlgebraicGeometry.exists_fg_forall_le_forall_section`: finitely many sections of `Y_L ⟶ Spec L`
  are base changes of sections of `Y_E' ⟶ Spec E'`.
* `AlgebraicGeometry.exists_fg_forall_le_isPullback_isFinite_etale_of_sections`: a finite cover of
  `Y_L` étale off finitely many sections descends, with the sections, to a finite cover étale off
  the descended sections.

## References

* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)),
  [Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC) and Lemma 32.8.10
  ([Tag 07RP](https://stacks.math.columbia.edu/tag/07RP)).
* The Stacks Project, Chapter *Descent*, Section 35.23, for properties of morphisms local in the
  fpqc topology on the target.
-/

public section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

universe u

variable {K : Type*} {L : Type u} [Field K] [Field L] [Algebra K L]

/-- **Rational points descend to a finitely generated subfield.** Let `L / K` be a field
extension, `E₀` an intermediate field finitely generated over `K` and `Y` a scheme locally of
finite type over `Spec E₀`. For every `L`-point `a : Spec L ⟶ Y` over `Spec E₀`, there is an
intermediate field `E ⊇ E₀` finitely generated over `K` such that for every intermediate field
`E' ⊇ E`, `a` factors as `Spec L ⟶ Spec E' ⟶ Y` through an `E'`-point of `Y` over `Spec E₀`. -/
theorem exists_fg_forall_le_algebraMap_comp_eq {E₀ : IntermediateField K L} (hE₀ : E₀.FG)
    {Y : Scheme.{u}} (q : Y ⟶ Spec (.of E₀)) [LocallyOfFiniteType q] (a : Spec (.of L) ⟶ Y)
    (ha : a ≫ q = Spec.algebraMap E₀ L) :
    ∃ (E : IntermediateField K L) (hE : E₀ ≤ E), E.FG ∧
      ∀ (E' : IntermediateField K L) (h : E ≤ E'), ∃ b : Spec (.of E') ⟶ Y,
        Spec.algebraMap E' L ≫ b = a ∧
          b ≫ q =
            Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom) := by
  -- `Spec L` is the limit of the spectra of the finitely generated intermediate fields, and `Y`
  -- lies over the member `Spec E₀`.
  let F := OrderHom.Subtype.val fun E : IntermediateField K L ↦ E.FG
  let i₀ : {E : IntermediateField K L // E.FG}ᵒᵖ := op ⟨E₀, hE₀⟩
  have : LocallyOfFinitePresentation q :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let q' : Y ⟶ (intermediateFieldSpecDiagram F).obj i₀ := q
  have : LocallyOfFinitePresentation q' := ‹LocallyOfFinitePresentation q›
  obtain ⟨⟨E, hE⟩, t, b, hb, hbq⟩ :=
    (isLimitIntermediateFieldSpecCone F TauCeti.IntermediateField.iSup_fg_eq_top
      ).exists_π_app_comp_eq_of_locallyOfFinitePresentation q' a ha
  -- Read the stage `b` as an `E`-point of `Y` over `Spec E₀`.
  let b' : Spec (.of E) ⟶ Y := b
  have hb' : Spec.algebraMap E L ≫ b' = a := hb
  have hbq' : b' ≫ q =
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion t.unop.le).toRingHom) := hbq
  refine ⟨E, t.unop.le, hE, fun E' h ↦
    ⟨Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom) ≫ b', ?_, ?_⟩⟩
  · rw [Spec.algebraMap_comp_map_inclusion_assoc, hb']
  · rw [Category.assoc, hbq', Spec.map_inclusion_comp_map_inclusion]

/-- **Sections descend to a finitely generated subfield.** Let `L / K` be a field extension,
`E₀` an intermediate field finitely generated over `K` and `Y` a scheme locally of finite type
over `Spec E₀`. For finitely many sections `σ m` of the base change `Y_L ⟶ Spec L`, there is an
intermediate field `E ⊇ E₀` finitely generated over `K` such that for every intermediate field
`E' ⊇ E`, each `σ m` lies over a section `τ` of `Y_E' ⟶ Spec E'`: its composite with the base
change map `Y_L ⟶ Y_E'` is `Spec L ⟶ Spec E'` followed by `τ`. -/
theorem exists_fg_forall_le_forall_section {κ : Type*} [Finite κ] {E₀ : IntermediateField K L}
    (hE₀ : E₀.FG) {Y : Scheme.{u}} (q : Y ⟶ Spec (.of E₀)) [LocallyOfFiniteType q]
    (σ : κ → (Spec (.of L) ⟶ pullback (Spec.algebraMap E₀ L) q))
    (hσ : ∀ m, σ m ≫ pullback.fst _ _ = 𝟙 _) :
    ∃ (E : IntermediateField K L) (hE : E₀ ≤ E), E.FG ∧
      ∀ (E' : IntermediateField K L) (h : E ≤ E') (m : κ), ∃ τ : Spec (.of E') ⟶ pullback
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q,
        τ ≫ pullback.fst _ _ = 𝟙 _ ∧
          σ m ≫ pullback.map (Spec.algebraMap E₀ L) q
              (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q
              (Spec.algebraMap E' L) (𝟙 Y) (𝟙 _)
              (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp) =
            Spec.algebraMap E' L ≫ τ := by
  -- Descend the `L`-point `σ m ≫ pullback.snd` of `Y` for each `m`.
  choose E hE hfg H using fun m ↦ exists_fg_forall_le_algebraMap_comp_eq hE₀ q
    (σ m ≫ pullback.snd _ _) (by rw [Category.assoc, ← pullback.condition, reassoc_of% hσ m])
  refine ⟨E₀ ⊔ ⨆ m, E m, le_sup_left, IntermediateField.fg_sup hE₀ (IntermediateField.fg_iSup hfg),
    fun E' h m ↦ ?_⟩
  obtain ⟨b, hb, hbq⟩ := H m E' ((le_iSup E m).trans (le_sup_right.trans h))
  refine ⟨pullback.lift (𝟙 _) b (by rw [Category.id_comp, hbq]), pullback.lift_fst .., ?_⟩
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, Category.comp_id]
    rw [reassoc_of% hσ m]
  · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, hb]

/-- **Finite covers étale off finitely many sections descend, with the sections, to a finitely
generated subfield.** Let `L / K` be a field extension, `E₀` an intermediate field finitely
generated over `K` and `Y` a quasi-compact scheme locally of finite type over `Spec E₀`. Let `σ m`
be finitely many sections of `Y_L ⟶ Spec L`, and `f : X ⟶ Y_L` a finite morphism which is étale
over the complement `U'` of their images. There is an intermediate field `E ⊇ E₀` finitely
generated over `K` such that over every intermediate field `E' ⊇ E`:
* each `σ m` lies over a section `τ m` of `Y_E' ⟶ Spec E'`;
* `f` is the base change of a finite morphism `g : X' ⟶ Y_E'` of finite presentation along
  `Y_L ⟶ Y_E'`;
* the complement of the images of the `τ m` is open, and `g` is étale over it. -/
theorem exists_fg_forall_le_isPullback_isFinite_etale_of_sections {κ : Type*} [Finite κ]
    {E₀ : IntermediateField K L} (hE₀ : E₀.FG) {X Y : Scheme.{u}} (q : Y ⟶ Spec (.of E₀))
    [QuasiCompact q] [LocallyOfFiniteType q]
    (σ : κ → (Spec (.of L) ⟶ pullback (Spec.algebraMap E₀ L) q))
    (hσ : ∀ m, σ m ≫ pullback.fst _ _ = 𝟙 _) (f : X ⟶ pullback (Spec.algebraMap E₀ L) q)
    [IsFinite f] {U' : (pullback (Spec.algebraMap E₀ L) q).Opens}
    (hU' : (U' : Set _) = (⋃ m, Set.range (σ m))ᶜ)
    (hf : Etale (f ∣_ U')) :
    ∃ (E : IntermediateField K L) (hE : E₀ ≤ E), E.FG ∧
      ∀ (E' : IntermediateField K L) (h : E ≤ E'), ∃ (τ : κ → (Spec (.of E') ⟶ pullback
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q))
        (X' : Scheme.{u}) (g : X' ⟶ pullback
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q)
        (_ : IsFinite g) (_ : LocallyOfFinitePresentation g) (a : X ⟶ X'),
        (∀ m, τ m ≫ pullback.fst _ _ = 𝟙 _ ∧
          σ m ≫ pullback.map (Spec.algebraMap E₀ L) q
              (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q
              (Spec.algebraMap E' L) (𝟙 Y) (𝟙 _)
              (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp) =
            Spec.algebraMap E' L ≫ τ m) ∧
        IsPullback a f g (pullback.map (Spec.algebraMap E₀ L) q
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q
          (Spec.algebraMap E' L) (𝟙 Y) (𝟙 _)
          (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)) ∧
        IsOpen (⋃ m, Set.range (τ m))ᶜ ∧
        ∀ U : (pullback (Spec.map
            (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) q).Opens,
          (U : Set _) = (⋃ m, Set.range (τ m))ᶜ → Etale (g ∣_ U) := by
  -- Over a field, `Y` and `Y_L` are locally Noetherian: `Y` is quasi-separated, and the finite
  -- morphism `f` is of finite presentation.
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  have : QuasiSeparated q := QuasiSeparated.of_quasiSeparatedSpace q
  have : IsLocallyNoetherian (pullback (Spec.algebraMap E₀ L) q) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst (Spec.algebraMap E₀ L) q)
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  obtain ⟨E₁, h₁, hfg₁, Hσ⟩ := exists_fg_forall_le_forall_section hE₀ q σ hσ
  obtain ⟨E₂, h₂, hfg₂, X₂, g₂, _, _, a₂, sq₂⟩ := Scheme.Hom.exists_fg_isPullback_isFinite hE₀ q f
  refine ⟨E₁ ⊔ E₂, le_sup_of_le_left h₁, IntermediateField.fg_sup hfg₁ hfg₂, fun E' h ↦ ?_⟩
  choose τ hτ using Hσ E' (le_sup_left.trans h)
  obtain ⟨X', g, _, _, a, sq⟩ := sq₂.exists_isPullback_isFinite_of_le (le_sup_right.trans h)
  refine ⟨τ, X', g, ‹_›, ‹_›, a, hτ, sq, ?_, fun U hU ↦ ?_⟩
  · -- The image of a section over a field is a closed point.
    refine (isClosed_iUnion_of_finite fun m ↦ ?_).isOpen_compl
    have := isClosedImmersion_of_comp_eq_id _ (τ m) (hτ m).1
    exact (τ m).isClosedEmbedding.isClosed_range
  -- `Y_L` is the base change of `Y_E'` along `Spec L ⟶ Spec E'`, and finite étaleness off the
  -- sections descends along it.
  have hY := IsPullback.pullback_map_fst (pX := Spec.map (CommRingCat.ofHom
      (IntermediateField.inclusion ((h₁.trans le_sup_left).trans h)).toRingHom))
    (pX' := Spec.algebraMap E₀ L) (iX := Spec.algebraMap E' L)
    (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (IsPullback.id_vert q)
  exact ((hY.isFinite_and_etale_morphismRestrict_iff_of_sections sq (fun m ↦ (hτ m).1) hσ
    (fun m ↦ (hτ m).2) hU hU').mp ⟨inferInstance, hf⟩).2

end AlgebraicGeometry
