/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.FieldExtension.DirectedUnion
public import TauCeti.AlgebraicGeometry.Limits.Finite.Descent
import TauCeti.CategoryTheory.MorphismProperty.Limits
import TauCeti.FieldTheory.IntermediateField.FG

/-!
# Finite covers over a field descend to a finitely generated subfield

Let `L / K` be a field extension, `E₀` an intermediate field finitely generated over `K`, and `Y` a
quasi-compact quasi-separated scheme over `E₀`, such as the projective line. Let `u : U ⟶ Y` be
quasi-compact, for instance the inclusion of the complement of finitely many rational points. A
finite morphism of finite presentation `f : X ⟶ Y_L` to the base change of `Y` to `L`, étale over
`U_L`, is the base change of a finite morphism of finite presentation `X' ⟶ Y_E`, étale over
`U_E`, for an intermediate field `E ⊇ E₀` finitely generated over `K`
(`AlgebraicGeometry.Scheme.Hom.exists_fg_isPullback_isFinite_etale_pullback_snd`), and then also for
every intermediate field containing `E`
(`CategoryTheory.IsPullback.exists_isPullback_isFinite_etale_pullback_snd_of_le`).
The finitely generated intermediate fields form a directed family exhausting `L`, so `Spec L` is the
cofiltered limit of their spectra. As `Y` lies over the member `Spec E₀`, the descent theorem for
finite morphisms along cofiltered limits applies
(`CategoryTheory.Limits.IsLimit.exists_isPullback_isFinite_etale_pullback_snd`).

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

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

universe u

variable {K : Type*} {L : Type u} [Field K] [Field L] [Algebra K L]

/-- **Finite covers descend to a finitely generated subfield.** Let `L / K` be a field extension,
`E₀` an intermediate field finitely generated over `K`, `Y` quasi-compact and quasi-separated over
`E₀`, and `u : U ⟶ Y` quasi-compact. A finite morphism of finite presentation `f : X ⟶ Y_L`, étale
over `U_L`, is the base change of a finite morphism of finite presentation `X' ⟶ Y_E`, étale over
`U_E`, for some intermediate field `E ⊇ E₀` finitely generated over `K`. -/
theorem Scheme.Hom.exists_fg_isPullback_isFinite_etale_pullback_snd {E₀ : IntermediateField K L}
    (hE₀ : E₀.FG) {X Y U : Scheme.{u}} (q : Y ⟶ Spec (.of E₀)) [QuasiCompact q] [QuasiSeparated q]
    (u : U ⟶ Y) [QuasiCompact u] (f : X ⟶ pullback (Spec.algebraMap E₀ L) q) [IsFinite f]
    [LocallyOfFinitePresentation f]
    (hf : Etale (pullback.snd f (pullback.map (Spec.algebraMap E₀ L) (u ≫ q)
      (Spec.algebraMap E₀ L) q (𝟙 _) u (𝟙 _) (by simp) (by simp)))) :
    ∃ (E : IntermediateField K L) (h : E₀ ≤ E), E.FG ∧ ∃ (X' : Scheme.{u})
      (g : X' ⟶ pullback (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)) q)
      (_ : IsFinite g) (_ : LocallyOfFinitePresentation g)
      (_ : Etale (pullback.snd g (pullback.map
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)) (u ≫ q)
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)) q
        (𝟙 _) u (𝟙 _) (by simp) (by simp))))
      (a : X ⟶ X'), IsPullback a f g (pullback.map (Spec.algebraMap E₀ L) q
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h).toRingHom)) q
        (Spec.algebraMap E L) (𝟙 Y) (𝟙 _)
        (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)) := by
  -- The finitely generated intermediate fields form a directed family exhausting `L`.
  let F : {E : IntermediateField K L // E.FG} →o IntermediateField K L :=
    ⟨Subtype.val, fun _ _ h ↦ h⟩
  have hF : ⨆ E, F E = ⊤ := eq_top_iff.mpr fun x _ ↦
    le_iSup F ⟨IntermediateField.adjoin K {x}, ⟨{x}, by simp⟩⟩
      (IntermediateField.subset_adjoin K _ rfl)
  -- `Spec L` is the limit of their spectra; `Y` lies over the member `Spec E₀`.
  let i₀ : {E : IntermediateField K L // E.FG}ᵒᵖ := op ⟨E₀, hE₀⟩
  let c := intermediateFieldSpecCone F
  -- Read `q` and `f` as morphisms to the member at `i₀` and to its base change to the cone point,
  -- which are `Spec E₀` and `Y_L` by definition.
  let q' : Y ⟶ (intermediateFieldSpecDiagram F).obj i₀ := q
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated q
  let f' : X ⟶ pullback (c.π.app i₀) q' := f
  let : IsFinite f' := ‹IsFinite f›
  let : LocallyOfFinitePresentation f' := ‹LocallyOfFinitePresentation f›
  obtain ⟨j, a, X', g, _, _, hg, b, sq⟩ :=
    (isLimitIntermediateFieldSpecCone F hF).exists_isPullback_isFinite_etale_pullback_snd q' u f' hf
  exact ⟨j.unop.val, a.unop.le, j.unop.property, X', g, ‹_›, ‹_›, hg, b, sq⟩

/-- Let `E₀ ≤ E₁ ≤ E₂` be intermediate fields of `L / K`. If `X ⟶ Y_L` is the base change of a
finite morphism of finite presentation `X₁ ⟶ Y_E₁` that is étale over `U_E₁`, then it is also the
base change of a finite morphism of finite presentation `X₂ ⟶ Y_E₂` that is étale over `U_E₂`. -/
theorem _root_.CategoryTheory.IsPullback.exists_isPullback_isFinite_etale_pullback_snd_of_le
    {E₀ E₁ E₂ : IntermediateField K L} {h₁ : E₀ ≤ E₁} {X Y U X₁ : Scheme.{u}}
    {q : Y ⟶ Spec (.of E₀)} (u : U ⟶ Y) {f : X ⟶ pullback (Spec.algebraMap E₀ L) q}
    {g : X₁ ⟶ pullback (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom)) q}
    {a : X ⟶ X₁} [IsFinite g] [LocallyOfFinitePresentation g]
    (hg : Etale (pullback.snd g (pullback.map
      (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom)) (u ≫ q)
      (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom)) q
      (𝟙 _) u (𝟙 _) (by simp) (by simp))))
    (sq : IsPullback a f g (pullback.map (Spec.algebraMap E₀ L) q
      (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom)) q
      (Spec.algebraMap E₁ L) (𝟙 Y) (𝟙 _)
      (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)))
    (h₂ : E₁ ≤ E₂) :
    ∃ (X₂ : Scheme.{u}) (g₂ : X₂ ⟶ pullback
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom)) q)
      (_ : IsFinite g₂) (_ : LocallyOfFinitePresentation g₂)
      (_ : Etale (pullback.snd g₂ (pullback.map
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom))
        (u ≫ q)
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom)) q
        (𝟙 _) u (𝟙 _) (by simp) (by simp))))
      (a₂ : X ⟶ X₂), IsPullback a₂ f g₂ (pullback.map (Spec.algebraMap E₀ L) q
        (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom)) q
        (Spec.algebraMap E₂ L) (𝟙 Y) (𝟙 _)
        (by rw [Category.comp_id, Spec.algebraMap_comp_map_inclusion]) (by simp)) := by
  -- `Spec E₂ ⟶ Spec E₀` factors through `Spec E₂ ⟶ Spec E₁`.
  have hι : Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₂).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion h₁).toRingHom) =
        Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (h₁.trans h₂)).toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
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
    apply pullback.hom_ext <;>
      simp only [m, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
        Category.comp_id, Spec.algebraMap_comp_map_inclusion]
  rw [← hm] at sq
  refine ⟨_, pullback.snd g (m q), inferInstance, inferInstance, ?_, _,
    sq.of_right' (IsPullback.of_hasPullback g (m q))⟩
  -- Over `U`, the base change of `g` along `U_E₂ ⟶ Y_E₂ ⟶ Y_E₁` is that along `U_E₂ ⟶ U_E₁ ⟶ Y_E₁`.
  refine MorphismProperty.pullback_snd_pullback_snd g (m q) _ _ (m (u ≫ q)) ?_ hg
  apply pullback.hom_ext <;>
    simp only [m, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.comp_id]

/-- **Finitely many finite covers descend to a finitely generated subfield.** Let `L / K` be a
field extension and `E₀` an intermediate field finitely generated over `K`. Take finitely many
quasi-compact quasi-separated schemes `Y j` over `E₀`, quasi-compact morphisms `U j ⟶ Y j`, and
finite morphisms of finite presentation `X j ⟶ (Y j)_L`, étale over `(U j)_L`. There is an
intermediate field `E ⊇ E₀`, finitely generated over `K`, such that over every intermediate field
`E' ⊇ E` each of them is the base change of a finite morphism of finite presentation
`X' ⟶ (Y j)_E'`, étale over `(U j)_E'`. -/
theorem exists_fg_forall_le_isPullback_isFinite_etale_pullback_snd {κ : Type*} [Finite κ]
    {E₀ : IntermediateField K L} (hE₀ : E₀.FG) {X Y U : κ → Scheme.{u}}
    (q : ∀ j, Y j ⟶ Spec (.of E₀)) [∀ j, QuasiCompact (q j)] [∀ j, QuasiSeparated (q j)]
    (u : ∀ j, U j ⟶ Y j) [∀ j, QuasiCompact (u j)]
    (f : ∀ j, X j ⟶ pullback (Spec.algebraMap E₀ L) (q j)) [∀ j, IsFinite (f j)]
    [∀ j, LocallyOfFinitePresentation (f j)]
    (hf : ∀ j, Etale (pullback.snd (f j) (pullback.map (Spec.algebraMap E₀ L) (u j ≫ q j)
      (Spec.algebraMap E₀ L) (q j) (𝟙 _) (u j) (𝟙 _) (by simp) (by simp)))) :
    ∃ (E : IntermediateField K L) (hE : E₀ ≤ E), E.FG ∧
      ∀ (E' : IntermediateField K L) (h : E ≤ E') (j : κ), ∃ (X' : Scheme.{u})
        (g : X' ⟶ pullback
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom)) (q j))
        (_ : IsFinite g) (_ : LocallyOfFinitePresentation g)
        (_ : Etale (pullback.snd g (pullback.map
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom))
          (u j ≫ q j)
          (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (hE.trans h)).toRingHom))
          (q j) (𝟙 _) (u j) (𝟙 _) (by simp) (by simp))))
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
