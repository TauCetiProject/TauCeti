/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Finite.Basic
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.CategoryTheory.MorphismProperty.Limits

/-!
# Finite morphisms descend along cofiltered limits

Let `S = lim Dⱼ` be a cofiltered limit of schemes with affine transition maps, with a
quasi-compact quasi-separated member `Dᵢ₀`. A finite morphism `A ⟶ S` of finite presentation is the
base change of a finite morphism of finite presentation `B ⟶ Dⱼ` for some `j ⟶ i₀`
(`CategoryTheory.Limits.IsLimit.exists_isPullback_isFinite`): `A` descends as a finitely presented
scheme, and finiteness holds at a later stage.

The relative form concerns a quasi-compact quasi-separated scheme `Y` with a morphism to a member
`Dᵢ` and a finite morphism `A ⟶ Y ×_{Dᵢ} S` of finite presentation which is étale over
`U ×_{Dᵢ} S` for a quasi-compact morphism `U ⟶ Y`, for instance the inclusion of a quasi-compact
open. Then `A` is the base change of a finite morphism `B ⟶ Y ×_{Dᵢ} Dⱼ` of finite presentation
which is étale over `U ×_{Dᵢ} Dⱼ`
(`CategoryTheory.Limits.IsLimit.exists_isPullback_isFinite_etale_pullback_snd`). For a finite cover
of a curve that is étale over the complement `U` of finitely many points already defined over
`Dᵢ`, this descends the cover and keeps it étale over `U`.

## Main results

* `CategoryTheory.Limits.IsLimit.exists_isPullback_isFinite`: finite morphisms of finite
  presentation to the limit descend to a finite stage.
* `CategoryTheory.Limits.IsLimit.exists_isPullback_isFinite_etale_pullback_snd`: the relative form,
  keeping étaleness over a prescribed quasi-compact `U ⟶ Y`.

## References

* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)),
  [Tag 01ZO](https://stacks.math.columbia.edu/tag/01ZO) and Lemma 32.8.10
  ([Tag 07RP](https://stacks.math.columbia.edu/tag/07RP)).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace CategoryTheory.Limits.IsLimit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D}

/-- **Finite morphisms descend along cofiltered limits.** Let `S = lim Dⱼ` be a cofiltered limit
of schemes with affine transition maps, and let `Dᵢ₀` be a quasi-compact quasi-separated member.
Every finite morphism to `S` of finite presentation is the base change of a finite morphism of
finite presentation to some `Dⱼ` with a morphism `j ⟶ i₀`. -/
theorem exists_isPullback_isFinite (hc : IsLimit c) (i₀ : I) [CompactSpace (D.obj i₀)]
    [QuasiSeparatedSpace (D.obj i₀)] {A : Scheme.{u}} (α : A ⟶ c.pt) [IsFinite α]
    [LocallyOfFinitePresentation α] :
    ∃ (j : I) (_ : j ⟶ i₀) (B : Scheme.{u}) (β : B ⟶ D.obj j) (_ : IsFinite β)
      (_ : LocallyOfFinitePresentation β) (a : A ⟶ B), IsPullback a α β (c.π.app j) := by
  -- Descend `A` as a finitely presented scheme.
  obtain ⟨j₁, a₁, Z, r, _, _, _, b, sq⟩ := hc.exists_isPullback_of_finitePresentation i₀ α
  have : CompactSpace (D.obj j₁) := QuasiCompact.compactSpace_of_compactSpace (D.map a₁)
  -- It is finite over a later stage.
  obtain ⟨j₂, a₂, hfin⟩ := hc.exists_isFinite_pullback_snd r (by
    rw [← sq.isoPullback_inv_snd]
    infer_instance)
  rw [← c.w a₂] at sq
  exact ⟨j₂, a₂ ≫ a₁, _, pullback.snd r (D.map a₂), hfin, inferInstance, _,
    sq.of_right' (IsPullback.of_hasPullback r (D.map a₂))⟩

/-- **Finite morphisms descend along cofiltered limits, keeping an étale locus.** Let
`S = lim Dⱼ` be a cofiltered limit of schemes with affine transition maps, let `Y` be a
quasi-compact quasi-separated scheme with a morphism to a member `Dᵢ`, and let `u : U ⟶ Y` be
quasi-compact. Let `α : A ⟶ Y ×_{Dᵢ} S` be finite of finite presentation, and étale over
`U ×_{Dᵢ} S`. Then for some `Dⱼ` over `Dᵢ`, `α` is the base change of a finite morphism
`β : B ⟶ Y ×_{Dᵢ} Dⱼ` of finite presentation which is étale over `U ×_{Dᵢ} Dⱼ`. -/
theorem exists_isPullback_isFinite_etale_pullback_snd (hc : IsLimit c) {i : I} {Y U : Scheme.{u}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (q : Y ⟶ D.obj i) (u : U ⟶ Y) [QuasiCompact u]
    {A : Scheme.{u}} (α : A ⟶ pullback (c.π.app i) q) [IsFinite α]
    [LocallyOfFinitePresentation α]
    (hα : Etale (pullback.snd α
      (pullback.map (c.π.app i) (u ≫ q) (c.π.app i) q (𝟙 _) u (𝟙 _) (by simp) (by simp)))) :
    ∃ (j : I) (a : j ⟶ i) (B : Scheme.{u}) (β : B ⟶ pullback (D.map a) q) (_ : IsFinite β)
      (_ : LocallyOfFinitePresentation β) (_ : Etale (pullback.snd β
        (pullback.map (D.map a) (u ≫ q) (D.map a) q (𝟙 _) u (𝟙 _) (by simp) (by simp))))
      (b : A ⟶ B), IsPullback b α β
        (pullback.map (c.π.app i) q (D.map a) q (c.π.app j) (𝟙 Y) (𝟙 _) (by simp) (by simp)) := by
  -- Descend `α` as a finite morphism to the diagram `Dⱼ ×_{Dᵢ} Y` with limit `S ×_{Dᵢ} Y`.
  have : CompactSpace ((D.pullbackOver q).obj (Over.mk (𝟙 i))) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map (𝟙 i)) q)
  have : QuasiSeparatedSpace ((D.pullbackOver q).obj (Over.mk (𝟙 i))) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd (D.map (𝟙 i)) q)
  obtain ⟨j₁, _, B₁, β₁, _, _, b₁, sq₁⟩ :=
    (hc.pullbackOver q).exists_isPullback_isFinite (Over.mk (𝟙 i)) α
  -- Over the diagram `Dⱼ ×_{Dᵢ} U`, the restriction of `β₁` to `U` becomes étale at a later stage.
  let m (j : Over i) : pullback (D.map j.hom) (u ≫ q) ⟶ pullback (D.map j.hom) q :=
    pullback.map _ _ _ _ (𝟙 _) u (𝟙 _) (by simp) (by simp)
  let mS : pullback (c.π.app i) (u ≫ q) ⟶ pullback (c.π.app i) q :=
    pullback.map _ _ _ _ (𝟙 _) u (𝟙 _) (by simp) (by simp)
  let p := pullback.snd β₁ (m j₁)
  have hm (j : Over i) : (c.pullbackOver (u ≫ q)).π.app j ≫ m j =
      mS ≫ (c.pullbackOver q).π.app j := by
    simp only [m, mS, Cone.pullbackOver, pullback.map_comp, Category.comp_id, Category.id_comp]
  have hp : Etale (pullback.snd p ((c.pullbackOver (u ≫ q)).π.app j₁)) := by
    have h₁ := (IsPullback.of_hasPullback p ((c.pullbackOver (u ≫ q)).π.app j₁)).paste_horiz
      (IsPullback.of_hasPullback β₁ (m j₁))
    have h₂ := (IsPullback.of_hasPullback α mS).paste_horiz sq₁
    rw [hm] at h₁
    -- Both are base changes of `β₁` along the same morphism `U ×_{Dᵢ} S ⟶ Y ×_{Dᵢ} Dⱼ`.
    rw [← h₁.isoIsPullback_hom_snd _ _ h₂]
    infer_instance
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace u
  have : CompactSpace ((D.pullbackOver (u ≫ q)).obj j₁) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd (D.map j₁.hom) (u ≫ q))
  obtain ⟨j₂, a₂, hp₂⟩ := (hc.pullbackOver (u ≫ q)).exists_etale_pullback_snd p
  -- Base change `β₁` to the stage `j₂`.
  let β₂ := pullback.snd β₁ ((D.pullbackOver q).map a₂)
  rw [← (c.pullbackOver q).w a₂] at sq₁
  refine ⟨j₂.left, j₂.hom, _, β₂, inferInstance, inferInstance, ?_, _,
    sq₁.of_right' (IsPullback.of_hasPullback β₁ ((D.pullbackOver q).map a₂))⟩
  have hmap : m j₂ ≫ (D.pullbackOver q).map a₂ = (D.pullbackOver (u ≫ q)).map a₂ ≫ m j₁ := by
    simp only [m, Functor.pullbackOver, pullback.map_comp, Category.comp_id, Category.id_comp]
  have : MorphismProperty.RespectsIso @Etale.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact MorphismProperty.pullback_snd_pullback_snd β₁ ((D.pullbackOver q).map a₂)
    (m j₂) _ (𝟙 _) (by simpa only [Category.id_comp] using hmap)
    (MorphismProperty.pullback_snd_comp_of_iterated_pullback β₁ (m j₁)
      ((D.pullbackOver (u ≫ q)).map a₂) hp₂)

end CategoryTheory.Limits.IsLimit
