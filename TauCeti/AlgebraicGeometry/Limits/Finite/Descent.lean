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

/-!
# Finite morphisms descend along cofiltered limits

Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps. A finite morphism `A ⟶ S` of finite presentation is the base change of a finite
morphism of finite presentation `B ⟶ Dⱼ` for some `j`
(`CategoryTheory.Limits.IsLimit.exists_isPullback_isFinite`): `A` descends as a finitely presented
scheme, and finiteness holds at a later stage.

The relative form concerns a quasi-compact quasi-separated scheme `Y` over a member `Dᵢ` and a
finite morphism `A ⟶ Y ×_{Dᵢ} S` of finite presentation which is étale over `U ×_{Dᵢ} S` for a
quasi-compact morphism `U ⟶ Y`, for instance the inclusion of a quasi-compact open. Then `A` is the
base change of a finite morphism `B ⟶ Y ×_{Dᵢ} Dⱼ` of finite presentation which is étale over
`U ×_{Dᵢ} Dⱼ` (`CategoryTheory.Limits.IsLimit.exists_isPullback_isFinite_etale`). For a finite
cover of a curve that is étale away from finitely many branch points, this descends the cover
together with its branch locus.

## Main results

* `CategoryTheory.Limits.IsLimit.exists_isPullback_isFinite`: finite morphisms of finite
  presentation to the limit descend to a finite stage.
* `CategoryTheory.Limits.IsLimit.exists_isPullback_isFinite_etale`: the relative form, keeping
  étaleness over a prescribed quasi-compact `U ⟶ Y`.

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
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)] {c : Cone D}

/-- **Finite morphisms descend along cofiltered limits.** Let `S = lim Dⱼ` be a cofiltered limit
of quasi-compact quasi-separated schemes with affine transition maps. Every finite morphism to `S`
of finite presentation is the base change of a finite morphism of finite presentation to some
`Dⱼ`. -/
theorem exists_isPullback_isFinite (hc : IsLimit c) {A : Scheme.{u}} (α : A ⟶ c.pt) [IsFinite α]
    [LocallyOfFinitePresentation α] :
    ∃ (j : I) (B : Scheme.{u}) (β : B ⟶ D.obj j) (_ : IsFinite β)
      (_ : LocallyOfFinitePresentation β) (a : A ⟶ B), IsPullback a α β (c.π.app j) := by
  obtain ⟨i₀⟩ : Nonempty I := IsCofiltered.nonempty
  -- Descend `A` as a finitely presented scheme.
  obtain ⟨j₁, -, Z, r, _, _, _, b, sq⟩ := hc.exists_isPullback_of_finitePresentation i₀ α
  -- It is finite over a later stage.
  obtain ⟨j₂, a₂, hfin⟩ := hc.exists_isFinite_pullback_snd r (by
    rw [← sq.isoPullback_inv_snd]
    infer_instance)
  refine ⟨j₂, _, pullback.snd r (D.map a₂), hfin, inferInstance,
    pullback.lift b (α ≫ c.π.app j₂) (by simp [sq.w]), ?_⟩
  exact .of_right (by simpa using sq) (by simp) (IsPullback.of_hasPullback r (D.map a₂))

/-- **Finite morphisms descend along cofiltered limits, keeping an étale locus.** Let
`S = lim Dⱼ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine transition
maps, let `Y` be quasi-compact and quasi-separated over a member `Dᵢ`, and let `u : U ⟶ Y` be
quasi-compact. Let `α : A ⟶ Y ×_{Dᵢ} S` be finite of finite presentation, and étale over
`U ×_{Dᵢ} S`. Then for some `Dⱼ` over `Dᵢ`, `α` is the base change of a finite morphism
`β : B ⟶ Y ×_{Dᵢ} Dⱼ` of finite presentation which is étale over `U ×_{Dᵢ} Dⱼ`. -/
theorem exists_isPullback_isFinite_etale (hc : IsLimit c) {i : I} {Y U : Scheme.{u}}
    (q : Y ⟶ D.obj i) [QuasiCompact q] [QuasiSeparated q] (u : U ⟶ Y) [QuasiCompact u]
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
  obtain ⟨j₁, B₁, β₁, _, _, b₁, sq₁⟩ := (hc.pullbackOver q).exists_isPullback_isFinite α
  -- Over the diagram `Dⱼ ×_{Dᵢ} U`, the restriction of `β₁` to `U` becomes étale at a later stage.
  let m (j : Over i) : pullback (D.map j.hom) (u ≫ q) ⟶ pullback (D.map j.hom) q :=
    pullback.map _ _ _ _ (𝟙 _) u (𝟙 _) (by simp) (by simp)
  let mS : pullback (c.π.app i) (u ≫ q) ⟶ pullback (c.π.app i) q :=
    pullback.map _ _ _ _ (𝟙 _) u (𝟙 _) (by simp) (by simp)
  let p := pullback.snd β₁ (m j₁)
  have hm (j : Over i) : (c.pullbackOver (u ≫ q)).π.app j ≫ m j =
      mS ≫ (c.pullbackOver q).π.app j := by
    apply pullback.hom_ext <;> simp [m, mS]
  have hp : Etale (pullback.snd p ((c.pullbackOver (u ≫ q)).π.app j₁)) := by
    have h₁ := (IsPullback.of_hasPullback p ((c.pullbackOver (u ≫ q)).π.app j₁)).paste_horiz
      (IsPullback.of_hasPullback β₁ (m j₁))
    have h₂ := (IsPullback.of_hasPullback α mS).paste_horiz sq₁
    rw [hm] at h₁
    -- Both are base changes of `β₁` along the same morphism `U ×_{Dᵢ} S ⟶ Y ×_{Dᵢ} Dⱼ`.
    rw [← h₁.isoIsPullback_hom_snd _ _ h₂]
    infer_instance
  obtain ⟨j₂, a₂, hp₂⟩ := (hc.pullbackOver (u ≫ q)).exists_etale_pullback_snd p
  -- Base change `β₁` to the stage `j₂`.
  let β₂ := pullback.snd β₁ ((D.pullbackOver q).map a₂)
  rw [← (c.pullbackOver q).w a₂] at sq₁
  refine ⟨j₂.left, j₂.hom, _, β₂, inferInstance, inferInstance, ?_, _,
    sq₁.of_right' (IsPullback.of_hasPullback β₁ ((D.pullbackOver q).map a₂))⟩
  have hmap : m j₂ ≫ (D.pullbackOver q).map a₂ = (D.pullbackOver (u ≫ q)).map a₂ ≫ m j₁ := by
    apply pullback.hom_ext <;> simp [m]
  have h₁ := (IsPullback.of_hasPullback β₂ (m j₂)).paste_horiz
    (IsPullback.of_hasPullback β₁ ((D.pullbackOver q).map a₂))
  have h₂ := (IsPullback.of_hasPullback p ((D.pullbackOver (u ≫ q)).map a₂)).paste_horiz
    (IsPullback.of_hasPullback β₁ (m j₁))
  rw [hmap] at h₁
  -- Both are base changes of `β₁` along the same morphism `U ×_{Dᵢ} Dⱼ ⟶ Y ×_{Dᵢ} Dⱼ₁`.
  rw [← h₁.isoIsPullback_hom_snd _ _ h₂]
  infer_instance

end CategoryTheory.Limits.IsLimit
