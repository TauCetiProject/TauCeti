/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.AlgebraicGeometry.Limits.Finite.Basic
import TauCeti.AlgebraicGeometry.Limits.Finite.Presentation
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

/-!
# Finite étale covers of a cofiltered limit descend to a finite stage

Let `S = lim Dⱼ` be a cofiltered limit of quasi-compact quasi-separated schemes with affine
transition maps. Every finite étale cover `A` of `S` is the base change of a finite étale cover of
some `Dⱼ` (`TauCeti.FiniteEtaleScheme.exists_isPullback_of_isLimit`): finitely presented schemes
descend to a stage, and étaleness and finiteness hold at a later stage. If the diagram lies over a
scheme `X`, a morphism from `A` to a scheme `Y` locally of finite presentation over `X` descends
together with `A` (`TauCeti.FiniteEtaleScheme.exists_isPullback_hom_of_isLimit`). Finite étale
covers of some `Dᵢ` that become isomorphic over `S` are already isomorphic over some `Dⱼ`
(`TauCeti.FiniteEtaleScheme.exists_nonempty_iso_pullback_of_isLimit`).

## Main results

* `TauCeti.FiniteEtaleScheme.exists_isPullback_of_isLimit`: a finite étale cover of `S` descends
  to a finite étale cover of some `Dⱼ`.
* `TauCeti.FiniteEtaleScheme.exists_isPullback_hom_of_isLimit`: the same, together with a morphism
  to a scheme locally of finite presentation over a common base.
* `TauCeti.FiniteEtaleScheme.exists_nonempty_iso_pullback_of_isLimit`: finite étale covers of a
  member of the diagram that are isomorphic over the limit are isomorphic at a finite stage.

## References

* The Stacks Project, Lemma 58.14.1 (tag 0BTV), Lemma 32.10.1 (tag 01ZM) and Lemma 32.8.11
  (tag 081E).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)] [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)] {c : Cone D} (hc : IsLimit c)

include hc

/-- **Finite étale covers descend along cofiltered limits.** Let `S = lim Dⱼ` be a cofiltered limit
of quasi-compact quasi-separated schemes with affine transition maps. Every finite étale cover of
`S` is the base change of a finite étale cover of some `Dⱼ`. -/
theorem exists_isPullback_of_isLimit {A : Scheme.{u}} (α : A ⟶ c.pt) [IsFinite α] [Etale α] :
    ∃ (j : I) (B : Scheme.{u}) (β : B ⟶ D.obj j) (_ : IsFinite β) (_ : Etale β) (a : A ⟶ B),
      IsPullback a α β (c.π.app j) := by
  obtain ⟨i₀⟩ : Nonempty I := IsCofiltered.nonempty
  -- Descend `A` as a finitely presented scheme.
  obtain ⟨j₁, -, Z, r, _, _, _, b, sq⟩ :=
    hc.exists_isPullback_of_finitePresentation i₀ α
  -- It is étale over a later stage.
  have : Etale (pullback.snd r (c.π.app j₁)) := by
    rw [← sq.isoPullback_inv_snd]
    infer_instance
  obtain ⟨j₂, a₂, _⟩ := hc.exists_etale_pullback_snd r
  let r₂ := pullback.snd r (D.map a₂)
  obtain ⟨b₂, sq₂⟩ : ∃ b₂, IsPullback b₂ α r₂ (c.π.app j₂) :=
    ⟨pullback.lift b (α ≫ c.π.app j₂) (by simp [sq.w]),
      .of_right (by simpa using sq) (by simp [r₂]) (IsPullback.of_hasPullback r (D.map a₂))⟩
  -- It is finite over a still later stage.
  let f₀ : Over.mk r₂ ⟶ Over.mk (𝟙 (D.obj j₂)) := Over.homMk r₂
  have hf₀ {T : Scheme.{u}} (t : T ⟶ D.obj j₂) :
      ((Over.pullback t).map f₀).left ≫ pullback.snd (𝟙 _) t = pullback.snd r₂ t := by
    simp [f₀]
  have : CompactSpace (Over.mk r₂).left := QuasiCompact.compactSpace_of_compactSpace r₂
  have : QuasiSeparatedSpace (Over.mk r₂).left := quasiSeparatedSpace_of_quasiSeparated r₂
  have : CompactSpace (Over.mk (𝟙 (D.obj j₂))).left := inferInstanceAs (CompactSpace (D.obj j₂))
  have : QuasiSeparatedSpace (Over.mk (𝟙 (D.obj j₂))).left :=
    inferInstanceAs (QuasiSeparatedSpace (D.obj j₂))
  have : LocallyOfFiniteType f₀.left := inferInstanceAs (LocallyOfFiniteType r₂)
  obtain ⟨j₃, a₃, hfin⟩ := hc.exists_isFinite_baseChange f₀ (by
    rw [(IsIso.eq_comp_inv _).2 (hf₀ _), ← sq₂.isoPullback_inv_snd]
    infer_instance)
  have hfin' : IsFinite (pullback.snd r₂ (D.map a₃)) := by
    rw [← hf₀]
    infer_instance
  refine ⟨j₃, _, pullback.snd r₂ (D.map a₃), hfin', inferInstance,
    pullback.lift b₂ (α ≫ c.π.app j₃) (by simp [sq₂.w]), ?_⟩
  exact .of_right (by simpa using sq₂) (by simp) (IsPullback.of_hasPullback r₂ (D.map a₃))

/-- **Finite étale covers descend along cofiltered limits, together with morphisms.** Let
`S = lim Dⱼ` be a cofiltered limit of quasi-compact quasi-separated schemes over `X` with affine
transition maps, and let `A` be a finite étale cover of `S`. Every morphism over `X` from `A` to a
scheme `Y` locally of finite presentation over `X` factors through a finite étale cover of some
`Dⱼ` whose base change to `S` is `A`. -/
theorem exists_isPullback_hom_of_isLimit {X Y : Scheme.{u}} (t : D ⟶ (Functor.const I).obj X)
    (q : Y ⟶ X) [LocallyOfFinitePresentation q] {A : Scheme.{u}} (α : A ⟶ c.pt) [IsFinite α]
    [Etale α] (i : A ⟶ Y) (hi : ∀ j, i ≫ q = α ≫ c.π.app j ≫ t.app j) :
    ∃ (j : I) (B : Scheme.{u}) (β : B ⟶ D.obj j) (_ : IsFinite β) (_ : Etale β) (a : A ⟶ B)
      (v : B ⟶ Y), IsPullback a α β (c.π.app j) ∧ a ≫ v = i ∧ v ≫ q = β ≫ t.app j := by
  obtain ⟨j, B, r, _, _, a, sq⟩ := exists_isPullback_of_isLimit hc α
  -- `A` is the limit of the base changes of `B` to the later stages.
  have (k : Over j) : CompactSpace ((D.pullbackOver r).obj k) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (D.map k.hom) r)
  have (k : Over j) : QuasiSeparatedSpace ((D.pullbackOver r).obj k) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (D.map k.hom) r)
  let t' : D.pullbackOver r ⟶ (Functor.const (Over j)).obj X :=
    { app k := pullback.snd _ _ ≫ r ≫ t.app j
      naturality k l f := by simp [D.pullbackOver_map_snd_assoc r f] }
  let e := sq.flip.isoPullback
  obtain ⟨k, v, hv, hv'⟩ :=
    AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
      (D.pullbackOver r) t' q _ (hc.pullbackOver r) (e.inv ≫ i) (by
        ext k
        simp [t', e, hi j, pullback.condition_assoc])
  have ht : D.map k.hom ≫ t.app j = t.app k.left := by simp
  refine ⟨k.left, _, pullback.fst (D.map k.hom) r, inferInstance, inferInstance,
    e.hom ≫ (c.pullbackOver r).π.app k, v, ?_, ?_, ?_⟩
  · refine .of_right (h₁₂ := pullback.snd (D.map k.hom) r) (h₂₂ := D.map k.hom) (v₁₃ := r) ?_ ?_
      (IsPullback.of_hasPullback (D.map k.hom) r).flip
    · simpa [e] using sq
    · simp [e]
  · rw [Category.assoc, hv, Iso.hom_inv_id_assoc]
  · rw [hv', ← ht, pullback.condition_assoc]

/-- **Isomorphisms of finite étale covers descend along cofiltered limits.** Let `S = lim Dⱼ` be
a cofiltered limit of quasi-compact quasi-separated schemes with affine transition maps. If two
finite étale covers `E` and `F` of a member `Dᵢ` become isomorphic after base change to `S`, they
are already isomorphic after base change to `Dⱼ` for some `j ⟶ i`. -/
theorem exists_nonempty_iso_pullback_of_isLimit {i : I} {E F : FiniteEtaleScheme (D.obj i)}
    (e : (pullback (c.π.app i)).obj E ≅ (pullback (c.π.app i)).obj F) :
    ∃ (j : I) (a : j ⟶ i), Nonempty ((pullback (D.map a)).obj E ≅ (pullback (D.map a)).obj F) := by
  -- The isomorphism `e` over the limit, as a morphism `S ×_{Dᵢ} E ⟶ S ×_{Dᵢ} F` over `S`.
  let eL : Limits.pullback E.obj.hom (c.π.app i) ≅ Limits.pullback F.obj.hom (c.π.app i) :=
    (Over.forget _).mapIso ((ObjectProperty.ι _).mapIso e)
  have heL : eL.hom ≫ Limits.pullback.snd _ _ = Limits.pullback.snd _ _ := Over.w e.hom.hom
  let e' : Limits.pullback (c.π.app i) E.obj.hom ≅ Limits.pullback (c.π.app i) F.obj.hom :=
    pullbackSymmetry _ _ ≪≫ eL ≪≫ pullbackSymmetry _ _
  have he' : e'.hom ≫ Limits.pullback.fst _ F.obj.hom = Limits.pullback.fst _ _ := by
    simp only [e', Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
    rw [heL, pullbackSymmetry_hom_comp_snd]
  -- It is the base change of an isomorphism over some `Dⱼ`.
  obtain ⟨j, a, e₀, he₀, -⟩ := hc.exists_iso_pullback_of_iso e' he'
  let Φ : Limits.pullback E.obj.hom (D.map a) ≅ Limits.pullback F.obj.hom (D.map a) :=
    pullbackSymmetry _ _ ≪≫ e₀ ≪≫ pullbackSymmetry _ _
  have hΦ : Φ.hom ≫ Limits.pullback.snd F.obj.hom _ = Limits.pullback.snd E.obj.hom (D.map a) := by
    simp [Φ, he₀]
  exact ⟨j, a, ⟨ObjectProperty.isoMk _ (Over.isoMk Φ hΦ)⟩⟩

end TauCeti.FiniteEtaleScheme
