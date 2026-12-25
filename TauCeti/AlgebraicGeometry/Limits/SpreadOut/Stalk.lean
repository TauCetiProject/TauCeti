/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Stalk
import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Descent
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Separated
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Spreading out from a local ring of the base

Let `s` be a point of a scheme `S`. The local scheme `Spec 𝒪_{S,s}` is the limit of the principal
open neighbourhoods of `s` in an affine open of `S`, so data of finite presentation over
`Spec 𝒪_{S,s}` extend to a neighbourhood of `s`. This file states two cases in terms of the
canonical morphism `Spec 𝒪_{S,s} ⟶ S`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_opens_hom_of_pullback_fromSpecStalk`: an `S`-morphism
  `Y ×_S Spec 𝒪_{S,s} ⟶ X`, with `Y` quasi-compact and quasi-separated and `X` locally of finite
  presentation over `S`, extends to the preimage in `Y` of an open neighbourhood of `s`.
* `AlgebraicGeometry.exists_smooth_isPullback_fromSpecStalk`: a smooth, quasi-compact and separated
  scheme over `Spec 𝒪_{S,s}`, for `S` locally Noetherian, is the base change of a smooth,
  quasi-compact and separated `S`-scheme.

## References

* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)).
* The Stacks Project, Lemma 32.20.3 ([Tag 0BQ5](https://stacks.math.columbia.edu/tag/0BQ5)).
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- **Morphisms spread out from a local ring of the base.** Let `f : Y ⟶ S` be quasi-compact and
quasi-separated and `g : X ⟶ S` locally of finite presentation. An `S`-morphism `h` from
`Y ×_S Spec 𝒪_{S,s}` to `X` extends to an `S`-morphism `h' : f⁻¹ U ⟶ X` for an open neighbourhood
`U` of `s`. That `h'` extends `h` means that the two agree on every scheme mapping compatibly to
`f⁻¹ U` and to `Y ×_S Spec 𝒪_{S,s}`. -/
theorem Scheme.Hom.exists_opens_hom_of_pullback_fromSpecStalk {X Y S : Scheme.{u}}
    (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f] (g : X ⟶ S) [LocallyOfFinitePresentation g]
    (s : S) (h : pullback f (S.fromSpecStalk s) ⟶ X) (hh : h ≫ g = pullback.fst _ _ ≫ f) :
    ∃ (U : S.Opens) (h' : (f ⁻¹ᵁ U).toScheme ⟶ X), s ∈ U ∧ h' ≫ g = (f ⁻¹ᵁ U).ι ≫ f ∧
      ∀ {T : Scheme.{u}} (b : T ⟶ f ⁻¹ᵁ U) (c : T ⟶ pullback f (S.fromSpecStalk s)),
        c ≫ pullback.fst _ _ = b ≫ (f ⁻¹ᵁ U).ι → b ≫ h' = c ≫ h := by
  obtain ⟨A, (hA : IsAffineOpen A), hsA, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (U := ⊤) (x := s) trivial
  let D := hA.specStalkDiagram hsA
  let ι := hA.specStalkDiagramι hsA
  let c₀ := hA.specStalkCone hsA
  have hc : IsLimit c₀ := hA.specStalkConeIsLimit hsA
  -- Base change the presentation along `Y ×_S D₀ ⟶ D₀`.
  let i₀ : (Finset (hA.primeIdealOf ⟨s, hsA⟩).asIdeal.primeCompl)ᵒᵖ := Opposite.op ∅
  let r : pullback f (ι i₀) ⟶ D.obj i₀ := pullback.snd f (ι i₀)
  -- The projection of a member of the base-changed diagram to `Y` is a monomorphism.
  let q (j : Over i₀) : (D.pullbackOver r).obj j ⟶ Y := pullback.snd _ _ ≫ pullback.fst f (ι i₀)
  have hD (j : Over i₀) : D.map j.hom ≫ ι i₀ = ι j.left :=
    hA.specStalkDiagram_map_specStalkDiagramι hsA j.hom
  have hq (j : Over i₀) : Mono (q j) := by
    have : Mono (D.map j.hom) := mono_of_mono_fac (hD j)
    exact mono_comp _ _
  -- The limit is `Y ×_S Spec 𝒪_{S,s}`.
  have hι (j) : c₀.π.app j ≫ ι j = S.fromSpecStalk s :=
    hA.specStalkCone_π_app_specStalkDiagramι hsA j
  let φ : pullback f (S.fromSpecStalk s) ≅ (c₀.pullbackOver r).pt :=
    (pullback.congrHom rfl (hι i₀).symm) ≪≫ (pullbackLeftPullbackSndIso f (ι i₀) _).symm ≪≫
      pullbackSymmetry _ _
  have hφ (j : Over i₀) : φ.hom ≫ (c₀.pullbackOver r).π.app j ≫ q j = pullback.fst _ _ := by
    simp only [q]
    rw [Cone.pullbackOver_π_app_snd_assoc]
    simp [φ, r]
  let t : D.pullbackOver r ⟶ (Functor.const _).obj S :=
    { app j := q j ≫ f
      naturality j k a := by
        simp only [q, Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
        rw [Category.assoc, Functor.pullbackOver_map_snd_assoc, Category.assoc] }
  obtain ⟨j, h₁, hh₁, hh₁g⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (D.pullbackOver r) t g _ (hc.pullbackOver r) (φ.inv ≫ h) (by
      ext j : 2
      rw [← cancel_epi φ.hom]
      simpa [t, hh] using congr($(hφ j) ≫ f))
  -- The preimage in `Y` of the member `D j` of the presentation maps to `Y ×_S D j`.
  let U := (ι j.left).opensRange
  let ψ : (f ⁻¹ᵁ U).toScheme ⟶ (D.pullbackOver r).obj j :=
    pullback.lift (f ∣_ U ≫ (ι j.left).isoOpensRange.inv)
      (pullback.lift (f ⁻¹ᵁ U).ι (f ∣_ U ≫ (ι j.left).isoOpensRange.inv ≫ D.map j.hom) (by
        rw [Category.assoc, Category.assoc, hD, Scheme.Hom.isoOpensRange_inv_comp,
          morphismRestrict_ι])) (by simp [r])
  have hψ : ψ ≫ q j = (f ⁻¹ᵁ U).ι := by simp [ψ, q]
  refine ⟨U, ψ ≫ h₁, hA.mem_opensRange_specStalkDiagramι hsA _, ?_, fun b c hbc ↦ ?_⟩
  · rw [Category.assoc, hh₁g]
    exact (reassoc_of% hψ) f
  · have key : b ≫ ψ = c ≫ φ.hom ≫ (c₀.pullbackOver r).π.app j := by
      rw [← cancel_mono (q j), Category.assoc, hψ, Category.assoc, Category.assoc, hφ, hbc]
    rw [reassoc_of% key, hh₁, Iso.hom_inv_id_assoc]

/-- **Smooth schemes spread out from a local ring of the base.** Let `s` be a point of a locally
Noetherian scheme `S`. Every smooth, quasi-compact and separated scheme over `Spec 𝒪_{S,s}` is the
base change of a smooth, quasi-compact and separated `S`-scheme. The latter lies over a
neighbourhood of `s`, and need not be surjective over `S` when the former is. -/
theorem exists_smooth_isPullback_fromSpecStalk {S : Scheme.{u}} [IsLocallyNoetherian S] (s : S)
    {X : Scheme.{u}} (p : X ⟶ Spec (S.presheaf.stalk s)) [Smooth p] [QuasiCompact p]
    [IsSeparated p] :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ S) (a : X ⟶ Y), Smooth q ∧ QuasiCompact q ∧ IsSeparated q ∧
      IsPullback a p q (S.fromSpecStalk s) := by
  obtain ⟨A, (hA : IsAffineOpen A), hsA, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (U := ⊤) (x := s) trivial
  let D := hA.specStalkDiagram hsA
  let ι := hA.specStalkDiagramι hsA
  let c := hA.specStalkCone hsA
  have hc : IsLimit c := hA.specStalkConeIsLimit hsA
  -- Descend `X` to a member of the presentation, then its properties to later members.
  obtain ⟨i, -, Y₀, p₀, _, _, _, a₀, h₀⟩ :=
    hc.exists_isPullback_of_finitePresentation (Opposite.op ∅) p
  have : Smooth (pullback.snd p₀ (c.π.app i)) := by
    rw [← h₀.isoPullback_inv_snd]
    infer_instance
  obtain ⟨j, b, _⟩ := hc.exists_smooth_pullback_snd p₀
  let p₁ := pullback.snd p₀ (D.map b)
  have hb : c.π.app j ≫ D.map b = c.π.app i := c.w b
  have h₁ : IsPullback (pullback.lift a₀ (p ≫ c.π.app j) (by rw [h₀.w, Category.assoc, hb])) p p₁
      (c.π.app j) := by
    refine .of_right ?_ (by simp [p₁]) (.of_hasPullback p₀ (D.map b))
    simpa [hb] using h₀
  have : IsSeparated (pullback.snd p₁ (c.π.app j)) := by
    rw [← h₁.isoPullback_inv_snd]
    infer_instance
  have : CompactSpace ↥(pullback p₀ (D.map b)) :=
    QuasiCompact.compactSpace_of_compactSpace p₁
  have : QuasiSeparatedSpace ↥(pullback p₀ (D.map b)) := quasiSeparatedSpace_of_quasiSeparated p₁
  obtain ⟨k, d, _⟩ := hc.exists_isSeparated_pullback_snd p₁
  let p₂ := pullback.snd p₁ (D.map d)
  have hd : c.π.app k ≫ D.map d = c.π.app j := c.w d
  have h₂ : IsPullback (pullback.lift _ (p ≫ c.π.app k) (by rw [h₁.w, Category.assoc, hd])) p p₂
      (c.π.app k) := by
    refine .of_right ?_ (by simp [p₂]) (.of_hasPullback p₁ (D.map d))
    simpa [hd] using h₁
  have : IsLocallyNoetherian (D.obj k) := isLocallyNoetherian_of_isOpenImmersion (ι k)
  have : IsNoetherian (D.obj k) := {}
  have : Smooth p₁ := ‹_›
  -- The member `D k` is an open subscheme of `S`.
  have h₃ : IsPullback _ (p ≫ 𝟙 (Spec (S.presheaf.stalk s))) (p₂ ≫ ι k) (c.π.app k ≫ ι k) :=
    h₂.paste_vert (.of_id_snd_comp_mono (c.π.app k) (ι k))
  rw [Category.comp_id, hA.specStalkCone_π_app_specStalkDiagramι hsA k] at h₃
  exact ⟨_, p₂ ≫ ι k, _, inferInstance, inferInstance, inferInstance, h₃⟩

end AlgebraicGeometry
