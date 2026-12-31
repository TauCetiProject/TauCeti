/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Nonspecial.Translate
import TauCeti.AlgebraicGeometry.Curves.Nonspecial.DistinctPoints
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section.Ample
import TauCeti.AlgebraicGeometry.PicardFunctor.Rigidified.Sheaf

/-!
# The Picard scheme of a family of curves with disjoint sections

Let `f : X ⟶ S` be a smooth proper family of geometrically connected curves of genus `g` over a
locally Noetherian scheme. If `f` has at least `2 g` pairwise disjoint sections, and at least one,
then its relative Picard fppf sheaf is representable (`hasPicardScheme_of_sections`), and the Picard
scheme is smooth over `S` of relative dimension `g`
(`smoothOfRelativeDimension_picardScheme_of_sections`).

Such a family has nonspecial translates (`HasNonspecialTranslates.of_sections`): a line-bundle
class on `X` twists any line bundle on the base change of `f` to a field into a rank-one nonspecial
one. The twist is found as a combination of the sections: on that curve the sections are distinct
rational points, and `LineBundleClass.exists_mem_closure_nonspecial` applies. A section is
relatively ample, so the effective divisors of every degree are representable, and it makes the
relative Picard presheaf an fppf sheaf. The Picard scheme is then glued from translates of the chart
of rank-one nonspecial divisors of degree `g`
(`hasPicardScheme_of_hasNonspecialTranslates`).

A smooth proper family of curves acquires any number of disjoint sections étale locally on the base,
so this is the local case of the construction of the Picard scheme of a family of curves.

## References

* S. L. Kleiman, *The Picard scheme*, in *FGA Explained*, Theorem 4.8.
* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Sections 8.2 and 9.3.
* J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, §4.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f]

/-- **Disjoint sections give nonspecial translates.** Let `f : X ⟶ S` be a smooth proper family of
geometrically connected curves of genus `d`, with a nonempty finite family of at least `2 d`
sections which are pairwise disjoint, that is, take distinct values at every point of `S`. Then
`f` has nonspecial translates: every line-bundle class on the base change of `f` to a field becomes
rank-one nonspecial after a twist by a line-bundle class on `X`. -/
theorem HasNonspecialTranslates.of_sections {d : ℕ} (hd : f.HasGenus d) {ι : Type*}
    [Nonempty ι] {σ : ι → (S ⟶ X)} (hσ : ∀ i, σ i ≫ f = 𝟙 S)
    (hdisj : ∀ s : S, Function.Injective fun i ↦ σ i s) (hcard : 2 * d ≤ Nat.card ι) :
    HasNonspecialTranslates f := by
  refine (hasNonspecialTranslates_iff f).mpr fun K _ s a ↦ ?_
  let Y := pullback s f
  let _ : Y.Over (Spec (.of K)) := ⟨pullback.fst s f⟩
  have H : IsPullback (pullback.snd s f) (Y ↘ Spec (.of K)) f s :=
    (IsPullback.of_hasPullback s f).flip
  have : IsProper (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
  have : SmoothOfRelativeDimension 1 (Y ↘ Spec (.of K)) :=
    MorphismProperty.of_isPullback H inferInstance
  have : GeometricallyConnected (Y ↘ Spec (.of K)) := MorphismProperty.of_isPullback H inferInstance
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of K))
  have : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated (Y ↘ Spec (.of K))
  have hgenus : Y.genus K = d := (Scheme.hasGenus_genus K Y).unique (hd.of_isPullback H)
  -- The points of the fibre cut out by the sections are distinct.
  let q (i : ι) : Spec (.of K) ⟶ Y := baseChangeSection f (σ i) (hσ i) (Over.mk s)
  have hq (i : ι) : q i ≫ Y ↘ Spec (.of K) = 𝟙 _ := baseChangeSection_fst f (σ i) (hσ i) _
  have hqσ (i : ι) : q i ≫ pullback.snd s f = s ≫ σ i := baseChangeSection_snd f (σ i) (hσ i) _
  have hinj : Function.Injective fun i ↦ q i default := fun i j hij ↦ hdisj (s default) <| by
    simpa only [← Scheme.Hom.comp_apply, hqσ] using congrArg (pullback.snd s f) hij
  obtain ⟨c', hc', N, hN, h₀, h₁⟩ := LineBundleClass.exists_mem_closure_nonspecial K hq hinj
    (hgenus ▸ hcard) a
  -- Their classes are pulled back from `X`.
  have hpull : (Set.range fun i ↦ LineBundleClass.mk (sectionDivisorLineBundle (hq i) 1)) =
      LineBundleClass.pullbackHom (pullback.snd s f) ''
        Set.range fun i ↦ LineBundleClass.mk (sectionDivisorLineBundle (hσ i) 1) := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun i ↦ ?_)
    rw [Function.comp_apply, LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mk]
    exact (LineBundleClass.mk_eq_mk_iff.mpr ⟨(ObjectProperty.ι _).mapIso
      (pullbackSectionDivisorLineBundleIso (hσ i) 1 H (hq i) (hqσ i))⟩).symm
  rw [hpull, ← MonoidHom.map_closure] at hc'
  obtain ⟨c, -, rfl⟩ := hc'
  refine ⟨c, ?_⟩
  rw [← LineBundleClass.pullbackHom_apply, ← hN]
  exact (relativePicardRankOneNonspecialLocus_mk f (T := Over.mk s) N).trans
    (N.rankOneNonspecialLocus_eq_univ_of_field h₀ h₁)

section Picard

variable [IsLocallyNoetherian S] {d : ℕ} (hd : f.HasGenus d) {ι : Type*} [Nonempty ι]
  {σ : ι → (S ⟶ X)} (hσ : ∀ i, σ i ≫ f = 𝟙 S)
  (hdisj : ∀ s : S, Function.Injective fun i ↦ σ i s) (hcard : 2 * d ≤ Nat.card ι)

include hd hσ hdisj hcard

/-- **The Picard scheme of a family of curves with disjoint sections.** Let `f : X ⟶ S` be a smooth
proper family of geometrically connected curves of genus `d` over a locally Noetherian scheme, with
a nonempty finite family of at least `2 d` pairwise disjoint sections. Then the relative Picard fppf
sheaf of `f` is representable. -/
theorem hasPicardScheme_of_sections : HasPicardScheme f :=
  have i : ι := Classical.arbitrary ι
  have := SmoothOfRelativeDimension.smooth 1 f
  have := isIso_relativePicardToFppfSheaf_of_section (hσ i)
  have := isRepresentable_relativeEffectiveCartierDegreeSubfunctor_of_section (hσ i) d
  hasPicardScheme_of_hasNonspecialTranslates
    (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.representableBy hd
      (.of_sections hd hσ hdisj hcard)

/-- The Picard scheme of a smooth proper family of geometrically connected curves of genus `d`, over
a locally Noetherian scheme and with a nonempty finite family of at least `2 d` pairwise disjoint
sections, is smooth over the base, of relative dimension `d`. -/
theorem smoothOfRelativeDimension_picardScheme_of_sections [HasPicardScheme f] :
    SmoothOfRelativeDimension d (picardScheme f).hom :=
  have i : ι := Classical.arbitrary ι
  have := SmoothOfRelativeDimension.smooth 1 f
  have := isIso_relativePicardToFppfSheaf_of_section (hσ i)
  smoothOfRelativeDimension_picardScheme_of_hasNonspecialTranslates hd
    (.of_sections hd hσ hdisj hcard) fun n _ ↦
      isRepresentable_relativeEffectiveCartierDegreeSubfunctor_of_section (hσ i) n

end Picard

end TauCeti.AlgebraicGeometry
