/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Stalk
public import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Descent.Property
import TauCeti.AlgebraicGeometry.Limits.MorphismProperty
import TauCeti.AlgebraicGeometry.Limits.Separated
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.CategoryTheory.MorphismProperty.Limits.Cofiltered

/-!
# Spreading out schemes over a localization or a local ring of the base

Let `K` be a localization of a commutative ring `R` at a submonoid `M`. Each of the following
results gives a Cartesian square over `Spec R` exhibiting a `K`-scheme as the base change of a
scheme of finite presentation over `R[1/f]` for some `f ∈ M`.

* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_localizationAway_of_property` spreads out
  any property of morphisms that descends from `Spec K = lim Spec R[1/f]` to a finite stage.
* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_localizationAway_of_finitePresentation`
  applies to any `K`-scheme of finite presentation.
* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_localizationAway_of_finiteType`
  needs only finite type when `K` is Noetherian, including for a Noetherian total quotient ring.
* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_localizationAway_of_isFractionRing`
  takes `M = nonZeroDivisors R` for a domain `R`. Every scheme of finite type over its fraction
  field is the generic fibre of a family over a nonempty principal open of `Spec R`.
  The domain need not be Noetherian.

For a point `s` of a scheme `S`, the local scheme `Spec 𝒪_{S,s}` is the limit of the principal
open neighbourhoods of `s` in an affine open of `S`, so data over it spread out to a neighbourhood
of `s`.

* `AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_of_pullback_fst_fromSpecStalk`: for `X`
  quasi-compact and quasi-separated over `S`, a property of schemes over `X` that descends from
  cofiltered limits to finite stages spreads out from `X ×_S Spec 𝒪_{S,s}` to the preimage in `X` of
  an affine open neighbourhood of `s`.
* `AlgebraicGeometry.Scheme.Hom.exists_opens_hom_of_pullback_fromSpecStalk`: an `S`-morphism
  `Y ×_S Spec 𝒪_{S,s} ⟶ X`, with `Y` quasi-compact and quasi-separated and `X` locally of finite
  presentation over `S`, extends to the preimage in `Y` of an open neighbourhood of `s`.
* `AlgebraicGeometry.Scheme.Hom.exists_smooth_isPullback_fromSpecStalk`: a smooth, quasi-compact and
  separated scheme over `Spec 𝒪_{S,s}`, for `S` quasi-separated, is the base change of a smooth,
  quasi-compact and separated `S`-scheme.

## References

* The Stacks Project, Lemma 32.2.1 ([Tag 01YW](https://stacks.math.columbia.edu/tag/01YW)),
  for the affine limit used in `Submonoid.localizationAwaySpecConeIsLimit`.
* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)),
  for finite presentation descent
  (`CategoryTheory.Limits.IsLimit.exists_isPullback_of_finitePresentation`).
* The Stacks Project, Lemma 32.20.3 ([Tag 0BQ5](https://stacks.math.columbia.edu/tag/0BQ5)),
  for the presentation of `Spec 𝒪_{S,s}` as a limit of affine open neighbourhoods of `s`.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- Let `K` be the localization of `R` at `M`, and let `P` be a property of morphisms that passes
from the limit `Spec K = lim Spec R[1/f]` to a finite stage. Then a scheme of finite presentation
over `K` whose structure morphism has `P` is the base change of a scheme of finite presentation
over some `R[1/f]`, with `f ∈ M`, whose structure morphism has `P`. -/
theorem Scheme.Hom.exists_isPullback_over_localizationAway_of_property
    {K : Type u} [CommRing K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [LocallyOfFinitePresentation p] [QuasiCompact p] [QuasiSeparated p]
    {R : Type u} [CommRing R] [Algebra R K] (M : Submonoid R) [IsLocalization M K]
    (P : MorphismProperty Scheme.{u}) [P.RespectsLeft (MorphismProperty.isomorphisms Scheme.{u})]
    (hP : ∀ {s : (Finset M)ᵒᵖ} {Y : Scheme.{u}} (q : Y ⟶ M.localizationAwaySpecDiagram.obj s)
      [LocallyOfFinitePresentation q] [QuasiCompact q] [QuasiSeparated q],
      P (Limits.pullback.snd q ((M.localizationAwaySpecCone K).π.app s)) →
        ∃ (t : (Finset M)ᵒᵖ) (a : t ⟶ s),
          P (Limits.pullback.snd q (M.localizationAwaySpecDiagram.map a)))
    (hp : P p) :
    ∃ (f : M) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away (f : R))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧ P q ∧
      IsPullback a p q k := by
  have desc :=
    (M.localizationAwaySpecConeIsLimit K).exists_isPullback_of_property
      (Opposite.op ∅) P (fun {_} _ _ {_} q _ _ _ hq ↦ hP q hq) (X := X)
  dsimp only [M.localizationAwaySpecCone_pt K] at desc
  obtain ⟨t, -, Y, q, hfp, hqc, hqs, ht, a, h⟩ := desc p hp
  obtain ⟨f, k, hk, Y', q', a', h₁⟩ := M.exists_localizationAway_of_stage K
    (fun A k ↦ ∃ (Y : Scheme.{u}) (q : Y ⟶ Spec (.of A)) (a : X ⟶ Y),
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧ P q ∧
        IsPullback a p q k) t
    ⟨Y, q, a, hfp, hqc, hqs, ht, h⟩
  exact ⟨f, Y', q', k, a', hk, h₁⟩

/-- A scheme of finite presentation over a localization `K` of `R` at `M` has a model of
finite presentation over some `R[1/f]` with `f ∈ M`. The map `k` lies over `Spec R`, and the
Cartesian square identifies the given scheme with the base change of `q` along `k`. -/
theorem Scheme.Hom.exists_isPullback_over_localizationAway_of_finitePresentation
    {K : Type u} [CommRing K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [LocallyOfFinitePresentation p] [QuasiCompact p] [QuasiSeparated p]
    {R : Type u} [CommRing R] [Algebra R K] (M : Submonoid R) [IsLocalization M K] :
    ∃ (f : M) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away (f : R))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧
      IsPullback a p q k := by
  obtain ⟨f, Y, q, k, a, hk, hfp, hqc, hqs, -, h⟩ :=
    p.exists_isPullback_over_localizationAway_of_property M ⊤
      (fun {s _} _ _ _ _ _ ↦ ⟨s, 𝟙 s, trivial⟩) trivial
  exact ⟨f, Y, q, k, a, hk, hfp, hqc, hqs, h⟩

/-- A scheme of finite type over a Noetherian localization `K` of `R` at `M` has a model of
finite presentation over some `R[1/f]` with `f ∈ M`. -/
theorem Scheme.Hom.exists_isPullback_over_localizationAway_of_finiteType
    {K : Type u} [CommRing K] [IsNoetherianRing K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p]
    {R : Type u} [CommRing R] [Algebra R K] (M : Submonoid R) [IsLocalization M K] :
    ∃ (f : M) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away (f : R))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧
      IsPullback a p q k := by
  -- Local Noetherianity of X gives quasi-separatedness of p.
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact p.exists_isPullback_over_localizationAway_of_finitePresentation M

/-- A scheme of finite type over the fraction field `K` of a domain `R` has a model of finite
presentation over some `R[1/f]` with `f ≠ 0`. The Cartesian square identifies the generic fibre
of this model with the original `K`-scheme. -/
theorem Scheme.Hom.exists_isPullback_over_localizationAway_of_isFractionRing
    {K : Type u} [CommRing K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p]
    (R : Type u) [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K] :
    ∃ (f : R) (_ : f ≠ 0) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away f)))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away f))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away f) = Spec.algebraMap R K ∧
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧
      IsPullback a p q k := by
  let : Field K := IsFractionRing.toField R
  obtain ⟨f, h⟩ := p.exists_isPullback_over_localizationAway_of_finiteType (nonZeroDivisors R)
  exact ⟨f, nonZeroDivisors.coe_ne_zero f, h⟩

section Stalk

open Limits

/-- For `f : Y ⟶ S` quasi-compact and quasi-separated, `Y ×_S Spec 𝒪_{S,s}` is a cofiltered limit,
with affine transition maps, of quasi-compact and quasi-separated schemes `F i` over `Y`, each
isomorphic over `Y` to `f⁻¹ U` for an affine open neighbourhood `U` of `s`. It is the base change to
`Y` of the presentation of `Spec 𝒪_{S,s}` by the principal open neighbourhoods of `s` in an affine
open. -/
private theorem Scheme.Hom.exists_isLimit_pullback_fromSpecStalk {Y S : Scheme.{u}} (f : Y ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (s : S) :
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I) (F : I ⥤ Scheme.{u}) (c : Cone F)
      (_ : IsLimit c) (q : F ⟶ (Functor.const I).obj Y)
      (φ : pullback f (S.fromSpecStalk s) ≅ c.pt),
      (∀ {i j} (a : i ⟶ j), IsAffineHom (F.map a)) ∧ (∀ i, CompactSpace (F.obj i)) ∧
      (∀ i, QuasiSeparatedSpace (F.obj i)) ∧
      (∀ i, φ.hom ≫ c.π.app i ≫ q.app i = pullback.fst _ _) ∧
      ∀ i, ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧
        ∃ ψ : (f ⁻¹ᵁ U).toScheme ≅ F.obj i, ψ.hom ≫ q.app i = (f ⁻¹ᵁ U).ι := by
  obtain ⟨A, (hA : IsAffineOpen A), hsA, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (U := ⊤) (x := s) trivial
  let D := hA.specStalkDiagram hsA
  let ι := hA.specStalkDiagramι hsA
  let c := hA.specStalkCone hsA
  have hc : IsLimit c := hA.specStalkConeIsLimit hsA
  -- Base change the presentation along `Y ×_S D₀ ⟶ D₀`.
  let i₀ : (Finset (hA.primeIdealOf ⟨s, hsA⟩).asIdeal.primeCompl)ᵒᵖ := Opposite.op ∅
  let r : pullback f (ι i₀) ⟶ D.obj i₀ := pullback.snd f (ι i₀)
  let q : D.pullbackOver r ⟶ (Functor.const _).obj Y :=
    { app j := pullback.snd _ _ ≫ pullback.fst f (ι i₀)
      naturality j k a := by
        rw [Functor.pullbackOver_map_snd_assoc]
        exact (Category.comp_id _).symm }
  -- The base change of `T ⟶ D₀` is the base change of `f` along `T ⟶ D₀ ⟶ S`.
  have sq {T : Scheme.{u}} (a : T ⟶ D.obj i₀) {b : T ⟶ S} (hb : a ≫ ι i₀ = b) :
      IsPullback (pullback.snd a r ≫ pullback.fst f (ι i₀)) (pullback.fst a r) f b :=
    hb ▸ (IsPullback.of_hasPullback a r).flip.paste_horiz (IsPullback.of_hasPullback f (ι i₀))
  have sq₀ := sq (c.π.app i₀) (hA.specStalkCone_π_app_specStalkDiagramι hsA i₀)
  refine ⟨_, inferInstance, inferInstance, D.pullbackOver r, c.pullbackOver r, hc.pullbackOver r, q,
    sq₀.isoPullback.symm, inferInstance, inferInstance, inferInstance, fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [q]
    rw [Cone.pullbackOver_π_app_snd_assoc]
    exact sq₀.isoPullback_inv_fst
  · -- `f⁻¹ U` and the member over `D j` are both the base change of `f` to the image `U` of `D j`.
    have sqj := sq (D.map j.hom) (hA.specStalkDiagram_map_specStalkDiagramι hsA j.hom)
    let e := (ι j.left).isoOpensRange
    have sqU : IsPullback (f ⁻¹ᵁ (ι j.left).opensRange).ι (f ∣_ (ι j.left).opensRange ≫ e.inv) f
        (ι j.left) :=
      (isPullback_morphismRestrict f _).flip.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp [e])
    exact ⟨_, isAffineOpen_opensRange _, hA.mem_opensRange_specStalkDiagramι hsA _,
      sqU.isoIsPullback _ _ sqj, sqU.isoIsPullback_hom_fst _ _ sqj⟩

/-- A property `P` of schemes over `X` which is invariant under isomorphisms and descends from
cofiltered limits with affine transitions to finite stages spreads out from `X ×_S Spec 𝒪_{S,s}` to
`f⁻¹ U` for an affine open neighbourhood `U` of `s`, by presenting `Spec 𝒪_{S,s}` as the limit of
the principal open neighbourhoods of `s` in an affine open. -/
theorem Scheme.Hom.exists_isAffineOpen_of_pullback_fst_fromSpecStalk {X S : Scheme.{u}}
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] (s : S)
    (P : ∀ {Y : Scheme.{u}}, (Y ⟶ X) → Prop)
    (hiso : ∀ {Y Z : Scheme.{u}} (e : Y ⟶ Z) [IsIso e] (g : Z ⟶ X), P g → P (e ≫ g))
    (hlim : ∀ {I : Type u} [SmallCategory I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
      [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] [∀ i, CompactSpace (F.obj i)]
      [∀ i, QuasiSeparatedSpace (F.obj i)] {c : Cone F} (_ : IsLimit c) {i : I} (g : F.obj i ⟶ X),
      P (c.π.app i ≫ g) → ∃ (j : I) (t : j ⟶ i), P (F.map t ≫ g))
    (hP : P (pullback.fst f (S.fromSpecStalk s))) :
    ∃ U : S.Opens, IsAffineOpen U ∧ s ∈ U ∧ P (f ⁻¹ᵁ U).ι := by
  obtain ⟨I, _, _, F, c, hc, q, φ, _, _, _, hφ, hU⟩ := f.exists_isLimit_pullback_fromSpecStalk s
  have i : I := IsCofiltered.nonempty.some
  obtain ⟨j, t, ht⟩ := hlim hc (q.app i) (by
    rw [← φ.inv_hom_id_assoc (c.π.app i ≫ _), hφ]
    exact hiso φ.inv _ hP)
  obtain ⟨U, hUA, hsU, ψ, hψ⟩ := hU j
  refine ⟨U, hUA, hsU, ?_⟩
  rw [(q.naturality t).trans (Category.comp_id _)] at ht
  exact hψ ▸ hiso ψ.hom _ ht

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
  obtain ⟨I, _, _, F, c, hc, q, φ, _, _, _, hφ, hU⟩ := f.exists_isLimit_pullback_fromSpecStalk s
  obtain ⟨j, h₁, hh₁, hh₁g⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    F (q ≫ (Functor.const I).map f) g _ hc (φ.inv ≫ h) (by
      ext j : 2
      rw [← cancel_epi φ.hom]
      simpa [hh] using congr($(hφ j) ≫ f))
  obtain ⟨U, -, hsU, ψ, hψ⟩ := hU j
  refine ⟨U, ψ.hom ≫ h₁, hsU, ?_, fun b c' hbc ↦ ?_⟩
  · rw [Category.assoc, hh₁g, ← hψ]
    simp
  · have key : b ≫ ψ.hom = c' ≫ φ.hom ≫ c.π.app j := by
      have : Mono (q.app j) := by
        rw [← ψ.inv_comp_eq.2 hψ.symm]
        infer_instance
      rw [← cancel_mono (q.app j), Category.assoc, hψ, Category.assoc, Category.assoc, hφ, hbc]
    rw [reassoc_of% key, hh₁, Iso.hom_inv_id_assoc]

/-- **Smooth schemes spread out from a local ring of the base.** Let `s` be a point of a
quasi-separated scheme `S`, for instance a locally Noetherian one. Every smooth, quasi-compact and
separated scheme over `Spec 𝒪_{S,s}` is the base change of a smooth, quasi-compact and separated
`S`-scheme. The statement does not control the image of the `S`-scheme; in particular it need not
be surjective over `S` when the given scheme is surjective over `Spec 𝒪_{S,s}`. -/
theorem Scheme.Hom.exists_smooth_isPullback_fromSpecStalk {X S : Scheme.{u}}
    [QuasiSeparatedSpace S] {s : S} (p : X ⟶ Spec (S.presheaf.stalk s)) [Smooth p]
    [QuasiCompact p] [IsSeparated p] :
    ∃ (Y : Scheme.{u}) (q : Y ⟶ S) (a : X ⟶ Y), Smooth q ∧ QuasiCompact q ∧ IsSeparated q ∧
      IsPullback a p q (S.fromSpecStalk s) := by
  obtain ⟨A, (hA : IsAffineOpen A), hsA, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (U := ⊤) (x := s) trivial
  let D := hA.specStalkDiagram hsA
  let ι := hA.specStalkDiagramι hsA
  let c := hA.specStalkCone hsA
  have hc : IsLimit c := hA.specStalkConeIsLimit hsA
  -- Descend a finitely presented model with both smoothness and separatedness.
  let P : MorphismProperty Scheme.{u} := @Smooth ⊓ @IsSeparated
  have : P.IsStableUnderBaseChange := MorphismProperty.IsStableUnderBaseChange.inf
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  obtain ⟨k, _, _, p₂, _, _, _, hp₂, _, h₂⟩ :=
    hc.exists_isPullback_of_property (Opposite.op ∅) P
      (fun {_} _ _ {_} r _ _ _ hr ↦ by
        have : Smooth (pullback.snd r _) := hr.1
        have : IsSeparated (pullback.snd r _) := hr.2
        have : CompactSpace _ := QuasiCompact.compactSpace_of_compactSpace r
        have : QuasiSeparatedSpace _ := quasiSeparatedSpace_of_quasiSeparated r
        exact MorphismProperty.exists_inf_pullback_snd_of_cofiltered
          (P := @Smooth) (Q := @IsSeparated) r
          (fun _ ↦ ⟨fun h ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback h⟩)
          (fun _ ↦ ⟨fun h ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback h⟩)
          (hc.exists_smooth_pullback_snd r) (hc.exists_isSeparated_pullback_snd r))
      p ⟨inferInstance, inferInstance⟩
  have : Smooth p₂ := hp₂.1
  have : IsSeparated p₂ := hp₂.2
  -- The member `D k` is an open subscheme of `S`.
  have h₃ : IsPullback _ (p ≫ 𝟙 (Spec (S.presheaf.stalk s))) (p₂ ≫ ι k) (c.π.app k ≫ ι k) :=
    h₂.paste_vert (.of_id_snd_comp_mono (c.π.app k) (ι k))
  rw [Category.comp_id, hA.specStalkCone_π_app_specStalkDiagramι hsA k] at h₃
  exact ⟨_, p₂ ≫ ι k, _, inferInstance, inferInstance, inferInstance, h₃⟩

end Stalk

end AlgebraicGeometry
