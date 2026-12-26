/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Limits.BaseChange
import TauCeti.AlgebraicGeometry.Limits.Descent

/-!
# Spreading out schemes over a localization

Let `K` be a localization of a commutative ring `R` at a submonoid `M`. Each result gives
a Cartesian square over `Spec R` exhibiting a `K`-scheme as the base change of a scheme of
finite presentation over `R[1/f]` for some `f ∈ M`.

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

In the other direction, `Spec 𝒪_{S,s}` is the limit of the principal open neighbourhoods of `s` in
an affine open of `S`. So a property of schemes over `X` that descends from cofiltered limits to
finite stages spreads out from `X ×_S Spec 𝒪_{S,s}` to the preimage in `X` of an affine open
neighbourhood of `s`, for `X` quasi-compact and quasi-separated over `S`
(`AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_of_pullback_fst_fromSpecStalk`).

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
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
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
  obtain ⟨t, Y, q, hfp, hqc, hqs, ht, a, h⟩ := desc p hp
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
  obtain ⟨A, hA, hsA, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top s)
  have hA : IsAffineOpen A := hA
  let D := hA.specStalkDiagram hsA
  let c := hA.specStalkCone hsA
  have hc : IsLimit c := hA.specStalkConeIsLimit hsA
  let g := hA.specStalkDiagramι hsA
  -- Base change the presentation along `X ×_S A ⟶ A`; the limit maps to `X ×_S Spec 𝒪_{S,s}`.
  let t₀ : (Finset (hA.primeIdealOf ⟨s, hsA⟩).asIdeal.primeCompl)ᵒᵖ := Opposite.op ∅
  let r := pullback.snd f (g t₀)
  let φ : (c.pullbackOver r).pt ⟶ pullback f (S.fromSpecStalk s) :=
    (pullbackSymmetry _ _).hom ≫ (pullbackLeftPullbackSndIso f (g t₀) (c.π.app t₀)).hom ≫
      (pullback.congrHom rfl (hA.specStalkCone_π_app_specStalkDiagramι hsA t₀)).hom
  have hφ : (c.pullbackOver r).π.app (Over.mk (𝟙 t₀)) ≫ pullback.snd _ _ ≫
      pullback.fst f (g t₀) = φ ≫ pullback.fst f (S.fromSpecStalk s) := by
    rw [Cone.pullbackOver_π_app_snd_assoc]
    simp only [φ, r, g, c, Category.assoc, pullback.congrHom_hom, pullback.lift_fst,
      Category.comp_id, pullbackLeftPullbackSndIso_hom_fst, pullbackSymmetry_hom_comp_fst_assoc]
  obtain ⟨j, e, he⟩ := hlim (hc.pullbackOver r) (i := Over.mk (𝟙 t₀))
    (pullback.snd _ _ ≫ pullback.fst f (g t₀)) (hφ ▸ hiso φ _ hP)
  rw [Functor.pullbackOver_map_snd_assoc] at he
  -- The stage `j`, base changed to `X`, maps to the stage `j` of the base-changed diagram.
  let ψ : pullback f (g j.left) ⟶ pullback (D.map j.hom) r :=
    (pullback.congrHom rfl (hA.specStalkDiagram_map_specStalkDiagramι hsA j.hom).symm).hom ≫
      (pullbackLeftPullbackSndIso f (g t₀) (D.map j.hom)).inv ≫ (pullbackSymmetry _ _).hom
  have hψ : ψ ≫ pullback.snd _ _ ≫ pullback.fst f (g t₀) = pullback.fst f (g j.left) := by
    simp only [ψ, r, g, D, Category.assoc, pullbackSymmetry_hom_comp_snd_assoc,
      pullbackLeftPullbackSndIso_inv_fst, pullback.congrHom_hom, pullback.lift_fst,
      Category.comp_id]
  -- `f⁻¹ U` is the image of the open immersion `X ×_S D_j ⟶ X`, for the image `U` of `D_j` in `S`.
  have hrange : Set.range (f ⁻¹ᵁ (g j.left).opensRange).ι =
      Set.range (pullback.fst f (g j.left)) := by
    rw [Scheme.Opens.range_ι, Scheme.Pullback.range_fst, Scheme.Hom.coe_preimage,
      Scheme.Hom.coe_opensRange]
  refine ⟨(g j.left).opensRange, isAffineOpen_opensRange _,
    hA.mem_opensRange_specStalkDiagramι hsA j.left, ?_⟩
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange]
  exact hiso _ _ (hψ ▸ hiso ψ _ he)

end Stalk

end AlgebraicGeometry
