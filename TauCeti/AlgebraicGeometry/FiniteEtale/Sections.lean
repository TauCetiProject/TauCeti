/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.PuncturedSpectrum
public import TauCeti.RingTheory.Depth.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import TauCeti.AlgebraicGeometry.PuncturedSpectrum.Sections

/-!
# Localizations of the sections of a finite étale cover of the punctured spectrum

Let `A` be a Noetherian local ring of depth at least two, `U` its punctured spectrum and `V` a
finite étale scheme over `U`. Write `R = Γ(V, 𝒪_V)`, an `A`-algebra through `V ⟶ U ⟶ Spec A`.
Since `A` has depth at least two, `V` is the restriction of `Spec R ⟶ Spec A` to `U`
(`TauCeti.IsLocalRing.isPullback_puncturedSpectrum_toSpecΓ`). So for each `z` in the maximal
ideal, the restriction of `Spec R ⟶ Spec A` over `D(z) ⊆ U` is finite étale, that is, the
localization `R_z` is finite étale over `A_z`.

When `A` is moreover a domain, `R` itself is a finite `A`-module
(`TauCeti.IsLocalRing.finite_sections`, in `TauCeti.AlgebraicGeometry.FiniteEtale.Extension`).

## Main results

* `TauCeti.IsLocalRing.finite_etale_awayMap_puncturedSpectrum`: for `z` in the maximal ideal, the
  localization at `z` of the ring of sections is finite étale over `A_z`.
* `TauCeti.IsLocalRing.formallyEtale_away_sections_puncturedSpectrum`: hence it is formally étale
  over `A`.

## References

* [Stacks Project, Lemma 58.20.3](https://stacks.math.columbia.edu/tag/0BM9).
-/

public section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.IsLocalRing

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- For a finite étale scheme `V` over the punctured spectrum of a Noetherian local ring of depth
at least two and `z` in the maximal ideal, the localization at `z` of the `A`-algebra `Γ(V, 𝒪_V)`
is finite étale over `A_z`. -/
theorem finite_etale_awayMap_puncturedSpectrum (hdepth : 2 ≤ depth (ModuleCat.of A A))
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme) {z : A} (hz : z ∈ maximalIdeal A) :
    (Localization.awayMap ((Scheme.ΓSpecIso (.of A)).inv ≫
        (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop).hom z).Finite ∧
      (Localization.awayMap ((Scheme.ΓSpecIso (.of A)).inv ≫
        (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop).hom z).Etale := by
  set φ := (Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop
  let U := puncturedSpectrum A
  let g := Spec.map φ
  -- Instance search does not derive `RespectsIso` for `Etale` at a fixed universe.
  have : MorphismProperty.RespectsIso @Etale.{u} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  -- Over `U`, the morphism `Spec Γ(V, 𝒪_V) ⟶ Spec A` is the finite étale `V ⟶ U`.
  have hpb := isPullback_puncturedSpectrum_toSpecΓ A hdepth V.obj.hom
  let e := hpb.isoIsPullback _ _ (isPullback_morphismRestrict g U)
  have : IsFinite (g ∣_ U) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsFinite e.hom, hpb.isoIsPullback_hom_fst]
    infer_instance
  have : Etale (g ∣_ U) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso @Etale e.hom, hpb.isoIsPullback_hom_fst]
    infer_instance
  -- The basic open `D(z)` lies in `U`, and the restriction over it is `Spec` of `A_z ⟶ R_z`.
  let D : (Spec (.of A)).Opens := PrimeSpectrum.basicOpen z
  have hD : U.ι ''ᵁ (U.ι ⁻¹ᵁ D) = D := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
    intro p hp
    refine (mem_puncturedSpectrum_iff A p).2 fun h ↦ hp ?_
    rw [h]
    exact hz
  let iso := (SpecMapRestrictBasicOpenIso φ z).symm ≪≫
    (morphismRestrictRestrict g U (U.ι ⁻¹ᵁ D) ≪≫ morphismRestrictEq g hD).symm
  exact ⟨(IsFinite.SpecMap_iff _).mp ((MorphismProperty.arrow_mk_iso_iff @IsFinite iso).mpr
      inferInstance),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp
      ((MorphismProperty.arrow_mk_iso_iff @Etale iso).mpr inferInstance)⟩

/-- For a finite étale scheme `V` over the punctured spectrum of a Noetherian local ring `A` of
depth at least two and `z` in the maximal ideal, the localization at `z` of the `A`-algebra
`Γ(V, 𝒪_V)` is formally étale over `A`. -/
theorem formallyEtale_away_sections_puncturedSpectrum (hdepth : 2 ≤ depth (ModuleCat.of A A))
    (V : FiniteEtaleScheme (puncturedSpectrum A).toScheme) {z : A} (hz : z ∈ maximalIdeal A) :
    letI := (((Scheme.ΓSpecIso (.of A)).inv ≫
      (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop).hom).toAlgebra
    Algebra.FormallyEtale A (Localization.Away (algebraMap A Γ(V.obj.left, ⊤) z)) := by
  set φ := (Scheme.ΓSpecIso (.of A)).inv ≫ (V.obj.hom ≫ (puncturedSpectrum A).ι).appTop
  let := φ.hom.toAlgebra
  -- `A → A_z` is formally étale, and `A_z → Γ(V, 𝒪_V)_z` is étale.
  have hcomp : (Localization.awayMap φ.hom z).comp (algebraMap A (Localization.Away z)) =
      algebraMap A (Localization.Away (algebraMap A Γ(V.obj.left, ⊤) z)) :=
    (IsLocalization.map_comp _).trans (IsScalarTower.algebraMap_eq A Γ(V.obj.left, ⊤) _).symm
  rw [← RingHom.formallyEtale_algebraMap, ← hcomp]
  exact .comp (RingHom.formallyEtale_algebraMap.mpr inferInstance)
    (finite_etale_awayMap_puncturedSpectrum hdepth V hz).2.formallyEtale

end TauCeti.IsLocalRing
