/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Grauert
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# `f_* 𝒪_X = 𝒪_S` for proper flat families with geometrically reduced connected fibres

Let `f : X ⟶ S` be proper and flat, with geometrically reduced and geometrically connected
fibres, over a locally Noetherian scheme `S`. This file proves that `f_* 𝒪_X = 𝒪_S`: every map
`f.app V : Γ(S, V) ⟶ Γ(X, f⁻¹ V)` is an isomorphism, in the namespace
`AlgebraicGeometry.Scheme.Hom`
(`isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected`). Over a field this is the
statement that such a scheme has only constant global functions
(`AlgebraicGeometry.Scheme.appTop_bijective_of_geometricallyReduced_of_geometricallyConnected`);
here the base may have positive dimension and need not be reduced. Geometrically integral fibres
are a special case, which covers abelian schemes and the families of the seesaw principle.

Over an affine base `Spec R`, the statement is that `R ⟶ Γ(X, 𝒪_X)` is bijective, in the
namespace `AlgebraicGeometry.Scheme`
(`baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected`).
Each fibre `X_p` over a prime `p` has only constant global functions, so `H⁰(X_p, 𝒪)` is the line
spanned by the restriction of the unit section of `𝒪_X`, and the base change map
`κ(p) ⊗_R H⁰(X, 𝒪_X) ⟶ H⁰(X_p, 𝒪)` is surjective
(`surjective_cohomologyBaseChange_zero_trivial_of_geometricallyReduced_of_geometricallyConnected`,
which only needs `X` to be universally closed over `R`). By cohomology and base change in degree
zero
(`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_forall_surjective`,
`TauCeti.AlgebraicGeometry.projective_cohomology_zero_of_forall_surjective`), the base change map
is then bijective along every ring map `R → R'`, and `Γ(X, 𝒪_X)` is a finite projective
`R`-module whose rank at `p` is `dim_{κ(p)} H⁰(X_p, 𝒪) = 1`. A finite flat `R`-algebra of
constant rank one is `R` itself (`Module.algebraMap_bijective_of_rankAtStalk`). The general case
is glued from affine opens of `S` by `Scheme.Hom.isIso_app_of_isBasis`.

Conversely, a proper flat morphism `f` with geometrically reduced fibres is geometrically connected
exactly when `𝒪_{S'} ⟶ f'_* 𝒪_{X ×_S S'}` is an isomorphism for its base change `f'` along every
morphism `S' ⟶ S` from a locally Noetherian scheme; here `S` itself need not be locally Noetherian
(`AlgebraicGeometry.Scheme.Hom.geometricallyConnected_iff_forall_isIso_app_pullback_snd`). The
converse uses only field-valued points
(`AlgebraicGeometry.GeometricallyConnected.of_forall_isIso_appTop_pullback_snd`).

## References

* D. Mumford, *Abelian Varieties*, §5, Corollary 2, and §6, the rigidity lemma over a base.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.11.
-/

public section

open CategoryTheory Limits Module Opposite

universe u

namespace AlgebraicGeometry.Scheme

open Modules TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

variable {R X} in
/-- The fibre `X ×_R κ(p)` of `X` over a prime `p`, as a scheme over `Spec κ(p)`, inherits every
property of morphisms stable under base change from `X ↘ Spec R`. The structure morphism of the
`Over` instance on the pullback is by definition the second projection `pullback.snd`, which is
the base change of `X ↘ Spec R`. -/
private lemma fiber_over_of_isStableUnderBaseChange (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] (h : P (X ↘ Spec (.of R))) (p : PrimeSpectrum R) :
    P (pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) ↘
        Spec (.of p.asIdeal.ResidueField)) :=
  P.pullback_snd _ _ h

/-- The fibre over any prime of a universally closed family with geometrically connected fibres
is connected. -/
private lemma connectedSpace_fiber [UniversallyClosed (X ↘ Spec (.of R))]
    [GeometricallyConnected (X ↘ Spec (.of R))] (p : PrimeSpectrum R) :
    ConnectedSpace (pullback (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) : Scheme.{u}) := by
  have := fiber_over_of_isStableUnderBaseChange @UniversallyClosed ‹_› p
  have := fiber_over_of_isStableUnderBaseChange @GeometricallyConnected ‹_› p
  exact GeometricallyConnected.connectedSpace_of_subsingleton
    (_ ↘ Spec (.of p.asIdeal.ResidueField))

/-- The structure sheaf of each fibre of a universally closed family with geometrically reduced
and geometrically connected fibres has a one-dimensional space of global sections. -/
private lemma finrank_cohomology_zero_trivial_fiber [UniversallyClosed (X ↘ Spec (.of R))]
    [GeometricallyReduced (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
    (p : PrimeSpectrum R) :
    finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj
          (InvertibleSheaf.trivial X).obj) 0) = 1 := by
  let K := p.asIdeal.ResidueField
  let f := X ↘ Spec (.of R)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let F := pullback f b
  have : UniversallyClosed (F ↘ Spec (.of K)) :=
    fiber_over_of_isStableUnderBaseChange @UniversallyClosed ‹_› p
  have : GeometricallyReduced (F ↘ Spec (.of K)) :=
    fiber_over_of_isStableUnderBaseChange @GeometricallyReduced ‹_› p
  have : GeometricallyConnected (F ↘ Spec (.of K)) :=
    fiber_over_of_isStableUnderBaseChange @GeometricallyConnected ‹_› p
  have : ConnectedSpace F := connectedSpace_fiber R X p
  rw [finrank_cohomology_congr K (InvertibleSheaf.pullbackTrivialObjIso (pullback.fst f b)) 0]
  exact finrank_cohomology_zero_trivial_eq_one_of_surjective K
    (F.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected
      K).surjective

/-- **Surjectivity of base change for global functions.** For a universally closed scheme `X`
over `R` with geometrically reduced and geometrically connected fibres, for instance a proper one,
the base change map `κ(p) ⊗_R H⁰(X, 𝒪_X) ⟶ H⁰(X_p, 𝒪)` to the fibre over any prime `p` is
surjective: its target is one-dimensional and contains the restriction of the unit section, which
vanishes nowhere. -/
theorem
    surjective_cohomologyBaseChange_zero_trivial_of_geometricallyReduced_of_geometricallyConnected
    [UniversallyClosed (X ↘ Spec (.of R))]
    [GeometricallyReduced (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
    (p : PrimeSpectrum R) :
    Function.Surjective (cohomologyBaseChange (R := R) (R' := p.asIdeal.ResidueField)
      (IsPullback.of_hasPullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
      (InvertibleSheaf.trivial X).obj 0) := by
  have := connectedSpace_fiber R X p
  obtain ⟨t, ht⟩ := (InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top
    (InvertibleSheaf.trivial X)).1
    LineBundleClass.mk_trivial
  -- The pullback of the nowhere vanishing section `t` vanishes nowhere on the nonempty fibre.
  have hne := (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom
    (algebraMap R p.asIdeal.ResidueField)))).pullbackSections_ne_zero_of_nonvanishingLocus_eq_top ht
  refine surjective_of_ne_zero_of_finrank_eq_one (finrank_cohomology_zero_trivial_fiber R X p)
    fun hz ↦ hne ?_
  let x := (cohomologyZeroEquiv (InvertibleSheaf.trivial X).obj).symm t
  have h₁ := (cohomologyBaseChange_tmul _ _ 0 1 x).symm.trans (LinearMap.congr_fun hz (1 ⊗ₜ x))
  rw [one_smul, LinearMap.zero_apply] at h₁
  have h₂ := congrArg (cohomologyZeroEquiv _) h₁
  rw [Scheme.Hom.cohomologyZeroEquiv_cohomologyPullback, AddEquiv.apply_symm_apply,
    map_zero] at h₂
  exact h₂

/-- **Global functions on a proper flat family over a Noetherian ring.** Let `R` be a Noetherian
ring and `X` a proper flat scheme over `R` with geometrically reduced and geometrically connected
fibres. Then `R ⟶ Γ(X, 𝒪_X)` is bijective. -/
theorem
    baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
    [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    [GeometricallyReduced (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))] :
    Function.Bijective (baseRingToGlobalSections R X) := by
  let L := InvertibleSheaf.trivial X
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of R))
  have : IsSeparated (terminal.from X) := by
    rw [← terminal.comp_from (X ↘ Spec (.of R))]
    infer_instance
  have hflat (x : X) : Module.Flat R (L.obj.presheaf.stalk x) := L.obj.flat_stalk_over_base R x
  have hfin (n : ℕ) : Module.Finite R (Cohomology L.obj n) := finite_cohomology_of_isProper R _ n
  have hsurj (I : Ideal R) [I.IsMaximal] :=
    surjective_cohomologyBaseChange_zero_trivial_of_geometricallyReduced_of_geometricallyConnected
      R X ⟨I, inferInstance⟩
  have := projective_cohomology_zero_of_forall_surjective L.obj hflat hfin hsurj
  -- Transport finiteness, flatness and the rank from `H⁰(X, 𝒪_X)` to the `R`-algebra `Γ(X, ⊤)`.
  let _ : Algebra R Γ(X, ⊤) := ((X.baseRingToStructurePresheaf R).app (op ⊤)).hom.toAlgebra
  let e := trivialCohomologyZeroBaseLinearEquiv R X
  have := hfin 0
  have : Module.Finite R Γ(X, ⊤) := Module.Finite.equiv e
  have : Module.Flat R Γ(X, ⊤) := Module.Flat.of_linearEquiv e.symm
  have hr : rankAtStalk (R := R) Γ(X, ⊤) = 1 := by
    ext p
    let eₚ := LinearEquiv.ofBijective _ (bijective_cohomologyBaseChange_zero_of_forall_surjective
      L.obj hflat hfin hsurj (R' := p.asIdeal.ResidueField)
        (IsPullback.of_hasPullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))))
    rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_eq, Pi.one_apply]
    exact eₚ.finrank_eq.trans (finrank_cohomology_zero_trivial_fiber R X p)
  have h := Module.algebraMap_bijective_of_rankAtStalk hr
  rwa [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top,
    CommRingCat.hom_ofHom] at h

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

open Modules

/-- **`f_* 𝒪_X = 𝒪_S`.** Let `f : X ⟶ S` be a proper flat morphism with geometrically reduced
and geometrically connected fibres over a locally Noetherian scheme. Then
`f.app V : Γ(S, V) ⟶ Γ(X, f⁻¹ V)` is an isomorphism for every open `V` of `S`. -/
theorem isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected
    {X S : Scheme.{u}} [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsProper f] [Flat f] [GeometricallyReduced f] [GeometricallyConnected f]
    (V : S.Opens) : IsIso (f.app V) := by
  refine f.isIso_app_of_isBasis (B := fun U : S.affineOpens ↦ (U : S.Opens))
    (by simpa using S.isBasis_affineOpens) (fun ⟨U, hU⟩ ↦ ?_) V
  -- Over the affine open `U ≅ Spec Γ(S, U)`, apply the affine case to `f⁻¹ U`.
  let W := f ⁻¹ᵁ U
  let A := Γ(S, U)
  let : W.toScheme.Over (Spec (.of A)) := ⟨f.resLE U W le_rfl ≫ hU.isoSpec.hom⟩
  -- `W ⟶ Spec A` is the restriction `f ∣_ U` followed by an isomorphism.
  have hP (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (h : P (f ∣_ U)) :
      P (W.toScheme ↘ Spec (.of A)) := by
    -- The structure morphism of the local `Over` instance is this composite by definition.
    change P (f.resLE U W le_rfl ≫ hU.isoSpec.hom)
    rw [resLE_eq_morphismRestrict f, P.cancel_right_of_respectsIso]
    exact h
  have : IsProper (W.toScheme ↘ Spec (.of A)) := hP @IsProper inferInstance
  have : Flat (W.toScheme ↘ Spec (.of A)) := hP @Flat inferInstance
  -- Instance search does not find `RespectsIso` from stability under base change for these two.
  have : GeometricallyReduced (W.toScheme ↘ Spec (.of A)) :=
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyReduced)
    hP _ inferInstance
  have : GeometricallyConnected (W.toScheme ↘ Spec (.of A)) :=
    have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected)
    hP _ inferInstance
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hb :=
    baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
      A W
  have he : baseRingToGlobalSections A W = (f.app U ≫ W.topIso.inv).hom :=
    RingHom.ext (f.baseRingToGlobalSections_preimage hU)
  rw [he, CommRingCat.hom_comp] at hb
  have : IsIso (f.app U ≫ W.topIso.inv) := (ConcreteCategory.isIso_iff_bijective _).mpr hb
  exact IsIso.of_isIso_comp_right _ W.topIso.inv

/-- **The structure-sheaf characterization of geometric connectedness.** A proper flat morphism
`f : X ⟶ S` with geometrically reduced fibres is geometrically connected exactly when, for its
base change `f' : X ×_S S' ⟶ S'` along every morphism `g : S' ⟶ S` from a locally Noetherian
scheme, `𝒪_{S'} ⟶ f'_* 𝒪_{X ×_S S'}` is an isomorphism. -/
theorem geometricallyConnected_iff_forall_isIso_app_pullback_snd {X S : Scheme.{u}}
    (f : X ⟶ S) [IsProper f] [Flat f] [GeometricallyReduced f] :
    GeometricallyConnected f ↔ ∀ ⦃S' : Scheme.{u}⦄ [IsLocallyNoetherian S'] (g : S' ⟶ S)
      (V : S'.Opens), IsIso ((pullback.snd f g).app V) :=
  ⟨fun _ _ _ g V ↦
    (pullback.snd f g).isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected V,
    fun H ↦ .of_forall_isIso_appTop_pullback_snd fun _ _ y ↦ H y ⊤⟩

end AlgebraicGeometry.Scheme.Hom
