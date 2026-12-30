/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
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
is then bijective along every ring map `R → R'`
(`bijective_cohomologyBaseChange_zero_trivial_of_isPullback`), and `H⁰(X, 𝒪_X)` is a finite
projective `R`-module whose rank at `p` is `dim_{κ(p)} H⁰(X_p, 𝒪) = 1`. So for every `R`-algebra
`R'` the global functions of `X ×_R R'` form a finite flat `R'`-algebra of constant rank one, which
is `R'` itself (`Module.algebraMap_bijective_of_rankAtStalk`,
`baseRingToGlobalSections_bijective_of_isPullback_of_flat`). The general case is glued from affine
opens by `Scheme.Hom.isIso_app_of_isBasis`.

The ring `R'` need not be Noetherian. Hence for `f : X ⟶ S` as above and every morphism `T ⟶ S`
from an arbitrary scheme, `𝒪_T ⟶ π_* 𝒪_{X ×_S T}` is an isomorphism for the base change `π` of `f`
(`isIso_app_of_isPullback_of_geometricallyReduced_of_geometricallyConnected`).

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
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))).toCommSq
      (InvertibleSheaf.trivial X).obj 0) := by
  have := connectedSpace_fiber R X p
  obtain ⟨t, ht⟩ := (InvertibleSheaf.mk_eq_one_iff_exists_nonvanishingLocus_eq_top
    (InvertibleSheaf.trivial X)).1
    LineBundleClass.mk_trivial
  -- The pullback of the nowhere vanishing section `t` vanishes nowhere on the nonempty fibre.
  have hne := (pullback.fst (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom
    (algebraMap R p.asIdeal.ResidueField)))).pullbackSections_ne_zero_of_nonvanishingLocus_eq_top ht
  exact CommSq.surjective_cohomologyBaseChange_zero_of_pullbackSections_ne_zero_of_finrank_eq_one
    _ _ hne (finrank_cohomology_zero_trivial_fiber R X p)

/-- Cohomology and base change in degree zero for the structure sheaf of a proper flat family with
geometrically reduced and geometrically connected fibres over a Noetherian ring: `H⁰(X, 𝒪_X)` is a
finite projective `R`-module, and the base change map to `H⁰` of every base change of `X` is
bijective. -/
private lemma cohomology_zero_trivial_of_flat_of_geometricallyReduced_of_geometricallyConnected
    [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    [GeometricallyReduced (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))] :
    Module.Finite R (Cohomology (InvertibleSheaf.trivial X).obj 0) ∧
      Module.Projective R (Cohomology (InvertibleSheaf.trivial X).obj 0) ∧
      ∀ {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
        {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
        Function.Bijective
          (cohomologyBaseChange H.toCommSq (InvertibleSheaf.trivial X).obj 0) := by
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
  exact ⟨hfin 0, projective_cohomology_zero_of_forall_surjective L.obj hflat hfin hsurj,
    fun H ↦ bijective_cohomologyBaseChange_zero_of_forall_surjective L.obj hflat hfin hsurj H⟩

variable {X} in
/-- **Cohomology and base change in degree zero for the structure sheaf.** Let `R` be a Noetherian
ring and `X` a proper flat scheme over `R` with geometrically reduced and geometrically connected
fibres. For every `R`-algebra `R'`, Noetherian or not, and every base change `g : Y ⟶ X` of `X` to
`R'`, the base change map `R' ⊗_R H⁰(X, 𝒪_X) ⟶ H⁰(Y, g^* 𝒪_X)` is bijective. -/
theorem bijective_cohomologyBaseChange_zero_trivial_of_isPullback
    [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    [GeometricallyReduced (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (cohomologyBaseChange H.toCommSq (InvertibleSheaf.trivial X).obj 0) :=
  (cohomology_zero_trivial_of_flat_of_geometricallyReduced_of_geometricallyConnected R X).2.2 H

variable {R X} in
/-- **Global functions on a base change of a proper flat family over a Noetherian ring.** Let `R`
be a Noetherian ring, `X` a proper flat scheme over `R` with geometrically reduced and
geometrically connected fibres, and `Y = X ×_R R'` its base change to an arbitrary `R`-algebra
`R'`. Then `R' ⟶ Γ(Y, 𝒪_Y)` is bijective. -/
theorem baseRingToGlobalSections_bijective_of_isPullback_of_flat
    [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    [GeometricallyReduced (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))]
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (baseRingToGlobalSections R' Y) := by
  obtain ⟨_, _, -⟩ :=
    cohomology_zero_trivial_of_flat_of_geometricallyReduced_of_geometricallyConnected R X
  have hr : rankAtStalk (R := R) (Cohomology (InvertibleSheaf.trivial X).obj 0) = 1 := by
    ext p
    let eₚ := LinearEquiv.ofBijective _ (bijective_cohomologyBaseChange_zero_trivial_of_isPullback R
      (R' := p.asIdeal.ResidueField) (IsPullback.of_hasPullback (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))))
    rw [rankAtStalk_eq, Pi.one_apply]
    exact eₚ.finrank_eq.trans (finrank_cohomology_zero_trivial_fiber R X p)
  -- Transport finiteness, flatness and the rank from `R' ⊗_R H⁰(X, 𝒪_X)` to the `R'`-algebra
  -- `Γ(Y, ⊤)`.
  let _ : Algebra R' Γ(Y, ⊤) := ((Y.baseRingToStructurePresheaf R').app (op ⊤)).hom.toAlgebra
  let e := ((LinearEquiv.ofBijective _
    (bijective_cohomologyBaseChange_zero_trivial_of_isPullback R H)).trans
      (cohomologyBaseLinearEquivOfIso R' (InvertibleSheaf.pullbackTrivialObjIso g) 0)).trans
        (trivialCohomologyZeroBaseLinearEquiv R' Y)
  have : Module.Finite R' Γ(Y, ⊤) := Module.Finite.equiv e
  have : Module.Flat R' Γ(Y, ⊤) := Module.Flat.of_linearEquiv e.symm
  have hr' : rankAtStalk (R := R') Γ(Y, ⊤) = 1 := by
    ext p
    rw [← rankAtStalk_eq_of_equiv e, rankAtStalk_baseChange, hr, Pi.one_apply, Pi.one_apply]
  have h := Module.algebraMap_bijective_of_rankAtStalk hr'
  rwa [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app_top,
    CommRingCat.hom_ofHom] at h

/-- **Global functions on a proper flat family over a Noetherian ring.** Let `R` be a Noetherian
ring and `X` a proper flat scheme over `R` with geometrically reduced and geometrically connected
fibres. Then `R ⟶ Γ(X, 𝒪_X)` is bijective. -/
theorem
    baseRingToGlobalSections_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
    [IsNoetherianRing R] [IsProper (X ↘ Spec (.of R))] [Flat (X ↘ Spec (.of R))]
    [GeometricallyReduced (X ↘ Spec (.of R))] [GeometricallyConnected (X ↘ Spec (.of R))] :
    Function.Bijective (baseRingToGlobalSections R X) :=
  baseRingToGlobalSections_bijective_of_isPullback_of_flat (R := R) (X := X) (g := 𝟙 X)
    (IsPullback.of_horiz_isIso ⟨by simp [Algebra.algebraMap_self]⟩)

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

open Modules

/-- **`f_* 𝒪_X = 𝒪_S` universally.** Let `f : X ⟶ S` be a proper flat morphism with geometrically
reduced and geometrically connected fibres over a locally Noetherian scheme, and let `π : P ⟶ T` be
its base change along an arbitrary morphism `g : T ⟶ S`; the scheme `T` need not be locally
Noetherian. Then `π.app V : Γ(T, V) ⟶ Γ(P, π⁻¹ V)` is an isomorphism for every open `V` of `T`. -/
theorem isIso_app_of_isPullback_of_geometricallyReduced_of_geometricallyConnected
    {X S T P : Scheme.{u}} [IsLocallyNoetherian S] {f : X ⟶ S} {g : T ⟶ S} {pX : P ⟶ X} {π : P ⟶ T}
    (H : IsPullback pX π f g) [IsProper f] [Flat f] [GeometricallyReduced f]
    [GeometricallyConnected f] (V : T.Opens) : IsIso (π.app V) := by
  -- The affine opens of `T` lying over an affine open of `S` form a basis of `T`.
  let ι := {UV : T.affineOpens × S.affineOpens // (UV.1 : T.Opens) ≤ g ⁻¹ᵁ UV.2}
  refine π.isIso_app_of_isBasis (B := fun i : ι ↦ i.val.1)
    g.isBasis_range_affineOpens_le_preimage (fun ⟨⟨V, U⟩, hVU⟩ ↦ ?_) V
  obtain ⟨V, hV : IsAffineOpen V⟩ := V
  obtain ⟨U, hU : IsAffineOpen U⟩ := U
  -- Over the affine opens `V ≅ Spec B` and `U ≅ Spec A`, apply the affine case to `f⁻¹ U`.
  let W := f ⁻¹ᵁ U
  let A := Γ(S, U)
  let B := Γ(T, V)
  let := f.preimageOverAffineOpen hU
  let := π.preimageOverAffineOpen hV
  let : Algebra A B := (g.appLE U V hVU).hom.toAlgebra
  have hP (Q : MorphismProperty Scheme.{u}) [Q.RespectsIso] (h : Q (f ∣_ U)) :
      Q (W.toScheme ↘ Spec (.of A)) := f.property_preimageOverAffineOpen hU Q h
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
  -- The square of the charts is cartesian.
  have HW : IsPullback (pX.resLE W (π ⁻¹ᵁ V) (H.toCommSq.preimage_le_preimage_of_le hVU))
      ((π ⁻¹ᵁ V).toScheme ↘ Spec (.of B)) (W.toScheme ↘ Spec (.of A))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    H.isPullback_resLE_preimage hU hV hVU
  have hb := baseRingToGlobalSections_bijective_of_isPullback_of_flat HW
  have he : baseRingToGlobalSections B (π ⁻¹ᵁ V) = (π.app V ≫ (π ⁻¹ᵁ V).topIso.inv).hom :=
    RingHom.ext (π.baseRingToGlobalSections_preimage hV)
  rw [he, CommRingCat.hom_comp] at hb
  have : IsIso (π.app V ≫ (π ⁻¹ᵁ V).topIso.inv) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  exact IsIso.of_isIso_comp_right _ (π ⁻¹ᵁ V).topIso.inv

/-- **`f_* 𝒪_X = 𝒪_S`.** Let `f : X ⟶ S` be a proper flat morphism with geometrically reduced
and geometrically connected fibres over a locally Noetherian scheme. Then
`f.app V : Γ(S, V) ⟶ Γ(X, f⁻¹ V)` is an isomorphism for every open `V` of `S`. -/
theorem isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected
    {X S : Scheme.{u}} [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsProper f] [Flat f] [GeometricallyReduced f] [GeometricallyConnected f]
    (V : S.Opens) : IsIso (f.app V) :=
  isIso_app_of_isPullback_of_geometricallyReduced_of_geometricallyConnected
    (IsPullback.of_id_fst (f := f)) V

/-- Let `f : X ⟶ S` be a proper flat morphism with geometrically reduced and geometrically
connected fibres over a locally Noetherian scheme. Then for every scheme `T` over `S`, pullback of
global functions `Γ(T, 𝒪) ⟶ Γ(T ×_S X, 𝒪)` is bijective. -/
theorem appTop_pullback_fst_bijective_of_flat_of_geometricallyReduced_of_geometricallyConnected
    {X S T : Scheme.{u}} [IsLocallyNoetherian S]
    (f : X ⟶ S) [IsProper f] [Flat f] [GeometricallyReduced f] [GeometricallyConnected f]
    (g : T ⟶ S) : Function.Bijective (pullback.fst g f).appTop :=
  have : IsIso (pullback.fst g f).appTop :=
    isIso_app_of_isPullback_of_geometricallyReduced_of_geometricallyConnected
      (IsPullback.of_hasPullback g f).flip ⊤
  ConcreteCategory.bijective_of_isIso _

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
    fun H ↦ .of_forall_isIso_appTop_pullback_snd fun _ _ _ y ↦ H y ⊤⟩

end AlgebraicGeometry.Scheme.Hom
