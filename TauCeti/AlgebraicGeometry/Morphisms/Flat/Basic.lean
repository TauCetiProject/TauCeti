/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.Composition
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Flat.Localization
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.RingTheory.Flat.Tower
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Flat morphisms: restrictions, stalkwise descent and generic points

Flatness on an open subset of the target is equivalent to flatness of the original stalk
maps at all points lying over that open subset. On affine opens, flatness of a stalk map is
flatness over the base of the localization at the corresponding prime.

Flatness of stalk maps descends along morphisms with flat stalk maps, since a flat local
homomorphism of local rings is faithfully flat. Hence if `g` is flat and surjective and `g ≫ f` is
flat, then `f` is flat.

A flat morphism of schemes is generalizing: every generization of the image of a point lifts to
a generization of that point. Between irreducible schemes this forces the generic point of the
source to map to the generic point of the target, since the generic point of the target
generizes the image of the generic point of the source, and the generic point of the source has no
proper generization. This is the dominance of a flat morphism between irreducible schemes, for
instance of a flat model of a curve over a discrete valuation ring, whose generic point lies in
the generic fibre. It also follows that the base change of a quasi-compact dominant morphism along a
flat morphism is dominant, and that the inverse image along a flat morphism of a dense open with
quasi-compact inclusion is dense.

Being flat and locally of finite presentation is local on the source, as both conditions are.
Instance search does not find this from Mathlib's instance for properties of ring homomorphisms.

## Main results

* `TauCeti.flat_respectsIso`: flat morphisms of schemes respect isomorphisms.
* `AlgebraicGeometry.Scheme.Hom.flat_ker_subschemeι_comp`: flatness of a closed immersion
  composite passes to the closed subscheme defined by its kernel.
* `TauCeti.flat_specAlgebraMap`, `TauCeti.surjective_specAlgebraMap`: if `S` is flat, resp.
  faithfully flat, over `R`, then `Spec S ⟶ Spec R` is flat, resp. surjective.
* `AlgHom.faithfullyFlat_range_of_comp_eq`: `B` is faithfully flat over the image of `A` if
  `Spec B ⟶ Spec A` is a flat surjective morphism followed by a closed immersion.
* `AlgebraicGeometry.Scheme.Hom.flat_restrict_iff`: the stalk criterion for flatness of a
  restriction.
* `AlgebraicGeometry.flat_stalkMap_iff`: on affine opens `x ∈ V ⊆ f⁻¹ U`, the stalk map at `x` is
  flat iff the localization of `Γ(X, V)` at the prime of `x` is flat over `Γ(Y, U)`.
* `AlgebraicGeometry.flat_stalkMap_specMap_iff`: the stalk map of `Spec S ⟶ Spec R` at `q` is flat
  iff `S_q` is flat over `R`.
* `AlgebraicGeometry.Scheme.Hom.moduleFlat_appTop`: the global sections of an affine scheme flat
  over `Spec R` form a flat `R`-module.
* `AlgebraicGeometry.Scheme.Hom.faithfullyFlat_stalkMap`: a flat stalk map is faithfully flat.
* `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_flat_of_surjectiveOnStalks`: the stalk maps of
  a flat morphism surjective on stalks are isomorphisms.
* `AlgebraicGeometry.Scheme.Hom.isReduced_of_flat_of_surjectiveOnStalks`: the source of a flat
  morphism surjective on stalks into a reduced scheme is reduced.
* `AlgebraicGeometry.Scheme.Hom.flat_stalkMap_of_comp`: flatness of stalk maps descends along
  morphisms with flat stalk maps.
* `AlgebraicGeometry.Flat.of_comp_surjective`: if `g` is flat and surjective and `g ≫ f` is flat,
  then `f` is flat.
* `AlgebraicGeometry.Scheme.Hom.genericPoint_eq_of_flat`: a flat morphism between irreducible
  schemes sends the generic point to the generic point.
* `AlgebraicGeometry.IsDominant.of_isPullback_of_flat`: the base change of a quasi-compact dominant
  morphism along a flat morphism is dominant.
* `AlgebraicGeometry.Scheme.Hom.dense_preimage_of_flat`: the inverse image along a flat morphism of
  a dense open with quasi-compact inclusion is dense.
* `AlgebraicGeometry.isZariskiLocalAtSource_flat_inf_locallyOfFinitePresentation`: flatness
  together with local finite presentation is local on the source.

## References

* [The Stacks Project, Lemma 29.25.9](https://stacks.math.columbia.edu/tag/01U1), flat
  morphisms are generalizing.
-/

public section

open AlgebraicGeometry

namespace TauCeti

universe u

open CategoryTheory in
/-- Flat morphisms of schemes respect isomorphisms. -/
instance flat_respectsIso :
    MorphismProperty.RespectsIso (@Flat : MorphismProperty Scheme.{u}) :=
  MorphismProperty.respectsIso_of_isStableUnderComposition
    (fun _ _ f (_ : IsIso f) ↦ inferInstance)

/-- If `S` is flat over `R`, then `Spec S ⟶ Spec R` is flat. -/
instance flat_specAlgebraMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] : Flat (Spec.algebraMap R S) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- If `S` is faithfully flat over `R`, then `Spec S ⟶ Spec R` is surjective. -/
instance surjective_specAlgebraMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] : Surjective (Spec.algebraMap R S) :=
  ((flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2

open CategoryTheory in
/-- Let the morphism `Spec B ⟶ Spec A` of an algebra homomorphism `f : A →ₐ[R] B` factor as a flat
surjective morphism `g`, followed by a closed immersion `i`. Then `B` is faithfully flat over the
image of `f`. -/
theorem _root_.AlgHom.faithfullyFlat_range_of_comp_eq {R : Type*} {A B : Type u} [CommRing R]
    [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {Z : Scheme.{u}}
    (g : Spec (.of B) ⟶ Z) (i : Z ⟶ Spec (.of A)) [Flat g] [Surjective g] [IsClosedImmersion i]
    (h : g ≫ i = Spec.map (CommRingCat.ofHom (f : A →+* B))) : Module.FaithfullyFlat f.range B := by
  -- The closed subscheme `Z` is `Spec (A ⧸ I)`, and `f` factors through a homomorphism `p`.
  obtain ⟨I, e, rfl⟩ := IsClosedImmersion.Spec_iff.1 ‹IsClosedImmersion i›
  obtain ⟨p, hp⟩ := Spec.map_surjective (g ≫ e.hom)
  have hpf : p.hom.comp (Ideal.Quotient.mk I) = f := by
    rw [← Category.assoc, ← hp, ← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  let p' : A ⧸ I →ₐ[R] B :=
    { p.hom with commutes' r := (RingHom.congr_fun hpf (algebraMap R A r)).trans (f.commutes r) }
  have hr : f.range = p'.range := by
    have hp' : p'.comp (Ideal.Quotient.mkₐ R I) = f := AlgHom.ext (RingHom.congr_fun hpf)
    rw [← hp', AlgHom.range_comp, (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective R I),
      Algebra.map_top]
  rw [hr]
  exact RingHom.FaithfullyFlat.range (f := p')
    ((flat_and_surjective_SpecMap_iff p).1 (hp ▸ ⟨inferInstance, inferInstance⟩))

/-- A flat morphism between irreducible schemes sends the generic point to the generic point. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.genericPoint_eq_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [IrreducibleSpace X] [IrreducibleSpace Y] : f (genericPoint X) = genericPoint Y := by
  -- Flat morphisms are generalizing, so the generic point of `Y` lifts to a generization of the
  -- generic point of `X`, which can only be that generic point itself.
  obtain ⟨η, hη, hfη⟩ := Flat.generalizingMap f (genericPoint_specializes (f (genericPoint X)))
  rw [← hfη, (hη.antisymm (genericPoint_specializes η)).eq]

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

/-- If `i : Z ⟶ X` is a closed immersion with `i ≫ f` flat, then `V(i.ker) ⟶ S` is flat. -/
instance flat_ker_subschemeι_comp {Z X S : Scheme.{u}} (i : Z ⟶ X) (f : X ⟶ S)
    [IsClosedImmersion i] [Flat (i ≫ f)] : Flat (i.ker.subschemeι ≫ f) :=
  (i.property_ker_subschemeι_comp_iff f @Flat).mpr inferInstance

/-- Base change of a quasi-compact dominant morphism along a flat morphism is dominant, for any
cartesian square. -/
theorem _root_.AlgebraicGeometry.IsDominant.of_isPullback_of_flat {P X Y S : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (H : IsPullback fst snd f g)
    [QuasiCompact f] [IsDominant f] [Flat g] : IsDominant snd :=
  .of_isPullback_of_generalizingMap H (Flat.generalizingMap g)

/-- The inverse image along a flat morphism `g : X' ⟶ X` of a dense open `U` of `X` is dense, if
the inclusion of `U` is quasi-compact (for instance, if `X` is locally Noetherian). -/
theorem dense_preimage_of_flat {X X' : Scheme.{u}} (g : X' ⟶ X) [Flat g] {U : X.Opens}
    [QuasiCompact U.ι] (hU : Dense (U : Set X)) : Dense (g ⁻¹ᵁ U : Set X') :=
  g.dense_preimage_of_generalizingMap (Flat.generalizingMap g) hU

/-- Flatness of a restriction is equivalent to flatness of the original stalk maps
at all points lying above the chosen open subset of the target. -/
theorem flat_restrict_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    Flat (f ∣_ U) ↔ ∀ x : X, f x ∈ U → (f.stalkMap x).hom.Flat := by
  rw [Flat.iff_flat_stalkMap]
  constructor
  · intro h x hx
    exact (CommRingCat.flat.arrow_mk_iso_iff
      (morphismRestrictStalkMap f U ⟨x, hx⟩)).mp (h ⟨x, hx⟩)
  · intro h x
    exact (CommRingCat.flat.arrow_mk_iso_iff
      (morphismRestrictStalkMap f U x)).mpr (h x.val x.property)

/-- The global sections of an affine scheme flat over `Spec R` form a flat `R`-module, for an
`R`-algebra structure compatible with the map of global sections. -/
theorem moduleFlat_appTop {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsAffine X] [Flat f] [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom) :
    Module.Flat R Γ(X, ⊤) := by
  rw [← RingHom.flat_algebraMap_iff, hf]
  exact (RingHom.Flat.respectsIso.cancel_left_isIso _ _).mpr f.flat_appTop

/-- **A flat stalk map is faithfully flat**, being a local homomorphism of local rings. -/
theorem faithfullyFlat_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (hf : (f.stalkMap x).hom.Flat) : (f.stalkMap x).hom.FaithfullyFlat := by
  algebraize [(f.stalkMap x).hom]
  rw [← RingHom.algebraMap_toAlgebra (f.stalkMap x).hom, RingHom.faithfullyFlat_algebraMap_iff]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  exact .of_flat_of_isLocalHom

/-- The stalk maps of a flat morphism surjective on stalks are isomorphisms. -/
theorem isIso_stalkMap_of_flat_of_surjectiveOnStalks {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [SurjectiveOnStalks f] (x : X) : IsIso (f.stalkMap x) :=
  -- surjective by assumption, injective as a flat local homomorphism of local rings
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨(f.faithfullyFlat_stalkMap x (Flat.stalkMap f x)).injective, f.stalkMap_surjective x⟩

/-- The source of a flat morphism surjective on stalks into a reduced scheme is reduced. -/
theorem isReduced_of_flat_of_surjectiveOnStalks {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [SurjectiveOnStalks f] [IsReduced Y] : IsReduced X := by
  -- the stalks of `X` are those of `Y`
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    have := f.isIso_stalkMap_of_flat_of_surjectiveOnStalks x
    exact isReduced_of_injective (inv (f.stalkMap x)).hom
      (ConcreteCategory.bijective_of_isIso _).injective
  exact isReduced_of_isReduced_stalk _

/-- Flatness of stalk maps descends along flat morphisms: if `g` has flat stalk map at `x'` and
`g ≫ f` has flat stalk map at `x'`, then `f` has flat stalk map at `g x'`. -/
theorem flat_stalkMap_of_comp {X X' Y : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y) (x' : X')
    (hg : (g.stalkMap x').hom.Flat) (h : ((g ≫ f).stalkMap x').hom.Flat) :
    (f.stalkMap (g x')).hom.Flat := by
  have h' : ((g.stalkMap x').hom.comp (f.stalkMap (g x')).hom).Flat := by
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    -- The stalks at `(g ≫ f) x'` and `f (g x')` agree definitionally, but not reducibly.
    exact h
  algebraize [(f.stalkMap (g x')).hom, (g.stalkMap x').hom,
    (g.stalkMap x').hom.comp (f.stalkMap (g x')).hom]
  have : Module.FaithfullyFlat (X.presheaf.stalk (g x')) (X'.presheaf.stalk x') :=
    g.faithfullyFlat_stalkMap x' hg
  exact Module.Flat.of_faithfullyFlat_of_flat _ _ (X'.presheaf.stalk x')

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

open CategoryTheory

variable {X Y : Scheme.{u}}

/-- On affine opens `x ∈ V ⊆ f⁻¹ U`, the stalk map of `f` at `x` is flat iff the localization of
`Γ(X, V)` at the prime of `x` is flat over `Γ(Y, U)`. -/
theorem flat_stalkMap_iff {f : X ⟶ Y} {x : X} (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens)
    (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    (f.stalkMap x).hom.Flat ↔
      Module.Flat Γ(Y, U) (Localization.AtPrime (hV.primeIdealOf ⟨x, hx⟩).asIdeal) := by
  algebraize [(f.appLE U V hVU).hom]
  rw [RingHom.Flat.respectsIso.arrow_mk_iso_iff
    (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx)]
  exact Localization.flat_localRingHom_iff _ _
    congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).asIdeal).symm

/-- The stalk map of `Spec S ⟶ Spec R` at `q` is flat iff `S_q` is flat over `R`. -/
theorem flat_stalkMap_specMap_iff {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (q : PrimeSpectrum S) :
    ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap q).hom.Flat ↔
      Module.Flat R (Localization.AtPrime q.asIdeal) := by
  have h := RingHom.Flat.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R S)) q)
  simp only [CommRingCat.hom_ofHom] at h
  exact h.trans (Localization.flat_localRingHom_iff _ _ _)

/-- **Flatness descends along flat surjections.** If `g` is flat and surjective and `g ≫ f` is
flat, then `f` is flat. -/
theorem Flat.of_comp_surjective {X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y) [Flat g]
    [Surjective g] [Flat (g ≫ f)] : Flat f :=
  Flat.of_stalkMap f fun x ↦ by
    obtain ⟨x', rfl⟩ := g.surjective x
    exact g.flat_stalkMap_of_comp f x' (Flat.stalkMap g x') (Flat.stalkMap (g ≫ f) x')

/-- Every power of a flat endomorphism is flat. -/
instance Flat.pow_asHom {X : Scheme} (f : End X) [Flat f.asHom] (n : ℕ) :
    Flat (f ^ n).asHom :=
  MorphismProperty.pow_asHom_mem @Flat f inferInstance n

/-- Flatness together with local finite presentation is local on the source. -/
instance isZariskiLocalAtSource_flat_inf_locallyOfFinitePresentation :
    IsZariskiLocalAtSource (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
  have : IsZariskiLocalAtSource @Flat.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
  .inf _ _

end AlgebraicGeometry
