/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
public import TauCeti.AlgebraicGeometry.Restrict
public import TauCeti.RingTheory.Etale.Locus
public import TauCeti.RingTheory.QuasiFinite.Localization
public import TauCeti.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.ZariskisMainTheorem
import TauCeti.RingTheory.Flat.Noetherian
import TauCeti.RingTheory.Unramified.Normal

/-!
# Unramified, étale and quasi-finite at a point, read off from the stalk map

For a morphism of schemes `f : X ⟶ Y` and a point `x : X`, the Stacks Project calls `f`
*unramified at `x`* (Definition 29.36.1 (02G4)) if `x` has an open neighbourhood `U` such that
`U.ι ≫ f` is locally of finite type and formally unramified, and *étale at `x`* (Definition
29.37.1 (02GI)) if `x` has an open neighbourhood `U` such that `U.ι ≫ f` is étale. This file
shows that both conditions only depend on the stalk map `f.stalkMap x`:

* for `f` locally of finite type, `f` is unramified at `x` iff `f.stalkMap x` is formally
  unramified (`AlgebraicGeometry.Scheme.Hom.unramifiedAt_iff_stalkMap`);
* for `f` locally of finite presentation, `f` is étale at `x` iff `f.stalkMap x` is flat and
  formally unramified (`AlgebraicGeometry.Scheme.Hom.etaleAt_iff_stalkMap`, Stacks, Lemma
  29.37.15 (02GU), conditions (1) and (4)).

Both stalk conditions descend along flat morphisms: for `g : X' ⟶ X` with flat stalk map at
`x'`, if the stalk map of `g ≫ f` at `x'` is flat (resp. formally unramified, with `f` and
`g ≫ f` locally of finite type), then so is the stalk map of `f` at `g x'`; the flat case is
`AlgebraicGeometry.Scheme.Hom.flat_stalkMap_of_comp`. Hence if `f` is locally of finite
presentation, `g` is flat and surjective and `g ≫ f` is étale, then `f` is étale
(`AlgebraicGeometry.Etale.of_comp_surjective`), because a morphism étale on an open
neighbourhood of every point is étale
(`AlgebraicGeometry.IsZariskiLocalAtSource.of_forall_exists_ι_comp`). For
an étale surjective `g` this is the statement of Stacks, Lemma 35.31.1 (036W), that étaleness is
étale local on the source, for `f` locally of finite presentation.
Similarly, if `g` is flat and surjective, `f` and `g ≫ f` are locally of finite type and `g ≫ f`
is formally unramified, then `f` is formally unramified
(`AlgebraicGeometry.FormallyUnramified.of_comp_surjective`). No quasi-compactness assumption on
`g` is needed for either descent statement.

In a commutative square with étale vertical maps, the horizontal maps are étale at
corresponding points simultaneously, provided the bottom map is locally of finite presentation
(`AlgebraicGeometry.Scheme.Hom.exists_etale_iff_of_etale_square`). Neither a cartesian square nor
surjective vertical maps are needed. This permits passage to finite local models in purity of
the branch locus (Stacks, Lemma 58.21.4 (0BMB)).

When the local ring of `Y` at `f x` is a Dedekind domain, for instance a discrete valuation ring,
and the local ring of `X` at `x` is a domain but not a field, flatness of the stalk map is
automatic, so `f` is étale at `x` as soon as its stalk map is formally unramified
(`AlgebraicGeometry.Scheme.Hom.exists_etale_of_formallyUnramified_stalkMap_of_isDedekindDomain`).
This is purity of the branch locus in dimension one, the case from which the proof of Stacks,
Lemma 58.21.4 (0BMB) starts.

These are compared with Mathlib's affine pointwise notions: on affine opens `V ⊆ f⁻¹ U`, the stalk
map at `x` is formally unramified iff `Γ(X, V)` is unramified over `Γ(Y, U)` at the prime of `x`
(`AlgebraicGeometry.formallyUnramified_stalkMap_iff`), in parallel with Mathlib's
`AlgebraicGeometry.formallySmooth_stalkMap_iff` and with the flat analogue
`AlgebraicGeometry.flat_stalkMap_iff`. For `Spec S ⟶ Spec R` this gives
`AlgebraicGeometry.Scheme.Hom.etaleAt_spec_iff` and
`AlgebraicGeometry.Scheme.Hom.unramifiedAt_spec_iff`: `Spec S ⟶ Spec R` is étale (resp.
unramified) at `q` exactly when `Algebra.IsEtaleAt R q` (resp. `Algebra.IsUnramifiedAt R q`).

For `f` locally of finite type over a locally Noetherian `Y` whose local ring at `f x` is a normal
domain, a formally unramified stalk map at `x` already makes `f` étale near `x` as soon as
`dim 𝒪_{Y, f x} ≤ dim 𝒪_{X, x}`
(`AlgebraicGeometry.Scheme.Hom.exists_etale_of_formallyUnramified_stalkMap_of_ringKrullDim_le`,
the scheme form of `Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le`).

Mathlib defines quasi-finiteness at `x` in stalk form, `f.QuasiFiniteAt x`, and shows that it
implies quasi-finiteness of `Γ(X, V)` over `Γ(Y, U)` at the prime of `x` for affine opens
`x ∈ V ⊆ f⁻¹ U` (`AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt.quasiFiniteAt`). The converse is
`AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_of_appLE`. With both directions,
`AlgebraicGeometry.Scheme.Hom.exists_appLE_quasiFiniteAt_iff` shows that `f` is quasi-finite at
`x` in the sense of the Stacks Project, Tag 01TD, iff `f` is locally of finite type near `x` and
`f.QuasiFiniteAt x`. For `Spec S ⟶ Spec R`,
`AlgebraicGeometry.Scheme.Hom.quasiFiniteAt_spec_iff` identifies quasi-finiteness at `q` with
`Algebra.QuasiFiniteAt R q`.

Viewing the stalk map as an algebra `𝒪_{Y, f x} → 𝒪_{X, x}`, it is local
(`AlgebraicGeometry.Scheme.Hom.isLocalHom_stalkMap_toAlgebra`), essentially of finite type when `f`
is locally of finite type (`AlgebraicGeometry.Scheme.Hom.essFiniteType_stalkMap_toAlgebra`), and
formally unramified when `f` is
(`AlgebraicGeometry.Scheme.Hom.formallyUnramified_stalkMap_toAlgebra`). When `f` is moreover flat,
the stalk map is faithfully flat, so `𝒪_{Y, f x}` is Noetherian exactly when `𝒪_{X, x}` is
(`AlgebraicGeometry.Scheme.Hom.isNoetherianRing_stalk_iff_of_flat_of_locallyOfFiniteType`).
For `f` formally unramified and locally of finite type, the maximal ideal of `𝒪_{Y, f x}`
generates the maximal ideal of `𝒪_{X, x}` along the stalk map
(`AlgebraicGeometry.Scheme.Hom.map_maximalIdeal_stalkMap_of_formallyUnramified`).

The passage from the stalk to a neighbourhood follows Mathlib's
`AlgebraicGeometry.exists_smooth_of_formallySmooth_stalk`: Mathlib's
`Algebra.exists_formallyUnramified_of_isUnramifiedAt` and `Algebra.exists_etale_of_isEtaleAt`
spread the condition from the prime of `x` to a basic open `D(r)`, and
`AlgebraicGeometry.HasRingHomProperty.exists_ι_comp_of_away` turns this into an open
neighbourhood of `x`. For étaleness the stalk condition is first turned into `Algebra.IsEtaleAt` by
`Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt`.

## References

* [The Stacks Project, Tag 01TD](https://stacks.math.columbia.edu/tag/01TD)
* [The Stacks Project, Definition 29.36.1 (02G4)](https://stacks.math.columbia.edu/tag/02G4)
* [The Stacks Project, Definition 29.37.1 (02GI)](https://stacks.math.columbia.edu/tag/02GI)
* [The Stacks Project, Lemma 29.37.15 (02GU)](https://stacks.math.columbia.edu/tag/02GU)
* [The Stacks Project, Lemma 35.31.1 (036W)](https://stacks.math.columbia.edu/tag/036W)
* [The Stacks Project, Lemma 58.21.4 (0BMB)](https://stacks.math.columbia.edu/tag/0BMB)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- On affine opens `x ∈ V ⊆ f⁻¹ U`, the stalk map of `f` at `x` is formally unramified iff
`Γ(X, V)` is unramified over `Γ(Y, U)` at the prime of `x`. -/
theorem formallyUnramified_stalkMap_iff {f : X ⟶ Y} {x : X} (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    (f.stalkMap x).hom.FormallyUnramified ↔
      Algebra.IsUnramifiedAt Γ(Y, U) (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  algebraize [(f.appLE U V hVU).hom]
  rw [RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
    (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hx)]
  exact Localization.formallyUnramified_localRingHom_iff _ _
    congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).asIdeal).symm

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- The stalk map of `Spec S ⟶ Spec R` at `q` is formally unramified iff `S` is unramified over
`R` at `q`. -/
theorem formallyUnramified_stalkMap_specMap_iff (q : PrimeSpectrum S) :
    ((Spec.map (CommRingCat.ofHom (algebraMap R S))).stalkMap q).hom.FormallyUnramified ↔
      Algebra.IsUnramifiedAt R q.asIdeal := by
  have h := RingHom.FormallyUnramified.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R S)) q)
  simp only [CommRingCat.hom_ofHom] at h
  exact h.trans (Localization.formallyUnramified_localRingHom_iff _ _ _)

/-- For an open immersion `i`, a ring-hom property `Q` stable under isomorphisms holds for the
stalk map of `i ≫ f` at `x` iff it holds for the stalk map of `f` at `i x`. -/
theorem _root_.RingHom.RespectsIso.stalkMap_comp_isOpenImmersion_iff
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hQ : RingHom.RespectsIso Q) {U : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i] (f : X ⟶ Y)
    (x : U) : Q ((i ≫ f).stalkMap x).hom ↔ Q (f.stalkMap (i x)).hom := by
  refine Iff.trans ?_ (hQ.cancel_right_isIso _ (i.stalkMap x))
  rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
  -- The stalks at `(i ≫ f) x` and `f (i x)` agree definitionally, but not reducibly.
  exact Iff.rfl

/-- Let `V ⊆ f⁻¹ U` with `U` and `V` affine, and let `P` be a morphism property attached to the
ring-hom property `Q`. If `Q` holds for `Γ(Y, U) → Γ(X, V)_r`, then `P` holds for the restriction
`D(r) ⟶ U` of `f`. -/
theorem HasRingHomProperty.resLE_basicOpen (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]
    {f : X ⟶ Y} {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (r : Γ(X, V))
    (H : Q ((algebraMap Γ(X, V) (Localization.Away r)).comp (f.appLE U V hVU).hom)) :
    P (f.resLE U (X.basicOpen r) ((X.basicOpen_le r).trans hVU)) := by
  have hQ := (HasRingHomProperty.isLocal_ringHomProperty P).respectsIso
  refine (resLE_iff P hU (hV.basicOpen r) _).mpr ?_
  have := hV.isLocalization_basicOpen r
  -- Transport `H` along `Γ(X, V)_r ≃ Γ(X, D(r))` and identify the composite with `f.appLE`.
  convert hQ.1 _ (IsLocalization.algEquiv (.powers r) _ Γ(X, X.basicOpen r)).toRingEquiv H
  ext a
  simp [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply]

/-- Let `x ∈ V ⊆ f⁻¹ U` with `U` and `V` affine, and let `P` be a morphism property attached to
the ring-hom property `Q`, stable under composition and containing identities. If `Q` holds for
`Γ(Y, U) → Γ(X, V)_r` for some `r` not in the prime of `x`, then `x` has an open neighbourhood
`W` with `P (W.ι ≫ f)`, namely `W = D(r)`. -/
theorem HasRingHomProperty.exists_ι_comp_of_away (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]
    [P.IsMultiplicative] {f : X ⟶ Y} {x : X} {U : Y.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V)
    (r : Γ(X, V)) (hr : r ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal)
    (H : Q ((algebraMap Γ(X, V) (Localization.Away r)).comp (f.appLE U V hVU).hom)) :
    ∃ W : X.Opens, x ∈ W ∧ P (W.ι ≫ f) := by
  refine ⟨X.basicOpen r, (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ r).mpr hr, ?_⟩
  rw [← f.resLE_comp_ι ((X.basicOpen_le r).trans hVU)]
  exact P.comp_mem _ _ (resLE_basicOpen P hU hV hVU r H)
    (IsZariskiLocalAtSource.of_isOpenImmersion _)

namespace Scheme.Hom

/-- If `i ≫ f` is formally unramified for an open immersion `i`, the stalk map of `f` at `i x` is
formally unramified. -/
theorem formallyUnramified_stalkMap_of_isOpenImmersion_comp (f : X ⟶ Y) {U : Scheme.{u}}
    (i : U ⟶ X) [IsOpenImmersion i] (x : U) [FormallyUnramified (i ≫ f)] :
    (f.stalkMap (i x)).hom.FormallyUnramified :=
  (RingHom.FormallyUnramified.respectsIso.stalkMap_comp_isOpenImmersion_iff i f x).mp
    (FormallyUnramified.stalkMap _ _)

/-- A morphism locally of finite type is unramified at `x` in the sense of Stacks, Definition
29.36.1 (02G4), iff its stalk map at `x` is formally unramified. -/
@[stacks 02G4 "equivalence with the stalk form"]
theorem unramifiedAt_iff_stalkMap (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X) :
    (∃ U : X.Opens, x ∈ U ∧ LocallyOfFiniteType (U.ι ≫ f) ∧ FormallyUnramified (U.ι ≫ f)) ↔
      (f.stalkMap x).hom.FormallyUnramified := by
  refine ⟨fun ⟨U, hxU, _, _⟩ ↦ ?_, fun H ↦ ?_⟩
  · exact formallyUnramified_stalkMap_of_isOpenImmersion_comp f U.ι ⟨x, hxU⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  have := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have := (formallyUnramified_stalkMap_iff U hU V hV hVU hxV).mp H
  obtain ⟨r, hrx, hr⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := Γ(Y, U))
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  obtain ⟨W, hxW, hW⟩ := HasRingHomProperty.exists_ι_comp_of_away @FormallyUnramified hU hV hVU
    hxV r hrx (RingHom.formallyUnramified_algebraMap.mpr hr)
  exact ⟨W, hxW, inferInstance, hW⟩

/-- A morphism locally of finite presentation is étale at `x` in the sense of Stacks, Definition
29.37.1 (02GI), iff its stalk map at `x` is flat and formally unramified. -/
@[stacks 02GU "(1) ⇔ (4)"]
theorem etaleAt_iff_stalkMap (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) :
    (∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f)) ↔
      (f.stalkMap x).hom.Flat ∧ (f.stalkMap x).hom.FormallyUnramified := by
  refine ⟨fun ⟨U, hxU, _⟩ ↦ ⟨?_, ?_⟩, fun ⟨hflat, hfu⟩ ↦ ?_⟩
  · exact (RingHom.Flat.respectsIso.stalkMap_comp_isOpenImmersion_iff U.ι f
      ⟨x, hxU⟩).mp (Flat.stalkMap _ _)
  · exact formallyUnramified_stalkMap_of_isOpenImmersion_comp f U.ι ⟨x, hxU⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  have := f.finitePresentation_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have : Algebra.IsEtaleAt Γ(Y, U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    (Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt _).mpr
      ⟨(flat_stalkMap_iff U hU V hV hVU hxV).mp hflat,
        (formallyUnramified_stalkMap_iff U hU V hV hVU hxV).mp hfu⟩
  obtain ⟨r, hrx, hr⟩ := Algebra.exists_etale_of_isEtaleAt (R := Γ(Y, U))
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  exact HasRingHomProperty.exists_ι_comp_of_away @Etale hU hV hVU hxV r hrx
    (RingHom.etale_algebraMap.mpr hr)

/-- Formal unramifiedness of stalk maps descends along flat morphisms: for `f` and `g ≫ f` locally
of finite type, if `g` has flat stalk map at `x'` and `g ≫ f` has formally unramified stalk map at
`x'`, then `f` has formally unramified stalk map at `g x'`. -/
theorem formallyUnramified_stalkMap_of_comp {X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y)
    [LocallyOfFiniteType f] [LocallyOfFiniteType (g ≫ f)] (x' : X')
    (hg : (g.stalkMap x').hom.Flat) (h : ((g ≫ f).stalkMap x').hom.FormallyUnramified) :
    (f.stalkMap (g x')).hom.FormallyUnramified := by
  have h' : ((g.stalkMap x').hom.comp (f.stalkMap (g x')).hom).FormallyUnramified := by
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    -- The stalks at `(g ≫ f) x'` and `f (g x')` agree definitionally, but not reducibly.
    exact h
  have he : ((g.stalkMap x').hom.comp (f.stalkMap (g x')).hom).EssFiniteType := by
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp]
    -- As above, the two stalks of `Y` agree definitionally.
    exact LocallyOfFiniteType.stalkMap (g ≫ f) x'
  have := LocallyOfFiniteType.stalkMap f (g x')
  algebraize [(f.stalkMap (g x')).hom, (g.stalkMap x').hom,
    (g.stalkMap x').hom.comp (f.stalkMap (g x')).hom]
  -- The algebra structures are those of the stalk maps, which are local homomorphisms.
  have : IsLocalHom (algebraMap (X.presheaf.stalk (g x')) (X'.presheaf.stalk x')) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x').hom)
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f (g x'))) (X.presheaf.stalk (g x'))) :=
    inferInstanceAs (IsLocalHom (f.stalkMap (g x')).hom)
  exact Algebra.FormallyUnramified.of_flat_of_formallyUnramified (C := X'.presheaf.stalk x')

/-- In a commutative square with flat, formally unramified source map and formally
unramified target map, formal unramifiedness of the horizontal stalk maps is equivalent at
corresponding points. The source map and bottom horizontal map are locally of finite type;
no finite-type assumption is needed on the top horizontal map or the target map. -/
theorem formallyUnramified_stalkMap_iff_of_flat_square {X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (e : X' ⟶ X) (b : Y' ⟶ Y)
    [LocallyOfFiniteType f] [LocallyOfFiniteType e] [Flat e]
    [FormallyUnramified e] [FormallyUnramified b]
    (w : e ≫ f = f' ≫ b) (x' : X') :
    (f'.stalkMap x').hom.FormallyUnramified ↔
      (f.stalkMap (e x')).hom.FormallyUnramified := by
  -- Transport the predicate, including its source stalk, along the equality of composites.
  have hw := congrArg (fun k : X' ⟶ Y ↦ (k.stalkMap x').hom.FormallyUnramified) w
  constructor
  · intro h
    have hc := (FormallyUnramified.stalkMap b (f' x')).comp h
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp] at hc
    exact formallyUnramified_stalkMap_of_comp e f x' (Flat.stalkMap e x') (hw.mpr hc)
  · intro h
    have hc := h.comp (FormallyUnramified.stalkMap e x')
    rw [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp] at hc
    have hc' := hw.mp hc
    rw [Scheme.Hom.stalkMap_comp] at hc'
    exact RingHom.FormallyUnramified.of_comp hc'

/-- **Étaleness descends along flat morphisms.** Let `f` be locally of finite presentation and
`g : X' ⟶ X` a morphism with flat stalk map at `x'` such that `g ≫ f` is étale. Then `f` is étale
on an open neighbourhood of `g x'`. -/
theorem exists_etale_of_etale_comp {X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [Etale (g ≫ f)] (x' : X') (hg : (g.stalkMap x').hom.Flat) :
    ∃ U : X.Opens, g x' ∈ U ∧ Etale (U.ι ≫ f) :=
  (etaleAt_iff_stalkMap f (g x')).mpr
    ⟨flat_stalkMap_of_comp g f x' hg (Flat.stalkMap _ _),
      formallyUnramified_stalkMap_of_comp g f x' hg (FormallyUnramified.stalkMap _ _)⟩

/-- In a commutative square with étale vertical maps, the horizontal maps are étale
at corresponding points simultaneously. No cartesian or surjectivity hypothesis is needed. -/
theorem exists_etale_iff_of_etale_square {X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (e : X' ⟶ X) (b : Y' ⟶ Y)
    [LocallyOfFinitePresentation f] [Etale e] [Etale b]
    (w : e ≫ f = f' ≫ b) (x' : X') :
    (∃ U : X.Opens, e x' ∈ U ∧ Etale (U.ι ≫ f)) ↔
      (∃ U' : X'.Opens, x' ∈ U' ∧ Etale (U'.ι ≫ f')) := by
  constructor
  · rintro ⟨U, hxU, _⟩
    refine ⟨e ⁻¹ᵁ U, hxU, ?_⟩
    have hcomp : ((e ⁻¹ᵁ U).ι ≫ f') ≫ b = (e ∣_ U) ≫ U.ι ≫ f := by
      rw [Category.assoc, ← w, morphismRestrict_ι_assoc]
    have : Etale (((e ⁻¹ᵁ U).ι ≫ f') ≫ b) := by
      rw [hcomp]
      infer_instance
    exact Etale.of_comp _ b
  · rintro ⟨U', hxU', _⟩
    have hcomp : (U'.ι ≫ e) ≫ f = (U'.ι ≫ f') ≫ b := by
      simp only [Category.assoc, w]
    have : Etale ((U'.ι ≫ e) ≫ f) := by
      rw [hcomp]
      infer_instance
    exact exists_etale_of_etale_comp (U'.ι ≫ e) f ⟨x', hxU'⟩
      (Flat.stalkMap _ _)

/-- **Purity in dimension one.** Let `f` be locally of finite presentation, for instance locally
of finite type with `Y` locally Noetherian, and let `x : X` be a point at which the local ring of
`X` is a domain but not a field (so `x` is not the generic point of an irreducible component of
`X`), while the local ring of `Y` at `f x` is a Dedekind domain, for instance a discrete valuation
ring. If the stalk map of `f` at `x` is formally unramified, then `f` is étale on an open
neighbourhood of `x`. -/
theorem exists_etale_of_formallyUnramified_stalkMap_of_isDedekindDomain (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (x : X) [IsDedekindDomain (Y.presheaf.stalk (f x))]
    [IsDomain (X.presheaf.stalk x)] (hx : ¬IsField (X.presheaf.stalk x))
    (hfu : (f.stalkMap x).hom.FormallyUnramified) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) := by
  refine (etaleAt_iff_stalkMap f x).mpr ⟨?_, hfu⟩
  have := LocallyOfFiniteType.stalkMap f x
  algebraize [(f.stalkMap x).hom]
  -- The algebra structure is that of the stalk map, which is a local homomorphism.
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  -- The stalk at `x` is torsion-free over the Dedekind domain `𝒪_{Y, f x}`, hence flat over it.
  have := Algebra.FormallyUnramified.faithfulSMul_of_not_isField
    (R := Y.presheaf.stalk (f x)) hx
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

/-- **Unramified over a normal base of the same dimension implies étale** (compare SGA 1,
Exposé I, Théorème 9.5 (ii)). Let `f` be locally of finite type over a locally Noetherian
`Y`, with formally unramified stalk map at `x`. If the local ring of `Y` at `f x` is a normal
domain of dimension at most that of the local ring of `X` at `x`, then `f` is étale on an open
neighbourhood of `x`. -/
theorem exists_etale_of_formallyUnramified_stalkMap_of_ringKrullDim_le (f : X ⟶ Y)
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] {x : X}
    [IsDomain (Y.presheaf.stalk (f x))] [IsIntegrallyClosed (Y.presheaf.stalk (f x))]
    (hfu : (f.stalkMap x).hom.FormallyUnramified)
    (hdim : ringKrullDim (Y.presheaf.stalk (f x)) ≤ ringKrullDim (X.presheaf.stalk x)) :
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ f) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := f.finiteType_appLE hU hV hVU
  have := f.finitePresentation_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  -- Transport the hypotheses on the stalks to the localizations of `Γ(Y, U) → Γ(X, V)`.
  set q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  set p := (hU.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal
  have : q.LiesOver p :=
    ⟨(congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV)).symm⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  let := Y.presheaf.algebra_section_stalk ⟨f x, hVU hxV⟩
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  have := hU.isLocalization_stalk ⟨f x, hVU hxV⟩
  let e := IsLocalization.algEquiv p.primeCompl (Y.presheaf.stalk (f x)) (Localization.AtPrime p)
  have : IsDomain (Localization.AtPrime p) := e.symm.toMulEquiv.isDomain _
  have : IsIntegrallyClosed (Localization.AtPrime p) := .of_equiv e.toRingEquiv
  have : Algebra.IsUnramifiedAt Γ(Y, U) q :=
    (formallyUnramified_stalkMap_iff U hU V hV hVU hxV).mp hfu
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q (X.presheaf.stalk x),
    IsLocalization.AtPrime.ringKrullDim_eq_height p (Y.presheaf.stalk (f x))] at hdim
  have := Algebra.IsEtaleAt.of_isUnramifiedAt_of_height_le p q (by exact_mod_cast hdim)
  obtain ⟨r, hrx, hr⟩ := Algebra.exists_etale_of_isEtaleAt (R := Γ(Y, U)) q
  exact HasRingHomProperty.exists_ι_comp_of_away @Etale hU hV hVU hxV r hrx
    (RingHom.etale_algebraMap.mpr hr)

/-- For a finitely presented `R`-algebra `S`, the morphism `Spec S ⟶ Spec R` is étale at `q` in
the sense of Stacks, Definition 29.37.1 (02GI), iff `S` is étale over `R` at `q` in Mathlib's
sense `Algebra.IsEtaleAt`. -/
theorem etaleAt_spec_iff [Algebra.FinitePresentation R S] (q : PrimeSpectrum S) :
    (∃ U : (Spec (.of S)).Opens,
        q ∈ U ∧ Etale (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))) ↔
      Algebra.IsEtaleAt R q.asIdeal := by
  have : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finitePresentation_algebraMap.mpr ‹_›)
  rw [Algebra.isEtaleAt_iff_flat_and_isUnramifiedAt]
  exact (etaleAt_iff_stalkMap (Spec.map (CommRingCat.ofHom (algebraMap R S))) q).trans <|
    and_congr (flat_stalkMap_specMap_iff q) (formallyUnramified_stalkMap_specMap_iff q)

/-- For a finite type `R`-algebra `S`, the morphism `Spec S ⟶ Spec R` is unramified at `q` in
the sense of Stacks, Definition 29.36.1 (02G4), iff `S` is unramified over `R` at `q` in
Mathlib's sense `Algebra.IsUnramifiedAt`. -/
theorem unramifiedAt_spec_iff [Algebra.FiniteType R S] (q : PrimeSpectrum S) :
    (∃ U : (Spec (.of S)).Opens, q ∈ U ∧
        LocallyOfFiniteType (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
        FormallyUnramified (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)))) ↔
      Algebra.IsUnramifiedAt R q.asIdeal := by
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr ‹_›)
  exact (unramifiedAt_iff_stalkMap (Spec.map (CommRingCat.ofHom (algebraMap R S))) q).trans
    (formallyUnramified_stalkMap_specMap_iff q)

/-- Let `x ∈ V ⊆ f⁻¹ U` with `U` and `V` affine. If `Γ(X, V)` is quasi-finite over `Γ(Y, U)` at
the prime of `x`, then `f` is quasi-finite at `x`. This is the converse of Mathlib's
`AlgebraicGeometry.Scheme.Hom.QuasiFiniteAt.quasiFiniteAt`. -/
theorem quasiFiniteAt_of_appLE {f : X ⟶ Y} {x : X} {V : X.Opens} (hV : IsAffineOpen V)
    {U : Y.Opens} (hU : IsAffineOpen U) (hVU : V ≤ f ⁻¹ᵁ U) (hxV : x ∈ V)
    (h : (f.appLE U V hVU).hom.QuasiFiniteAt (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    f.QuasiFiniteAt x := by
  algebraize [(f.appLE U V hVU).hom]
  rw [QuasiFiniteAt, RingHom.QuasiFinite.respectsIso.arrow_mk_iso_iff
    (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hxV)]
  exact (Localization.quasiFinite_localRingHom_iff _ _
    congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV).asIdeal).symm).mpr h

/-- A local ring homomorphism `φ : A →+* B` from a localization `R_p` of `R` is quasi-finite
over `R` when `p` generates `𝔪_B` and the residue field extension `κ(A) → κ(B)` is finite. -/
private lemma quasiFinite_quotient_of_map_maximalIdeal_eq
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : p = q.comap (algebraMap R S))
    (hmap : p.map (algebraMap R (Localization.AtPrime q)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime q))
    (hfin : (IsLocalRing.ResidueField.map
      (Localization.localRingHom p q (algebraMap R S) hqp)).Finite) :
    Algebra.QuasiFinite R (Localization.AtPrime q ⧸
      p.map (algebraMap R (Localization.AtPrime q))) := by
  let eqQ : (Localization.AtPrime q ⧸ p.map (algebraMap R (Localization.AtPrime q))) ≃+*
      IsLocalRing.ResidueField (Localization.AtPrime q) :=
    Ideal.quotEquivOfEq hmap
  have hfac : eqQ.toRingHom.comp (algebraMap R _) =
      (IsLocalRing.ResidueField.map (Localization.localRingHom p q (algebraMap R S) hqp)).comp
        ((IsLocalRing.residue (Localization.AtPrime p)).comp
          (algebraMap R (Localization.AtPrime p))) := by
    refine RingHom.ext fun r ↦ ?_
    simp only [eqQ, RingHom.comp_apply, IsLocalRing.ResidueField.map_residue,
      Localization.localRingHom_to_map]
    rfl
  rw [← RingHom.quasiFinite_algebraMap]
  have hcomp : (eqQ.toRingHom.comp (algebraMap R _)).QuasiFinite := by
    rw [hfac]
    exact (RingHom.QuasiFinite.of_finite hfin).comp
      ((RingHom.QuasiFinite.of_finite
        (RingHom.Finite.of_surjective _ IsLocalRing.residue_surjective)).comp
        (RingHom.quasiFinite_algebraMap.mpr (.of_isLocalization p.primeCompl)))
  have hsymm := (RingHom.QuasiFinite.of_finite
    (RingHom.Finite.of_surjective eqQ.symm.toRingHom eqQ.symm.surjective)).comp hcomp
  simpa only [← RingHom.comp_assoc, RingEquiv.symm_toRingHom_comp_toRingHom,
    RingHom.id_comp] using hsymm

/-- If a local homomorphism `φ : A →+* B` is isomorphic as an arrow to `R_p → S_q`, generates
`𝔪_B` from `𝔪_A`, and has finite residue field extension, then `p` generates `𝔪_{S_q}` and the
residue field extension of `R_p → S_q` is finite. -/
private lemma map_maximalIdeal_and_finite_residueField_of_comm
    {R S A B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (hqp : p = q.comap (algebraMap R S))
    (φ : A →+* B) [IsLocalHom φ]
    (eL : Localization.AtPrime p ≃+* A) (eR : Localization.AtPrime q ≃+* B)
    (hcomm : eR.toRingHom.comp (Localization.localRingHom p q (algebraMap R S) hqp) =
      φ.comp eL.toRingHom)
    (hmax : (IsLocalRing.maximalIdeal A).map φ = IsLocalRing.maximalIdeal B)
    (hfin : (IsLocalRing.ResidueField.map φ).Finite) :
    p.map (algebraMap R (Localization.AtPrime q)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ∧
      (IsLocalRing.ResidueField.map
        (Localization.localRingHom p q (algebraMap R S) hqp)).Finite := by
  refine ⟨?_, ?_⟩
  · apply eR.idealComapOrderIso.symm.injective
    have hloc : (Localization.localRingHom p q (algebraMap R S) hqp).comp
        (algebraMap R (Localization.AtPrime p)) = algebraMap R (Localization.AtPrime q) :=
      RingHom.ext fun r ↦ by
        rw [RingHom.comp_apply, Localization.localRingHom_to_map,
          IsScalarTower.algebraMap_apply R S (Localization.AtPrime q)]
    have hcomp_eq : p.map (algebraMap R (Localization.AtPrime q)) =
        (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
          (Localization.localRingHom p q (algebraMap R S) hqp) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p),
        Ideal.map_map, hloc]
    rw [hcomp_eq, RingEquiv.idealComapOrderIso_symm_apply, RingEquiv.idealComapOrderIso_symm_apply,
      Ideal.map_map, ← RingEquiv.toRingHom_eq_coe, hcomm, ← Ideal.map_map,
      RingEquiv.toRingHom_eq_coe, IsLocalRing.map_ringEquiv_maximalIdeal, hmax,
      RingEquiv.toRingHom_eq_coe, IsLocalRing.map_ringEquiv_maximalIdeal]
  · have heq : IsLocalRing.ResidueField.map (Localization.localRingHom p q (algebraMap R S) hqp) =
        (IsLocalRing.ResidueField.mapEquiv eR).symm.toRingHom.comp
          ((IsLocalRing.ResidueField.map φ).comp
            (IsLocalRing.ResidueField.mapEquiv eL).toRingHom) :=
      RingHom.ext fun z ↦ by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective z
        apply (IsLocalRing.ResidueField.mapEquiv eR).injective
        simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.apply_symm_apply, IsLocalRing.ResidueField.mapEquiv_apply,
          IsLocalRing.ResidueField.map_residue] using
          congrArg (IsLocalRing.residue B) (congrFun (congrArg DFunLike.coe hcomm) r)
    rw [heq]
    have hR := RingHom.Finite.of_surjective _ (IsLocalRing.ResidueField.mapEquiv eR).symm.surjective
    have hL := RingHom.Finite.of_surjective _ (IsLocalRing.ResidueField.mapEquiv eL).surjective
    exact hR.comp (hfin.comp hL)

/-- A morphism `f : X ⟶ Y` locally of finite type is quasi-finite at `x` if the maximal ideal of
`𝒪_{Y, f x}` generates the maximal ideal of `𝒪_{X, x}` and the induced residue field extension is
finite. -/
theorem quasiFiniteAt_of_map_maximalIdeal_eq {f : X ⟶ Y} [LocallyOfFiniteType f] {x : X}
    (hmax : (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (hfin : (IsLocalRing.ResidueField.map (f.stalkMap x).hom).Finite) :
    f.QuasiFiniteAt x := by
  obtain ⟨_, ⟨U : Y.Opens, hU, rfl⟩, hfxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hfxU (U.is_open'.preimage f.continuous)
  have hU' : IsAffineOpen U := hU
  have hV' : IsAffineOpen V := hV
  have : LocallyOfFiniteType (f.resLE U V hVU ≫ U.ι) := by
    rw [f.resLE_comp_ι hVU]; infer_instance
  have hft' : (f.appLE U V hVU).hom.FiniteType :=
    (HasRingHomProperty.resLE_iff @LocallyOfFiniteType hU' hV' hVU).mp
      (locallyOfFiniteType_of_comp (f.resLE U V hVU) U.ι)
  algebraize [(f.appLE U V hVU).hom]
  have hft : Algebra.FiniteType Γ(Y, U) Γ(X, V) := RingHom.finiteType_algebraMap.mp hft'
  let q : Ideal Γ(X, V) := (hV'.primeIdealOf ⟨x, hxV⟩).asIdeal
  let p : Ideal Γ(Y, U) := (hU'.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal
  have hqp : p = q.comap (algebraMap Γ(Y, U) Γ(X, V)) :=
    congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU' V hV' hVU hxV).asIdeal).symm
  let e := (IsAffineOpen.arrowStalkMapIso f U hU' V hV' hVU hxV).symm
  have hcomm : (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv.toRingHom.comp
      (Localization.localRingHom p q _ hqp) =
      (f.stalkMap x).hom.comp (Arrow.leftFunc.mapIso e).commRingCatIsoToRingEquiv.toRingHom :=
    RingHom.ext fun r ↦ (congrArg (fun g ↦ g r) (CommRingCat.hom_ext_iff.mp e.hom.w)).symm
  obtain ⟨hmap, hfin'⟩ := map_maximalIdeal_and_finite_residueField_of_comm p q hqp
    (f.stalkMap x).hom _ _ hcomm hmax hfin
  have : Algebra.WeaklyQuasiFiniteAt Γ(Y, U) q := by
    have hunder : q.under Γ(Y, U) = p := hqp.symm
    rw [Algebra.weaklyQuasiFiniteAt_iff, hunder]
    exact quasiFinite_quotient_of_map_maximalIdeal_eq p q hqp hmap hfin'
  exact quasiFiniteAt_of_appLE hV' hU' hVU hxV (Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt q)

/-- The morphism `Spec S ⟶ Spec R` is quasi-finite at `q` iff `S` is quasi-finite over `R` at
`q` in Mathlib's sense `Algebra.QuasiFiniteAt`. -/
theorem quasiFiniteAt_spec_iff (q : PrimeSpectrum S) :
    (Spec.map (CommRingCat.ofHom (algebraMap R S))).QuasiFiniteAt q ↔
      Algebra.QuasiFiniteAt R q.asIdeal := by
  have h := RingHom.QuasiFinite.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R S)) q)
  simp only [CommRingCat.hom_ofHom] at h
  exact h.trans (Localization.quasiFinite_localRingHom_iff _ _ _)

/-- A morphism `f` is quasi-finite at `x` in the sense of the Stacks Project, Tag 01TD, that is,
there are affine opens `x ∈ V ⊆ f⁻¹ U` such that `Γ(X, V)` is of finite type over `Γ(Y, U)` and
quasi-finite over it at the prime of `x`, iff `f` is locally of finite type on an open
neighbourhood of `x` and quasi-finite at `x` in Mathlib's stalk form `Scheme.Hom.QuasiFiniteAt`.

Quasi-finiteness at a prime is Mathlib's `Algebra.QuasiFiniteAt`; for algebras of finite type it
agrees with the Stacks Project's notion (the prime is isolated in its fibre) by Mathlib's
`Algebra.quasiFiniteAt_iff_isOpen_singleton_fiber`. -/
@[stacks 01TD "equivalence with the stalk form"]
theorem exists_appLE_quasiFiniteAt_iff (f : X ⟶ Y) (x : X) :
    (∃ (U : Y.Opens) (_ : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V)
        (hVU : V ≤ f ⁻¹ᵁ U) (hxV : x ∈ V), (f.appLE U V hVU).hom.FiniteType ∧
          (f.appLE U V hVU).hom.QuasiFiniteAt (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) ↔
      (∃ W : X.Opens, x ∈ W ∧ LocallyOfFiniteType (W.ι ≫ f)) ∧ f.QuasiFiniteAt x := by
  refine ⟨fun ⟨U, hU, V, hV, hVU, hxV, hft, hqf⟩ ↦
    ⟨⟨V, hxV, ?_⟩, quasiFiniteAt_of_appLE hV hU hVU hxV hqf⟩, fun ⟨⟨W, hxW, _⟩, hqf⟩ ↦ ?_⟩
  · have := (HasRingHomProperty.resLE_iff @LocallyOfFiniteType hU hV hVU).mpr hft
    rw [← f.resLE_comp_ι hVU]
    infer_instance
  obtain ⟨_, ⟨U : Y.Opens, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, hVWU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_inter hxW hxU) (W.is_open'.inter (U.is_open'.preimage f.continuous))
  have hVU : V ≤ f ⁻¹ᵁ U := fun _ hy ↦ (hVWU hy).2
  -- `V.ι ≫ f` factors through `W.ι ≫ f`, hence so does the restriction `V ⟶ U` of `f`.
  have : LocallyOfFiniteType (f.resLE U V hVU ≫ U.ι) := by
    rw [f.resLE_comp_ι hVU, ← X.homOfLE_ι fun _ hy ↦ (hVWU hy).1, Category.assoc]
    infer_instance
  have := locallyOfFiniteType_of_comp (f.resLE U V hVU) U.ι
  exact ⟨U, hU, V, hV, hVU, hxV, (HasRingHomProperty.resLE_iff @LocallyOfFiniteType hU hV hVU).mp
    this, hqf.quasiFiniteAt hV hU hVU hxV⟩

section StalkAlgebra

open IsLocalRing

variable (f : X ⟶ Y) (x : X)

/-- The stalk map at `x` of a morphism `f : X ⟶ Y`, as an algebra, is local. -/
theorem isLocalHom_stalkMap_toAlgebra :
    letI := (f.stalkMap x).hom.toAlgebra
    IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
  inferInstanceAs <| IsLocalHom (f.stalkMap x).hom

/-- The stalk map at `x` of a morphism `f : X ⟶ Y` locally of finite type, as an algebra, is
essentially of finite type. -/
theorem essFiniteType_stalkMap_toAlgebra [LocallyOfFiniteType f] :
    letI := (f.stalkMap x).hom.toAlgebra
    Algebra.EssFiniteType (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
  let := (f.stalkMap x).hom.toAlgebra
  rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
  exact LocallyOfFiniteType.stalkMap f x

/-- A flat morphism `f : X ⟶ Y` locally of finite type preserves and reflects Noetherian local
rings: the local ring of `Y` at `f x` is Noetherian exactly when the local ring of `X` at `x` is. -/
theorem isNoetherianRing_stalk_iff_of_flat_of_locallyOfFiniteType [Flat f]
    [LocallyOfFiniteType f] :
    IsNoetherianRing (Y.presheaf.stalk (f x)) ↔ IsNoetherianRing (X.presheaf.stalk x) := by
  let := (f.stalkMap x).hom.toAlgebra
  have := essFiniteType_stalkMap_toAlgebra f x
  refine ⟨fun _ ↦
    Algebra.EssFiniteType.isNoetherianRing (Y.presheaf.stalk (f x)) (X.presheaf.stalk x),
    fun _ ↦ ?_⟩
  -- a flat local homomorphism is faithfully flat, and Noetherianity descends along it
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    f.faithfullyFlat_stalkMap x (Flat.stalkMap f x)
  exact .of_faithfullyFlat (X.presheaf.stalk x)

/-- The stalk map at `x` of a formally unramified morphism `f : X ⟶ Y`, as an algebra, is formally
unramified. -/
theorem formallyUnramified_stalkMap_toAlgebra [FormallyUnramified f] :
    letI := (f.stalkMap x).hom.toAlgebra
    Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := by
  let := (f.stalkMap x).hom.toAlgebra
  rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
  exact FormallyUnramified.stalkMap f x

/-- Along the stalk map at `x` of a morphism `f : X ⟶ Y` that is formally unramified and locally of
finite type, the maximal ideal of the local ring of `Y` at `f x` generates the maximal ideal of the
local ring of `X` at `x`. -/
theorem map_maximalIdeal_stalkMap_of_formallyUnramified [FormallyUnramified f]
    [LocallyOfFiniteType f] :
    (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      maximalIdeal (X.presheaf.stalk x) := by
  let := (f.stalkMap x).hom.toAlgebra
  have := isLocalHom_stalkMap_toAlgebra f x
  have := essFiniteType_stalkMap_toAlgebra f x
  have := formallyUnramified_stalkMap_toAlgebra f x
  exact Algebra.FormallyUnramified.map_maximalIdeal

end StalkAlgebra

end Scheme.Hom

/-- **Étaleness descends along flat surjections.** Let `f` be locally of finite presentation and
`g` flat and surjective. If `g ≫ f` is étale, then `f` is étale. For an étale surjective `g`, this
is Stacks, Lemma 35.31.1 (036W) for `f` locally of finite presentation. -/
@[stacks 036W "for `f` locally of finite presentation, with `g` flat and surjective"]
theorem Etale.of_comp_surjective {X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y) [Flat g]
    [Surjective g] [LocallyOfFinitePresentation f] [Etale (g ≫ f)] : Etale f := by
  -- Instance search does not derive this from `HasRingHomProperty @Etale RingHom.Etale` by itself.
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_forall_exists_ι_comp fun x ↦ ?_
  obtain ⟨x', rfl⟩ := g.surjective x
  exact g.exists_etale_of_etale_comp f x' (Flat.stalkMap g x')

/-- Formal unramifiedness of a morphism locally of finite type descends along a flat
surjection of its source. The composite is also assumed locally of finite type. -/
theorem FormallyUnramified.of_comp_surjective {X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Y)
    [Flat g] [Surjective g] [LocallyOfFiniteType f] [LocallyOfFiniteType (g ≫ f)]
    [FormallyUnramified (g ≫ f)] : FormallyUnramified f := by
  apply HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime
  intro x
  obtain ⟨x', rfl⟩ := g.surjective x
  exact g.formallyUnramified_stalkMap_of_comp f x' (Flat.stalkMap g x')
    (FormallyUnramified.stalkMap (g ≫ f) x')

end AlgebraicGeometry
