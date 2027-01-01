/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.Fpqc
public import TauCeti.AlgebraicGeometry.Descent.ModuleDatum
import TauCeti.AlgebraicGeometry.Descent.ModuleDatum.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.FlatBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Flat.QuasiAffine
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Ampleness and descent

Let `p : S' ⟶ S` be a morphism of schemes and `D` a descent datum relative to `p` on a scheme
`X ⟶ S'`, with action `D.act : S' ×_S X ⟶ X`, `(s, x) ↦ s · x`, and second projection
`pr₂ : S' ×_S X ⟶ X`. A descent datum on an invertible sheaf `M` on `X`, compatible with `D`,
includes an isomorphism `φ : D.act^* M ≅ pr₂^* M`, identifying the fibre of `M` at `s · x` with
its fibre at `x`. A global section `s` of `M` is *invariant* under `φ` when `φ` carries
`D.act^* s` to `pr₂^* s`. The nonvanishing locus `X_s` of an invariant section is then stable
under `D` (`TauCeti.DescentDatum.isStable_nonvanishingLocus`): its preimages under `D.act` and
`pr₂` are the nonvanishing loci of `D.act^* s` and `pr₂^* s`, which `φ` identifies. Only the
isomorphism `φ` enters here, not its cocycle condition.

If `M` is a line bundle whose class is a positive power of a class relatively ample for `X ⟶ S'`,
the nonvanishing locus of each of its global sections is quasi-affine over `S'`
(`LineBundleClass.IsRelativelyAmple.isRelativelyAmple_one_nonvanishingLocus`). Along an fpqc cover
`p` (`TauCeti.AlgebraicGeometry.IsFpqcCover`), for instance a surjective flat morphism which is
quasi-compact or locally of finite presentation, schemes quasi-affine over `S'` descend
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isQuasiAffine_preimage`), and effectivity
glues along covers by stable opens
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_iSup_eq_top`). Hence, if the nonvanishing loci
of invariant global sections of positive powers of a relatively ample class cover `X`, then `D` is
effective (`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isRelativelyAmple`). Neither `S` nor
`S'` need be affine. This is the local step of effective descent for schemes with a compatibly
descended relatively ample line bundle (SGA 1, Exposé VIII, §7). There the invariant sections arise
by descending the modules of sections of the powers of the line bundle over the preimages of affine
opens of `S`, and the covering hypothesis is what that descent supplies.

When `S` and `S'` are affine and `p` is flat, it is supplied by a full descent datum on the line
bundles, with cocycle and unit conditions (`TauCeti.DescentDatum.ModuleDatum`): their invariant
global sections span all global sections
(`TauCeti.DescentDatum.ModuleDatum.span_invariants_eq_top`), so they have the same nonvanishing
loci (`TauCeti.DescentDatum.ModuleDatum.iSup_nonvanishingLocus_invariants_eq`). Hence, if `p` is
moreover surjective, `D` is effective as soon as the nonvanishing loci of arbitrary global sections
of positive powers of the relatively ample class, each with a compatible descent datum, cover `X`
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isRelativelyAmple_of_moduleDatum`).

A datum on a single relatively ample invertible sheaf suffices: tensor powers inherit compatible
data (`TauCeti.DescentDatum.ModuleDatum.tensorPow`), and over an affine `S'`, ampleness gives a
positive power whose global sections have nonvanishing loci covering `X`. Thus the covering and
the data on the powers are consequences, rather than additional hypotheses. Neither base need be
affine either: along an fpqc cover `p`, effectivity is local on `S`
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_forall_affineOpens_pullbackAlong`), and over
an affine `S` it can be checked after refining `p` by an affine scheme over `S'` which covers `S`
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_iff_refine_of_comp`).
The line bundle, its relative
ampleness and its descent datum all pull back along these reductions
(`TauCeti.DescentDatum.ModuleDatum.pullbackAlong`, `TauCeti.DescentDatum.ModuleDatum.refine`).
This is effective descent for schemes with a compatibly descended relatively ample invertible
sheaf (`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple`).

Ampleness itself descends along faithfully flat base change
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.of_isPullback_of_faithfullyFlat`). Let
`R → S` be faithfully flat, `X` a scheme over `R` and `g : Y = X ×_R S ⟶ X` the base change. If
the pullback of a class `a` to `Y` is ample, then so is `a`. The scheme `X` is quasi-compact and
quasi-separated because `Y` is and `g` is an affine surjection. Pulled-back global sections span
the global sections after flat base change, so every point `g y` of `X` lies in the nonvanishing
locus `X_s` of a global section `s` of a positive power of `a` whose pullback does not vanish at
`y` (`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_mem_nonvanishingLocus_pullbackSections`).
The nonvanishing locus of that pullback is the base change of `X_s` and is quasi-affine, since the
pullback of `a` is ample. So `X_s` is quasi-affine
(`AlgebraicGeometry.Scheme.IsQuasiAffine.of_isPullback_of_surjective_of_flat`), and quasi-affine
nonvanishing loci suffice for ampleness. For a proper scheme over a field `k`, this shows that a
line-bundle class defined over `k` is ample, and so gives projectivity, as soon as it becomes
ample over the algebraic closure of `k`.

## Main results

* `TauCeti.DescentDatum.isStable_nonvanishingLocus`: the nonvanishing locus of an invariant global
  section of an invertible sheaf is stable under the descent datum.
* `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isRelativelyAmple`: along an fpqc cover, a
  descent datum on a scheme covered by the nonvanishing loci of invariant global sections of
  positive powers of a relatively ample class is effective.
* `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isRelativelyAmple_of_moduleDatum`: along a
  flat surjective morphism of affine schemes, a descent datum on a scheme covered by the
  nonvanishing loci of global sections of positive powers of a relatively ample class, each power
  carrying a compatible descent datum, is effective.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.of_isPullback_of_faithfullyFlat`: ampleness
  descends along faithfully flat base change.
* `CategoryTheory.IsPullback.isAmple_pullback_iff_of_faithfullyFlat`: a line-bundle class is ample
  exactly when its pullback along a faithfully flat base change is.
* `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple`:
  **polarised descent**. Along an fpqc cover, over an arbitrary base, a single relatively ample
  invertible sheaf with compatible descent datum makes the scheme descent datum effective.

## References

* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Exposé VIII, §7.
* The Stacks Project, Chapter *Descent*, Section *Descent data for schemes over schemes*.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.DescentDatum

open TauCeti.AlgebraicGeometry

variable {S S' : Scheme.{u}} {p : S' ⟶ S} {X : Over S'}

/-- **Invariant sections have stable nonvanishing loci.** Let `M` be an invertible sheaf on the
carrier of a descent datum `D`, with an isomorphism `φ : D.act^* M ≅ pr₂^* M` on `S' ×_S X`. If a
global section `s` of `M` is invariant, in that `φ` carries the pullback of `s` along the action
to its pullback along the second projection, then the nonvanishing locus `X_s` is stable
under `D`. -/
theorem isStable_nonvanishingLocus (D : DescentDatum p X) {M : X.left.Modules}
    [SheafOfModules.isInvertible X.left M]
    (φ : (Scheme.Modules.pullback D.act).obj M ≅
      (Scheme.Modules.pullback (pullback.snd p (X.hom ≫ p))).obj M) {s : Γ(M, ⊤)}
    (hs : φ.hom.app ⊤ (D.act.pullbackSections M ⊤ s) =
      (pullback.snd p (X.hom ≫ p)).pullbackSections M ⊤ s) :
    D.IsStable (M.nonvanishingLocus s) :=
  isStable_iff.mpr fun z ↦ by
    simpa only [Scheme.Hom.mem_preimage] using
      SetLike.ext_iff.mp (Scheme.Hom.preimage_nonvanishingLocus_eq_of_iso _ _ φ hs) z

/-- **Descent along invariant sections of a relatively ample class.** Let `p : S' ⟶ S` be an
fpqc cover, `D` a descent datum relative to `p` on a scheme `X`
over `S'`, and `a` a line-bundle class on `X` relatively ample for `X ⟶ S'`. Suppose that `X` is
covered by the nonvanishing loci of global sections `s i` of line bundles `L i` of classes
`a ^ n i`, with `n i > 0`, each invariant under an isomorphism
`φ i : D.act^* (L i) ≅ pr₂^* (L i)`. Then `D` is effective: it is isomorphic to the canonical
descent datum on the base change of a scheme over `S`. -/
theorem exists_baseChange_hom_isIso_of_isRelativelyAmple [IsFpqcCover p]
    (D : DescentDatum p X) {a : LineBundleClass X.left} (ha : a.IsRelativelyAmple X.hom)
    {ι : Type*} (n : ι → ℕ) (hn : ∀ i, 0 < n i) (L : ι → InvertibleSheaf X.left)
    (hL : ∀ i, LineBundleClass.mk (L i) = a ^ n i)
    (φ : ∀ i, (Scheme.Modules.pullback D.act).obj (L i).obj ≅
      (Scheme.Modules.pullback (pullback.snd p (X.hom ≫ p))).obj (L i).obj)
    (s : ∀ i, Γ((L i).obj, ⊤))
    (hs : ∀ i, (φ i).hom.app ⊤ (D.act.pullbackSections (L i).obj ⊤ (s i)) =
      (pullback.snd p (X.hom ≫ p)).pullbackSections (L i).obj ⊤ (s i))
    (hcov : ⨆ i, (L i).obj.nonvanishingLocus (s i) = ⊤) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom := by
  refine exists_baseChange_hom_isIso_of_iSup_eq_top _ hcov
    (fun i ↦ D.isStable_nonvanishingLocus (φ i) (hs i)) fun i ↦ ?_
  -- Each nonvanishing locus is quasi-affine over `S'`, so the restriction of `D` to it descends.
  have h := LineBundleClass.isRelativelyAmple_one_iff.mp
    (ha.isRelativelyAmple_one_nonvanishingLocus (hn i) (hL i) (s i))
  exact exists_baseChange_hom_isIso_of_isQuasiAffine_preimage _ h

/-- **Invariant sections have the nonvanishing loci of all sections.** Let `p : S' ⟶ S` be a flat
morphism of affine schemes, `D` a descent datum relative to `p` on a quasi-compact
quasi-separated scheme `X` over `S'`, and `φ` a compatible descent datum on an invertible sheaf
`L` on `X`. Every point at which some global section of `L` does not vanish lies in the
nonvanishing locus of a global section invariant under `φ`. -/
theorem ModuleDatum.iSup_nonvanishingLocus_invariants_eq [IsAffine S] [IsAffine S'] [Flat p]
    [CompactSpace X.left] [QuasiSeparatedSpace X.left] {D : DescentDatum p X}
    {L : InvertibleSheaf X.left} (φ : D.ModuleDatum L.obj) :
    ⨆ s : φ.invariants, L.obj.nonvanishingLocus (s : Γ(L.obj, ⊤)) =
      ⨆ s : Γ(L.obj, ⊤), L.obj.nonvanishingLocus s :=
  Scheme.Modules.iSup_nonvanishingLocus_eq_of_span_eq_top _
    ((congrArg (Submodule.span Γ(X.left, ⊤)) Subtype.range_coe).trans φ.span_invariants_eq_top)

/-- **Polarised descent along a faithfully flat morphism of affine schemes.** Let `p : S' ⟶ S` be a
flat surjective morphism of affine schemes, `D` a descent datum relative to `p` on a scheme `X`
over `S'`, and `a` a line-bundle class on `X` relatively ample for `X ⟶ S'`. Let `L i` be line
bundles of classes `a ^ n i`, with `n i > 0`, each with a descent datum `φ i` compatible with `D`,
and suppose that the nonvanishing loci of the global sections of the `L i` cover `X`. Then `D` is
effective: it is isomorphic to the canonical descent datum on the base change of a scheme over
`S`.

Unlike in `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isRelativelyAmple`, the global
sections need not be invariant. -/
theorem exists_baseChange_hom_isIso_of_isRelativelyAmple_of_moduleDatum [IsAffine S] [IsAffine S']
    [Surjective p] [Flat p] (D : DescentDatum p X) {a : LineBundleClass X.left}
    (ha : a.IsRelativelyAmple X.hom) {ι : Type*} (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (L : ι → InvertibleSheaf X.left) (hL : ∀ i, LineBundleClass.mk (L i) = a ^ n i)
    (φ : ∀ i, D.ModuleDatum (L i).obj)
    (hcov : ⨆ i, ⨆ s : Γ((L i).obj, ⊤), (L i).obj.nonvanishingLocus s = ⊤) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom := by
  -- `X` is quasi-compact and quasi-separated, being so over the affine scheme `S'`.
  have := ha.quasiCompact
  have := ha.quasiSeparated
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := quasiSeparatedSpace_of_quasiSeparated X.hom
  refine D.exists_baseChange_hom_isIso_of_isRelativelyAmple ha (ι := Σ i, (φ i).invariants)
    (fun s ↦ n s.1) (fun s ↦ hn s.1) (fun s ↦ L s.1) (fun s ↦ hL s.1) (fun s ↦ (φ s.1).iso)
    (fun s ↦ s.2) (fun s ↦ ModuleDatum.mem_invariants_iff.mp s.2.property) ?_
  rw [iSup_sigma]
  simpa only [ModuleDatum.iSup_nonvanishingLocus_invariants_eq] using hcov

/-- Effective descent from a single relatively ample invertible sheaf, along a flat surjective
morphism of affine schemes. -/
private theorem exists_baseChange_hom_isIso_of_invertibleSheaf_of_isAffine_of_isAffine
    [IsAffine S] [IsAffine S'] [Surjective p] [Flat p] (D : DescentDatum p X)
    (L : InvertibleSheaf X.left) (φ : D.ModuleDatum L.obj)
    (hL : (LineBundleClass.mk L).IsRelativelyAmple X.hom) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom := by
  obtain ⟨n, hn, hcov⟩ := L.exists_common_power_nonvanishing_cover
    ((LineBundleClass.isRelativelyAmple_iff_isAmple _ _).mp hL)
  refine D.exists_baseChange_hom_isIso_of_isRelativelyAmple_of_moduleDatum hL
    (ι := Unit) (fun _ ↦ n) (fun _ ↦ hn) (fun _ ↦ L.objTensorPow n)
    (fun _ ↦ LineBundleClass.mk_objTensorPow L n) (fun _ ↦ φ.tensorPow n) ?_
  apply top_unique
  intro x _
  obtain ⟨s, hs, -⟩ := hcov x
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨Unit.unit, TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hs⟩⟩

/-- Effective descent from a single relatively ample invertible sheaf, along an fpqc cover of an
affine scheme. -/
private theorem exists_baseChange_hom_isIso_of_invertibleSheaf_of_isAffine [IsAffine S]
    [IsFpqcCover p] (D : DescentDatum p X) (L : InvertibleSheaf X.left)
    (φ : D.ModuleDatum L.obj) (hL : (LineBundleClass.mk L).IsRelativelyAmple X.hom) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom := by
  obtain ⟨T, q, _, _, _⟩ := IsFpqcCover.exists_hom_isAffine_etale p
  -- Refine the cover by the affine scheme `T`, pulling back the line bundle and its datum.
  obtain ⟨Y, f, hf⟩ := exists_baseChange_hom_isIso_of_invertibleSheaf_of_isAffine_of_isAffine
    (D.refine q) ((InvertibleSheaf.pullback (pullback.fst X.hom q)).obj L) (φ.refine q) (by
      rw [← LineBundleClass.pullback_mk]
      exact hL.of_isPullback (IsPullback.of_hasPullback X.hom q))
  exact ⟨Y, (D.exists_baseChange_hom_isIso_iff_refine_of_comp q Y).mpr ⟨f, hf⟩⟩

/-- **Polarised descent.** Let `p : S' ⟶ S` be an fpqc cover, over an arbitrary base `S`, and `D`
a descent datum relative to `p` on a scheme `X` over `S'`. If `X` carries an invertible sheaf `L`,
relatively ample for `X ⟶ S'`, with a descent datum compatible with `D` (cocycle and unit
conditions included), then `D` is effective: it is isomorphic to the canonical descent datum on
the base change of a scheme over `S`. -/
theorem exists_baseChange_hom_isIso_of_invertibleSheaf_of_isRelativelyAmple [IsFpqcCover p]
    (D : DescentDatum p X) (L : InvertibleSheaf X.left)
    (φ : D.ModuleDatum L.obj) (hL : (LineBundleClass.mk L).IsRelativelyAmple X.hom) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom :=
  exists_baseChange_hom_isIso_of_forall_affineOpens_pullbackAlong fun U ↦ by
    have : IsAffine U.val.toScheme := U.property
    -- Over an affine open `U` of `S`, base change the datum, the line bundle and its datum.
    exact exists_baseChange_hom_isIso_of_invertibleSheaf_of_isAffine (D.pullbackAlong U.val.ι)
      ((InvertibleSheaf.pullback (pullback.fst X.hom (pullback.snd U.val.ι p))).obj L)
      (φ.pullbackAlong U.val.ι) (by
        rw [← LineBundleClass.pullback_mk]
        exact hL.of_isPullback (IsPullback.of_hasPullback X.hom (pullback.snd U.val.ι p)))

end TauCeti.DescentDatum

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec (.of S)} {g : Y ⟶ X}

/-- **Ampleness descends along faithfully flat base change.** Let `R → S` be a faithfully flat
ring map, `X` a scheme over `R` and `g : Y = X ×_R S ⟶ X` the base change. A line-bundle class `a`
on `X` whose pullback to `Y` is ample is itself ample. -/
theorem IsAmple.of_isPullback_of_faithfullyFlat [Module.FaithfullyFlat R S]
    (H : IsPullback g fY fX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {a : LineBundleClass X} (h : (LineBundleClass.pullback g a).IsAmple) : a.IsAmple := by
  have hp : Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    (flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr ‹_›)
  have := hp.1
  have := hp.2
  -- `X` is quasi-compact and quasi-separated, being the image of `Y` under an affine surjection.
  have hg : Surjective g := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have := h.compactSpace
  have := h.quasiSeparatedSpace
  have : CompactSpace X := hg.surj.compactSpace g.continuous
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_surjective g
  -- Each point `g y` lies in the nonvanishing locus `X_s` of a global section `s` of a positive
  -- power of `a` whose pullback does not vanish at `y`.
  refine isAmple_iff_forall_exists_isQuasiAffine_nonvanishingLocus.mpr fun x ↦ ?_
  obtain ⟨y, rfl⟩ := hg.surj x
  obtain ⟨n, hn, hL⟩ := h.exists_pos_forall_mk_eq y
  obtain ⟨L, hLa⟩ := mk_surjective (a ^ n)
  have hgL : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L) =
      LineBundleClass.pullback g a ^ n := by
    rw [← pullback_mk, hLa, pullback_pow]
  obtain ⟨t, hyt, -⟩ := hL _ hgL
  obtain ⟨s, hys⟩ := InvertibleSheaf.exists_mem_nonvanishingLocus_pullbackSections H L t hyt
  have hs : ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
      (g.pullbackSections L.obj ⊤ s) = g ⁻¹ᵁ L.obj.nonvanishingLocus s :=
    g.nonvanishingLocus_pullbackSections s
  have hxs : y ∈ g ⁻¹ᵁ L.obj.nonvanishingLocus s := hs ▸ hys
  refine ⟨n, hn, L, hLa, s, hxs, ?_⟩
  -- The nonvanishing locus of the pullback of `s` is quasi-affine, and it is the base change of
  -- `X_s`, so `X_s` is quasi-affine by descent.
  have : (g ⁻¹ᵁ L.obj.nonvanishingLocus s).toScheme.IsQuasiAffine :=
    hs ▸ h.isQuasiAffine_nonvanishingLocus hn hgL (g.pullbackSections L.obj ⊤ s)
  exact Scheme.IsQuasiAffine.of_isPullback_of_surjective_of_flat
    ((isPullback_morphismRestrict g (L.obj.nonvanishingLocus s)).paste_vert H)

/-- **Ampleness can be checked after a faithfully flat base change.** Let `R → S` be a faithfully
flat ring map, for instance a field extension, `X` a scheme over `R` and `g : Y = X ×_R S ⟶ X` the
base change. The pullback to `Y` of a line-bundle class `a` on `X` is ample exactly when `a` is. -/
theorem _root_.CategoryTheory.IsPullback.isAmple_pullback_iff_of_faithfullyFlat
    [Module.FaithfullyFlat R S]
    (H : IsPullback g fY fX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {a : LineBundleClass X} : (LineBundleClass.pullback g a).IsAmple ↔ a.IsAmple :=
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  ⟨.of_isPullback_of_faithfullyFlat H, fun h ↦ h.pullback g⟩

end TauCeti.AlgebraicGeometry.LineBundleClass
