/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Modules.Pullback.FlatBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Flat.QuasiAffine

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

If `M` is a line bundle whose class is a positive power of an ample class on `X`, the
nonvanishing locus of each of its global sections is quasi-affine
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isQuasiAffine_nonvanishingLocus`). Over affine
`S` and `S'` with `p` flat and surjective, schemes covered by stable quasi-affine opens descend
(`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine`). Hence, if
the nonvanishing loci of invariant global sections of positive powers of an ample class cover
`X`, then `D` is effective (`TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isAmple`). This
is the local step of effective descent for schemes with a compatibly descended ample line bundle
(SGA 1, Exposé VIII, §7). There the invariant sections arise by descending the modules of global
sections of the powers of the line bundle, and the covering hypothesis is what that descent
supplies.

Ampleness itself descends along faithfully flat base change
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.of_isPullback_of_faithfullyFlat`). Let
`R → S` be faithfully flat, `X` a quasi-separated scheme over `R` and `g : Y = X ×_R S ⟶ X` the
base change. If the pullback of a class `a` to `Y` is ample, then so is `a`. Pulled-back global
sections span the global sections after flat base change, so every point of `X` lies in the
nonvanishing locus `X_s` of a global section of a positive power of `a` whose pullback is a
defining section for the ample class on `Y`. The base change of `X_s` is then quasi-affine, so
`X_s` is quasi-affine
(`AlgebraicGeometry.Scheme.IsQuasiAffine.of_isPullback_of_surjective_of_flat`), and quasi-affine
nonvanishing loci suffice for ampleness. Over a field this passes ampleness, and with it
projectivity, from the algebraic closure to the ground field.

## Main results

* `TauCeti.DescentDatum.isStable_nonvanishingLocus`: the nonvanishing locus of an invariant global
  section of an invertible sheaf is stable under the descent datum.
* `TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_isAmple`: along a flat surjective
  morphism of affine schemes, a descent datum on a scheme covered by the nonvanishing loci of
  invariant global sections of positive powers of an ample class is effective.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.of_isPullback_of_faithfullyFlat`: ampleness
  descends along faithfully flat base change.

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

/-- **Descent along invariant sections of an ample class.** Let `p : S' ⟶ S` be a flat surjective
morphism of affine schemes, `D` a descent datum relative to `p` on a scheme `X` over `S'`, and `a`
an ample class on `X`. Suppose that `X` is covered by the nonvanishing loci of global sections
`s i` of line bundles `L i` of classes `a ^ n i`, with `n i > 0`, each invariant under an
isomorphism `φ i : D.act^* (L i) ≅ pr₂^* (L i)`. Then `D` is effective: it is isomorphic to the
canonical descent datum on the base change of a scheme over `S`. -/
theorem exists_baseChange_hom_isIso_of_isAmple [IsAffine S] [IsAffine S'] [Flat p]
    [Surjective p] (D : DescentDatum p X) {a : LineBundleClass X.left} (ha : a.IsAmple)
    {ι : Type*} (n : ι → ℕ) (hn : ∀ i, 0 < n i) (L : ι → InvertibleSheaf X.left)
    (hL : ∀ i, LineBundleClass.mk (L i) = a ^ n i)
    (φ : ∀ i, (Scheme.Modules.pullback D.act).obj (L i).obj ≅
      (Scheme.Modules.pullback (pullback.snd p (X.hom ≫ p))).obj (L i).obj)
    (s : ∀ i, Γ((L i).obj, ⊤))
    (hs : ∀ i, (φ i).hom.app ⊤ (D.act.pullbackSections (L i).obj ⊤ (s i)) =
      (pullback.snd p (X.hom ≫ p)).pullbackSections (L i).obj ⊤ (s i))
    (hcov : ⨆ i, (L i).obj.nonvanishingLocus (s i) = ⊤) :
    ∃ (Y : Over S) (g : Hom (baseChange p Y) D), IsIso g.hom := by
  have := fun i ↦ ha.isQuasiAffine_nonvanishingLocus (hn i) (hL i) (s i)
  exact D.exists_baseChange_hom_isIso_of_iSup_eq_top_of_isQuasiAffine _ hcov
    fun i ↦ D.isStable_nonvanishingLocus (φ i) (hs i)

end TauCeti.DescentDatum

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of R)} {fY : Y ⟶ Spec (.of S)} {g : Y ⟶ X}

/-- After flat base change `g : Y = X ×_R S ⟶ X` of a quasi-compact quasi-separated scheme, a
point `y` of `Y` at which some global section of the pullback `g^* L` of a line bundle does not
vanish already lies in the nonvanishing locus of the pullback of a global section of `L`: the
pulled-back sections span the global sections of `g^* L` over `S`, and the sections vanishing at
`y` form an `S`-submodule. -/
private theorem exists_mem_nonvanishingLocus_pullbackSections [Module.Flat R S] [CompactSpace X]
    [QuasiSeparatedSpace X] (H : IsPullback g fY fX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (L : InvertibleSheaf X) {y : Y}
    (t : Γ((Scheme.Modules.pullback g).obj L.obj, g ⁻¹ᵁ ⊤))
    (hy : y ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus t) :
    ∃ s : Γ(L.obj, ⊤),
      y ∈ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
        (g.pullbackSections L.obj ⊤ s) := by
  let : X.Over (Spec (.of R)) := ⟨fX⟩
  let : Y.Over (Spec (.of S)) := ⟨fY⟩
  let : Algebra S Γ(Y, g ⁻¹ᵁ ⊤) :=
    ((Y.baseRingToStructurePresheaf S).app (Opposite.op (g ⁻¹ᵁ ⊤))).hom.toAlgebra
  let : Module S Γ((Scheme.Modules.pullback g).obj L.obj, g ⁻¹ᵁ ⊤) :=
    Module.compHom _ (algebraMap S Γ(Y, g ⁻¹ᵁ ⊤))
  have : IsScalarTower S Γ(Y, g ⁻¹ᵁ ⊤) Γ((Scheme.Modules.pullback g).obj L.obj, g ⁻¹ᵁ ⊤) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hspan := Scheme.Hom.span_range_pullbackSections_of_isPullback (R := R) (S := S)
    (X := X) (Y := Y) g L.obj H (U := ⊤)
    (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ)
  by_contra! h
  -- The sections of `g^* L` vanishing at `y` form an `S`-submodule containing the pullbacks.
  have hy' : y ∈ g ⁻¹ᵁ ⊤ := trivial
  refine Submodule.span_induction (p := fun t _ ↦
      y ∉ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus t)
    (fun _ hs ↦ ?_) ?_ (fun t₁ t₂ _ _ h₁ h₂ ↦ ?_) (fun c t _ ht ↦ ?_)
    (hspan ▸ Submodule.mem_top (x := t)) hy
  · obtain ⟨s, rfl⟩ := hs
    exact h s
  · exact fun h₀ ↦ (Scheme.Modules.nonvanishingLocus_zero
      (M := (Scheme.Modules.pullback g).obj L.obj) (g ⁻¹ᵁ ⊤)).le h₀
  · rw [Scheme.Modules.mem_nonvanishingLocus_iff_pullbackSectionsLE_ne_zero _ hy', not_not]
      at h₁ h₂ ⊢
    rw [map_add, h₁, h₂, add_zero]
  · change y ∉ ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
      (algebraMap S Γ(Y, g ⁻¹ᵁ ⊤) c • t)
    rw [Scheme.Modules.nonvanishingLocus_smul]
    exact fun hc ↦ ht hc.2

/-- **Ampleness descends along faithfully flat base change.** Let `R → S` be a faithfully flat
ring map, `X` a quasi-separated scheme over `R` and `g : Y = X ×_R S ⟶ X` the base change. A
line-bundle class `a` on `X` whose pullback to `Y` is ample is itself ample.

`X` is quasi-compact because `g` is surjective. Each point `x = g y` lies in the nonvanishing locus
`X_s` of a global section `s` of a positive power of `a` whose pullback vanishes nowhere at `y`,
since the pulled-back sections span the global sections over `S`. The nonvanishing locus of the
pullback of `s` is the base change of `X_s`, and it is quasi-affine because the pullback of `a` is
ample, so `X_s` is quasi-affine by descent
(`AlgebraicGeometry.Scheme.IsQuasiAffine.of_isPullback_of_surjective_of_flat`). This suffices for
ampleness (`LineBundleClass.isAmple_iff_forall_exists_isQuasiAffine_nonvanishingLocus`).
-/
theorem IsAmple.of_isPullback_of_faithfullyFlat [Module.FaithfullyFlat R S]
    [QuasiSeparatedSpace X] (H : IsPullback g fY fX (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {a : LineBundleClass X} (h : (LineBundleClass.pullback g a).IsAmple) : a.IsAmple := by
  have hp : Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    (flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr ‹_›)
  have := hp.1
  have := hp.2
  have hg : Surjective g := MorphismProperty.of_isPullback H.flip inferInstance
  have := h.compactSpace
  have : CompactSpace X := by
    rw [← isCompact_univ_iff, ← hg.surj.range_eq, ← Set.image_univ]
    exact isCompact_univ.image g.continuous
  refine isAmple_iff_forall_exists_isQuasiAffine_nonvanishingLocus.mpr fun x ↦ ?_
  obtain ⟨y, rfl⟩ := hg.surj x
  obtain ⟨n, hn, hL⟩ := h.exists_pos_forall_mk_eq y
  obtain ⟨L, hLa⟩ := mk_surjective (a ^ n)
  have hgL : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj L) =
      LineBundleClass.pullback g a ^ n := by
    rw [← pullback_mk, hLa, pullback_pow]
  obtain ⟨t, hyt, -⟩ := hL _ hgL
  obtain ⟨s, hys⟩ := exists_mem_nonvanishingLocus_pullbackSections H L t hyt
  have hs : ((Scheme.Modules.pullback g).obj L.obj).nonvanishingLocus
      (g.pullbackSections L.obj ⊤ s) = g ⁻¹ᵁ L.obj.nonvanishingLocus s :=
    g.nonvanishingLocus_pullbackSections s
  have hxs : y ∈ g ⁻¹ᵁ L.obj.nonvanishingLocus s := hs ▸ hys
  refine ⟨n, hn, L, hLa, s, hxs, ?_⟩
  -- The nonvanishing locus of the pullback of `s` is quasi-affine, and it is the base change of
  -- `X_s`.
  have : (g ⁻¹ᵁ L.obj.nonvanishingLocus s).toScheme.IsQuasiAffine :=
    hs ▸ h.isQuasiAffine_nonvanishingLocus hn hgL (g.pullbackSections L.obj ⊤ s)
  have : CompactSpace (L.obj.nonvanishingLocus s) :=
    isCompact_iff_compactSpace.mp
      (Scheme.Modules.isCompact_nonvanishingLocus (by simpa using isCompact_univ) _)
  have : QuasiSeparatedSpace (L.obj.nonvanishingLocus s) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (L.obj.nonvanishingLocus s).isOpen).mp
      (isQuasiSeparated_univ.of_subset (Set.subset_univ _))
  exact Scheme.IsQuasiAffine.of_isPullback_of_surjective_of_flat
    ((isPullback_morphismRestrict g (L.obj.nonvanishingLocus s)).paste_vert H)

end TauCeti.AlgebraicGeometry.LineBundleClass
