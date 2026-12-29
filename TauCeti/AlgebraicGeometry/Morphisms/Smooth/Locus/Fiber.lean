/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Fibers.Composition
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import Mathlib.RingTheory.Smooth.Fiber
import TauCeti.AlgebraicGeometry.Fibers.Basic

/-!
# Smoothness along a fibre

For a morphism `f : X ⟶ S` locally of finite presentation and a point `s` of `S`, this file
compares three ways of saying that `f` is smooth over `s`:

1. `f` is smooth at every point of the fibre `f⁻¹(s)`, that is, `f ⁻¹' {s} ⊆ f.smoothLocus`;
2. the scheme-theoretic fibre `X_s ⟶ Spec κ(s)` is smooth;
3. the base change `X ×_S Spec 𝒪_{S,s} ⟶ Spec 𝒪_{S,s}` is smooth.

Always (1) implies (2), and (3) implies (2). For flat `f` the fibrewise criterion makes (2) imply
(1); this is the pointwise form of Mathlib's `Smooth.of_smooth_fiberToSpecResidueField`, resting on
Mathlib's `Algebra.IsSmoothAt.of_formallySmooth_fiber` on affine charts. For universally closed
(for instance proper) `f`, smoothness along the fibre over `s` spreads to the fibres over all
generizations of `s`, because the image of the non-smooth locus is closed; so (1) implies (3).
For the same reason, over a quasi-compact base a universally closed `f` is smooth as soon as it is
smooth along its closed fibres.

The criterion also has a form in which the fibre may have singular points: for flat `f`, the smooth
locus of the fibre `X_s` over `κ(s)` is the part of the smooth locus of `f` in `X_s`. It follows by
applying the criterion to an open subscheme of `X` whose fibre over `s` is the smooth locus of
`X_s`.

These are the local forms of good reduction for models over a Dedekind scheme: a model is smooth
near a closed point exactly when its special fibre there is smooth, and exactly when it is smooth
over the local ring.

## Main results

* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_of_smooth_fiberToSpecResidueField`: a flat
  morphism locally of finite presentation is smooth at every point of a smooth fibre.
* `AlgebraicGeometry.Scheme.Hom.smooth_fiberToSpecResidueField_SpecMap_appLE`: smooth fibres
  restrict to the affine charts `Spec Γ(X, V) ⟶ Spec Γ(S, U)`.
* `AlgebraicGeometry.Scheme.Hom.smooth_fiberToSpecResidueField_iff`: for flat `f`, the fibre over
  `s` is smooth exactly when `f` is smooth along it.
* `AlgebraicGeometry.Scheme.Hom.preimage_fiberι_smoothLocus`: for flat `f`, the smooth locus of a
  fibre is the inverse image of the smooth locus of `f`.
* `AlgebraicGeometry.Scheme.Hom.smooth_pullback_snd_of_range_subset_smoothLocus`: a base change
  landing in the smooth locus is smooth.
* `AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_of_specializes`: for universally closed `f`,
  smoothness along a fibre spreads to the fibres over generizations.
* `AlgebraicGeometry.Scheme.Hom.smooth_pullback_fromSpecStalk_iff`: for flat universally closed
  `f`, the base change to `Spec 𝒪_{S,s}` is smooth exactly when `f` is smooth along the fibre
  over `s`.
* `AlgebraicGeometry.Scheme.Hom.smooth_iff_forall_isClosed_preimage_subset_smoothLocus`: over a
  quasi-compact base, a universally closed morphism is smooth exactly when it is smooth along its
  closed fibres.

## References

* The Stacks Project, Tag 00TF (a flat finitely presented algebra with smooth fibre is smooth at
  the primes over it).
* A. Grothendieck, *Éléments de géométrie algébrique IV₄*, Publ. Math. IHÉS 32 (1967),
  Théorème 17.5.1 (smoothness is flatness with smooth fibres).
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S T : Scheme.{u}}

/-- **Smooth fibres restrict to affine charts.** Let `U ⊆ S` and `V ⊆ f ⁻¹ U` be affine opens and
`y ∈ U`. If the fibre of `f` over `y` is smooth over `κ(y)`, then so is the fibre of the chart
`Spec Γ(X, V) ⟶ Spec Γ(S, U)` over the prime ideal of `y`. -/
theorem smooth_fiberToSpecResidueField_SpecMap_appLE (f : X ⟶ S) {U : S.Opens}
    (hU : IsAffineOpen U) {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) (y : U)
    (h : Smooth (f.fiberToSpecResidueField (y : S))) :
    Smooth ((Spec.map (f.appLE U V hVU)).fiberToSpecResidueField (hU.primeIdealOf y)) := by
  -- The fibre of `f ∣_ U` over `y` is a base change of the fibre of `f`, and the fibre of
  -- `f.resLE U V = X.homOfLE hVU ≫ f ∣_ U` is open in it.
  have h₁ : Smooth ((f ∣_ U).fiberToSpecResidueField y) :=
    MorphismProperty.of_isPullback
      (isPullback_fiberToSpecResidueField_of_isPullback (isPullback_morphismRestrict f U).flip y) h
  have h₂ : Smooth ((f.resLE U V hVU).fiberToSpecResidueField y) := by
    have : Smooth ((X.homOfLE hVU).fiberCompMap (f ∣_ U) y) :=
      MorphismProperty.of_isPullback
        (isPullback_fiberCompMap (X.homOfLE hVU) (f ∣_ U) y).flip inferInstance
    exact fiberCompMap_fiberToSpecResidueField _ _ _ ▸ MorphismProperty.comp_mem _ _ _ this h₁
  -- Transport along `V ≅ Spec Γ(X, V)` and `U ≅ Spec Γ(S, U)`.
  have hsq : IsPullback hV.isoSpec.inv (Spec.map (f.appLE U V hVU)) (f.resLE U V hVU)
      hU.isoSpec.inv := by
    refine .of_horiz_isIso ⟨?_⟩
    rw [Iso.inv_comp_eq, ← Category.assoc, IsAffineOpen.isoSpec_hom,
      Scheme.Opens.toSpecΓ_SpecMap_appLE, Category.assoc, ← hU.isoSpec_hom,
      Iso.hom_inv_id, Category.comp_id]
  refine MorphismProperty.of_isPullback
    (isPullback_fiberToSpecResidueField_of_isPullback hsq (hU.primeIdealOf y)) ?_
  -- `primeIdealOf` is by definition the image under `isoSpec`, so `isoSpec.inv` returns `y`.
  rwa [show hU.isoSpec.inv (hU.primeIdealOf y) = y from Scheme.hom_inv_apply hU.isoSpec y]

/-- **Smoothness at a point from a smooth fibre.** Let `f : X ⟶ S` be flat and locally of finite
presentation. If the fibre of `f` over `f x` is smooth over the residue field `κ(f x)`, then `f`
is smooth at `x`. -/
theorem mem_smoothLocus_of_smooth_fiberToSpecResidueField (f : X ⟶ S)
    [LocallyOfFinitePresentation f] [Flat f] {x : X}
    (h : Smooth (f.fiberToSpecResidueField (f x))) : x ∈ f.smoothLocus := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.isOpen.preimage f.continuous)
  replace hVU : V ≤ f ⁻¹ᵁ U := hVU
  replace hU : IsAffineOpen U := hU
  replace hV : IsAffineOpen V := hV
  have hflat := f.flat_appLE hU hV hVU
  have hfp : (f.appLE U V hVU).hom.FinitePresentation :=
    HasRingHomProperty.appLE @LocallyOfFinitePresentation f inferInstance ⟨U, hU⟩ ⟨V, hV⟩ hVU
  algebraize [(f.appLE U V hVU).hom]
  rw [mem_smoothLocus, formallySmooth_stalkMap_iff U hU V hV hVU hxV]
  let p := hU.primeIdealOf ⟨f x, hVU hxV⟩
  let q := hV.primeIdealOf ⟨x, hxV⟩
  have : q.asIdeal.LiesOver p.asIdeal :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV).asIdeal).symm⟩
  -- The fibre of the chart over `p` is smooth; read it as the fibre algebra `κ(p) ⊗ Γ(X, V)`.
  have : Algebra.FormallySmooth p.asIdeal.ResidueField (p.asIdeal.Fiber Γ(X, V)) := by
    -- Instance search does not find this instance, which `arrow_mk_iso_iff` needs.
    have : MorphismProperty.RespectsIso @Smooth :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [← RingHom.formallySmooth_algebraMap]
    refine RingHom.Smooth.formallySmooth ?_
    rw [← CommRingCat.hom_ofHom (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber Γ(X, V))),
      ← HasRingHomProperty.Spec_iff (P := @Smooth),
      ← MorphismProperty.arrow_mk_iso_iff (P := @Smooth)
        (Spec.fiberToSpecResidueFieldIso Γ(S, U) Γ(X, V) p)]
    exact f.smooth_fiberToSpecResidueField_SpecMap_appLE hU hV hVU ⟨f x, hVU hxV⟩ h
  exact Algebra.IsSmoothAt.of_formallySmooth_fiber p.asIdeal q.asIdeal

/-- **Base change over the smooth locus is smooth.** If the projection `X ×_S T ⟶ X` lands in the
smooth locus of `f : X ⟶ S`, then the projection `X ×_S T ⟶ T` is smooth. -/
theorem smooth_pullback_snd_of_range_subset_smoothLocus (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (g : T ⟶ S)
    (h : Set.range (pullback.fst f g) ⊆ f.smoothLocus) : Smooth (pullback.snd f g) := by
  rw [← smoothLocus_eq_top_iff, eq_top_iff]
  intro x _
  exact preimage_smoothLocus_le_smoothLocus_pullback_snd f g (h ⟨x, rfl⟩)

/-- If `f` is smooth at every point of the fibre over `s`, that fibre is smooth over `κ(s)`. -/
theorem smooth_fiberToSpecResidueField_of_preimage_subset_smoothLocus (f : X ⟶ S)
    [LocallyOfFinitePresentation f] {s : S} (h : f ⁻¹' {s} ⊆ f.smoothLocus) :
    Smooth (f.fiberToSpecResidueField s) := by
  refine f.smooth_pullback_snd_of_range_subset_smoothLocus _ ?_
  rwa [← range_fiberι] at h

/-- **The fibrewise criterion for smoothness along a fibre.** A flat morphism `f` locally of
finite presentation is smooth at every point of the fibre over `s` exactly when that fibre is
smooth over the residue field `κ(s)`. -/
theorem smooth_fiberToSpecResidueField_iff (f : X ⟶ S) [LocallyOfFinitePresentation f]
    [Flat f] {s : S} : Smooth (f.fiberToSpecResidueField s) ↔ f ⁻¹' {s} ⊆ f.smoothLocus := by
  refine ⟨fun h x hx ↦ ?_, f.smooth_fiberToSpecResidueField_of_preimage_subset_smoothLocus⟩
  obtain rfl : f x = s := hx
  exact f.mem_smoothLocus_of_smooth_fiberToSpecResidueField h

/-- **The smooth locus of a fibre.** Let `f : X ⟶ S` be flat and locally of finite presentation.
For every point `s` of `S`, the smooth locus of the fibre `X_s` over the residue field `κ(s)` is
the inverse image of the smooth locus of `f` under the embedding `X_s ⟶ X`. -/
theorem preimage_fiberι_smoothLocus (f : X ⟶ S) [LocallyOfFinitePresentation f] [Flat f] (s : S) :
    f.fiberι s ⁻¹ᵁ f.smoothLocus = (f.fiberToSpecResidueField s).smoothLocus := by
  -- By definition the fibre is the base change to `Spec κ(s)`, which gives one inclusion.
  refine le_antisymm
    (preimage_smoothLocus_le_smoothLocus_pullback_snd f (S.fromSpecResidueField s)) fun z hz ↦ ?_
  -- For the other, take an open `U` of `X` whose fibre over `s` is the smooth locus of `X_s`.
  obtain ⟨U, hUV⟩ : ∃ U : X.Opens,
      f.fiberι s ⁻¹ᵁ U = (f.fiberToSpecResidueField s).smoothLocus :=
    let hι := (f.fiberι s).isEmbedding.isInducing
    ⟨hι.functorObj _, hι.map_functorObj _⟩
  obtain ⟨u, hu⟩ : f.fiberι s z ∈ Set.range U.ι := by
    rwa [Scheme.Opens.range_ι, SetLike.mem_coe, ← Scheme.Hom.mem_preimage, hUV]
  have H := isPullback_fiberCompMap U.ι f s
  have : IsOpenImmersion (U.ι.fiberCompMap f s) :=
    MorphismProperty.of_isPullback H.flip inferInstance
  -- The fibre of `U` lands in the smooth locus of `X_s`, so it is smooth.
  have htop : U.ι.fiberCompMap f s ⁻¹ᵁ (f.fiberToSpecResidueField s).smoothLocus = ⊤ := by
    simpa only [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top,
      hUV] using congrArg (· ⁻¹ᵁ U) H.w
  have hsm : Smooth ((U.ι ≫ f).fiberToSpecResidueField s) := by
    rw [← fiberCompMap_fiberToSpecResidueField, ← smoothLocus_eq_top_iff,
      ← preimage_smoothLocus_eq, htop]
  have hs : (U.ι ≫ f) u = s := by rw [Scheme.Hom.comp_apply, hu, f.apply_fiberι]
  have h : u ∈ (U.ι ≫ f).smoothLocus :=
    mem_smoothLocus_of_smooth_fiberToSpecResidueField (U.ι ≫ f) (hs.symm ▸ hsm)
  rwa [← preimage_smoothLocus_eq, Scheme.Hom.mem_preimage, hu, ← Scheme.Hom.mem_preimage] at h

/-- For a universally closed `f`, smoothness along the fibre over `s` spreads to the fibres over
all generizations of `s`. -/
theorem mem_smoothLocus_of_specializes (f : X ⟶ S) [LocallyOfFinitePresentation f]
    [UniversallyClosed f] {s : S} (h : f ⁻¹' {s} ⊆ f.smoothLocus) {x : X} (hx : f x ⤳ s) :
    x ∈ f.smoothLocus := by
  have hs : s ∈ f.fiberSubsetOpen f.smoothLocus := (f.mem_fiberSubsetOpen _ s).2 fun _ hy ↦ h hy
  exact (f.mem_fiberSubsetOpen _ _).1 (hx.mem_open (f.fiberSubsetOpen _).isOpen hs) x rfl

/-- If the base change of `f` to the local ring `𝒪_{S,s}` is smooth, then so is the fibre of `f`
over `s`, which is its closed fibre. -/
theorem smooth_fiberToSpecResidueField_of_smooth_pullback_fromSpecStalk (f : X ⟶ S) {s : S}
    (h : Smooth (pullback.snd f (S.fromSpecStalk s))) : Smooth (f.fiberToSpecResidueField s) := by
  have H : IsPullback (pullback.map f (S.fromSpecResidueField s) f (S.fromSpecStalk s) (𝟙 X)
      (Spec.map (S.residue s)) (𝟙 S) (by simp) (by simp [Scheme.fromSpecResidueField]))
      (f.fiberToSpecResidueField s) (pullback.snd f (S.fromSpecStalk s))
      (Spec.map (S.residue s)) := by
    refine .of_right (h₁₂ := pullback.fst _ _) ?_ (by simp [fiberToSpecResidueField])
      (IsPullback.of_hasPullback _ _)
    simpa [Scheme.fromSpecResidueField, fiberToSpecResidueField] using
      IsPullback.of_hasPullback f (S.fromSpecResidueField s)
  exact MorphismProperty.of_isPullback H h

/-- **Smoothness along a fibre is smoothness over the local ring.** Let `f` be flat, universally
closed (for instance proper) and locally of finite presentation. Then `f` is smooth at every point
of the fibre over `s` exactly when its base change to `Spec 𝒪_{S,s}` is smooth. -/
theorem smooth_pullback_fromSpecStalk_iff (f : X ⟶ S) [LocallyOfFinitePresentation f]
    [UniversallyClosed f] [Flat f] {s : S} :
    Smooth (pullback.snd f (S.fromSpecStalk s)) ↔ f ⁻¹' {s} ⊆ f.smoothLocus := by
  refine ⟨fun h ↦ f.smooth_fiberToSpecResidueField_iff.1
    (f.smooth_fiberToSpecResidueField_of_smooth_pullback_fromSpecStalk h), fun h ↦ ?_⟩
  refine f.smooth_pullback_snd_of_range_subset_smoothLocus _ ?_
  rw [Scheme.Pullback.range_fst, range_fromSpecStalk]
  exact fun x hx ↦ f.mem_smoothLocus_of_specializes h hx

/-- **Smoothness is tested on closed fibres.** Over a quasi-compact base, a universally closed
morphism locally of finite presentation is smooth as soon as it is smooth along the fibre over
every closed point. -/
theorem smooth_iff_forall_isClosed_preimage_subset_smoothLocus (f : X ⟶ S)
    [LocallyOfFinitePresentation f] [UniversallyClosed f] [CompactSpace S] :
    Smooth f ↔ ∀ s : S, IsClosed {s} → f ⁻¹' {s} ⊆ f.smoothLocus := by
  refine ⟨fun _ s _ ↦ by simp [smoothLocus_eq_top], fun h ↦ ?_⟩
  rw [← smoothLocus_eq_top_iff, eq_top_iff]
  intro x _
  by_contra hx
  obtain ⟨s, hs, hsc⟩ :=
    (f.fiberSubsetOpen f.smoothLocus).isOpen.isClosed_compl.exists_closed_singleton
    ⟨f x, fun H ↦ hx ((f.mem_fiberSubsetOpen _ _).1 H x rfl)⟩
  exact hs ((f.mem_fiberSubsetOpen _ s).2 fun _ hy ↦ h s hsc hy)

/-- For universally closed `f`, the restriction `f ∣_ U` is smooth exactly when
`U ≤ f.fiberSubsetOpen f.smoothLocus`, so this is the largest base open over which `f` is smooth. -/
theorem smooth_restrict_iff_le_fiberSubsetOpen (f : X ⟶ S) [LocallyOfFinitePresentation f]
    [UniversallyClosed f] (U : S.Opens) :
    Smooth (f ∣_ U) ↔ U ≤ f.fiberSubsetOpen f.smoothLocus := by
  rw [smooth_restrict_iff_preimage_le_smoothLocus, le_fiberSubsetOpen_iff]

/-- **Smoothness along fibres is invariant under isomorphisms of the source.** For an isomorphism
`e : Y ⟶ X`, the composite `e ≫ f` is smooth at every point over a set `t ⊆ S` exactly when `f`
is. -/
theorem preimage_subset_smoothLocus_comp_iff_of_isIso {Y : Scheme.{u}} (e : Y ⟶ X) [IsIso e]
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (t : Set S) :
    (e ≫ f) ⁻¹' t ⊆ (e ≫ f).smoothLocus ↔ f ⁻¹' t ⊆ f.smoothLocus := by
  rw [← preimage_smoothLocus_eq, Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp,
    Scheme.Hom.coe_preimage]
  exact Set.preimage_subset_preimage_iff (by simp [e.surjective.range_eq])

end AlgebraicGeometry.Scheme.Hom
