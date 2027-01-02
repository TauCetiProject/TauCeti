/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.Morphisms.ArcCover.Basic
public import TauCeti.Topology.Spectral.Submersion
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.RingTheory.Spectrum.Prime.Interval.Valuation
import TauCeti.Topology.Spectral.ImmediateSpecialization

/-!
# Arc-covers are universal spectral submersions

For a quasi-compact morphism, being an arc-cover is equivalent to
being a spectral submersion after every base change to a qcqs scheme.
In fact it suffices to test base change to spectra of valuation domains of rank at most one.

For the forward direction, an arc-cover lifts every immediate specialization, since
adjacent primes in a stalk can be realized by a rank-one valuation. This suffices for
descent of quasi-compact opens. Conversely a spectral submersion onto a valuation spectrum
of rank at most one lifts the generic-to-closed specialization.
The affine criterion applied to the stalk at the lifted closed end then gives an arc-cover.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, arXiv:1807.04725v4, Lemma 2.4
  and Proposition 2.19.
-/

public section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- An arc-cover lifts every specialization with no point strictly between the endpoints. -/
theorem IsArcCover.exists_specializes_of_covBy (f : Y ⟶ X) [IsArcCover f]
    {x y : X} (h : y ⋖ x) : ∃ a b : Y, a ⤳ b ∧ f a = x ∧ f b = y := by
  -- The order on scheme points is opposite to inclusion of primes.
  let R := X.presheaf.stalk y
  let i := X.fromSpecStalk y
  obtain ⟨p, hp⟩ := Scheme.range_fromSpecStalk.superset (Scheme.le_iff_specializes.mp h.le)
  have hq : i (closedPoint R) = y := Scheme.fromSpecStalk_closedPoint
  have hcov : CovBy (α := PrimeSpectrum R) p (closedPoint R) := by
    let j : PrimeSpectrum R ↪o (↥X)ᵒᵈ :=
      OrderEmbedding.ofMapLEIff (fun z ↦ OrderDual.toDual (i z)) fun a b ↦
        (i.isEmbedding.isInducing.specializes_iff.trans (PrimeSpectrum.le_iff_specializes a b).symm)
    apply CovBy.of_image j
    have hx : i p = x := hp
    have hij : i (closedPoint R) ⋖ i p := by
      rw [hq, hx]
      exact h
    exact hij.toDual
  obtain ⟨V, _, _, _, _, φ, hφ, hφ'⟩ := hcov.exists_valuationRing_comap_eq
  obtain ⟨a, b, hab, ha, hb⟩ :=
    IsArcCover.exists_specializes f (Spec.map (CommRingCat.ofHom φ) ≫ i)
  -- The test sends the generic and closed points to the two stalk primes.
  have hmap (w : Spec (.of V)) :
      (Spec.map (CommRingCat.ofHom φ) ≫ i) w = i (PrimeSpectrum.comap φ w) := by
    rw [Scheme.Hom.comp_apply, Spec.map_apply, CommRingCat.hom_ofHom]
  exact ⟨a, b, hab, ha.trans ((hmap _).trans ((congrArg i hφ).trans hp)),
    hb.trans ((hmap _).trans ((congrArg i hφ').trans hq))⟩

private theorem IsArcCover.isOpen_of_compactSpace (f : Y ⟶ X) [IsArcCover f] [QuasiCompact f]
    [CompactSpace X] [QuasiSeparatedSpace X] {U : Set X}
    (ho : IsOpen (f ⁻¹' U)) (hk : IsCompact (f ⁻¹' U)) : IsOpen U := by
  have : SpectralSpace X := {}
  -- Present the compact open separately, since its pullback to an affine cover of Y
  -- need not be compact when Y is not quasi-separated.
  have hU : IsProConstructible U := by
    obtain ⟨R, g, hg⟩ := (isCompact_iff_exists (X := Y) (U := ⟨_, ho⟩)).mp hk
    have hr : Set.range g = f ⁻¹' U := hg
    have him := isProConstructible_univ.image (g ≫ f).isSpectralMap
    simpa only [Set.image_univ, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      hr, Set.image_preimage_eq _ f.surjective] using him
  have hUc : IsProConstructible Uᶜ := by
    obtain ⟨R, g, hg⟩ := compactSpace_iff_exists.mp (QuasiCompact.compactSpace_of_compactSpace f)
    have hs : Function.Surjective (g ≫ f) := f.surjective.comp hg
    rw [← Set.image_preimage_eq Uᶜ hs, Set.preimage_compl]
    exact (ho.preimage g.continuous).isClosed_compl.isProConstructible.image (g ≫ f).isSpectralMap
  rw [isProConstructible_iff_isClosed] at hU hUc
  have hcon := isClopen_constructibleTopology_iff_isConstructible.mp
    ⟨hU, (@isClosed_compl_iff X (constructibleTopology X) U).mp hUc⟩
  refine hcon.isOpen_iff_forall_covBy.mpr fun x y h hy ↦ ?_
  obtain ⟨a, b, hab, rfl, rfl⟩ := IsArcCover.exists_specializes_of_covBy f h
  exact hab.mem_open ho hy

/-- A quasi-compact arc-cover of a quasi-separated scheme is a spectral submersion. -/
theorem IsArcCover.isSpectralSubmersion (f : Y ⟶ X) [IsArcCover f] [QuasiCompact f]
    [QuasiSeparatedSpace X] : IsSpectralSubmersion f := by
  refine ⟨f.surjective, f.isSpectralMap, fun U ho hk ↦ ?_⟩
  -- The image of the compact preimage fits inside a quasi-compact open.
  have hU : IsCompact U := by
    simpa only [Set.image_preimage_eq _ f.surjective] using hk.image f.continuous
  obtain ⟨W, hW, hWo, hUW, -⟩ :=
    PrespectralSpace.exists_isCompact_and_isOpen_between hU isOpen_univ (Set.subset_univ _)
  let V : X.Opens := ⟨W, hWo⟩
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hW
  have : QuasiSeparatedSpace V.toScheme := V.ι.isOpenEmbedding.quasiSeparatedSpace
  have : IsArcCover (f ∣_ V) :=
    IsArcCover.isStableUnderBaseChange.of_isPullback (isPullback_morphismRestrict f V).flip ‹_›
  apply (V.ι.isOpenEmbedding.isOpen_iff_preimage_isOpen (by rw [V.range_ι]; exact hUW)).mpr
  have he : (f ∣_ V) ⁻¹' (V.ι ⁻¹' U) = (f ⁻¹ᵁ V).ι ⁻¹' (f ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
  apply IsArcCover.isOpen_of_compactSpace (f ∣_ V) <;> rw [he]
  · exact ho.preimage (f ⁻¹ᵁ V).ι.continuous
  · apply (f ⁻¹ᵁ V).ι.isEmbedding.isInducing.isCompact_preimage' hk
    rw [Scheme.Opens.range_ι, Scheme.Hom.coe_preimage]
    exact Set.preimage_mono hUW

/-- A spectral submersion onto a valuation spectrum of rank at most one is an arc-cover. -/
theorem IsArcCover.of_isSpectralSubmersion
    {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (f : Y ⟶ Spec (.of V)) (hf : IsSpectralSubmersion f) : IsArcCover f := by
  have : QuasiCompact f := quasiCompact_iff_isSpectralMap.mpr hf.isSpectralMap
  -- The fiber inclusion is a quasi-compact embedding, so a specialization-stable
  -- fiber is closed.
  have hclosed (p : Spec (.of V)) :
      StableUnderSpecialization (f ⁻¹' {p}) → IsClosed (f ⁻¹' {p}) := by
    rw [← f.range_fiberι]
    intro hs
    -- The fiber inclusion is the pullback of the residue field point.
    have : QuasiCompact (f.fiberι p) :=
      inferInstanceAs (QuasiCompact (pullback.fst f ((Spec (.of V)).fromSpecResidueField p)))
    exact ((isClosedMap_iff_specializingMap _).mpr
      ((f.fiberι p).isEmbedding.isInducing.specializingMap hs)).isClosed_range
  exact (isArcCover_iff_exists_specializes_of_valuationRing f).mpr <|
    hf.exists_specializes_of_forall_eq_or_eq
      (specializes_closedPoint (⊥ : PrimeSpectrum V)) IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top
      (hclosed _) (f.isCompact_preimage_singleton _)

/-- A morphism is an arc-cover if it is a spectral submersion after every
base change to a valuation spectrum of rank at most one. -/
theorem IsArcCover.of_forall_isSpectralSubmersion (f : Y ⟶ X)
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
      (g : Spec (.of V) ⟶ X), IsSpectralSubmersion (pullback.snd f g)) :
    IsArcCover f := by
  refine ⟨fun V _ _ _ _ g ↦ ?_⟩
  have hc := IsArcCover.of_isSpectralSubmersion _ (h V g)
  obtain ⟨W, _, _, _, _, e, b, he, he', hb⟩ := hc.exists_lift V (𝟙 _)
  refine ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, e, b ≫ pullback.fst f g, he, he', ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hb, Category.comp_id]

/-- **Spectral characterization of arc-covers** (Bhatt–Mathew, Proposition 2.19).
A quasi-compact morphism is an arc-cover if and only if every base change to a qcqs scheme is a
spectral submersion. -/
theorem isArcCover_iff_forall_isSpectralSubmersion (f : Y ⟶ X) [QuasiCompact f] :
    IsArcCover f ↔ ∀ (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T]
      (g : T ⟶ X), IsSpectralSubmersion (pullback.snd f g) :=
  ⟨fun _ _ _ _ g ↦ IsArcCover.isSpectralSubmersion (pullback.snd f g),
    fun h ↦ IsArcCover.of_forall_isSpectralSubmersion f (fun _ _ _ _ _ g ↦ h _ g)⟩

end TauCeti.AlgebraicGeometry
