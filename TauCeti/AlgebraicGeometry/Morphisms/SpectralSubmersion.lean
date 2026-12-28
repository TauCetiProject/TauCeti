/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Morphisms.ArcCover
public import TauCeti.Topology.Spectral.Submersion
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.RingTheory.Spectrum.Prime.Interval.Valuation
import TauCeti.Topology.Spectral.ImmediateSpecialization

/-!
# Arc-covers are universal spectral submersions

For a quasi-compact quasi-separated morphism, being an arc-cover is equivalent to
being a spectral submersion after every base change to a qcqs scheme.
In fact it suffices to test base change to spectra of valuation domains of rank at most one.

For the forward direction, an arc-cover lifts every immediate specialization, since
adjacent primes in a stalk can be realized by a rank-one valuation. This suffices for
descent of quasi-compact opens. Conversely a spectral submersion onto the spectrum of
a valuation domain of rank at most one lifts the generic-to-closed specialization.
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

/-- An arc-cover lifts the images of the two endpoints of every valuation test of rank
at most one to a specialization in the source. -/
theorem IsArcCover.exists_specializes (f : Y ⟶ X) [IsArcCover f]
    {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (g : Spec (.of V) ⟶ X) :
    ∃ a b : Y, a ⤳ b ∧ f a = g (⊥ : PrimeSpectrum V) ∧ f b = g (closedPoint V) := by
  obtain ⟨W, _, _, _, _, e, b, he, _, hb⟩ := IsArcCover.exists_lift (f := f) V g
  have h₀ : PrimeSpectrum.comap e ⊥ = ⊥ :=
    PrimeSpectrum.ext (Ideal.comap_bot_of_injective e he)
  have hmap (w : PrimeSpectrum W) : f (b w) = g (PrimeSpectrum.comap e w) := by
    -- The spectrum map of e acts on points by contraction.
    exact (Scheme.Hom.comp_apply b f w).symm.trans
      (congrArg (fun k : Spec (.of W) ⟶ X ↦ k w) hb)
  exact ⟨b (⊥ : PrimeSpectrum W), b (closedPoint W),
    (specializes_closedPoint _).map b.continuous, (hmap _).trans (congrArg g h₀),
    (hmap _).trans (congrArg g (comap_closedPoint e))⟩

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
  exact ⟨a, b, hab, ha.trans ((congrArg i hφ).trans hp), hb.trans ((congrArg i hφ').trans hq)⟩

/-- A quasi-compact arc-cover between qcqs schemes is a spectral submersion. -/
theorem IsArcCover.isSpectralSubmersion (f : Y ⟶ X) [IsArcCover f] [QuasiCompact f]
    [CompactSpace X] [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] :
    IsSpectralSubmersion f := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  refine isSpectralSubmersion_iff_isClopen_constructibleTopology.mpr
    ⟨f.surjective, f.isSpectralMap, fun U hU ho _ ↦ ?_⟩
  have : SpectralSpace X := {}
  have hUc := isClopen_constructibleTopology_iff_isConstructible.mp hU
  refine hUc.isOpen_iff_forall_covBy.mpr fun x y h hy ↦ ?_
  obtain ⟨a, b, hab, rfl, rfl⟩ := IsArcCover.exists_specializes_of_covBy f h
  exact hab.mem_open ho hy

/-- A morphism to a rank-at-most-one valuation spectrum is an arc-cover exactly when it lifts
the specialization from the generic to the closed point. This includes field spectra. -/
theorem isArcCover_iff_exists_specializes_of_valuationRing {V : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Ring.KrullDimLE 1 V] (f : Y ⟶ Spec (.of V)) :
    IsArcCover f ↔ ∃ a b : Y, a ⤳ b ∧ f a = (⊥ : PrimeSpectrum V) ∧ f b = closedPoint V := by
  refine ⟨fun _ ↦ IsArcCover.exists_specializes f (𝟙 _), ?_⟩
  rintro ⟨a, b, hab, ha, hb⟩
  obtain ⟨p, hp⟩ := Scheme.range_fromSpecStalk.superset hab
  suffices IsArcCover (Y.fromSpecStalk b ≫ f) from IsArcCover.of_comp (Y.fromSpecStalk b) f
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Y.fromSpecStalk b ≫ f)
  rw [← hφ, IsArcCover.SpecMap_iff, RingHom.isArcCover_iff_exists_isPrime_le_of_valuationRing]
  refine ⟨p.asIdeal, maximalIdeal _, p.isPrime, inferInstance, le_maximalIdeal p.isPrime.ne_top,
    ?_, ?_⟩
  · have he : Spec.map φ p = (⊥ : PrimeSpectrum V) := by
      rw [hφ, Scheme.Hom.comp_apply, hp, ha]
    exact congrArg PrimeSpectrum.asIdeal he
  · have he : Spec.map φ (closedPoint (Y.presheaf.stalk b)) = closedPoint V := by
      rw [hφ]
      exact (congrArg f Scheme.fromSpecStalk_closedPoint).trans hb
    exact congrArg PrimeSpectrum.asIdeal he

/-- A spectral submersion from a quasi-separated scheme onto a valuation spectrum of rank at most
one is an arc-cover. -/
theorem IsArcCover.of_isSpectralSubmersion [QuasiSeparatedSpace Y]
    {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (f : Y ⟶ Spec (.of V)) (hf : IsSpectralSubmersion f) : IsArcCover f :=
  (isArcCover_iff_exists_specializes_of_valuationRing f).mpr <|
    hf.exists_specializes_of_forall_eq_or_eq
      (specializes_closedPoint (⊥ : PrimeSpectrum V)) IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top

/-- To detect arc-covers it suffices to test spectral submersiveness after base change to
valuation spectra of rank at most one. -/
theorem IsArcCover.of_forall_isSpectralSubmersion (f : Y ⟶ X) [QuasiSeparated f]
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
      (g : Spec (.of V) ⟶ X), IsSpectralSubmersion (pullback.snd f g)) :
    IsArcCover f := by
  refine ⟨fun V _ _ _ _ g ↦ ?_⟩
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f g)
  have hc := IsArcCover.of_isSpectralSubmersion _ (h V g)
  obtain ⟨W, _, _, _, _, e, b, he, he', hb⟩ := hc.exists_lift V (𝟙 _)
  refine ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, e, b ≫ pullback.fst f g, he, he', ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hb, Category.comp_id]

/-- **Spectral characterization of arc-covers** (Bhatt–Mathew, Proposition 2.19).
A qcqs morphism is an arc-cover if and only if every base change to a qcqs scheme is a
spectral submersion. -/
theorem isArcCover_iff_forall_isSpectralSubmersion (f : Y ⟶ X) [QuasiCompact f] [QuasiSeparated f] :
    IsArcCover f ↔ ∀ (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T]
      (g : T ⟶ X), IsSpectralSubmersion (pullback.snd f g) := by
  refine ⟨fun _ T _ _ g ↦ ?_, fun h ↦ IsArcCover.of_forall_isSpectralSubmersion f
    (fun _ _ _ _ _ g ↦ h _ g)⟩
  have := quasiSeparatedSpace_of_quasiSeparated (pullback.snd f g)
  exact IsArcCover.isSpectralSubmersion _

end TauCeti.AlgebraicGeometry
