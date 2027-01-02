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
import TauCeti.AlgebraicGeometry.Scheme.Basic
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

/-- Along a quasi-compact arc-cover, openness descends for any quasi-sober subset.
Quasi-sobriety passes to open subspaces, so we can check openness on affine charts. -/
theorem IsArcCover.isOpen_of_quasiSober (f : Y ⟶ X) [IsArcCover f] [QuasiCompact f]
    {U : Set X} [QuasiSober U] (ho : IsOpen (f ⁻¹' U)) : IsOpen U := by
  rw [X.affineCover.isOpenCover_opensRange.isOpen_iff_inter]
  intro i
  let j := X.affineCover.f i
  rw [Scheme.Hom.coe_opensRange, ← Set.image_preimage_eq_inter_range]
  refine j.isOpenEmbedding.isOpenMap _ ?_
  have : QuasiSober (j ⁻¹' U) := (j.isOpenEmbedding.restrictPreimage U).quasiSober
  have : SpectralSpace (X.affineCover.X i) := {}
  let p := pullback.snd f j
  have hV : IsOpen (p ⁻¹' (j ⁻¹' U)) := by
    rw [Scheme.Hom.preimage_preimage_eq_of_comp_eq (pullback.condition (f := f) (g := j)).symm]
    exact ho.preimage (pullback.fst f j).continuous
  have hc : IsProConstructible (j ⁻¹' U)ᶜ := by
    obtain ⟨R, g, hg⟩ := compactSpace_iff_exists.mp (QuasiCompact.compactSpace_of_compactSpace p)
    have hs : Function.Surjective (g ≫ p) := p.surjective.comp hg
    rw [← Set.image_preimage_eq (j ⁻¹' U)ᶜ hs, Set.preimage_compl]
    exact (hV.preimage g.continuous).isClosed_compl.isProConstructible.image (g ≫ p).isSpectralMap
  refine hc.isOpen_iff_forall_covBy.mpr fun x y h hy ↦ ?_
  obtain ⟨a, b, hab, rfl, rfl⟩ := IsArcCover.exists_specializes_of_covBy p h
  exact hab.mem_open hV hy

/-- A quasi-compact arc-cover is a spectral submersion. -/
theorem IsArcCover.isSpectralSubmersion (f : Y ⟶ X) [IsArcCover f] [QuasiCompact f] :
    IsSpectralSubmersion f := by
  refine ⟨f.surjective, f.isSpectralMap, fun U ho hk ↦ ?_⟩
  suffices QuasiSober U from IsArcCover.isOpen_of_quasiSober f ho
  refine ⟨fun {Z} hirr hcl ↦ ?_⟩
  obtain ⟨η, hη⟩ := QuasiSober.sober
    (hirr.image _ continuous_subtypeVal.continuousOn).closure isClosed_closure
  suffices η ∈ U by
    refine ⟨⟨η, this⟩, ?_⟩
    have he := Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image (X := ↥U)
    rw [isGenericPoint_def, he, Set.image_singleton, hη.def, ← he, hcl.closure_eq]
  -- If the generic point were missing, each point above its specializations in U
  -- would have a neighbourhood whose image misses η even after taking closure.
  by_contra h
  let K := f ⁻¹' (U ∩ closure {η})
  have hK : IsCompact K := hk.inter_right (isClosed_closure.preimage f.continuous)
  suffices η ∉ closure (f '' K) by
    rw [Set.image_preimage_eq _ f.surjective] at this
    exact this (closure_mono (Set.subset_inter (Subtype.coe_image_subset U Z)
      (hη.def.symm ▸ subset_closure)) hη.mem)
  refine hK.induction_on (p := fun S ↦ η ∉ closure (f '' S)) (by simp)
    (fun _ _ hst ht hηs ↦ ht (closure_mono (Set.image_mono hst) hηs)) ?_ ?_
  · intro S T hs ht
    simpa only [Set.image_union, closure_union, Set.mem_union, not_or] using And.intro hs ht
  intro y hy
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := f y) trivial
  let a : V.toScheme := ⟨η, (specializes_iff_mem_closure.mpr hy.2).mem_open V.isOpen hyV⟩
  obtain ⟨W, hW, hyW, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨_, ho.inter (V.isOpen.preimage f.continuous)⟩) (x := y) ⟨hy.1, hyV⟩
  let k := f.resLE V W (fun _ hz ↦ (hsub hz).2)
  have : IsAffine V.toScheme := hV
  have : IsAffine W.toScheme := hW
  refine ⟨K ∩ W, inter_mem_nhdsWithin _ (W.isOpen.mem_nhds hyW), fun he ↦ ?_⟩
  -- On these affine charts the image of the closed part is pro-constructible.
  have hp := ((isClosed_closure (s := {a})).preimage k.continuous).isProConstructible.image
    k.isSpectralMap
  have hm : a ∈ V.ι ⁻¹' closure (f '' (K ∩ W)) := he
  rw [V.ι.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage V.ι.continuous] at hm
  have hle : V.ι ⁻¹' (f '' (K ∩ W)) ⊆ k '' (k ⁻¹' closure {a}) := by
    rintro b ⟨z, ⟨⟨-, hz⟩, hzW⟩, heq⟩
    have e : k ⟨z, hzW⟩ = b := Subtype.ext ((f.coe_resLE_apply _ _).trans heq)
    refine ⟨_, Set.mem_preimage.mpr ?_, e⟩
    rw [e, ← specializes_iff_mem_closure, ← V.ι.isEmbedding.isInducing.specializes_iff, ← heq]
    exact specializes_iff_mem_closure.mpr hz
  have hc := closure_mono hle hm
  obtain ⟨z, -, e⟩ := hp.mem_of_isGenericPoint (η := a)
    ((closure_minimal (Set.singleton_subset_iff.mpr hc) isClosed_closure).antisymm
      (closure_minimal (Set.image_preimage_subset _ _) isClosed_closure))
  have heq : f z.val = η := (f.coe_resLE_apply _ z).symm.trans (congrArg Subtype.val e)
  exact h (heq ▸ (hsub z.property).1)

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
