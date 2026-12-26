/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.RingTheory.RingHom.VCover
public import TauCeti.Topology.Spectral.ProConstructible
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.WithTopology

/-!
# Lifting specializations and the valuative test for v-covers

A morphism lifts specialization pairs if both ends of each specialization can be lifted
together. Unlike a specializing map, it need not lift the second point starting from a
prescribed lift of the first.

`TauCeti.AlgebraicGeometry.universally_liftsSpecializations_iff` identifies this property
after arbitrary base change with the v-cover test by injective local extensions of valuation
domains. Over affine schemes it recovers `RingHom.IsVCover`. The test includes fields and
allows valuation domains of arbitrary rank.

For a qcqs morphism this is subtrusiveness after every qcqs base change. For the
Zariski quotient conclusion, quasi-compactness of the morphism alone suffices, even
after base change by an arbitrary scheme.

See D. Rydh, *Submersions and effective descent of étale morphisms*, Definition 2.2 and
Theorem 2.8, and B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine
Grassmannian*, Definition 2.1.
-/

public section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry

/-- A map of spectra of domains preserves the generic point exactly when the ring map
is injective. -/
theorem Spec.map_bot_eq_bot_iff {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S]
    (φ : R ⟶ S) : Spec.map φ (⊥ : PrimeSpectrum S) = (⊥ : PrimeSpectrum R) ↔
      Function.Injective φ.hom := by
  -- The points of Spec are prime spectra, so equality here is equality of contracted ideals.
  erw [Spec.map_apply φ, PrimeSpectrum.ext_iff]
  simp only [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot, ← RingHom.ker_eq_comap_bot,
    RingHom.injective_iff_ker_eq_bot]

end AlgebraicGeometry

/-- Every specialization on a scheme is the image of the generic-to-closed specialization
of a valuation domain. -/
theorem Specializes.exists_valuationRing {X : Scheme.{u}} {x y : X} (h : x ⤳ y) :
    ∃ (V : Type u) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V)
      (a : Spec (.of V) ⟶ X), a (⊥ : PrimeSpectrum V) = x ∧ a (closedPoint V) = y := by
  -- Factor the local stalk into the residue field as in Mathlib's
  -- ValuativeCriterion.Existence.specializingMap.
  let φ := X.presheaf.stalkSpecializes h ≫ X.residue x
  obtain ⟨V, hV, hloc⟩ := exists_factor_valuationRing φ.hom
  let ψ : X.presheaf.stalk y ⟶ CommRingCat.of V :=
    CommRingCat.ofHom (φ.hom.codRestrict V.toSubring hV)
  let ι : CommRingCat.of V ⟶ X.residueField x := CommRingCat.ofHom V.subtype
  let a := Spec.map ψ ≫ X.fromSpecStalk y
  have fac : Spec.map ι ≫ a = X.fromSpecResidueField x := by
    have eq : ψ ≫ ι = φ := by ext; rfl
    rw [← Spec.map_comp_assoc, eq]
    simp only [φ, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.fromSpecResidueField]
  refine ⟨V, inferInstance, inferInstance, inferInstance, a, ?_, ?_⟩
  · have hι := (Spec.map_bot_eq_bot_iff ι).mpr Subtype.val_injective
    erw [← hι, ← Scheme.Hom.comp_apply, fac, Scheme.fromSpecResidueField_apply]
  · have hc : Spec.map ψ (closedPoint V) = closedPoint (X.presheaf.stalk y) :=
      comap_closedPoint (S := V) (φ.hom.codRestrict V.toSubring hV)
    erw [Scheme.Hom.comp_apply, hc, Scheme.fromSpecStalk_closedPoint]

namespace TauCeti.AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- The specialization lifting condition in subtrusiveness. The two lifts can be chosen
simultaneously, with the same direction of specialization. -/
def liftsSpecializations : MorphismProperty Scheme.{u} :=
  fun X Y f ↦ ∀ ⦃y y' : Y⦄, y ⤳ y' → ∃ x x' : X, x ⤳ x' ∧ f x = y ∧ f x' = y'

/-- The pointwise form of specialization lifting. -/
theorem liftsSpecializations_iff (f : X ⟶ Y) :
    liftsSpecializations f ↔
      ∀ ⦃y y' : Y⦄, y ⤳ y' → ∃ x x' : X, x ⤳ x' ∧ f x = y ∧ f x' = y' :=
  Iff.rfl

/-- Lifting constant pairs gives surjectivity. -/
theorem liftsSpecializations.surjective {f : X ⟶ Y} (hf : liftsSpecializations f) :
    Function.Surjective f := by
  intro y
  obtain ⟨x, _, _, hx, _⟩ := hf (specializes_refl y)
  exact ⟨x, hx⟩

instance : liftsSpecializations.IsMultiplicative where
  id_mem _ _ _ h := ⟨_, _, h, rfl, rfl⟩
  comp_mem f g hf hg := by
    intro z z' h
    obtain ⟨y, y', hy, rfl, rfl⟩ := hg h
    obtain ⟨x, x', hx, rfl, rfl⟩ := hf hy
    exact ⟨x, x', hx, rfl, rfl⟩

/-- A test from a local domain lifts after an injective local map to a valuation
domain exactly when the generic-to-closed specialization lifts in the base change.
This is the scheme analogue of `TauCeti.exists_lift_iff_exists_isPrime_le`. -/
theorem exists_lift_iff_exists_specializes (f : X ⟶ Y)
    {V : Type u} [CommRing V] [IsDomain V] [IsLocalRing V] (a : Spec (.of V) ⟶ Y) :
    (∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (e : V →+* W) (b : Spec (.of W) ⟶ X), Function.Injective e ∧ IsLocalHom e ∧
        b ≫ f = Spec.map (CommRingCat.ofHom e) ≫ a) ↔
      ∃ x y : ↥(pullback a f), x ⤳ y ∧ pullback.fst a f x = (⊥ : PrimeSpectrum V) ∧
        pullback.fst a f y = closedPoint V := by
  constructor
  · rintro ⟨W, _, _, _, e, b, hinj, hloc, hb⟩
    let φ := CommRingCat.ofHom e
    let l := pullback.lift (Spec.map φ) b hb.symm
    have hl : l ≫ pullback.fst a f = Spec.map φ := pullback.lift_fst _ _ _
    refine ⟨_, _, (specializes_closedPoint (⊥ : PrimeSpectrum W)).map l.continuous, ?_, ?_⟩
    · erw [← Scheme.Hom.comp_apply l, hl, (Spec.map_bot_eq_bot_iff φ).mpr hinj]
    · erw [← Scheme.Hom.comp_apply l, hl, Spec.map_apply, comap_closedPoint e]
  · rintro ⟨x, y, hxy, hx, hy⟩
    obtain ⟨W, _, _, _, b, hb, hb'⟩ := hxy.exists_valuationRing
    obtain ⟨e, he⟩ := Spec.map_surjective (b ≫ pullback.fst a f)
    refine ⟨W, inferInstance, inferInstance, inferInstance, e.hom, b ≫ pullback.snd a f,
      (Spec.map_bot_eq_bot_iff e).mp ?_, (isLocalHom_iff_comap_closedPoint e.hom).mpr ?_, ?_⟩
    · erw [he, Scheme.Hom.comp_apply, hb, hx]
    · erw [← Spec.map_apply e, he, Scheme.Hom.comp_apply, hb', hy]
    · rw [CommRingCat.ofHom_hom, he, Category.assoc, Category.assoc, pullback.condition]

/-- **Valuative criterion for universal specialization lifting.** A morphism lifts
specialization pairs after every base change iff every valuation test lifts along the
morphism after an injective local extension of valuation domains. -/
theorem universally_liftsSpecializations_iff (f : X ⟶ Y) :
    liftsSpecializations.universally f ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (a : Spec (.of V) ⟶ Y),
        ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
          (e : V →+* W) (b : Spec (.of W) ⟶ X), Function.Injective e ∧ IsLocalHom e ∧
            b ≫ f = Spec.map (CommRingCat.ofHom e) ≫ a := by
  constructor
  · intro hf V _ _ _ a
    apply (exists_lift_iff_exists_specializes f a).mpr
    exact hf _ _ _ (.of_hasPullback a f) (specializes_closedPoint (⊥ : PrimeSpectrum V))
  · intro hf X' Y' i g f' sq y y' h
    obtain ⟨V, _, _, _, a, ha, ha'⟩ := h.exists_valuationRing
    obtain ⟨x, x', hx, hx₁, hx₂⟩ :=
      (exists_lift_iff_exists_specializes f (a ≫ g)).mp (hf V (a ≫ g))
    -- Project the lifted pair over Spec V to the given base change.
    obtain ⟨l, hl, -⟩ := sq.exists_lift (pullback.fst (a ≫ g) f ≫ a) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
    refine ⟨l x, l x', hx.map l.continuous, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, hl, Scheme.Hom.comp_apply, hx₁, ha]
    · rw [← Scheme.Hom.comp_apply, hl, Scheme.Hom.comp_apply, hx₂, ha']

/-- On affine schemes the universal lifting condition agrees with the ring v-cover test. -/
@[simp]
theorem universally_liftsSpecializations_Spec_map_iff {A B : CommRingCat.{u}} (f : A ⟶ B) :
    liftsSpecializations.universally (Spec.map f) ↔ f.hom.IsVCover := by
  rw [universally_liftsSpecializations_iff, RingHom.isVCover_iff]
  constructor
  · intro h V _ _ _ φ
    obtain ⟨W, _, _, _, e, b, hinj, hloc, hb⟩ := h V (Spec.map (CommRingCat.ofHom φ))
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective b
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at hb
    exact ⟨W, inferInstance, inferInstance, inferInstance, e, ψ.hom, hinj, hloc,
      congrArg CommRingCat.Hom.hom hb⟩
  · intro h V _ _ _ a
    obtain ⟨φ, rfl⟩ := Spec.map_surjective a
    obtain ⟨W, _, _, _, e, ψ, hinj, hloc, hψ⟩ := h V φ.hom
    refine ⟨W, inferInstance, inferInstance, inferInstance, e, Spec.map (CommRingCat.ofHom ψ),
      hinj, hloc, ?_⟩
    rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
    exact CommRingCat.hom_ext hψ

/-- Universal lifting of specialization pairs descends to the last factor of a composite. -/
theorem universally_liftsSpecializations_of_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : liftsSpecializations.universally (f ≫ g)) : liftsSpecializations.universally g := by
  rw [universally_liftsSpecializations_iff] at h ⊢
  intro V _ _ _ a
  obtain ⟨W, _, _, _, e, b, hinj, hloc, hb⟩ := h V a
  exact ⟨W, inferInstance, inferInstance, inferInstance, e, b ≫ f, hinj, hloc,
    (Category.assoc _ _ _).trans hb⟩

/-- Flat surjections lift specialization pairs universally by lifting generalizations. -/
theorem universally_liftsSpecializations_of_flat (f : X ⟶ Y) [Flat f] [Surjective f] :
    liftsSpecializations.universally f := by
  intro X' Y' i g f' sq y y' h
  have : Flat f' := MorphismProperty.of_isPullback sq.flip ‹Flat f›
  have : Surjective f' := MorphismProperty.of_isPullback sq.flip ‹Surjective f›
  obtain ⟨x', rfl⟩ := f'.surjective y'
  obtain ⟨x, hx, he⟩ := Flat.generalizingMap f' h
  exact ⟨x, x', hx, he, rfl⟩

instance : liftsSpecializations.universally.IsMultiplicative where
  id_mem _ := universally_liftsSpecializations_of_flat _
  comp_mem _ _ hf hg := liftsSpecializations.universally.comp_mem _ _ hf hg

/-- Universally closed surjections, in particular proper surjections, lift specialization
pairs universally. -/
theorem universally_liftsSpecializations_of_universallyClosed (f : X ⟶ Y)
    [UniversallyClosed f] [Surjective f] : liftsSpecializations.universally f := by
  intro X' Y' i g f' sq y y' h
  have : UniversallyClosed f' := MorphismProperty.of_isPullback sq.flip ‹UniversallyClosed f›
  have : Surjective f' := MorphismProperty.of_isPullback sq.flip ‹Surjective f›
  obtain ⟨x, rfl⟩ := f'.surjective y
  obtain ⟨x', hx, he⟩ := f'.isClosedMap.specializingMap h
  exact ⟨x, x', hx, rfl, he⟩

/-- A subtrusive morphism lifts specialization pairs and is a quotient map for the
constructible topologies. -/
@[mk_iff]
structure IsSubtrusive (f : X ⟶ Y) : Prop where
  /-- Every specialization in the target has a lift. -/
  lifts : liftsSpecializations f
  /-- The topology on the target is the quotient in the constructible topology. -/
  quotient : Topology.IsQuotientMap
    (WithTopology.toTopology (constructibleTopology Y) ∘ f ∘ WithTopology.ofTopology :
      WithConstructibleTopology X → WithConstructibleTopology Y)

/-- For a quasi-compact map with qcqs source, lifting specializations suffices for
subtrusiveness. -/
theorem isSubtrusive_iff_liftsSpecializations [CompactSpace X] [QuasiSeparatedSpace X]
    (f : X ⟶ Y) [QuasiCompact f] : IsSubtrusive f ↔ liftsSpecializations f := by
  refine ⟨IsSubtrusive.lifts, fun hf ↦ ⟨hf, ?_⟩⟩
  exact .of_surjective_continuous
    ((WithTopology.toTopology_surjective _).comp
      (hf.surjective.comp (WithTopology.ofTopology_surjective _)))
    f.isSpectralMap.continuous_withConstructibleTopology

/-- For a qcqs morphism, universal lifting of specialization pairs is exactly
subtrusiveness after every base change by a qcqs scheme. -/
theorem universally_liftsSpecializations_iff_forall_isSubtrusive (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    liftsSpecializations.universally f ↔
      ∀ (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T] (g : T ⟶ Y),
        IsSubtrusive (pullback.fst g f) := by
  constructor
  · intro hf T _ _ g
    have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f)
    exact (isSubtrusive_iff_liftsSpecializations _).mpr (hf _ _ _ (.of_hasPullback g f))
  · intro h
    rw [universally_liftsSpecializations_iff]
    intro V _ _ _ a
    exact (exists_lift_iff_exists_specializes f a).mpr
      ((h _ a).lifts (specializes_closedPoint (⊥ : PrimeSpectrum V)))

/-- A quasi-compact morphism lifting specialization pairs is a quotient map for the
Zariski topology. No quasi-separatedness is required. -/
theorem liftsSpecializations.isQuotientMap {f : X ⟶ Y} [QuasiCompact f]
    (hf : liftsSpecializations f) : Topology.IsQuotientMap f := by
  have : Surjective f := ⟨hf.surjective⟩
  rw [Topology.isQuotientMap_iff_isClosed]
  refine ⟨hf.surjective, fun s ↦ ⟨fun hs ↦ hs.preimage f.continuous, fun hs ↦ ?_⟩⟩
  have hsp : StableUnderSpecialization s := by
    intro y y' h hy
    obtain ⟨x, x', hx, rfl, rfl⟩ := hf h
    exact hs.stableUnderSpecialization hx hy
  -- Check closedness on affine opens. As in Mathlib's isClosedMap_iff_specializingMap,
  -- a surjection from an affine scheme avoids any separation assumption on the source.
  rw [← isOpen_compl_iff, Y.affineCover.isOpenCover_opensRange.isOpen_iff_inter]
  intro i
  rw [Scheme.Hom.coe_opensRange, ← Set.image_preimage_eq_inter_range]
  apply (Y.affineCover.f i).isOpenEmbedding.isOpenMap
  rw [Set.preimage_compl, isOpen_compl_iff]
  let g := Y.affineCover.f i
  obtain ⟨R, p, hp⟩ := compactSpace_iff_exists.mp
    (inferInstance : CompactSpace ↥(pullback g f))
  have hpre : IsClosed ((p ≫ pullback.fst g f) ⁻¹' (g ⁻¹' s)) := by
    have he : (p ≫ pullback.fst g f) ⁻¹' (g ⁻¹' s) =
        (p ≫ pullback.snd g f) ⁻¹' (f ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, ← Scheme.Hom.comp_apply, Category.assoc, pullback.condition]
    rw [he]
    exact hs.preimage (Scheme.Hom.continuous _)
  have hsurj : Function.Surjective (p ≫ pullback.fst g f) :=
    (pullback.fst g f).surjective.comp hp
  have hpc := hpre.isProConstructible.image (p ≫ pullback.fst g f).isSpectralMap
  rw [Set.image_preimage_eq _ hsurj] at hpc
  exact hpc.isClosed_iff_stableUnderSpecialization.mpr (hsp.preimage g.continuous)

/-- Quasi-compact v-covers are universally submersive. -/
theorem universally_isQuotientMap_of_universally_liftsSpecializations {f : X ⟶ Y}
    [QuasiCompact f] (hf : liftsSpecializations.universally f) :
    (topologically @Topology.IsQuotientMap).universally f := by
  intro X' Y' i g f' sq
  have : QuasiCompact f' := MorphismProperty.of_isPullback sq.flip ‹QuasiCompact f›
  exact (hf _ _ _ sq).isQuotientMap

end TauCeti.AlgebraicGeometry
