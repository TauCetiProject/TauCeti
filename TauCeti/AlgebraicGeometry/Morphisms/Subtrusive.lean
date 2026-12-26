/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.RingTheory.RingHom.VCover
public import TauCeti.Topology.LiftsSpecializations
public import TauCeti.Topology.Spectral.ProConstructible
import Mathlib.Topology.WithTopology
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
import TauCeti.AlgebraicGeometry.ValuativeCriterion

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

namespace TauCeti.AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

instance : (topologically @LiftsSpecializations).IsMultiplicative where
  id_mem _ := LiftsSpecializations.id
  comp_mem f g hf hg := LiftsSpecializations.comp (f := f) (g := g) hg hf

instance : (topologically @LiftsSpecializations).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦
    (Flat.generalizingMap f).liftsSpecializations f.surjective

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
    have hl (w : Spec (.of W)) : pullback.fst a f (l w) = Spec.map φ w := by
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
    refine ⟨_, _, (specializes_closedPoint (⊥ : PrimeSpectrum W)).map l.continuous, ?_, ?_⟩
    · exact (hl _).trans ((Spec.map_bot_eq_bot_iff φ).mpr hinj)
    · have : IsLocalHom φ.hom := hloc
      exact (hl _).trans (Spec_closedPoint (f := φ))
  · rintro ⟨x, y, hxy, hx, hy⟩
    obtain ⟨W, _, _, _, b, hb, hb'⟩ := hxy.exists_valuationRing
    obtain ⟨e, he⟩ := Spec.map_surjective (b ≫ pullback.fst a f)
    have heval (w : Spec (.of W)) : Spec.map e w = pullback.fst a f (b w) := by
      rw [he, Scheme.Hom.comp_apply]
    refine ⟨W, inferInstance, inferInstance, inferInstance, e.hom, b ≫ pullback.snd a f,
      (Spec.map_bot_eq_bot_iff e).mp ?_, (isLocalHom_iff_comap_closedPoint e.hom).mpr ?_, ?_⟩
    · exact (heval _).trans ((congrArg (pullback.fst a f) hb).trans hx)
    · exact (heval (closedPoint W)).trans ((congrArg (pullback.fst a f) hb').trans hy)
    · rw [CommRingCat.ofHom_hom, he, Category.assoc, Category.assoc, pullback.condition]

/-- **Valuative criterion for universal specialization lifting.** A morphism lifts
specialization pairs after every base change iff every valuation test lifts along the
morphism after an injective local extension of valuation domains. -/
theorem universally_liftsSpecializations_iff (f : X ⟶ Y) :
    (topologically @LiftsSpecializations).universally f ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (a : Spec (.of V) ⟶ Y),
        ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
          (e : V →+* W) (b : Spec (.of W) ⟶ X), Function.Injective e ∧ IsLocalHom e ∧
            b ≫ f = Spec.map (CommRingCat.ofHom e) ≫ a := by
  constructor
  · intro hf V _ _ _ a
    apply (exists_lift_iff_exists_specializes f a).mpr
    exact liftsSpecializations_iff.mp (hf _ _ _ (.of_hasPullback a f))
      (specializes_closedPoint (⊥ : PrimeSpectrum V))
  · intro hf X' Y' i g f' sq
    apply liftsSpecializations_iff.mpr
    intro y y' h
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
theorem universally_liftsSpecializations_SpecMap_iff {A B : CommRingCat.{u}} (f : A ⟶ B) :
    (topologically @LiftsSpecializations).universally (Spec.map f) ↔ f.hom.IsVCover := by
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
    (h : (topologically @LiftsSpecializations).universally (f ≫ g)) :
    (topologically @LiftsSpecializations).universally g := by
  rw [universally_liftsSpecializations_iff] at h ⊢
  intro V _ _ _ a
  obtain ⟨W, _, _, _, e, b, hinj, hloc, hb⟩ := h V a
  exact ⟨W, inferInstance, inferInstance, inferInstance, e, b ≫ f, hinj, hloc,
    (Category.assoc _ _ _).trans hb⟩

/-- Universally generalizing surjections lift specialization pairs universally. -/
theorem universally_liftsSpecializations_of_universally_generalizingMap {f : X ⟶ Y}
    [Surjective f] (hf : (topologically @GeneralizingMap).universally f) :
    (topologically @LiftsSpecializations).universally f := by
  intro X' Y' i g f' sq
  have : Surjective f' := MorphismProperty.of_isPullback sq.flip ‹Surjective f›
  exact GeneralizingMap.liftsSpecializations (hf _ _ _ sq) f'.surjective

/-- Universally specializing surjections lift specialization pairs universally. -/
theorem universally_liftsSpecializations_of_universally_specializingMap {f : X ⟶ Y}
    [Surjective f] (hf : (topologically @SpecializingMap).universally f) :
    (topologically @LiftsSpecializations).universally f := by
  intro X' Y' i g f' sq
  have : Surjective f' := MorphismProperty.of_isPullback sq.flip ‹Surjective f›
  exact SpecializingMap.liftsSpecializations (hf _ _ _ sq) f'.surjective

/-- Flat surjections lift specialization pairs universally by lifting generalizations. -/
theorem universally_liftsSpecializations_of_flat (f : X ⟶ Y) [Flat f] [Surjective f] :
    (topologically @LiftsSpecializations).universally f := by
  apply universally_liftsSpecializations_of_universally_generalizingMap
  intro X' Y' i g f' sq
  have : Flat f' := MorphismProperty.of_isPullback sq.flip ‹Flat f›
  exact Flat.generalizingMap f'

instance : (topologically @LiftsSpecializations).universally.IsMultiplicative where
  id_mem _ := universally_liftsSpecializations_of_flat _
  comp_mem _ _ hf hg := (topologically @LiftsSpecializations).universally.comp_mem _ _ hf hg

/-- Universally closed surjections, in particular proper surjections, lift specialization
pairs universally. -/
theorem universally_liftsSpecializations_of_universallyClosed (f : X ⟶ Y)
    [UniversallyClosed f] [Surjective f] :
    (topologically @LiftsSpecializations).universally f := by
  apply universally_liftsSpecializations_of_universally_specializingMap
  have h := ‹UniversallyClosed f›
  rw [universallyClosed_eq_universallySpecializing] at h
  exact h.1

section QuasiSeparated

/-- A subtrusive morphism lifts specialization pairs and is a quotient map for the
constructible topologies. Quasi-separatedness ensures that the topology generated by
quasi-compact opens and their complements agrees with the one defined on affine charts. -/
@[mk_iff]
structure IsSubtrusive [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] (f : X ⟶ Y) : Prop where
  /-- Every specialization in the target has a lift. -/
  liftsSpecializations : LiftsSpecializations f
  /-- The topology on the target is the quotient in the constructible topology. -/
  isQuotientMap_withConstructibleTopology : Topology.IsQuotientMap
    (WithTopology.toTopology (constructibleTopology Y) ∘ f ∘ WithTopology.ofTopology :
      WithConstructibleTopology X → WithConstructibleTopology Y)

variable [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] [QuasiSeparatedSpace Z]

/-- The identity is subtrusive. -/
@[simp]
theorem IsSubtrusive.id : IsSubtrusive (𝟙 X) :=
  ⟨LiftsSpecializations.id, .id⟩

/-- Subtrusive morphisms compose. -/
theorem IsSubtrusive.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsSubtrusive f)
    (hg : IsSubtrusive g) : IsSubtrusive (f ≫ g) :=
  ⟨hg.liftsSpecializations.comp hf.liftsSpecializations,
    hg.isQuotientMap_withConstructibleTopology.comp hf.isQuotientMap_withConstructibleTopology⟩

/-- An isomorphism is subtrusive since its inverse is also constructibly continuous. -/
theorem IsSubtrusive.of_isIso (f : X ⟶ Y) [IsIso f] : IsSubtrusive f :=
  ⟨(Flat.generalizingMap f).liftsSpecializations f.surjective,
    .of_inverse (inv f).isSpectralMap.continuous_withConstructibleTopology
      f.isSpectralMap.continuous_withConstructibleTopology
      (fun y ↦ congrArg (WithTopology.toTopology _)
        (Scheme.inv_hom_apply (asIso f) (WithTopology.ofTopology y)))⟩

/-- For a quasi-compact map from a qcqs scheme to a quasi-separated scheme, lifting
specializations suffices for subtrusiveness. -/
theorem isSubtrusive_iff_liftsSpecializations [CompactSpace X]
    (f : X ⟶ Y) [QuasiCompact f] : IsSubtrusive f ↔ LiftsSpecializations f := by
  refine ⟨IsSubtrusive.liftsSpecializations, fun hf ↦ ⟨hf, ?_⟩⟩
  exact .of_surjective_continuous
    ((WithTopology.toTopology_surjective _).comp
      (hf.surjective.comp (WithTopology.ofTopology_surjective _)))
    f.isSpectralMap.continuous_withConstructibleTopology

end QuasiSeparated

/-- For a qcqs morphism, universal lifting of specialization pairs is exactly
subtrusiveness after every base change by a qcqs scheme. -/
theorem universally_liftsSpecializations_iff_forall_isSubtrusive (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    (topologically @LiftsSpecializations).universally f ↔
      ∀ (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T] (g : T ⟶ Y),
        letI := quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f)
        IsSubtrusive (pullback.fst g f) := by
  constructor
  · intro hf T _ _ g
    have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f)
    exact (isSubtrusive_iff_liftsSpecializations _).mpr (hf _ _ _ (.of_hasPullback g f))
  · intro h
    rw [universally_liftsSpecializations_iff]
    intro V _ _ _ a
    have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst a f)
    exact (exists_lift_iff_exists_specializes f a).mpr
      (liftsSpecializations_iff.mp (h _ a).liftsSpecializations
        (specializes_closedPoint (⊥ : PrimeSpectrum V)))

/-- A quasi-compact morphism lifting specialization pairs is a quotient map for the
Zariski topology. No quasi-separatedness is required. -/
theorem _root_.TauCeti.LiftsSpecializations.isQuotientMap {f : X ⟶ Y} [QuasiCompact f]
    (hf : LiftsSpecializations f) : Topology.IsQuotientMap f := by
  have : Surjective f := ⟨hf.surjective⟩
  rw [Topology.isQuotientMap_iff_isClosed]
  refine ⟨hf.surjective, fun s ↦ ⟨fun hs ↦ hs.preimage f.continuous, fun hs ↦ ?_⟩⟩
  have hsp : StableUnderSpecialization s := by
    intro y y' h hy
    obtain ⟨x, x', hx, rfl, rfl⟩ := liftsSpecializations_iff.mp hf h
    exact hs.stableUnderSpecialization hx hy
  -- Check closedness on affine opens. As in Mathlib's isClosedMap_iff_specializingMap,
  -- a surjection from an affine scheme avoids any separation assumption on the source.
  refine f.isClosed_of_openCover Y.affineCover hs fun i hi ↦ ?_
  let g := Y.affineCover.f i
  obtain ⟨R, p, hp⟩ := compactSpace_iff_exists.mp
    (inferInstance : CompactSpace ↥(pullback g f))
  have hpre : IsClosed ((p ≫ pullback.fst g f) ⁻¹' (g ⁻¹' s)) := hi.preimage p.continuous
  have hsurj : Function.Surjective (p ≫ pullback.fst g f) :=
    (pullback.fst g f).surjective.comp hp
  have hpc := hpre.isProConstructible.image (p ≫ pullback.fst g f).isSpectralMap
  rw [Set.image_preimage_eq _ hsurj] at hpc
  exact hpc.isClosed_iff_stableUnderSpecialization.mpr (hsp.preimage g.continuous)

/-- Quasi-compact v-covers are universally submersive. -/
theorem universally_isQuotientMap_of_universally_liftsSpecializations {f : X ⟶ Y}
    [QuasiCompact f] (hf : (topologically @LiftsSpecializations).universally f) :
    (topologically @Topology.IsQuotientMap).universally f := by
  intro X' Y' i g f' sq
  have : QuasiCompact f' := MorphismProperty.of_isPullback sq.flip ‹QuasiCompact f›
  exact LiftsSpecializations.isQuotientMap (hf _ _ _ sq)

end TauCeti.AlgebraicGeometry
