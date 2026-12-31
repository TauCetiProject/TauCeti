/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.RingTheory.RingHom.VCover
public import TauCeti.Topology.LiftsSpecializationPairs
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

`TauCeti.AlgebraicGeometry.isVCover_iff_universally_liftsSpecializationPairs` equates pair lifting
after arbitrary base change with `TauCeti.AlgebraicGeometry.IsVCover`, the valuative test
using injective local extensions of valuation domains. Over affine schemes it recovers
`RingHom.IsVCover`. The test follows the scheme arc-cover API in
`TauCeti.AlgebraicGeometry.Morphisms.ArcCover` with valuation domains of arbitrary rank.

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

instance : (topologically @LiftsSpecializationPairs).IsMultiplicative where
  id_mem X := by
    simp only [topologically, Scheme.Hom.id_base, TopCat.coe_id]
    exact LiftsSpecializationPairs.id
  toIsStableUnderComposition :=
    topologically_isStableUnderComposition _ fun _ _ hf hg ↦ hg.comp hf

instance : (topologically @LiftsSpecializationPairs).RespectsIso :=
  topologically_respectsIso _ (fun e ↦ e.isOpenEmbedding.generalizingMap.liftsSpecializationPairs
    e.surjective) fun _ _ hf hg ↦ hg.comp hf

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

/-- A morphism is a *v-cover* if every map from the spectrum of a valuation domain lifts
after an injective local extension of valuation domains. Both domains have the universe
of the schemes. No rank or quasi-compactness assumption is imposed. -/
@[mk_iff]
class IsVCover (f : X ⟶ Y) : Prop where
  /-- Lift a valuation test after extending the valuation domain. -/
  exists_lift (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (a : Spec (.of V) ⟶ Y) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (e : V →+* W) (b : Spec (.of W) ⟶ X), Function.Injective e ∧ IsLocalHom e ∧
        b ≫ f = Spec.map (CommRingCat.ofHom e) ≫ a

/-- **Valuative criterion for universal specialization lifting.** A morphism is a v-cover
iff it lifts specialization pairs after every base change. -/
theorem isVCover_iff_universally_liftsSpecializationPairs (f : X ⟶ Y) :
    IsVCover f ↔ (topologically @LiftsSpecializationPairs).universally f := by
  constructor
  · intro hf X' Y' i g f' sq
    apply liftsSpecializationPairs_iff.mpr
    intro y y' h
    obtain ⟨V, _, _, _, a, ha, ha'⟩ := h.exists_valuationRing
    obtain ⟨x, x', hx, hx₁, hx₂⟩ :=
      (exists_lift_iff_exists_specializes f (a ≫ g)).mp (hf.exists_lift V (a ≫ g))
    -- Project the lifted pair over Spec V to the given base change.
    obtain ⟨l, hl, -⟩ := sq.exists_lift (pullback.fst (a ≫ g) f ≫ a) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
    refine ⟨l x, l x', hx.map l.continuous, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, hl, Scheme.Hom.comp_apply, hx₁, ha]
    · rw [← Scheme.Hom.comp_apply, hl, Scheme.Hom.comp_apply, hx₂, ha']
  · intro hf
    refine ⟨fun V _ _ _ a ↦ (exists_lift_iff_exists_specializes f a).mpr ?_⟩
    exact liftsSpecializationPairs_iff.mp (hf _ _ _ (.of_hasPullback a f))
      (specializes_closedPoint (⊥ : PrimeSpectrum V))

/-- On affine schemes the scheme and ring v-cover tests agree. -/
@[simp]
theorem isVCover_SpecMap_iff {A B : CommRingCat.{u}} (f : A ⟶ B) :
    IsVCover (Spec.map f) ↔ f.hom.IsVCover := by
  rw [isVCover_iff, RingHom.isVCover_iff]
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

namespace IsVCover

/-- If a composite is a v-cover, so is its last factor. -/
theorem of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [h : IsVCover (f ≫ g)] : IsVCover g := by
  refine ⟨fun V _ _ _ a ↦ ?_⟩
  obtain ⟨W, _, _, _, e, b, hinj, hloc, hb⟩ := h.exists_lift V a
  exact ⟨W, inferInstance, inferInstance, inferInstance, e, b ≫ f, hinj, hloc,
    (Category.assoc _ _ _).trans hb⟩

/-- Universally generalizing surjections are v-covers. -/
theorem of_universally_generalizingMap {f : X ⟶ Y}
    [Surjective f] (hf : (topologically @GeneralizingMap).universally f) :
    IsVCover f := by
  rw [isVCover_iff_universally_liftsSpecializationPairs]
  intro X' Y' i g f' sq
  have : Surjective f' := MorphismProperty.of_isPullback sq.flip ‹Surjective f›
  exact GeneralizingMap.liftsSpecializationPairs (hf _ _ _ sq) f'.surjective

/-- Universally specializing surjections are v-covers. -/
theorem of_universally_specializingMap {f : X ⟶ Y}
    [Surjective f] (hf : (topologically @SpecializingMap).universally f) :
    IsVCover f := by
  rw [isVCover_iff_universally_liftsSpecializationPairs]
  intro X' Y' i g f' sq
  have : Surjective f' := MorphismProperty.of_isPullback sq.flip ‹Surjective f›
  exact SpecializingMap.liftsSpecializationPairs (hf _ _ _ sq) f'.surjective

/-- Flat surjections are v-covers by lifting generalizations. -/
instance (priority := 100) of_flat (f : X ⟶ Y) [Flat f] [Surjective f] : IsVCover f := by
  apply of_universally_generalizingMap
  intro X' Y' i g f' sq
  have : Flat f' := MorphismProperty.of_isPullback sq.flip ‹Flat f›
  exact Flat.generalizingMap f'

/-- Universally closed surjections, in particular proper surjections, are v-covers. -/
instance (priority := 100) of_universallyClosed (f : X ⟶ Y)
    [UniversallyClosed f] [Surjective f] : IsVCover f := by
  apply of_universally_specializingMap
  have h := ‹UniversallyClosed f›
  rw [universallyClosed_eq_universallySpecializing] at h
  exact h.1

/-- Every v-cover lifts specialization pairs. -/
theorem liftsSpecializationPairs (f : X ⟶ Y) [hf : IsVCover f] : LiftsSpecializationPairs f :=
  (topologically @LiftsSpecializationPairs).universally_le _
    ((isVCover_iff_universally_liftsSpecializationPairs f).mp hf)

/-- Every v-cover is surjective. -/
instance (priority := 100) surjective (f : X ⟶ Y) [IsVCover f] : Surjective f :=
  ⟨(liftsSpecializationPairs f).surjective⟩

/-- V-covers as a morphism property, expressed by universal specialization lifting. -/
theorem eq_universally_liftsSpecializationPairs :
    @IsVCover.{u} = (topologically @LiftsSpecializationPairs).universally :=
  MorphismProperty.ext _ _ fun _ _ f ↦ isVCover_iff_universally_liftsSpecializationPairs f

instance : MorphismProperty.IsStableUnderComposition @IsVCover.{u} := by
  rw [eq_universally_liftsSpecializationPairs]
  infer_instance

instance : MorphismProperty.IsMultiplicative @IsVCover.{u} where
  id_mem X := of_flat (𝟙 X)

/-- V-covers compose. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [hf : IsVCover f] [hg : IsVCover g] :
    IsVCover (f ≫ g) :=
  MorphismProperty.comp_mem _ _ _ hf hg

instance : MorphismProperty.IsStableUnderBaseChange @IsVCover.{u} := by
  rw [eq_universally_liftsSpecializationPairs]
  infer_instance

instance : MorphismProperty.RespectsIso @IsVCover.{u} := by
  rw [eq_universally_liftsSpecializationPairs]
  infer_instance

/-- Base change of a v-cover along the first map is a v-cover. -/
instance pullback_fst (f : X ⟶ Z) (g : Y ⟶ Z) [hg : IsVCover g] :
    IsVCover (pullback.fst f g) :=
  MorphismProperty.of_isPullback (IsPullback.of_hasPullback f g).flip hg

/-- Base change of a v-cover along the second map is a v-cover. -/
instance pullback_snd (f : X ⟶ Z) (g : Y ⟶ Z) [hf : IsVCover f] :
    IsVCover (pullback.snd f g) :=
  MorphismProperty.of_isPullback (.of_hasPullback f g) hf

end IsVCover

section QuasiSeparated

/-- A subtrusive morphism lifts specialization pairs and is a quotient map for the
constructible topologies. Quasi-separatedness ensures that the topology generated by
quasi-compact opens and their complements agrees with the one defined on affine charts. -/
@[mk_iff]
structure IsSubtrusive [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] (f : X ⟶ Y) : Prop where
  /-- Every specialization in the target has a lift. -/
  liftsSpecializationPairs : LiftsSpecializationPairs f
  /-- The topology on the target is the quotient in the constructible topology. -/
  isQuotientMap_withConstructibleTopology : Topology.IsQuotientMap
    (WithTopology.toTopology (constructibleTopology Y) ∘ f ∘ WithTopology.ofTopology :
      WithConstructibleTopology X → WithConstructibleTopology Y)

variable [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y] [QuasiSeparatedSpace Z]

/-- The identity is subtrusive. -/
@[simp]
theorem IsSubtrusive.id : IsSubtrusive (𝟙 X) := by
  refine ⟨(topologically @LiftsSpecializationPairs).id_mem X, ?_⟩
  simp only [Scheme.Hom.id_base, TopCat.coe_id, Function.comp_def, id_eq,
    WithTopology.toTopology_ofTopology]
  exact .id

/-- Subtrusive morphisms compose. -/
theorem IsSubtrusive.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsSubtrusive f)
    (hg : IsSubtrusive g) : IsSubtrusive (f ≫ g) := by
  refine ⟨(topologically @LiftsSpecializationPairs).comp_mem f g
    hf.liftsSpecializationPairs hg.liftsSpecializationPairs, ?_⟩
  simpa only [Function.comp_def, Scheme.Hom.comp_apply, WithTopology.ofTopology_toTopology]
    using hg.isQuotientMap_withConstructibleTopology.comp hf.isQuotientMap_withConstructibleTopology

/-- An isomorphism is subtrusive since its inverse is also constructibly continuous. -/
theorem IsSubtrusive.of_isIso (f : X ⟶ Y) [IsIso f] : IsSubtrusive f := by
  refine ⟨(Flat.generalizingMap f).liftsSpecializationPairs f.surjective,
    .of_inverse (inv f).isSpectralMap.continuous_withConstructibleTopology
      f.isSpectralMap.continuous_withConstructibleTopology ?_⟩
  intro y
  simp only [Function.comp_apply]
  rw [WithTopology.ofTopology_toTopology, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id,
    Scheme.Hom.id_base, TopCat.coe_id,
    id_eq, WithTopology.toTopology_ofTopology]

/-- For a map from a qcqs scheme to a quasi-separated scheme, lifting specialization
pairs suffices for subtrusiveness. -/
theorem isSubtrusive_iff_liftsSpecializationPairs [CompactSpace X]
    (f : X ⟶ Y) : IsSubtrusive f ↔ LiftsSpecializationPairs f := by
  refine ⟨IsSubtrusive.liftsSpecializationPairs, fun hf ↦ ⟨hf, ?_⟩⟩
  exact .of_surjective_continuous
    ((WithTopology.toTopology_surjective _).comp
      (hf.surjective.comp (WithTopology.ofTopology_surjective _)))
    f.isSpectralMap.continuous_withConstructibleTopology

end QuasiSeparated

/-- A qcqs morphism is a v-cover iff it is subtrusive after every base change by a
qcqs scheme. -/
theorem isVCover_iff_forall_isSubtrusive (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    IsVCover f ↔
      ∀ (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T] (g : T ⟶ Y),
        letI := quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f)
        IsSubtrusive (pullback.fst g f) := by
  constructor
  · intro hf T _ _ g
    have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f)
    exact (isSubtrusive_iff_liftsSpecializationPairs _).mpr (IsVCover.liftsSpecializationPairs _)
  · intro h
    refine ⟨fun V _ _ _ a ↦ ?_⟩
    have := quasiSeparatedSpace_of_quasiSeparated (pullback.fst a f)
    exact (exists_lift_iff_exists_specializes f a).mpr
      (liftsSpecializationPairs_iff.mp (h _ a).liftsSpecializationPairs
        (specializes_closedPoint (⊥ : PrimeSpectrum V)))

/-- A quasi-compact morphism lifting specialization pairs is a quotient map for the
Zariski topology. No quasi-separatedness is required. -/
theorem _root_.TauCeti.LiftsSpecializationPairs.isQuotientMap {f : X ⟶ Y} [QuasiCompact f]
    (hf : LiftsSpecializationPairs f) : Topology.IsQuotientMap f := by
  have : Surjective f := ⟨hf.surjective⟩
  rw [Topology.isQuotientMap_iff_isClosed]
  refine ⟨hf.surjective, fun s ↦ ⟨fun hs ↦ hs.preimage f.continuous, fun hs ↦ ?_⟩⟩
  have hsp : StableUnderSpecialization s := by
    intro y y' h hy
    obtain ⟨x, x', hx, rfl, rfl⟩ := liftsSpecializationPairs_iff.mp hf h
    exact hs.stableUnderSpecialization hx hy
  -- Check closedness on affine opens. As in Mathlib's isClosedMap_iff_specializingMap,
  -- a surjection from an affine scheme avoids any separation assumption on the source.
  refine f.isClosed_of_isClosed_preimage_of_openCover Y.affineCover hs fun i hi ↦ ?_
  let g := Y.affineCover.f i
  obtain ⟨R, p, hp⟩ := compactSpace_iff_exists.mp
    (inferInstance : CompactSpace ↥(pullback g f))
  have hpre : IsClosed ((p ≫ pullback.fst g f) ⁻¹' (g ⁻¹' s)) := hi.preimage p.continuous
  have hsurj : Function.Surjective (p ≫ pullback.fst g f) :=
    (pullback.fst g f).surjective.comp hp
  exact (p ≫ pullback.fst g f).isSpectralMap.isClosed_of_isClosed_preimage hsurj hpre
    (hsp.preimage g.continuous)

/-- A quasi-compact v-cover is a quotient map for the Zariski topology. -/
theorem IsVCover.isQuotientMap (f : X ⟶ Y) [QuasiCompact f] [IsVCover f] :
    Topology.IsQuotientMap f :=
  (IsVCover.liftsSpecializationPairs f).isQuotientMap

/-- Quasi-compact v-covers are universally submersive. -/
theorem IsVCover.universally_isQuotientMap (f : X ⟶ Y) [QuasiCompact f] [IsVCover f] :
    (topologically @Topology.IsQuotientMap).universally f := by
  intro X' Y' i g f' sq
  have : QuasiCompact f' := MorphismProperty.of_isPullback sq.flip ‹QuasiCompact f›
  have : IsVCover f' := MorphismProperty.of_isPullback sq.flip ‹IsVCover f›
  exact IsVCover.isQuotientMap f'

end TauCeti.AlgebraicGeometry
