/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.UniversallyInjective.Basic
public import TauCeti.Topology.Sheaves.Homeomorph
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Perfect.IsPRadical.Spectrum
import TauCeti.RingTheory.Spectrum.Prime.Finite

/-!
# Universal homeomorphisms of schemes

A universal homeomorphism is a scheme morphism whose every base change is a homeomorphism on
underlying spaces. Such maps are surjective, universally injective and universally closed.
Conversely, these three properties suffice. Equivalently, a universal homeomorphism is an
integral, universally injective, surjective morphism. It is also the same as an integral morphism
which is geometrically connected
(`TauCeti.AlgebraicGeometry.isUniversalHomeomorphism_iff_isIntegralHom_geometricallyConnected`):
a connected scheme which is integral over a field has only one point. So in the factorization of a
morphism with geometrically connected fibres through an integral morphism, the second map is a
universal homeomorphism as soon as the first one is surjective.

This criterion applies to Frobenius without imposing finiteness or reducedness assumptions. It
also shows that being a universal homeomorphism descends along surjections: if `f ≫ g` is a
universal homeomorphism and `f` is surjective, so is `g`
(`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.of_comp_surjective`). This, and the same
descent for universal closedness, are also instances of `MorphismProperty.HasOfPrecompProperty`.

For a ring map `B → R` with `Spec R → Spec B` a universal homeomorphism and any `B`-algebra `C`,
contraction along `C → R ⊗[B] C` is a homeomorphism of prime spectra
(`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.isHomeomorph_comap_includeRight`).

For a field extension `L / K`, the morphism `Spec L ⟶ Spec K` is always a homeomorphism, and is a
universal homeomorphism exactly when `L / K` is purely inseparable
(`TauCeti.AlgebraicGeometry.isUniversalHomeomorphism_Spec_algebraMap_iff`). In characteristic `p`,
a ring map inducing a universal homeomorphism of spectra is `p`-radical
(`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.isPRadical`).

## References

* [TauCetiProject/TauCeti#18102](https://github.com/TauCetiProject/TauCeti/pull/18102) by
  @sqrt-of-2, whose class construction via `mk_iff`, universally-closed criterion, and
  integrality proof via `isAffineHom_of_isInducing` this module follows.
* The Stacks Project, [Tag 04DD](https://stacks.math.columbia.edu/tag/04DD), universal
  homeomorphisms.
* The Stacks Project, [Tag 04DF](https://stacks.math.columbia.edu/tag/04DF), the integral
  characterization of universal homeomorphisms.
* The Stacks Project, [Tag 0CNF](https://stacks.math.columbia.edu/tag/0CNF), universal
  homeomorphisms in characteristic `p`.
* The Stacks Project, [Tag 01S4](https://stacks.math.columbia.edu/tag/01S4), the field-valued
  criterion for universal injectivity.
-/

public section

open CategoryTheory Limits MorphismProperty AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

/-- A universal homeomorphism is surjective. -/
theorem Surjective.of_universally_isHomeomorph (hf : (topologically @IsHomeomorph).universally f) :
    Surjective f :=
  ⟨(universally_le _ _ hf).surjective⟩

/-- A universal homeomorphism is universally injective. -/
theorem UniversallyInjective.of_universally_isHomeomorph
    (hf : (topologically @IsHomeomorph).universally f) : UniversallyInjective f :=
  ⟨universally_mono (fun _ _ _ ↦ IsHomeomorph.injective) _ hf⟩

/-- A universal homeomorphism is universally closed. -/
theorem UniversallyClosed.of_universally_isHomeomorph
    (hf : (topologically @IsHomeomorph).universally f) : UniversallyClosed f :=
  ⟨universally_mono (fun _ _ _ ↦ IsHomeomorph.isClosedMap) _ hf⟩

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

variable {X Y Z S : Scheme.{u}}

/-- Every base change of a universal homeomorphism is a homeomorphism on underlying spaces. -/
@[mk_iff]
class IsUniversalHomeomorphism (f : X ⟶ Y) : Prop where
  universally_isHomeomorph : (topologically IsHomeomorph).universally f

/-- Universal homeomorphisms are the universal closure of the homeomorphism property. -/
theorem isUniversalHomeomorphism_eq :
    @IsUniversalHomeomorphism.{u} =
      (topologically IsHomeomorph : MorphismProperty Scheme.{u}).universally := by
  ext X Y f
  exact isUniversalHomeomorphism_iff f

instance isUniversalHomeomorphism_respectsIso :
    MorphismProperty.RespectsIso @IsUniversalHomeomorphism.{u} := by
  rw [isUniversalHomeomorphism_eq]
  infer_instance

instance isUniversalHomeomorphism_isStableUnderBaseChange :
    MorphismProperty.IsStableUnderBaseChange @IsUniversalHomeomorphism.{u} := by
  rw [isUniversalHomeomorphism_eq]
  infer_instance

/-- A universal homeomorphism induces a homeomorphism before any base change. -/
theorem IsUniversalHomeomorphism.isHomeomorph
    (f : X ⟶ Y) [IsUniversalHomeomorphism f] : IsHomeomorph f :=
  MorphismProperty.universally_le _ _ IsUniversalHomeomorphism.universally_isHomeomorph

/-- Universal homeomorphisms are surjective on points. -/
instance (f : X ⟶ Y) [IsUniversalHomeomorphism f] : Surjective f :=
  Surjective.of_universally_isHomeomorph IsUniversalHomeomorphism.universally_isHomeomorph

/-- Universal homeomorphisms are universally closed. -/
instance (f : X ⟶ Y) [IsUniversalHomeomorphism f] : UniversallyClosed f :=
  UniversallyClosed.of_universally_isHomeomorph
    IsUniversalHomeomorphism.universally_isHomeomorph

/-- Universal homeomorphisms are universally injective. -/
instance (f : X ⟶ Y) [IsUniversalHomeomorphism f] : UniversallyInjective f :=
  UniversallyInjective.of_universally_isHomeomorph
    IsUniversalHomeomorphism.universally_isHomeomorph

/-- An explicit universal-homeomorphism hypothesis implies surjectivity on points. -/
theorem IsUniversalHomeomorphism.surjective {f : X ⟶ Y}
    (h : IsUniversalHomeomorphism f) : Surjective f :=
  Surjective.of_universally_isHomeomorph h.universally_isHomeomorph

/-- An explicit universal-homeomorphism hypothesis implies universal closedness. -/
theorem IsUniversalHomeomorphism.universallyClosed {f : X ⟶ Y}
    (h : IsUniversalHomeomorphism f) : UniversallyClosed f :=
  UniversallyClosed.of_universally_isHomeomorph h.universally_isHomeomorph

/-- An explicit universal-homeomorphism hypothesis implies universal injectivity. -/
theorem IsUniversalHomeomorphism.universallyInjective {f : X ⟶ Y}
    (h : IsUniversalHomeomorphism f) : UniversallyInjective f :=
  UniversallyInjective.of_universally_isHomeomorph h.universally_isHomeomorph

/-- The second pullback projection is a universal homeomorphism when the first input map is. -/
instance (f : X ⟶ S) (g : Y ⟶ S) [IsUniversalHomeomorphism f] :
    IsUniversalHomeomorphism (pullback.snd f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsUniversalHomeomorphism.{u}) (IsPullback.of_hasPullback f g) inferInstance

/-- The first pullback projection is a universal homeomorphism when the second input map is. -/
instance (f : X ⟶ S) (g : Y ⟶ S) [IsUniversalHomeomorphism g] :
    IsUniversalHomeomorphism (pullback.fst f g) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsUniversalHomeomorphism.{u}) (IsPullback.of_hasPullback f g).flip inferInstance

/-- Universally closed, universally injective, surjective scheme maps are precisely the
universal homeomorphisms. -/
theorem isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective
    (f : X ⟶ Y) :
    IsUniversalHomeomorphism f ↔
      UniversallyClosed f ∧ UniversallyInjective f ∧ Surjective f := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩, ?_⟩
  rintro ⟨hclosed, hinj, hsurj⟩
  constructor
  intro X' Y' i₁ i₂ f' H
  have : UniversallyClosed f' := MorphismProperty.of_isPullback H.flip hclosed
  have : UniversallyInjective f' := MorphismProperty.of_isPullback H.flip hinj
  have : Surjective f' := MorphismProperty.of_isPullback H.flip hsurj
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨f'.continuous, f'.isClosedMap, f'.injective, f'.surjective⟩

/-- Universal homeomorphisms are integral. -/
instance (f : X ⟶ Y) [IsUniversalHomeomorphism f] : IsIntegralHom f := by
  have : IsAffineHom f := isAffineHom_of_isInducing f
    (IsUniversalHomeomorphism.isHomeomorph f).isInducing
    (IsUniversalHomeomorphism.isHomeomorph f).isClosedEmbedding.isClosed_range
  exact IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr
    ⟨inferInstance, inferInstance⟩

/-- Integral, universally injective, surjective scheme maps are precisely the universal
homeomorphisms. -/
theorem isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective
    (f : X ⟶ Y) :
    IsUniversalHomeomorphism f ↔
      IsIntegralHom f ∧ UniversallyInjective f ∧ Surjective f := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance, inferInstance⟩, fun ⟨_, hinj, hsurj⟩ ↦ ?_⟩
  exact (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective f).mpr
    ⟨inferInstance, hinj, hsurj⟩

/-- A connected scheme which is integral over a field, or over any ring of Krull dimension zero, has
only one point. It need not be of finite type over the base. -/
theorem subsingleton_of_isIntegralHom_of_krullDimLE_zero {R : CommRingCat.{u}}
    [Ring.KrullDimLE 0 R] [PreconnectedSpace X] (f : X ⟶ Spec R) [IsIntegralHom f] :
    Subsingleton X := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let e := X.isoSpec.hom.homeomorph
  let _ : Algebra R Γ(X, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom.toAlgebra
  have : Algebra.IsIntegral R Γ(X, ⊤) :=
    algebraMap_isIntegral_iff.mp <| (RingHom.isIntegral_respectsIso.cancel_left_isIso _ _).mpr
      (isIntegral_appTop_of_universallyClosed f)
  have : Ring.KrullDimLE 0 Γ(X, ⊤) := Ring.krullDimLE_iff.mpr <|
    (ringKrullDim_le_of_isIntegral (R := R)).trans (Ring.krullDimLE_iff.mp inferInstance)
  have : PreconnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    e.surjective.denseRange.preconnectedSpace e.continuous
  have := PrimeSpectrum.subsingleton_of_krullDimLE_zero (R := Γ(X, ⊤))
  -- The points of `Spec Γ(X, ⊤)` are by definition those of the prime spectrum.
  exact Function.Injective.subsingleton (β := PrimeSpectrum Γ(X, ⊤)) e.injective

/-- **Universal homeomorphisms are the integral morphisms with geometrically connected fibres.** -/
theorem isUniversalHomeomorphism_iff_isIntegralHom_geometricallyConnected (f : X ⟶ Y) :
    IsUniversalHomeomorphism f ↔ IsIntegralHom f ∧ GeometricallyConnected f := by
  constructor
  · refine fun _ ↦ ⟨inferInstance, ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr
      fun K _ y ↦ ?_⟩⟩
    exact (IsUniversalHomeomorphism.isHomeomorph
      (pullback.snd f y)).homeomorph.connectedSpace_iff.mpr inferInstance
  · rintro ⟨_, _⟩
    refine (isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective f).mpr
      ⟨inferInstance, ⟨fun T Z i₁ i₂ g h ↦ ?_⟩, inferInstance⟩
    have : IsIntegralHom g := MorphismProperty.of_isPullback h.flip ‹_›
    have : GeometricallyConnected g := MorphismProperty.of_isPullback h.flip ‹_›
    -- Two points of `T` with the same image `z` lie in the fibre over `z`, which is one point.
    intro x x' hx
    have : IsIntegralHom (g.fiberToSpecResidueField (g x)) :=
      inferInstanceAs (IsIntegralHom (pullback.snd _ _))
    have := subsingleton_of_isIntegralHom_of_krullDimLE_zero (g.fiberToSpecResidueField (g x))
    exact congr($((g.fiberHomeo (g x)).symm.injective.subsingleton.elim ⟨x, rfl⟩ ⟨x', hx.symm⟩).val)

/-- Being a universal homeomorphism is local on the target. -/
instance isUniversalHomeomorphism_isZariskiLocalAtTarget :
    IsZariskiLocalAtTarget @IsUniversalHomeomorphism.{u} := by
  have : @IsUniversalHomeomorphism.{u} = (@UniversallyClosed.{u} ⊓ @UniversallyInjective.{u} ⊓
      @Surjective.{u} : MorphismProperty Scheme.{u}) := by
    ext X Y f
    exact (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective f).trans
      and_assoc.symm
  rw [this]
  -- Instance search does not find the infimum instance unaided, so the precoverage is given.
  have := MorphismProperty.IsLocalAtTarget.inf (K := Scheme.zariskiPrecoverage)
    @UniversallyClosed.{u} @UniversallyInjective.{u}
  exact MorphismProperty.IsLocalAtTarget.inf (K := Scheme.zariskiPrecoverage) _ _

/-- `Spec.map φ` is a universal homeomorphism iff `φ` is integral, any two ring maps from `S`
into a field that agree on `R` are equal, and `PrimeSpectrum.comap φ.hom` is surjective. -/
theorem IsUniversalHomeomorphism.SpecMap_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    IsUniversalHomeomorphism (Spec.map φ) ↔
      φ.hom.IsIntegral ∧
        (∀ (K : Type u) [Field K], Function.Injective fun g : S →+* K ↦ g.comp φ.hom) ∧
        Function.Surjective (PrimeSpectrum.comap φ.hom) := by
  rw [isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective,
    IsIntegralHom.SpecMap_iff, UniversallyInjective.SpecMap_iff, surjective_iff,
    funext (Spec.map_apply φ)]
  exact Iff.rfl

/-- **Universal homeomorphisms in characteristic `p` are `p`-radical** (Stacks, Tag 0CNF). If
`p = 0` in `R` and `Spec S ⟶ Spec R` is a universal homeomorphism, then every element of `S` has
some `p ^ n`-th power in the image of `R`, and the kernel of `R ⟶ S` is nil. -/
theorem IsUniversalHomeomorphism.isPRadical (p : ℕ) [Fact p.Prime] {R S : CommRingCat.{u}}
    (φ : R ⟶ S) [IsUniversalHomeomorphism (Spec.map φ)] (hR : (p : R) = 0) :
    IsPRadical φ.hom p := by
  obtain ⟨hint, hφ, hsurj⟩ := (IsUniversalHomeomorphism.SpecMap_iff φ).mp ‹_›
  exact .of_surjective_comap_of_injective_comp φ.hom p hR hint hsurj hφ

section Field

variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- For a field extension `L / K`, the morphism `Spec L ⟶ Spec K` is a homeomorphism: both
spaces are points. -/
theorem isHomeomorph_Spec_algebraMap :
    IsHomeomorph (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  convert (Homeomorph.homeomorphOfUnique (Spec (.of L)) (Spec (.of K))).isHomeomorph
  exact Subsingleton.elim _ _

/-- For a field extension `L / K`, the morphism `Spec L ⟶ Spec K` is a universal homeomorphism
iff `L / K` is purely inseparable. -/
theorem isUniversalHomeomorphism_Spec_algebraMap_iff :
    IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap K L))) ↔
      IsPurelyInseparable K L := by
  rw [isUniversalHomeomorphism_iff_isIntegralHom_universallyInjective_surjective,
    UniversallyInjective.SpecMap_iff, CommRingCat.hom_ofHom]
  refine ⟨fun ⟨_, h, _⟩ ↦ ?_, fun _ ↦ ⟨?_, fun M _ ↦
    IsPurelyInseparable.injective_comp_algebraMap K L M,
    ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩⟩⟩
  · have : Nonempty (L →+* AlgebraicClosure L) := ⟨algebraMap _ _⟩
    exact IsPurelyInseparable.of_injective_comp_algebraMap K L (AlgebraicClosure L) (h _)
  · rw [IsIntegralHom.SpecMap_iff, CommRingCat.hom_ofHom]
    exact fun x ↦ Algebra.IsIntegral.isIntegral x

/-- For a purely inseparable field extension `L / K`, the morphism `Spec L ⟶ Spec K` is a universal
homeomorphism. -/
instance isUniversalHomeomorphism_Spec_algebraMap_of_isPurelyInseparable
    [IsPurelyInseparable K L] :
    IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
  (isUniversalHomeomorphism_Spec_algebraMap_iff K L).mpr ‹_›

end Field

open scoped TensorProduct in
/-- If `Spec R ⟶ Spec B` is a universal homeomorphism, then for every `B`-algebra `C`,
contraction of prime ideals along `C → R ⊗[B] C` is a homeomorphism of prime spectra. -/
theorem IsUniversalHomeomorphism.isHomeomorph_comap_includeRight {B R : Type u} [CommRing B]
    [CommRing R] [Algebra B R]
    [IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap B R)))]
    (C : Type u) [CommRing C] [Algebra B C] :
    IsHomeomorph (PrimeSpectrum.comap
      (Algebra.TensorProduct.includeRight : C →ₐ[B] R ⊗[B] C).toRingHom) := by
  have : IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : C →ₐ[B] R ⊗[B] C).toRingHom)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsUniversalHomeomorphism.{u})
      (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct B R C))
      inferInstance
  have h := IsUniversalHomeomorphism.isHomeomorph (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : C →ₐ[B] R ⊗[B] C).toRingHom))
  rwa [funext (Spec.map_apply _)] at h

/-- Composites of universal homeomorphisms are universal homeomorphisms. -/
instance isUniversalHomeomorphism_isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition @IsUniversalHomeomorphism.{u} where
  comp_mem f g _ _ :=
    (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective _).mpr
      ⟨inferInstance, MorphismProperty.comp_mem _ f g inferInstance inferInstance, inferInstance⟩

/-- Typeclass inference recognizes composites of universal homeomorphisms. -/
instance (f : X ⟶ Y) (g : Y ⟶ Z) [IsUniversalHomeomorphism f]
    [IsUniversalHomeomorphism g] : IsUniversalHomeomorphism (f ≫ g) :=
  MorphismProperty.comp_mem @IsUniversalHomeomorphism f g inferInstance inferInstance

/-- **Being a universal homeomorphism descends along surjections**: if `f ≫ g` is a universal
homeomorphism and `f` is surjective, then `g` is a universal homeomorphism, since universal
closedness, universal injectivity and surjectivity each descend along `f`. -/
theorem IsUniversalHomeomorphism.of_comp_surjective (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsUniversalHomeomorphism (f ≫ g)] [Surjective f] : IsUniversalHomeomorphism g :=
  (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective g).mpr
    ⟨.of_comp_surjective f g, .of_comp_surjective f g, .of_comp f g⟩

/-- Precomposition with a universal homeomorphism does not affect geometric connectedness, although
geometrically connected morphisms do not compose in general. -/
theorem geometricallyConnected_comp_iff_of_isUniversalHomeomorphism (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsUniversalHomeomorphism f] : GeometricallyConnected (f ≫ g) ↔ GeometricallyConnected g := by
  refine ⟨fun _ ↦ .of_comp_surjective f g, fun _ ↦
    ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y ↦ ?_⟩⟩
  have : ConnectedSpace (pullback g y : Scheme.{u}) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.snd g y)
  exact ((pullbackRightPullbackFstIso g y f).symm.hom.homeomorph.trans
    (IsUniversalHomeomorphism.isHomeomorph
      (pullback.snd f (pullback.fst g y))).homeomorph).connectedSpace_iff.mpr inferInstance

/-- Universal closedness descends along surjections (Mathlib's
`UniversallyClosed.of_comp_surjective`). -/
instance : MorphismProperty.HasOfPrecompProperty @UniversallyClosed @Surjective.{u} where
  of_precomp f g _ (_ : UniversallyClosed (f ≫ g)) := .of_comp_surjective f g

/-- Being a universal homeomorphism descends along surjections
(`IsUniversalHomeomorphism.of_comp_surjective`). -/
instance : MorphismProperty.HasOfPrecompProperty @IsUniversalHomeomorphism @Surjective.{u} where
  of_precomp f g _ (_ : IsUniversalHomeomorphism (f ≫ g)) := .of_comp_surjective f g

/-- Every isomorphism of schemes is a universal homeomorphism. -/
instance IsUniversalHomeomorphism.of_isIso (f : X ⟶ Y) [IsIso f] :
    IsUniversalHomeomorphism f :=
  (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective f).mpr
    ⟨inferInstance, inferInstance, inferInstance⟩

/-- A universal homeomorphism `f : X ⟶ Y` onto an affine scheme with `p = 0` on `Y` is `p`-radical
on global sections. Such an `f` is affine, so `X` is affine and `f` is `Spec` of `f.appTop` up to
`X ≅ Spec Γ(X)` and `Y ≅ Spec Γ(Y)`; this is
`TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.isPRadical` for that ring map. -/
theorem IsUniversalHomeomorphism.isPRadical_appTop (p : ℕ) [Fact p.Prime] [IsAffine Y]
    (f : X ⟶ Y) [IsUniversalHomeomorphism f] (hY : (p : Γ(Y, ⊤)) = 0) :
    IsPRadical f.appTop.hom p := by
  have : IsAffine X := isAffine_of_isAffineHom f
  have : IsUniversalHomeomorphism (Spec.map f.appTop) := by
    rw [← MorphismProperty.cancel_left_of_respectsIso @IsUniversalHomeomorphism X.isoSpec.hom,
      Scheme.isoSpec_hom_naturality]
    infer_instance
  exact IsUniversalHomeomorphism.isPRadical p f.appTop hY

/-- The homeomorphism of underlying spaces induced by a universal homeomorphism of schemes. -/
noncomputable def IsUniversalHomeomorphism.homeomorph
    (f : X ⟶ Y) [IsUniversalHomeomorphism f] : X ≃ₜ Y :=
  (IsUniversalHomeomorphism.isHomeomorph f).homeomorph f

@[simp]
theorem IsUniversalHomeomorphism.homeomorph_apply
    (f : X ⟶ Y) [IsUniversalHomeomorphism f] (x : X) :
    (IsUniversalHomeomorphism.homeomorph f) x = f x :=
  (rfl)

/-- Pullback of opens along a universal homeomorphism is cocontinuous. -/
instance IsUniversalHomeomorphism.opensMap_isCocontinuous
    (f : X ⟶ Y) [IsUniversalHomeomorphism f] :
    (TopologicalSpace.Opens.map f.base).IsCocontinuous
      (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X) :=
  (IsUniversalHomeomorphism.isHomeomorph f).opensMap_isCocontinuous

/-- The inverse underlying homeomorphism sends the image of a point back to that point. -/
@[simp]
theorem IsUniversalHomeomorphism.homeomorph_symm_apply_apply
    (f : X ⟶ Y) [IsUniversalHomeomorphism f] (x : X) :
    (IsUniversalHomeomorphism.homeomorph f).symm (f x) = x := by
  simpa only [IsUniversalHomeomorphism.homeomorph_apply] using
    (IsUniversalHomeomorphism.homeomorph f).symm_apply_apply x

/-- Mapping the point supplied by the inverse homeomorphism recovers the original point. -/
@[simp]
theorem IsUniversalHomeomorphism.homeomorph_apply_symm_apply
    (f : X ⟶ Y) [IsUniversalHomeomorphism f] (y : Y) :
    f ((IsUniversalHomeomorphism.homeomorph f).symm y) = y := by
  simpa only [IsUniversalHomeomorphism.homeomorph_apply] using
    (IsUniversalHomeomorphism.homeomorph f).apply_symm_apply y

end TauCeti.AlgebraicGeometry
