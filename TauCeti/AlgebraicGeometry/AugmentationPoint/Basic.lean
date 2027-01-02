/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.RingTheory.Spectrum.Prime.RingHom
import TauCeti.Algebra.Algebra.Hom.Ker

/-!
# The spectrum point and section defined by an augmentation

For a commutative ring `R` and a commutative `R`-algebra `A`, an augmentation `f : A →ₐ[R] R` is a
retraction of the structure map `algebraMap R A`. Hence `Spec f : Spec R ⟶ Spec A` is a section of
the structure morphism `Spec A ⟶ Spec R`.

For example, the projection `TrivSqZeroExt.fstHom R R R` from the dual numbers `R[ε]` to `R`,
`ε ↦ 0`, is an augmentation, so the structure morphism `Spec R[ε] ⟶ Spec R` is split by the section
`Spec R ⟶ Spec R[ε]` that it induces. Base change along `Spec R[ε] ⟶ Spec R` is the trivial
first-order deformation of a scheme over `R`, and base change along the section
`Spec R ⟶ Spec R[ε]` is reduction modulo `ε`;
`TauCeti.AlgebraicGeometry.PrestableMap.infinitesimalAut` uses this splitting.

An algebra homomorphism `f : H →ₐ[k] k` from a commutative `k`-algebra to an integral domain `k`
determines a point of the algebra's prime spectrum, whose prime ideal is `ker f`: the image of the
generic point of `Spec k`. When `k` is a field this is the `k`-rational point cut out by `f`. This
file records that point and its underlying prime ideal.

## Main declarations

* `AlgHom.specSplitEpi`: the structure morphism `Spec A ⟶ Spec R`, split by the section induced
  by an augmentation `A →ₐ[R] R`.
* `AlgHom.kernelPoint`: the point cut out by the kernel of an augmentation.
* `AlgHom.kernelPoint_injective`: an augmentation is determined by its kernel point.
* `AlgHom.comap_kernelPoint`: contraction of a kernel point is the kernel point of the
  composite algebra homomorphism.
* `AlgHom.comap_kernelPoint_of_apply_eq`: contraction of a kernel point along a ring homomorphism
  compatible with the augmentations up to an injection of the base rings.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace AlgHom

universe u v w

section SplitEpi

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- The structure morphism `Spec A ⟶ Spec R` of a commutative `R`-algebra `A`, split by the
section `Spec R ⟶ Spec A` induced by an augmentation `f : A →ₐ[R] R`. -/
noncomputable def specSplitEpi (f : A →ₐ[R] R) :
    SplitEpi (Spec.map (CommRingCat.ofHom (algebraMap R A))) where
  section_ := Spec.map (CommRingCat.ofHom (f : A →+* R))
  id := by simp

/-- The section of `f.specSplitEpi` is induced by the augmentation `f`. -/
@[simp]
theorem specSplitEpi_section (f : A →ₐ[R] R) :
    f.specSplitEpi.section_ = Spec.map (CommRingCat.ofHom (f : A →+* R)) :=
  (rfl)

end SplitEpi

variable {k : Type u} [CommRing k] [IsDomain k]
variable {H : Type v} [CommRing H] [Algebra k H]
variable (f : H →ₐ[k] k)

/-- The point of `Spec H` defined by an augmentation `f : H →ₐ[k] k` to an integral domain: the
prime kernel `RingHom.kerPrimeSpectrum` of `f`, as a point of the spectrum scheme. -/
def kernelPoint : Spec (CommRingCat.of H) :=
  (f : H →+* k).kerPrimeSpectrum

/-- The prime ideal of an augmentation point is the kernel of the augmentation. -/
@[simp]
theorem kernelPoint_asIdeal :
    (kernelPoint f).asIdeal = RingHom.ker (f : H →+* k) :=
  RingHom.kerPrimeSpectrum_asIdeal _

/-- An augmentation is determined by its kernel point. -/
theorem kernelPoint_injective : Function.Injective (kernelPoint (k := k) (H := H)) := fun f g h ↦
  ker_injective_of_surjective Function.surjective_id <| by
    simpa only [kernelPoint_asIdeal] using congrArg PrimeSpectrum.asIdeal h

/-- Two augmentations have the same kernel point if and only if they are equal. -/
@[simp]
theorem kernelPoint_inj {f g : H →ₐ[k] k} : kernelPoint f = kernelPoint g ↔ f = g :=
  kernelPoint_injective.eq_iff

/-- A kernel point belongs to a basic open exactly when its defining homomorphism is
nonzero on the defining element. -/
@[simp]
theorem kernelPoint_mem_basicOpen_iff (a : H) :
    (kernelPoint f : PrimeSpectrum H) ∈ PrimeSpectrum.basicOpen a ↔ f a ≠ 0 := by
  -- The carrier of `Spec H` is the prime spectrum of `H`.
  change (f : H →+* k).kerPrimeSpectrum ∈ PrimeSpectrum.basicOpen a ↔ f a ≠ 0
  rw [RingHom.kerPrimeSpectrum_mem_basicOpen_iff, AlgHom.coe_toRingHom]

/-- Contracting a kernel point along an algebra homomorphism gives the kernel point of the
composite algebra homomorphism. -/
@[simp]
theorem comap_kernelPoint {A : Type w} [CommRing A] [Algebra k A] (g : A →ₐ[k] H) :
    PrimeSpectrum.comap (g : A →+* H) (kernelPoint f) = kernelPoint (f.comp g) := by
  rw [kernelPoint, kernelPoint, AlgHom.comp_toRingHom, RingHom.kerPrimeSpectrum_comp]

/-- Contracting a kernel point along a ring homomorphism `φ` gives the kernel point of `f`, when
`φ` carries `f` to the given augmentation up to an injective homomorphism `ι` of the base rings. -/
theorem comap_kernelPoint_of_apply_eq {k' : Type*} [CommRing k'] [IsDomain k'] {S : Type*}
    [CommRing S] [Algebra k' S] (g : S →ₐ[k'] k') (φ : H →+* S) (ι : k →+* k')
    (hι : Function.Injective ι) (h : ∀ y, g (φ y) = ι (f y)) :
    PrimeSpectrum.comap φ (kernelPoint g) = kernelPoint f := by
  have hφ : (g : S →+* k').comp φ = ι.comp f := RingHom.ext h
  refine PrimeSpectrum.ext ((PrimeSpectrum.comap_asIdeal φ (kernelPoint g)).trans ?_)
  rw [kernelPoint_asIdeal, kernelPoint_asIdeal, RingHom.comap_ker, hφ,
    RingHom.ker_comp_of_injective _ hι]

/-- The image of the unique point of `Spec k` is the kernel point of the augmentation. -/
theorem specMap_apply_eq_kernelPoint {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    (f : B →ₐ[k] k) (a : Spec (CommRingCat.of k)) :
    Spec.map (CommRingCat.ofHom (f : B →+* k)) a = f.kernelPoint := by
  rw [Spec.map_apply]
  -- A point of Spec k is definitionally a prime ideal of k.
  rw [Subsingleton.elim a (⊥ : PrimeSpectrum k)]
  apply PrimeSpectrum.ext
  rw [kernelPoint_asIdeal, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot,
    RingHom.ker_eq_comap_bot]
  -- The underlying ring homomorphism of CommRingCat.ofHom is its argument by definition.
  rfl

/-- Two homomorphisms from a `k`-algebra `B` to the field `k` are equal exactly when the points of
`Spec B` under them are equal. -/
@[simp]
theorem specMap_apply_inj {k B : Type u} [Field k] [CommRing B] [Algebra k B] {f g : B →ₐ[k] k}
    (a : Spec (CommRingCat.of k)) :
    Spec.map (CommRingCat.ofHom (f : B →+* k)) a = Spec.map (CommRingCat.ofHom (g : B →+* k)) a ↔
      f = g := by
  rw [specMap_apply_eq_kernelPoint, specMap_apply_eq_kernelPoint, kernelPoint_inj]

end AlgHom
