/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Flat.Epi

/-!
# Open immersions of affine schemes and fractions

Let `φ : R → S` be a homomorphism of commutative rings for which `Spec φ : Spec S → Spec R` is an
open immersion. An affine open need not be a principal open, so `S` need not be a localization of
`R`. Still, if `S` is Noetherian, every element `a` of `S` is a fraction `φ r / φ s`, in the sense
that `φ s * a = φ r` and `φ s` is not a zero divisor in `S`
(`RingHom.exists_map_mem_nonZeroDivisors_mul_eq_of_isOpenImmersion`). Without the Noetherian
hypothesis, but for `S` nonzero, there are such `r` and `s` with `φ s ≠ 0`
(`RingHom.exists_map_ne_zero_mul_eq_of_isOpenImmersion`).

Each point of a scheme `X` with an open immersion `X ⟶ Spec R` has a neighbourhood that is a
principal open of `Spec R` (`AlgebraicGeometry.IsOpenImmersion.exists_comp_eq_specMap_away`). For
`X = Spec S` this says that there is `f` in `R`, not vanishing at the point, such that `R → R_f`
factors through `φ`
(`RingHom.exists_comp_eq_algebraMap_away_of_isOpenImmersion`).

A morphism `Spec A → Spec R` factors through the open immersion as soon as its restriction to
`Spec (A ⧸ I)` does, for an ideal `I` contained in the Jacobson radical of `A`
(`RingHom.exists_comp_eq_of_le_jacobson_of_isOpenImmersion`). For a local ring `A` and `I` its
maximal ideal: a morphism that sends the closed point into an open subscheme factors through it.

If `R` is a domain and `S` is nonzero, then `φ` is injective
(`RingHom.injective_of_isOpenImmersion`) and `S`, which is a domain by
`AlgebraicGeometry.isIntegral_of_isOpenImmersion`, has the same field of fractions as `R`
(`RingHom.isFractionRing_of_isOpenImmersion`).

If `R` is normal, for instance an integrally closed domain, then an element of `S` that is integral
over `R` lies in the image of `φ` (`RingHom.mem_range_of_isIntegralElem_of_isOpenImmersion`). In
particular this holds for an element of `S` with a positive power in the image of `φ`
(`RingHom.mem_range_of_pow_mem_range_of_isOpenImmersion`): a function on an affine open subscheme of
`Spec R` with a power that extends to `Spec R` extends to `Spec R`.

These are the properties of flat epimorphisms of `TauCeti.RingTheory.Flat.Epi`, read on spectra: `φ`
is flat (`RingHom.flat_of_isOpenImmersion`) and an epimorphism of commutative rings
(`RingHom.isEpi_of_isOpenImmersion`). The latter holds because `Spec φ` is a monomorphism of schemes
exactly when `φ` is an epimorphism (`AlgebraicGeometry.mono_SpecMap_iff_epi`).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

/-- The morphism of affine schemes defined by a homomorphism `f` of commutative rings is a
monomorphism of schemes exactly when `f` is an epimorphism of commutative rings. -/
theorem AlgebraicGeometry.mono_SpecMap_iff_epi {R S : CommRingCat.{u}} (f : R ⟶ S) :
    Mono (Spec.map f) ↔ Epi f := by
  rw [← op_mono_iff]
  exact Scheme.Spec.mono_map_iff_mono f.op

/-- **An open subscheme of `Spec R` is covered by principal opens of `Spec R`.** For an open
immersion `j : X ⟶ Spec R` and a point `x` of `X` there are `f` in `R`, not vanishing at `j x`, and
an open immersion `Spec R_f ⟶ X` over `Spec R` whose image contains `x`. -/
theorem AlgebraicGeometry.IsOpenImmersion.exists_comp_eq_specMap_away {R : Type u} [CommRing R]
    {X : Scheme.{u}} (j : X ⟶ Spec (.of R)) [IsOpenImmersion j] (x : X) :
    ∃ (f : R) (i : Spec (.of (Localization.Away f)) ⟶ X), f ∉ (j x).asIdeal ∧
      IsOpenImmersion i ∧
        i ≫ j = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ∧
          x ∈ Set.range i := by
  obtain ⟨_, ⟨f, rfl⟩, hxf, hf⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_range_self (f := j) x) j.isOpenEmbedding.isOpen_range
  let ι := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))
  -- On points `ι` is `PrimeSpectrum.comap` by definition (`Spec.map_apply`).
  have hι : Set.range ι = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range _ f
  have hle : Set.range ι ⊆ Set.range j := hι.trans_subset hf
  have hfac := lift_fac j ι hle
  refine ⟨f, lift j ι hle, hxf, ?_, hfac, ?_⟩
  · have : IsOpenImmersion (lift j ι hle ≫ j) := by rw [hfac]; infer_instance
    exact .of_comp _ j
  · obtain ⟨z, hz⟩ := hι.ge hxf
    refine ⟨z, j.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hfac, hz]

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]

/-- The coordinate map of an affine open immersion is flat. -/
theorem flat_of_isOpenImmersion : φ.Flat :=
  AlgebraicGeometry.Flat.SpecMap_iff.mp
    (inferInstance : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom φ)))

/-- The coordinate map of an affine open immersion is an epimorphism of commutative rings. -/
theorem isEpi_of_isOpenImmersion :
    letI := φ.toAlgebra
    Algebra.IsEpi R S :=
  letI := φ.toAlgebra
  CommRingCat.epi_iff_epi.mp ((mono_SpecMap_iff_epi (CommRingCat.ofHom φ)).mp inferInstance)

/-- **An affine open contains a principal open around each of its points.** Let
`Spec φ : Spec S → Spec R` be an open immersion and `q` a prime of `S`. There is an element `f` of
`R`, not in the preimage of `q`, such that `R → R_f` factors through `φ`. -/
theorem exists_comp_eq_algebraMap_away_of_isOpenImmersion (q : Ideal S) [hq : q.IsPrime] :
    ∃ f ∉ q.comap φ, ∃ ψ : S →+* Localization.Away f, ψ.comp φ = algebraMap R _ := by
  obtain ⟨f, i, hqf, -, hi, -⟩ :=
    IsOpenImmersion.exists_comp_eq_specMap_away (Spec.map (CommRingCat.ofHom φ)) ⟨q, hq⟩
  -- On points `Spec.map` is `PrimeSpectrum.comap` by definition (`Spec.map_apply`).
  refine ⟨f, hqf, (Spec.preimage i).hom, ?_⟩
  have h : CommRingCat.ofHom φ ≫ Spec.preimage i =
      CommRingCat.ofHom (algebraMap R (Localization.Away f)) :=
    Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage, hi])
  exact congrArg CommRingCat.Hom.hom h

/-- **Factoring through an affine open can be tested modulo the Jacobson radical.** Let
`Spec φ : Spec S → Spec R` be an open immersion and `I` an ideal contained in every maximal ideal of
`A`. If a homomorphism `g : R → A` factors through `φ` modulo `I`, by a homomorphism
`f : S → A ⧸ I`, then `g` itself factors through `φ`, by a lift of `f`. -/
theorem exists_comp_eq_of_le_jacobson_of_isOpenImmersion {A : Type*} [CommRing A] {I : Ideal A}
    (hI : I ≤ Ideal.jacobson ⊥) {g : R →+* A} {f : S →+* A ⧸ I}
    (h : f.comp φ = (Ideal.Quotient.mk I).comp g) :
    ∃ ψ : S →+* A, ψ.comp φ = g ∧ (Ideal.Quotient.mk I).comp ψ = f := by
  let := φ.toAlgebra
  let := g.toAlgebra
  have : Module.Flat R S := φ.flat_of_isOpenImmersion
  have := φ.isEpi_of_isOpenImmersion
  let f' : S →ₐ[R] A ⧸ I := { f with commutes' := DFunLike.congr_fun h }
  obtain ⟨ψ, hψ⟩ := Algebra.IsEpi.exists_mkₐ_comp_eq_of_le_jacobson R hI f'
  exact ⟨ψ, ψ.comp_algebraMap, congrArg AlgHom.toRingHom hψ⟩

/-- Let `Spec φ : Spec S → Spec R` be an open immersion with `S` nonzero. For every element `a` of
`S` there are `r` and `s` in `R` with `φ s * a = φ r` and `φ s ≠ 0`. If `S` is not a domain, `φ s`
may be a zero divisor; for Noetherian `S` see
`RingHom.exists_map_mem_nonZeroDivisors_mul_eq_of_isOpenImmersion`. -/
theorem exists_map_ne_zero_mul_eq_of_isOpenImmersion [Nontrivial S] (a : S) :
    ∃ r s : R, φ s ≠ 0 ∧ φ s * a = φ r := by
  let := φ.toAlgebra
  have : Module.Flat R S := φ.flat_of_isOpenImmersion
  have := φ.isEpi_of_isOpenImmersion
  exact Algebra.IsEpi.exists_algebraMap_notMem_mul_eq R bot_ne_top a

/-- Let `Spec φ : Spec S → Spec R` be an open immersion with `S` Noetherian. Every element of `S` is
a fraction of images of elements of `R`, with a denominator that is not a zero divisor in `S`. -/
theorem exists_map_mem_nonZeroDivisors_mul_eq_of_isOpenImmersion [IsNoetherianRing S] (a : S) :
    ∃ r s : R, φ s ∈ nonZeroDivisors S ∧ φ s * a = φ r := by
  let := φ.toAlgebra
  have : Module.Flat R S := φ.flat_of_isOpenImmersion
  have := φ.isEpi_of_isOpenImmersion
  exact Algebra.IsEpi.exists_algebraMap_mem_nonZeroDivisors_mul_eq R a

/-- The coordinate map of a nonempty affine open subscheme of the spectrum of a domain is
injective. -/
theorem injective_of_isOpenImmersion [IsDomain R] [Nontrivial S] : Function.Injective φ := by
  let := φ.toAlgebra
  have : Module.Flat R S := φ.flat_of_isOpenImmersion
  have := φ.isEpi_of_isOpenImmersion
  exact FaithfulSMul.algebraMap_injective R S

/-- A nonempty affine open subscheme `Spec S` of the spectrum of a domain `R` has the same field of
fractions as `R`: a field of fractions `K` of `S`, with the `R`-algebra structure given by `φ`, is a
field of fractions of `R`. -/
theorem isFractionRing_of_isOpenImmersion [IsDomain R] [Nontrivial S] (K : Type*) [CommRing K]
    [Algebra R K] [Algebra S K] [IsFractionRing S K]
    (h : algebraMap R K = (algebraMap S K).comp φ) : IsFractionRing R K := by
  let := φ.toAlgebra
  have : Module.Flat R S := φ.flat_of_isOpenImmersion
  have := φ.isEpi_of_isOpenImmersion
  have : IsScalarTower R S K := .of_algebraMap_eq' h
  exact Algebra.IsEpi.isFractionRing_of_flat R S K

/-- Let `Spec φ : Spec S → Spec R` be an open immersion with `R` normal: the localizations of `R` at
its prime ideals are integrally closed domains. An element of `S` that is integral over `R` lies in
the image of `φ`. An integrally closed domain is normal by
`TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed`. -/
theorem mem_range_of_isIntegralElem_of_isOpenImmersion
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    {a : S} (ha : φ.IsIntegralElem a) : a ∈ φ.range := by
  let := φ.toAlgebra
  have : Module.Flat R S := φ.flat_of_isOpenImmersion
  have := φ.isEpi_of_isOpenImmersion
  exact Algebra.IsEpi.mem_range_algebraMap_of_isIntegral hR ha

/-- Let `Spec φ : Spec S → Spec R` be an open immersion with `R` normal: the localizations of `R` at
its prime ideals are integrally closed domains. An element of `S` with a positive power in the image
of `φ` lies in the image of `φ`. An integrally closed domain is normal by
`TauCeti.forall_isDomain_and_isIntegrallyClosed_of_isIntegrallyClosed`. -/
theorem mem_range_of_pow_mem_range_of_isOpenImmersion
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p))
    {a : S} {n : ℕ} (hn : n ≠ 0) (ha : a ^ n ∈ φ.range) : a ∈ φ.range := by
  obtain ⟨r, hr⟩ := ha
  let := φ.toAlgebra
  have h : _root_.IsIntegral R (a ^ n) := hr ▸ isIntegral_algebraMap
  exact φ.mem_range_of_isIntegralElem_of_isOpenImmersion hR (h.of_pow hn.pos)

end RingHom
