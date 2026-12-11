/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal

/-!
# The category of `p`-complete, `p`-torsion-free algebras and reduction modulo divided powers

For a natural number `p` and a commutative ring `S`, `TauCeti.CompleteTorsionFreeAlg p S` is the
full subcategory of `CommAlgCat S` consisting of `p`-adically complete, `p`-torsion-free
`S`-algebras (those `B` satisfying `IsAdicComplete (Ideal.span {(p : B)}) B` and
`IsSMulRegular B (p : B)`). Sending `B` to `B ⧸ factorialDvdPowIdeal B` defines a functor
`TauCeti.factorialDvdPowQuotient p S : CompleteTorsionFreeAlg p S ⥤ CommAlgCat (S ⧸ 𝔡(S))`, and
composing with `CommAlgCat.restrictScalars r` along `r : R →+* S ⧸ 𝔡(S)` gives
`TauCeti.factorialDvdPowReductionFunctor p r : CompleteTorsionFreeAlg p S ⥤ CommAlgCat R`.

## Main definitions

* `TauCeti.CompleteTorsionFreeAlg p S`: the full subcategory of `p`-complete, `p`-torsion-free
  `S`-algebras.
* `TauCeti.factorialDvdPowQuotient p S`: the functor `B ↦ B ⧸ 𝔡(B)` into
  `CommAlgCat (S ⧸ 𝔡(S))`.
* `TauCeti.factorialDvdPowReductionFunctor p r`: the composite with `CommAlgCat.restrictScalars r`.

## Main results

* `TauCeti.isSMulRegular_completeTorsionFreeAlg`: objects of `CompleteTorsionFreeAlg p S` are
  `p`-torsion-free.
* `TauCeti.factorialDvdPowQuotient_map_mk`, `TauCeti.factorialDvdPowReductionFunctor_def`:
  characterising equations for the quotient and reduction functors.

## Provenance

Adapted and generalized from `src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open CategoryTheory

universe u

namespace TauCeti

/-- The full subcategory of `CommAlgCat.{u} S` consisting of `p`-adically complete,
`p`-torsion-free `S`-algebras. -/
abbrev CompleteTorsionFreeAlg (p : ℕ) (S : Type u) [CommRing S] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun B : CommAlgCat.{u} S ↦
    IsAdicComplete (Ideal.span {(p : B)}) B ∧ IsSMulRegular B (p : B)

instance (p : ℕ) {S : Type u} [CommRing S] (B : CompleteTorsionFreeAlg p S) :
    IsAdicComplete (Ideal.span {(p : B.obj)}) B.obj :=
  B.property.left

/-- Every object of `CompleteTorsionFreeAlg p S` is `p`-torsion-free. -/
theorem isSMulRegular_completeTorsionFreeAlg (p : ℕ) {S : Type u} [CommRing S]
    (B : CompleteTorsionFreeAlg p S) : IsSMulRegular B.obj (p : B.obj) :=
  B.property.right

/-- The quotient `B ⧸ factorialDvdPowIdeal B` as an `S ⧸ factorialDvdPowIdeal S`-algebra,
functorial on `CompleteTorsionFreeAlg p S`. -/
@[expose] noncomputable def factorialDvdPowQuotient (p : ℕ) (S : Type u) [CommRing S] :
    CompleteTorsionFreeAlg p S ⥤ CommAlgCat.{u} (S ⧸ factorialDvdPowIdeal S) where
  obj B :=
    @CommAlgCat.of (S ⧸ factorialDvdPowIdeal S) _ (B.obj ⧸ factorialDvdPowIdeal B.obj) _
      (factorialDvdPowQuotientAlgebra S B.obj)
  map {B B'} f :=
    letI := factorialDvdPowQuotientAlgebra S B.obj
    letI := factorialDvdPowQuotientAlgebra S B'.obj
    CommAlgCat.ofHom
      { toRingHom := Ideal.quotientMap (factorialDvdPowIdeal B'.obj) f.hom.hom.toRingHom
          (factorialDvdPowIdeal_le_comap f.hom.hom.toRingHom)
        commutes' := fun c ↦ by
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
          simp only [RingHom.toFun_eq_coe, factorialDvdPowQuotientAlgebra_algebraMap_mk,
            Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] }
  map_id B := by
    let := factorialDvdPowQuotientAlgebra S B.obj
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp {X Y Z} f g := by
    let := factorialDvdPowQuotientAlgebra S X.obj
    let := factorialDvdPowQuotientAlgebra S Z.obj
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- On cosets, `(factorialDvdPowQuotient p S).map f` applies `f.hom.hom` and reduces modulo
`factorialDvdPowIdeal`. -/
@[simp]
theorem factorialDvdPowQuotient_map_mk {p : ℕ} {S : Type u} [CommRing S]
    {B B' : CompleteTorsionFreeAlg p S} (f : B ⟶ B') (b : B.obj) :
    ((factorialDvdPowQuotient p S).map f).hom
        (Ideal.Quotient.mk (factorialDvdPowIdeal B.obj) b) =
      Ideal.Quotient.mk (factorialDvdPowIdeal B'.obj) (f.hom.hom b) :=
  Ideal.quotientMap_mk (H := factorialDvdPowIdeal_le_comap f.hom.hom.toRingHom) (x := b)

/-- Reduction modulo `factorialDvdPowIdeal`, viewed as a functor into `CommAlgCat R` via a ring
homomorphism `r : R →+* S ⧸ factorialDvdPowIdeal S`. -/
noncomputable def factorialDvdPowReductionFunctor (p : ℕ) {S R : Type u} [CommRing S] [CommRing R]
    (r : R →+* S ⧸ factorialDvdPowIdeal S) :
    CompleteTorsionFreeAlg p S ⥤ CommAlgCat.{u} R :=
  factorialDvdPowQuotient p S ⋙ CommAlgCat.restrictScalars r

/-- `factorialDvdPowReductionFunctor p r` is the composite of `factorialDvdPowQuotient p S` with
`CommAlgCat.restrictScalars r`. -/
theorem factorialDvdPowReductionFunctor_def (p : ℕ) {S R : Type u} [CommRing S] [CommRing R]
    (r : R →+* S ⧸ factorialDvdPowIdeal S) :
    factorialDvdPowReductionFunctor p r =
      factorialDvdPowQuotient p S ⋙ CommAlgCat.restrictScalars r := by
  rfl

end TauCeti
