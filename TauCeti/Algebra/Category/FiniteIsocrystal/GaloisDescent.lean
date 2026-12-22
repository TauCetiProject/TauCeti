/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.Algebra.Category.FiniteIsocrystal.Linearization
public import TauCeti.Algebra.Category.FrobeniusModuleCat.GaloisDescent.Equivalence

/-!
# Finite Galois descent of isocrystals

Let `L/K` be a finite Galois extension, and let `σ'` be an automorphism of `L` that extends the
automorphism `σ` of `K`. Finite isocrystals over `(K, σ)` are equivalent to finite-dimensional
`L`-vector spaces with a bijective `σ'`-semilinear operator `Φ'` and a semilinear action `ρ` of
`Gal(L/K)` with `Φ' ∘ ρ g = ρ (σ' g σ'⁻¹) ∘ Φ'`. The descended isocrystal is the space of
invariant vectors with the restriction of `Φ'`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3, Definition 8.2.5.
* K. S. Kedlaya, *Slope filtrations revisited*, Doc. Math. 10 (2005), 4.5.7–4.5.8.
-/

public noncomputable section

open CategoryTheory

universe u

namespace TauCeti.FiniteIsocrystal

variable {E : Type*} {K L : Type u} [CommRing E] [Field K] [Field L] [Algebra E K] [Algebra E L]
  [Algebra K L] (σ : K ≃ₐ[E] K) (σ' : L ≃ₐ[E] L)
  (h : ∀ c, σ'.toRingEquiv (algebraMap K L c) = algebraMap K L (σ.toRingEquiv c))

/-- Finite isocrystals over `(L, σ')` with descent data relative to `K`: finite difference modules
over `(L, σ')` with a semilinear action `ρ` of `Gal(L/K)` such that
`ρ (σ' g σ'⁻¹) ∘ Φ' = Φ' ∘ ρ g`. -/
abbrev GaloisDescentCat :=
  ((FrobeniusModuleCat.isFG (σ'.toRingEquiv : L →+* L)).inverseImage
    (FrobeniusModuleCat.GaloisDescentCat.forget (L ≃ₐ[K] L) K
      (σ.toRingEquiv.algAutCongr σ'.toRingEquiv h) σ'.toRingEquiv)).FullSubcategory

variable [FiniteDimensional K L] [IsGalois K L]

/-- **Finite Galois descent of isocrystals.** Scalar extension from `(K, σ)` to `(L, σ')` is an
equivalence of finite isocrystals with finite isocrystals with descent data. -/
@[expose] def galoisDescentEquivalence : FiniteIsocrystal.{u} σ ≌ GaloisDescentCat σ σ' h :=
  (linearizationEquivalence σ).trans
    (FrobeniusModuleCat.finiteGaloisDescentEquivalence (σ := σ.toRingEquiv) (τ := σ'.toRingEquiv)
      (RingHom.ext fun c ↦ (h c).symm)
      fun g a ↦ (RingEquiv.semiconj_algAutCongr _ _ h g a).symm)

/-- The linearization of the descended isocrystal is the invariant submodule with the restricted
operator. -/
def linearizationGaloisDescentInverseIso (M : GaloisDescentCat σ σ' h) :
    ((galoisDescentEquivalence σ σ' h).inverse.obj M).toFrobeniusModuleCat ≅
      M.obj.data.descend (σ := σ.toRingEquiv) (RingHom.ext fun c ↦ (h c).symm) :=
  let e := FrobeniusModuleCat.finiteGaloisDescentEquivalence (G := L ≃ₐ[K] L)
    (γ := σ.toRingEquiv.algAutCongr σ'.toRingEquiv h) (σ := σ.toRingEquiv) (τ := σ'.toRingEquiv)
    (RingHom.ext fun c ↦ (h c).symm)
    fun g a ↦ (RingEquiv.semiconj_algAutCongr _ _ h g a).symm
  (ObjectProperty.ι _).mapIso ((linearizationEquivalence σ).counitIso.app (e.inverse.obj M))

end TauCeti.FiniteIsocrystal
