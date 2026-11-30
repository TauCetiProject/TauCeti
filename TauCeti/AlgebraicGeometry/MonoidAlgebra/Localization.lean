/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.AlgebraicGeometry.Scheme
import TauCeti.Algebra.MonoidAlgebra.Localization

/-!
# Localizations of affine semigroup schemes

For an additive submonoid or monoid homomorphism `f : M →+ H` into an abelian group `H` such that
every `g : H` satisfies `g + f b = f a` for some `a b : M`,
`AddMonoidAlgebra.isLocalization_mrange_of_of_exists_add_eq` identifies `R[H]` as the
localization of `R[M]` at all coefficient-one monomials. On prime spectra,
`TauCeti.AlgebraicGeometry.range_specMap_mapDomainRingHom` characterizes the image of
`Spec R[H] ⟶ Spec R[M]` as the primes avoiding every coefficient-one monomial `single m 1`.

## References

* W. Bruns and J. Gubeladze, *Polytopes, Rings, and K-Theory*, Chapters 2 and 4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §1.3 and §3.2.
* W. Fulton, *Introduction to Toric Varieties*, §§1.2–1.3.
-/

public section

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

namespace TauCeti.AlgebraicGeometry

universe u

/-- If `f : M →+ H` is an injective additive homomorphism from a commutative additive monoid `M`
into an abelian group `H` such that every `g : H` satisfies `g + f b = f a` for some `a b : M`,
then the set-theoretic image of `Spec.map (CommRingCat.ofHom (mapDomainRingHom R f))` consists
of all primes of `R[M]` avoiding every coefficient-one monomial `single m 1`. -/
theorem range_specMap_mapDomainRingHom {M H : Type u} [AddCommMonoid M] [AddCommGroup H]
    (R : Type u) [CommRing R] {f : M →+ H} (hf : Function.Injective f)
    (hshift : ∀ g : H, ∃ a b : M, g + f b = f a) :
    Set.range (Spec.map (CommRingCat.ofHom (mapDomainRingHom R f))) =
      {p | ∀ m : M, single m (1 : R) ∉ p.asIdeal} := by
  let := (mapDomainRingHom R f).toAlgebra
  have := isLocalization_mrange_of_of_exists_add_eq hf hshift R
  have halg : mapDomainRingHom R f = algebraMap (AddMonoidAlgebra R M) (AddMonoidAlgebra R H) :=
    (RingHom.algebraMap_toAlgebra (mapDomainRingHom R f)).symm
  have hrange : Set.range (Spec.map (CommRingCat.ofHom (mapDomainRingHom R f))) =
      Set.range (PrimeSpectrum.comap
        (algebraMap (AddMonoidAlgebra R M) (AddMonoidAlgebra R H))) := by
    rw [halg]
    exact congrArg Set.range <| funext fun y ↦ by rw [Spec.map_apply, CommRingCat.hom_ofHom]
  rw [hrange, PrimeSpectrum.localization_comap_range
    (AddMonoidAlgebra R H) (MonoidHom.mrange (of R M))]
  ext p
  simp only [Set.disjoint_left, SetLike.mem_coe, MonoidHom.mem_mrange, of_apply, Set.mem_ofPred_eq]
  exact ⟨fun h m ↦ h ⟨.ofAdd m, by simp⟩, fun h _ ⟨m, hm⟩ ↦ hm ▸ h m.toAdd⟩

end TauCeti.AlgebraicGeometry
