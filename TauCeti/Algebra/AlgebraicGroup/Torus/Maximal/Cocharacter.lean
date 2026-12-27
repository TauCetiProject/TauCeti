/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Cocharacter
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Image
import TauCeti.Algebra.AlgebraicGroup.Torus.Existence
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.GroupLike

/-!
# Cocharacters of a group and cocharacters of its maximal tori

Let `T` be a split maximal torus of an affine group `G`. A cocharacter `𝔾ₘ → G` whose image lies in
`T` is a cocharacter of `T`, that is, a homomorphism from the character lattice of `T` to `ℤ`. Over
an algebraically closed field every cocharacter of `G` arises in this way from some maximal torus:
its image is a torus, which is contained in a maximal one.

## Main declarations

* `TauCeti.SplitMaximalTorus.exists_cocharacter_eq`: a cocharacter with image in `T` is a
  cocharacter of `T`.
* `BialgHom.exists_splitMaximalTorus_cocharacter_eq`: over an algebraically closed field, every
  cocharacter is a cocharacter of a split maximal torus.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12 and §17.
-/

public section

open CategoryTheory TauCeti

universe u

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] {r : ℕ}

/-- **A cocharacter with image in a split maximal torus `T` is a cocharacter of `T`**: if the
functions vanishing on `T` restrict to zero along `l : 𝔾ₘ → G`, then `l` is given by a homomorphism
from the character lattice of `T` to `ℤ`. -/
theorem exists_cocharacter_eq (T : SplitMaximalTorus R H r) {l : H →ₐc[R] LaurentPolynomial R}
    (hl : ∀ x ∈ T.definingIdeal, l x = 0) :
    ∃ ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ,
      T.coordinateMap.hom.cocharacter ψ = l := by
  -- Factor `l` through the torus, and use that homomorphisms of diagonalizable groups are given by
  -- homomorphisms of their character groups.
  have hl' : (HopfIdeal.kerOfSurjective T.coordinateMap.hom T.surjective).toIdeal ≤
      RingHom.ker l.toAlgHom.toRingHom := T.definingIdeal_eq_kerOfSurjective ▸ hl
  let g : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐc[R] LaurentPolynomial R :=
    (Bialgebra.Quotient.liftBialgHom _ l hl').comp
      (HopfIdeal.kerLiftBialgEquiv T.coordinateMap.hom T.surjective).symm.toBialgHom
  have hg (x : H) : g (T.coordinateMap.hom x) = l x := by
    rw [BialgHom.comp_apply, BialgEquiv.toBialgHom_eq_ofClass, BialgHom.coe_ofClass,
      HopfIdeal.kerLiftBialgEquiv_symm_apply, Bialgebra.Quotient.liftBialgHom_mk]
  obtain ⟨ψ, hψ⟩ := MonoidAlgebra.mapDomainBialgHom_surjective (R := R)
    ((AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).toBialgHom.comp g)
  refine ⟨ψ, BialgHom.ext fun x ↦ (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ).injective ?_⟩
  have h := DFunLike.congr_fun
    (T.coordinateMap.hom.toMultiplicativeBialgEquiv_comp_cocharacter ψ) x
  rw [hψ] at h
  exact h.trans (congrArg (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R ℤ) (hg x))

end TauCeti.SplitMaximalTorus

/-- **Every cocharacter over an algebraically closed field is a cocharacter of a split maximal
torus.** -/
theorem BialgHom.exists_splitMaximalTorus_cocharacter_eq {k : Type u} [Field k] [IsAlgClosed k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] (l : H →ₐc[k] LaurentPolynomial k) :
    ∃ (r : ℕ) (T : SplitMaximalTorus k H r)
      (ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ),
      T.coordinateMap.hom.cocharacter ψ = l := by
  obtain ⟨J, hJ, hJmax⟩ := HopfIdeal.exists_isMaximalTorus_le (FiniteTypeCommHopfAlgCat.of k H)
    (HopfIdeal.torusCommHopfAlgProperty_quotient_ker (CommHopfAlgCat.ofHom l))
  obtain ⟨T, hT⟩ := hJmax.exists_splitMaximalTorus
  exact ⟨_, T, T.exists_cocharacter_eq fun x hx ↦ (HopfIdeal.mem_ker _).mp (hJ (hT ▸ hx))⟩
