/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import TauCeti.AlgebraicGeometry.Modules.RingAction.Projective
import Mathlib.RingTheory.Unramified.Finite
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.RingTheory.Etale.Discriminant

/-!
# Local projectivity over `𝒪_S ⊗ R` away from the discriminant

Let `R` be a commutative ring that is finite and free over `ℤ`, and let `S` be a scheme on which the
discriminant of `R` is invertible. Then `𝒪_S ⊗ R` is a finite étale algebra over `𝒪_S`. A module
over an étale algebra is projective as soon as it is projective over the base, so every finite
locally free sheaf on `S` with an action of `R` is locally projective over `𝒪_S ⊗ R`. This applies
to the ring of integers `𝓞 L` of a number field `L`, over a scheme on which the discriminant of `L`
is invertible.

The assumption on the discriminant cannot be dropped: if `𝔭` is a prime of `𝓞 L` ramified over the
prime `p`, then the residue field `𝓞 L ⧸ 𝔭` is a vector space over `𝔽_p` that is not projective over
`𝔽_p ⊗ 𝓞 L`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isTensorProjective_of_isUnit_algebraDiscr`: the statement for a
  ring `R` with a finite `ℤ`-basis.
* `AlgebraicGeometry.Scheme.Modules.isTensorProjective_of_isUnit_discr`: the statement for the ring
  of integers of a number field.

## References

* G. Kings and J. Sprang, *Eisenstein-Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, Ann. of Math. 202 (2025); arXiv:1912.03657v4, §1.1, p. 6,
  the splitting of `O_L ⊗ R` over an `O_{L^Gal}[1/d_L]`-algebra `R`, and Definition 1.8, p. 9,
  abelian schemes with complex multiplication by `O_L`. The theorems here need only that `d_L` is
  invertible on the base, and use that `𝒪_S ⊗ O_L` is étale over `𝒪_S` instead of the splitting.
-/

public section

open CategoryTheory
open scoped NumberField TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S : Scheme.{u}} {M : S.Modules}

/-- **Automatic projectivity over `𝒪_S ⊗ R`**: let `R` be a commutative ring with a finite basis `b`
over `ℤ` whose discriminant is invertible on `S`. Then every finite locally free sheaf with an
action of `R` is locally projective over `𝒪_S ⊗ R`. -/
theorem isTensorProjective_of_isUnit_algebraDiscr {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι ℤ R)
    (hd : IsUnit ((Algebra.discr ℤ b : ℤ) : Γ(S, ⊤))) (act : R →+* End M)
    (hM : isFiniteLocallyFree S M) : IsTensorProjective act := by
  have := M.isQuasicoherent_of_isFiniteLocallyFree hM
  refine isTensorProjective_iff.2 fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  refine ⟨U, hU, hxU, ?_⟩
  let := sectionsTensorModule act U
  have := isScalarTower_sectionsTensorModule act U
  have := (M.isFiniteLocallyFree_iff_forall_isAffineOpen.1 hM U hU).2
  have hdU : IsUnit (algebraMap ℤ Γ(S, U) (Algebra.discr ℤ b)) := by
    simpa using hd.map (S.presheaf.map U.leTop.op).hom
  have := (TauCeti.Algebra.isUnit_algebraMap_discr_iff_etale_baseChange b Γ(S, U)).1 hdU
  exact Algebra.FormallyUnramified.projective_of_restrictScalars Γ(S, U) (Γ(S, U) ⊗[ℤ] R) Γ(M, U)

/-- **Automatic projectivity over `𝒪_S ⊗ 𝓞 L`**: over a scheme on which the discriminant of the
number field `L` is invertible, every finite locally free sheaf with an action of `𝓞 L` is locally
projective over `𝒪_S ⊗ 𝓞 L`. -/
theorem isTensorProjective_of_isUnit_discr {L : Type*} [Field L] [NumberField L]
    (hd : IsUnit ((NumberField.discr L : ℤ) : Γ(S, ⊤))) (act : 𝓞 L →+* End M)
    (hM : isFiniteLocallyFree S M) : IsTensorProjective act := by
  classical
  exact isTensorProjective_of_isUnit_algebraDiscr (NumberField.RingOfIntegers.basis L)
    (by rwa [NumberField.discr_eq_discr]) act hM

end AlgebraicGeometry.Scheme.Modules
