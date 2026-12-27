/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import TauCeti.Algebra.Regular.SMul

/-!
# Divisible submodules

A submodule `P` of an `R`-module `X` is `c`-divisible (`TauCeti.IsSMulDivisible c P`) when every
element of `P` is `c` times an element of `P`. Two operations produce such submodules.

* If `X` is `c`-divisible and `P` is closed under cancelling `c`, that is `c • x ∈ P` implies
  `x ∈ P`, then `P` is `c`-divisible.
* The image of a `c`-divisible submodule under a linear map is `c`-divisible.

Together: when a nonzero scalar `c` acts invertibly on `X`, for instance on a vector space over the
fraction field of `R`, the image of a saturated submodule of `X` under any linear map is
`c`-divisible. This is how a local condition on the cohomology of a rational representation `V`
propagates to a divisible condition on the cohomology of `V/T`, for a lattice `T`, while its
preimage in the cohomology of `T` has torsion-free quotient
(`Submodule.isTorsionFree_quotient_comap`).

## Main results

* `Submodule.isSMulDivisible_of_smul_mem`: a submodule closed under cancelling `c` in a
  `c`-divisible module is `c`-divisible.
* `Submodule.isSMulDivisible_map`: images of `c`-divisible submodules are `c`-divisible.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press (2000),
  Chapter I, §3.2, Definition 3.4 and the proof of Lemma 3.5.
-/

public section

open TauCeti

namespace Submodule

variable {R X Y : Type*} [Semiring R] [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
  [Module R Y]

/-- **Saturated submodules of divisible modules are divisible.** If multiplication by `c` is
surjective on `X` and `c • x ∈ P` implies `x ∈ P`, then multiplication by `c` is surjective on
`P`. -/
theorem isSMulDivisible_of_smul_mem {P : Submodule R X} {c : R} (hX : IsSMulDivisible c X)
    (hP : ∀ x : X, c • x ∈ P → x ∈ P) : IsSMulDivisible c P :=
  (isSMulDivisible_iff c P).2 fun x ↦ by
    obtain ⟨y, hy : c • y = x⟩ := (isSMulDivisible_iff c X).1 hX x
    exact ⟨⟨y, hP y (hy ▸ x.property)⟩, Subtype.ext hy⟩

/-- **Images of divisible submodules are divisible.** If `P` is `c`-divisible, then so is its
image under any linear map. -/
theorem isSMulDivisible_map {P : Submodule R X} {c : R} (f : X →ₗ[R] Y)
    (hP : IsSMulDivisible c P) : IsSMulDivisible c (P.map f) :=
  hP.of_surjective (f.submoduleMap_surjective P) fun x ↦ Subtype.ext (map_smul f c (x : X))

end Submodule
