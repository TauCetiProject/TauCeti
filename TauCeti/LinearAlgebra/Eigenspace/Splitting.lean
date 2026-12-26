/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.LinearAlgebra.Eigenspace.Comp
import TauCeti.LinearAlgebra.Eigenspace.Smul

/-!
# Eigenvalues of complementary parts of two splittings

Let `W`, `H` and `Λ` be modules. Consider linear maps `J, E' : H → W`, `C, B' : Λ → W`,
`E, J' : W → H` and `B, C' : W → Λ` that split the identity of `W` in two ways,
`J E + C B = 1` and `E' J' + B' C' = 1`, and satisfy `E J = 1` and `C' B' = 1`. Then the
endomorphism `(E E') (J' J)` of `H` and the endomorphism `(C' C) (B B')` of `Λ` have the same
spectrum, and eigenspaces of the same `finrank`, away from `1`.

The reason is that the maps `f = C' J : H → Λ` and `g = E B' : Λ → H` satisfy
`(E E') (J' J) = 1 - g f` and `(C' C) (B B') = 1 - f g`, and that `g f` and `f g` have the same
nonzero eigenvalues.

When the second splitting is the transpose of the first for an inner product on `W`, this compares
the two complementary parts of a preconditioned operator, as in the comparison of the BDDC and
FETI-DP methods of domain decomposition. There `B C = 1` and `J' E' = 1` also hold, so both
splittings write `W` as a direct sum of copies of `H` and `Λ`; the results here do not need this.

## Main results

* `LinearMap.spectrum_comp_sdiff_one_of_splittings`: equal spectra away from `1`.
* `LinearMap.finrank_eigenspace_comp_of_splittings`: eigenspaces of equal `finrank` away from `1`.
-/

public section

open Module Module.End
open scoped Pointwise

namespace LinearMap

/-- If `E J = 1` and `E' J' + B' C' = 1`, then `(E E') (J' J) = 1 - (E B') (C' J)`. -/
private theorem comp_eq_one_sub_of_splitting {R W H Λ : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H] [AddCommGroup Λ] [Module R Λ]
    {E : W →ₗ[R] H} {J : H →ₗ[R] W} {E' : H →ₗ[R] W} {J' : W →ₗ[R] H} {B' : Λ →ₗ[R] W}
    {C' : W →ₗ[R] Λ} (hEJ : E ∘ₗ J = id) (h' : E' ∘ₗ J' + B' ∘ₗ C' = id) :
    (E ∘ₗ E') ∘ₗ (J' ∘ₗ J) = 1 - (E ∘ₗ B') ∘ₗ (C' ∘ₗ J) := by
  rw [one_eq_id]
  refine eq_sub_of_add_eq ?_
  calc (E ∘ₗ E') ∘ₗ (J' ∘ₗ J) + (E ∘ₗ B') ∘ₗ (C' ∘ₗ J)
    _ = E ∘ₗ (E' ∘ₗ J' + B' ∘ₗ C') ∘ₗ J := by simp only [comp_add, add_comp, comp_assoc]
    _ = id := by rw [h', id_comp, hEJ]

section Field

private theorem spectrum_one_sub_sdiff_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : End K V) : spectrum K (1 - f) \ {1} = {1} - spectrum K f \ {0} := by
  rw [← map_one (algebraMap K (End K V)), ← spectrum.singleton_sub_eq, Set.singleton_sub,
    Set.singleton_sub, Set.image_sdiff sub_right_injective, Set.image_singleton, sub_zero]

variable {K W H Λ : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
  [AddCommGroup Λ] [Module K Λ]
  {E : W →ₗ[K] H} {J : H →ₗ[K] W} {B : W →ₗ[K] Λ} {C : Λ →ₗ[K] W}
  {E' : H →ₗ[K] W} {J' : W →ₗ[K] H} {B' : Λ →ₗ[K] W} {C' : W →ₗ[K] Λ}

/-- **Complementary parts of two splittings have the same spectrum** away from `1`. For linear
maps with `E J = 1`, `C' B' = 1`, `J E + C B = 1` and `E' J' + B' C' = 1`, the endomorphisms
`(E E') (J' J)` of `H` and `(C' C) (B B')` of `Λ` have the same spectrum, except possibly for
`1`. -/
theorem spectrum_comp_sdiff_one_of_splittings (hEJ : E ∘ₗ J = id) (hCB' : C' ∘ₗ B' = id)
    (h : J ∘ₗ E + C ∘ₗ B = id) (h' : E' ∘ₗ J' + B' ∘ₗ C' = id) :
    spectrum K ((E ∘ₗ E') ∘ₗ (J' ∘ₗ J) : End K H) \ {1} =
      spectrum K ((C' ∘ₗ C) ∘ₗ (B ∘ₗ B') : End K Λ) \ {1} := by
  rw [comp_eq_one_sub_of_splitting hEJ h',
    comp_eq_one_sub_of_splitting hCB' ((add_comm _ _).trans h),
    spectrum_one_sub_sdiff_one, spectrum_one_sub_sdiff_one, spectrum_comp_comm_sdiff_zero]

end Field

variable {R W H Λ : Type*} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H]
  [AddCommGroup Λ] [Module R Λ]
  {E : W →ₗ[R] H} {J : H →ₗ[R] W} {B : W →ₗ[R] Λ} {C : Λ →ₗ[R] W}
  {E' : H →ₗ[R] W} {J' : W →ₗ[R] H} {B' : Λ →ₗ[R] W} {C' : W →ₗ[R] Λ}

/-- **Complementary parts of two splittings have the same eigenvalue multiplicities** away from
`1`: in the setting of `LinearMap.spectrum_comp_sdiff_one_of_splittings`, over a commutative ring,
the two eigenspaces at a scalar `μ` such that `1 - μ` is a unit have the same `finrank`. Since
`finrank` is `0` for spaces of infinite dimension, this does not distinguish an infinite-dimensional
eigenspace from a trivial one. -/
theorem finrank_eigenspace_comp_of_splittings (hEJ : E ∘ₗ J = id) (hCB' : C' ∘ₗ B' = id)
    (h : J ∘ₗ E + C ∘ₗ B = id) (h' : E' ∘ₗ J' + B' ∘ₗ C' = id) {μ : R} (hμ : IsUnit (1 - μ)) :
    finrank R (eigenspace ((E ∘ₗ E') ∘ₗ (J' ∘ₗ J)) μ) =
      finrank R (eigenspace ((C' ∘ₗ C) ∘ₗ (B ∘ₗ B')) μ) := by
  rw [comp_eq_one_sub_of_splitting hEJ h',
    comp_eq_one_sub_of_splitting hCB' ((add_comm _ _).trans h), eigenspace_one_sub,
    eigenspace_one_sub, finrank_eigenspace_comp_comm _ _ hμ]

end LinearMap
