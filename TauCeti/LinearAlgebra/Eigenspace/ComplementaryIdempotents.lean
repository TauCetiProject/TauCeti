/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Algebra.Algebra.Spectrum.ComplementaryIdempotents
import TauCeti.LinearAlgebra.Eigenspace.Comp
import TauCeti.LinearAlgebra.Projection.LeftInverse

/-!
# Eigenvalues of products of complementary idempotents

For idempotent endomorphisms `p` and `q` of a vector space, `p * q` and `(1 - p) * (1 - q)` have
the same eigenvalues with the same multiplicities away from `0` and `1`. This is the multiplicity
form of `IsIdempotentElem.spectrum_one_sub_mul_one_sub_sdiff_zero_one`: the map `q - μ` carries the
`μ`-eigenspace of `p * q` onto that of `(1 - p) * (1 - q)`. Over a commutative ring the same holds
for every `μ` such that `μ` and `1 - μ` are units.

The statement for maps between different spaces concerns two splittings of a space `W`. The first
writes `W` as a direct sum of `H` and `Λ`, with inclusions `J`, `C` and projections `E`, `B`, so
that `E J = 1` and `J E + C B = 1`. The second does the same with inclusions `E'`, `B'` and
projections `J'`, `C'`. Then the endomorphism `(E E') (J' J)` of `H` and the endomorphism
`(C' C) (B B')` of `Λ` have the same spectrum and the same eigenvalue multiplicities away from `0`
and `1`. When the second splitting is the transpose of the first for an inner product on `W`, this
compares the two complementary parts of a preconditioned operator, as in the comparison of the
BDDC and FETI-DP methods of domain decomposition.

## Main results

* `IsIdempotentElem.finrank_eigenspace_one_sub_mul_one_sub`: equal multiplicities for the products
  of idempotents.
* `LinearMap.spectrum_comp_sdiff_zero_one_of_splittings`: equal spectra for two splittings.
* `LinearMap.finrank_eigenspace_comp_of_splittings`: equal multiplicities for two splittings.
-/

public section

open Module Module.End

variable {R W H Λ : Type*} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup H] [Module R H]
  [AddCommGroup Λ] [Module R Λ]

/-- **Complementary idempotents, with multiplicity.** For idempotent endomorphisms `p` and `q` and
a scalar `μ` such that `μ` and `1 - μ` are units, for instance `μ ≠ 0, 1` in a field, the
`μ`-eigenspaces of `(1 - p) * (1 - q)` and of `p * q` have the same dimension. -/
theorem IsIdempotentElem.finrank_eigenspace_one_sub_mul_one_sub {p q : End R W}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) {μ : R} (h₀ : IsUnit μ)
    (h₁ : IsUnit (1 - μ)) :
    finrank R (eigenspace ((1 - p) * (1 - q)) μ) = finrank R (eigenspace (p * q) μ) := by
  -- The isomorphism `e = q - μ` pulls the first eigenspace back to the second.
  let e := LinearEquiv.ofBijective _
    ((End.isUnit_iff _).1 (hq.isUnit_sub_algebraMap h₀ h₁))
  have hinj := ((End.isUnit_iff _).1
    (hp.isUnit_sub_algebraMap h₁ (by simpa using h₀))).injective
  have hcomap : (eigenspace ((1 - p) * (1 - q)) μ).comap e.toLinearMap =
      eigenspace (p * q) μ := by
    ext x
    have hx := congr($(hp.one_sub_mul_one_sub_sub_algebraMap_mul hq μ) x)
    rw [Submodule.mem_comap, eigenspace_def, eigenspace_def, LinearMap.mem_ker, LinearMap.mem_ker,
      ← Algebra.algebraMap_eq_smul_one]
    refine (Eq.congr_left hx).trans ?_
    rw [LinearMap.neg_apply, neg_eq_zero, mul_apply_eq_comp, map_eq_zero_iff _ hinj]
  rw [← hcomap, Submodule.comap_equiv_eq_map_symm]
  exact (e.symm.finrank_map_eq _).symm

namespace LinearMap

section Field

variable {K W H Λ : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup H] [Module K H]
  [AddCommGroup Λ] [Module K Λ]
  {E : W →ₗ[K] H} {J : H →ₗ[K] W} {B : W →ₗ[K] Λ} {C : Λ →ₗ[K] W}
  {E' : H →ₗ[K] W} {J' : W →ₗ[K] H} {B' : Λ →ₗ[K] W} {C' : W →ₗ[K] Λ}

/-- **Complementary parts of two splittings have the same spectrum** away from `0` and `1`. Here
`W` is split by the inclusions `J`, `C` with projections `E`, `B`, and by the inclusions `E'`, `B'`
with projections `J'`, `C'`. -/
theorem spectrum_comp_sdiff_zero_one_of_splittings (hEJ : E ∘ₗ J = id) (hJE' : J' ∘ₗ E' = id)
    (h : J ∘ₗ E + C ∘ₗ B = id) (h' : E' ∘ₗ J' + B' ∘ₗ C' = id) :
    spectrum K ((E ∘ₗ E') ∘ₗ (J' ∘ₗ J) : End K H) \ {0, 1} =
      spectrum K ((C' ∘ₗ C) ∘ₗ (B ∘ₗ B') : End K Λ) \ {0, 1} := by
  have key := (isIdempotentElem_comp_of_comp_eq_id
    hJE').spectrum_one_sub_mul_one_sub_sdiff_zero_one (𝕜 := K)
      (isIdempotentElem_comp_of_comp_eq_id hEJ)
  rw [one_eq_id, ← eq_sub_of_add_eq' h, ← eq_sub_of_add_eq' h'] at key
  have hH := spectrum_comp_comm_sdiff_zero (E' ∘ₗ J' ∘ₗ J) E
  have hΛ := spectrum_comp_comm_sdiff_zero (C' ∘ₗ C ∘ₗ B) B'
  simp only [Set.insert_eq, ← Set.sdiff_sdiff, mul_eq_comp, comp_assoc] at key hH hΛ ⊢
  rw [hH, ← hΛ, key]

end Field

variable {E : W →ₗ[R] H} {J : H →ₗ[R] W} {B : W →ₗ[R] Λ} {C : Λ →ₗ[R] W}
  {E' : H →ₗ[R] W} {J' : W →ₗ[R] H} {B' : Λ →ₗ[R] W} {C' : W →ₗ[R] Λ}

/-- **Complementary parts of two splittings have the same eigenvalue multiplicities** at every `μ`
such that `μ` and `1 - μ` are units: the version of
`LinearMap.spectrum_comp_sdiff_zero_one_of_splittings` for the dimensions of the eigenspaces. -/
theorem finrank_eigenspace_comp_of_splittings (hEJ : E ∘ₗ J = id) (hJE' : J' ∘ₗ E' = id)
    (h : J ∘ₗ E + C ∘ₗ B = id) (h' : E' ∘ₗ J' + B' ∘ₗ C' = id) {μ : R} (h₀ : IsUnit μ)
    (h₁ : IsUnit (1 - μ)) :
    finrank R (eigenspace ((E ∘ₗ E') ∘ₗ (J' ∘ₗ J)) μ) =
      finrank R (eigenspace ((C' ∘ₗ C) ∘ₗ (B ∘ₗ B')) μ) := by
  have key := (isIdempotentElem_comp_of_comp_eq_id hJE').finrank_eigenspace_one_sub_mul_one_sub
    (isIdempotentElem_comp_of_comp_eq_id hEJ) h₀ h₁
  rw [one_eq_id, ← eq_sub_of_add_eq' h, ← eq_sub_of_add_eq' h'] at key
  have hH := finrank_eigenspace_comp_comm (E' ∘ₗ J' ∘ₗ J) E h₀
  have hΛ := finrank_eigenspace_comp_comm (C' ∘ₗ C ∘ₗ B) B' h₀
  simp only [mul_eq_comp, comp_assoc] at key hH hΛ ⊢
  rw [hH, ← hΛ, key]

end LinearMap
