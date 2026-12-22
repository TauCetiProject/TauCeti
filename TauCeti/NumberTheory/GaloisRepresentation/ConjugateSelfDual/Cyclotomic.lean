/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Inverse
import TauCeti.Algebra.Group.Hom.Powers
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational

/-!
# Conjugate self-duality of inverse cyclotomic powers

For any field `F` and subgroup `H` of `Gal(AlgebraicClosure F/F)` (in particular, the fixing
subgroup `E.fixingSubgroup` of an intermediate field `E`), the direct sum of the first `t` powers
of the inverse `ℓ`-adic cyclotomic character on `H` is conjugate self-dual for the conjugation
action of any element normalizing `H` (such as a lift of complex conjugation preserving `E`), over
any topological commutative semiring receiving a continuous ring homomorphism from `ℚ_[ℓ]`.
Whenever `H` has infinite image under `localCyclotomicCharacter ℓ F` (in particular, when
`H = E.fixingSubgroup` for a finite-degree intermediate field `E / ℚ`), the `ℚ_[ℓ]`-valued inverse
cyclotomic character has infinite image and therefore pairwise distinct powers, so the image of
this diagonal representation spans all diagonal matrices over `K`.

## Main results

* `TauCeti.ConjSelfDual.span_range_diagonalRep_inverseCyclotomicCharacter`: whenever `H` has
  infinite image under `localCyclotomicCharacter ℓ F`, the image of `⊕_{e < t} χ ^ e` spans all
  diagonal matrices over `K`.
* `TauCeti.ConjSelfDual.span_range_diagonalRep_inverseCyclotomicCharacter_rat`: specialization to
  the fixing subgroup of a finite-degree intermediate field `E / ℚ`.
* `TauCeti.ConjSelfDual.isConjSelfDual_diagonalRep_inverseCyclotomicCharacter`: for any subgroup
  `H ≤ Gal(AlgebraicClosure F/F)`, the direct sum of the first `t` powers of the inverse `ℓ`-adic
  cyclotomic character on `H` is conjugate self-dual with twist `t`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207:
  `src/New/Congruences/GaloisRepresentations/SelmerHypotheses.lean`
  (`New.Selmer.IsConjSelfDual`), specialized here to powers of the inverse `ℓ`-adic cyclotomic
  character.
-/

public section

noncomputable section

namespace TauCeti.ConjSelfDual

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*}

/-- Whenever `H` has infinite image under `localCyclotomicCharacter ℓ F`, the image of the direct
sum of the first `t` powers of the inverse `ℓ`-adic cyclotomic character on `H` spans all diagonal
matrices over any commutative semiring `K` receiving a ring homomorphism from `ℚ_[ℓ]`. -/
theorem span_range_diagonalRep_inverseCyclotomicCharacter {F : Type*} [Field F] [CommSemiring K]
    (H : Subgroup Gal(AlgebraicClosure F/F))
    [Infinite (H.map (localCyclotomicCharacter ℓ F))]
    (ι : ℚ_[ℓ] →+* K) (t : ℕ) :
    Submodule.span K (Set.range ((inverseCyclotomicCharacter H ι).diagonalRep t)) =
      LinearMap.range (Matrix.diagonalLinearMap (Fin t) K K) := by
  let χ₀ := inverseCyclotomicCharacter H (RingHom.id ℚ_[ℓ])
  have hχ₀ : Function.Injective fun e : Fin t => χ₀ ^ (e : ℕ) :=
    (χ₀.injective_pow_of_infinite_range
      (infinite_range_inverseCyclotomicCharacter H (RingHom.id ℚ_[ℓ]))).comp Fin.val_injective
  rw [inverseCyclotomicCharacter_eq_comp H ι]
  exact χ₀.span_range_diagonalRep_comp ι (χ₀.span_range_diagonalRep hχ₀)

/-- For a finite-degree intermediate field `E / ℚ`, the image of the direct sum of the first `t`
powers of the inverse `ℓ`-adic cyclotomic character on `E.fixingSubgroup` spans all diagonal
matrices over any commutative semiring `K` receiving a ring homomorphism from `ℚ_[ℓ]`. -/
theorem span_range_diagonalRep_inverseCyclotomicCharacter_rat [CommSemiring K]
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E]
    (ι : ℚ_[ℓ] →+* K) (t : ℕ) :
    Submodule.span K (Set.range ((inverseCyclotomicCharacter E.fixingSubgroup ι).diagonalRep t)) =
      LinearMap.range (Matrix.diagonalLinearMap (Fin t) K K) :=
  span_range_diagonalRep_inverseCyclotomicCharacter E.fixingSubgroup ι t

/-- The direct sum of the first `t` powers of the inverse `ℓ`-adic cyclotomic character on a
subgroup `H ≤ Gal(AlgebraicClosure F/F)` is conjugate self-dual with twist `t` over any topological
commutative semiring receiving a continuous ring homomorphism from `ℚ_[ℓ]`. The element `c` acts by
conjugation as an element of the normalizer of `H`, as does a lift of complex conjugation that
preserves an intermediate field. -/
theorem isConjSelfDual_diagonalRep_inverseCyclotomicCharacter {F : Type*} [Field F]
    [CommSemiring K] (H : Subgroup Gal(AlgebraicClosure F/F))
    [TopologicalSpace K] (ι : ℚ_[ℓ] →+* K) (hι : Continuous ι)
    (c : Subgroup.normalizer (↑H : Set Gal(AlgebraicClosure F/F))) (t : ℕ) :
    IsConjSelfDual (H.normalizerMonoidHom c) (inverseCyclotomicCharacter H ι) t
      ((inverseCyclotomicCharacter H ι).diagonalRep t) := by
  let χ₀ := inverseCyclotomicCharacter H (RingHom.id ℚ_[ℓ])
  have hcomp : inverseCyclotomicCharacter H ι = (ι : ℚ_[ℓ] →* K).comp χ₀ :=
    inverseCyclotomicCharacter_eq_comp H ι
  have hcont₀ : Continuous (χ₀.diagonalRep t) :=
    χ₀.continuous_diagonalRep
      (continuous_inverseCyclotomicCharacter H (RingHom.id ℚ_[ℓ]) continuous_id)
  exact
    { continuous := (hcont₀.matrix_map hι).congr fun g => by
        rw [hcomp, χ₀.diagonalRep_comp_ringHom]
      nondegenerate := by
        rw [hcomp]
        exact χ₀.traceBilinForm_restrict_span_range_diagonalRep_comp_nondegenerate ι
      trace_conj := fun g =>
        (inverseCyclotomicCharacter H ι).trace_diagonalRep_eq_pow_mul_trace_inv_of_apply_eq
          (inverseCyclotomicCharacter_normalizerMonoidHom H ι c g) }

end TauCeti.ConjSelfDual
