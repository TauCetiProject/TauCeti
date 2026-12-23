/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Basic
/-! # Products of local signs on principal ideles

For a quadratic extension of number fields the local norm signs of each `x ∈ Kˣ`, including
`-1`, multiply to one. The finite signs alone multiply to one for nonzero totally positive
elements, in particular positive rationals. This determines a missing ramified sign. -/
public section
namespace TauCeti.ClassFieldTheory
open IsDedekindDomain _root_.NumberField GlobalNumberFields Algebra.IsQuadraticExtension
variable (K : Type) (L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L]
/-- The product of the local norm signs of a principal idele is one. -/
theorem finprod_finiteNormCharacter_mul_prod_infiniteNormCharacter_eq_one (x : Kˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), finiteNormCharacter K L v
      (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x)) *
      ∏ w : InfinitePlace K, infiniteNormCharacter K L w
        (Units.map (algebraMap K w.Completion).toMonoidHom x) = 1 := by
  simpa only [IdeleClassGroup.mk_unitEmbedding, map_one,
    HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
    InfinitePlace.ideleInfiniteCoord_unitEmbedding] using
    (quadraticIdeleClassCharacter_eq_finprod_mul_prod K L
      (IdeleGroup.unitEmbedding (𝓞 K) K x)).symm
/-- The local norm signs of `-1` have product one. -/
theorem finprod_finiteNormCharacter_neg_one_mul_prod_infiniteNormCharacter_neg_one_eq_one :
    (∏ᶠ v : HeightOneSpectrum (𝓞 K), finiteNormCharacter K L v (-1)) *
      ∏ w : InfinitePlace K, infiniteNormCharacter K L w (-1) = 1 := by
  simpa only [RingHom.toMonoidHom_eq_coe, Units.map_neg_one] using
    finprod_finiteNormCharacter_mul_prod_infiniteNormCharacter_eq_one K L (-1)
/-- The finite product is one when the element is a norm everywhere at infinity. -/
theorem finprod_finiteNormCharacter_eq_one_of_forall_isInfiniteLocalNorm {x : Kˣ}
    (hx : ∀ w, IsInfiniteLocalNorm K L w x) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), finiteNormCharacter K L v
      (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x) = 1 := by
  have h := finprod_finiteNormCharacter_mul_prod_infiniteNormCharacter_eq_one K L x
  rwa [Finset.prod_eq_one, mul_one] at h
  intro w _
  rw [infiniteNormCharacter_eq_one_iff_mem_normGroup_baseChange, normGroup_def]
  simpa only [infiniteLocalNormMap] using (isInfiniteLocalNorm_def w x).mp (hx w)
/-- For a nonzero totally positive element of `K`, the finite local norm signs have product one. -/
theorem finprod_finiteNormCharacter_eq_one_of_isTotallyPositive {x : Kˣ}
    (hx : IsTotallyPositive (x : K)) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), finiteNormCharacter K L v
      (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x) = 1 :=
  finprod_finiteNormCharacter_eq_one_of_forall_isInfiniteLocalNorm K L
    (isInfiniteLocalNorm_of_isTotallyPositive hx)

variable (L : Type*) [Field L] [CharZero L] [Algebra.IsQuadraticExtension ℚ L]
/-- At a positive rational number the finite signs alone have product one. -/
theorem finprod_finiteNormCharacter_rat_eq_one_of_pos {x : ℚˣ} (hx : 0 < (x : ℚ)) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ), finiteNormCharacter ℚ L v
      (Units.map (algebraMap ℚ (v.adicCompletion ℚ)).toMonoidHom x) = 1 := by
  -- The statement uses `DivisionRing.toRatAlgebra`, while the general formula specializes
  -- `HeightOneSpectrum.instAlgebraAdicCompletion` to ℚ. Since ring maps out of ℚ are unique,
  -- `Subsingleton.elim` identifies the two maps before we apply `Units.map`.
  refine (finprod_congr fun v ↦ congrArg (finiteNormCharacter ℚ L v) ?_).trans
    (finprod_finiteNormCharacter_eq_one_of_isTotallyPositive ℚ L (x := x)
      (by simpa using isTotallyPositive_ratCast (K := ℚ) hx))
  exact congrArg (fun f : ℚ →+* v.adicCompletion ℚ ↦ Units.map f.toMonoidHom x)
    (Subsingleton.elim _ _)
end TauCeti.ClassFieldTheory
