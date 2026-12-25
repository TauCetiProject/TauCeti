/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Basic
public import TauCeti.GroupTheory.SpecificGroups.TameGroup
public import TauCeti.RingTheory.Syntomic.StandardSyntomic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.BaseChange
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Dimension
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.RepresentationScheme.Tame.Presentation
import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.BaseChange
import TauCeti.Algebra.AlgebraicGroup.RepresentationScheme.Tame.Dimension
import TauCeti.Algebra.Group.Conj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugacy.Spectrum
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Syntomic.Fiber.Dimension

/-!
# The scheme of representations of the tame group in `GLₙ` is a flat complete intersection

Let `q ≠ 1`. The representations of the tame group `⟨τ, F | F * τ * F⁻¹ = τ ^ q⟩` in `GLₙ` form an
affine scheme over each commutative ring `R`. This file proves that it is flat over `R`, and a
complete intersection of relative dimension `n ^ 2`. No condition on `R` is necessary: for example,
`R` can be `ℤ`, or a ring in which `q` is not invertible.

The scheme has a presentation with `2 * n ^ 2 + 1` generators and `n ^ 2 + 1` relations, so it is
sufficient to show that its geometric fibers have dimension at most `n ^ 2`. Let `X` be an
invertible matrix over an algebraically closed extension of an algebraically closed field `k`, and
let `X` be conjugate to `X ^ q`. The map `μ ↦ μ ^ q` permutes the eigenvalues of `X`, so these are
algebraic over `k`, and `X` is conjugate to a matrix over `k`. The scheme of pairs `(Y, X)` with
`Y * X * Y⁻¹ = X ^ q` thus has dimension at most the dimension of `GLₙ`.

For `q = 1` the scheme consists of the commuting pairs of invertible matrices. It contains the pairs
of diagonal matrices and their conjugates, so its dimension is at least `n ^ 2 + n`, and the results
of this file fail for `n ≠ 0`.

## Main declarations

* `TauCeti.GeneralLinear.isStandardSyntomicOfRelativeDimension_representationAlgebra_tameGroup`: the
  representing algebra is standard syntomic of relative dimension `n ^ 2`.
* `TauCeti.GeneralLinear.flat_representationAlgebra_tameGroup`: it is flat.
* `TauCeti.GeneralLinear.ringKrullDim_representationAlgebra_tameGroup`: over a field it has
  dimension `n ^ 2`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.1.3 and Lemma VIII.1.4.
* J.-F. Dat, D. Helm, R. Kurinczuk and G. Moss, *Moduli of Langlands parameters*, Theorem 4.1.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace GeneralLinear

open RepresentationScheme

universe u

variable {q : ℕ}

/-- The upper bound for the dimension over an algebraically closed field. -/
private theorem ringKrullDim_le_of_isAlgClosed (hq : q ≠ 1) (k : Type u) [Field k]
    [IsAlgClosed k] (n : ℕ) {S : Type u} [Finite S] [DecidableEq S] {s : S → TameGroup q}
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    ringKrullDim (RepresentationAlgebra k (coordinateHopfAlgebra k n) s) ≤ (n ^ 2 : ℕ) := by
  rw [← ringKrullDim_coordinateHopfAlgebra k n]
  refine ringKrullDim_representationAlgebra_tameGroup_le hs fun E _ _ _ y x h ↦ ?_
  obtain ⟨v, hv⟩ := Matrix.GeneralLinearGroup.exists_isConj_map_of_mul_mul_inv_eq_pow (k := k) hq
    (g := pointsMulEquiv n y) (u := pointsMulEquiv n x)
    (by simp only [← map_mul, ← map_inv, ← map_pow, h])
  refine ⟨(pointsMulEquiv n).symm v, ?_⟩
  rw [← (pointsMulEquiv n).isConj_apply_iff, pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply]
  exact hv

/-- The upper bound for the dimension of the fibers. -/
private theorem ringKrullDim_fiber_le (hq : q ≠ 1) {R : Type u} [CommRing R] (n : ℕ)
    {S : Type u} [Finite S] [DecidableEq S] {s : S → TameGroup q}
    (hs : Subgroup.closure (Set.range s) = ⊤) (p : Ideal R) [p.IsPrime] :
    ringKrullDim (p.Fiber (RepresentationAlgebra R (coordinateHopfAlgebra R n) s)) ≤
      (n ^ 2 : ℕ) := by
  cases nonempty_fintype S
  let K := AlgebraicClosure p.ResidueField
  rw [← p.ringKrullDim_tensorProduct_eq_ringKrullDim_fiber K,
    ringKrullDim_eq_of_ringEquiv (baseChangeEquiv K hs).toRingEquiv]
  let e := coordinateHopfAlgebraBaseChangeBialgEquiv R K n
  let φ : coordinateHopfAlgebra K n →ₐc[K] K ⊗[R] coordinateHopfAlgebra R n := e.symm.toBialgHom
  exact (ringKrullDim_le_of_surjective (map hs s (MonoidHom.id _) φ).toRingHom
    (map_surjective hs hs Function.surjective_id e.symm.surjective)).trans
      (ringKrullDim_le_of_isAlgClosed hq K n hs)

variable (hq : q ≠ 1) (n : ℕ) {S : Type*} [Finite S] [DecidableEq S] {s : S → TameGroup q}
  (hs : Subgroup.closure (Set.range s) = ⊤)

include hq hs

/-- **The scheme of representations of the tame group in `GLₙ` is a complete intersection.** For
`q ≠ 1` and each commutative ring `R`, the representing algebra is standard syntomic of relative
dimension `n ^ 2` over `R`. In particular it is flat over `R`. -/
theorem isStandardSyntomicOfRelativeDimension_representationAlgebra_tameGroup (R : Type u)
    [CommRing R] : Algebra.IsStandardSyntomicOfRelativeDimension (n ^ 2) R
      (RepresentationAlgebra R (coordinateHopfAlgebra R n) s) := by
  cases nonempty_fintype S
  -- The dimension bound needs a generating family in the universe of `R`.
  have ht : Subgroup.closure (Set.range fun b : ULift.{u} Bool ↦
      cond b.down (TameGroup.arithFrob q) (TameGroup.τ q)) = ⊤ := by
    rw [← TameGroup.closure_τ_arithFrob]
    exact congrArg _ <| (Equiv.ulift.surjective.range_comp
      fun b ↦ cond b (TameGroup.arithFrob q) (TameGroup.τ q)).trans (Bool.range_eq _)
  obtain ⟨P, -⟩ := exists_presentation_representationAlgebra_tameGroup R n ht
  have := P.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le (n := n ^ 2)
    (by simp only [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]; ring)
    fun p _ _ ↦ ringKrullDim_fiber_le hq n ht p
  exact .of_algEquiv (equivOfGenerators ht hs)

/-- **The scheme of representations of the tame group in `GLₙ` is flat** over each commutative ring,
for `q ≠ 1`. -/
theorem flat_representationAlgebra_tameGroup (R : Type u) [CommRing R] :
    Module.Flat R (RepresentationAlgebra R (coordinateHopfAlgebra R n) s) :=
  (isStandardSyntomicOfRelativeDimension_representationAlgebra_tameGroup hq n hs R).flat

/-- **The dimension of the scheme of representations of the tame group in `GLₙ`** over a field is
`n ^ 2`, for `q ≠ 1`. -/
theorem ringKrullDim_representationAlgebra_tameGroup (k : Type u) [Field k] :
    ringKrullDim (RepresentationAlgebra k (coordinateHopfAlgebra k n) s) = (n ^ 2 : ℕ) := by
  have := isStandardSyntomicOfRelativeDimension_representationAlgebra_tameGroup hq n hs k
  exact Algebra.IsStandardSyntomicOfRelativeDimension.ringKrullDim_of_field _ k _

end GeneralLinear

end TauCeti
