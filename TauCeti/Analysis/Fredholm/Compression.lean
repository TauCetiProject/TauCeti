/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.Analysis.Normed.Operator.ApproximateInverse
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Range

import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Compressions of operators between ranges of idempotents

For continuous linear endomorphisms `p`, `q` and `T` of a topological module `M`, the
*compression* `ContinuousLinearMap.compress p q T` is the operator `x ↦ q (T x)` from the range of
`p` to the range of `q`. When `p` and `q` are idempotent these ranges are closed complemented
subspaces, and `compress p q T` is the operator `q T p` regarded as a map between them. Toeplitz
operators, the compressions `P u P` of an invertible operator by a projection, and the
compressions `e F e` of the operator of a Fredholm module by an idempotent, from which the index
pairing of a Fredholm module with K-theory is built, are all of this form. The idempotents need
not be self-adjoint, or even defined on a Hilbert space.

Compression is linear in `T` and composes as
`compress q r S ∘ compress p q T = compress p r (S q T)`. A compact operator compresses to a
compact operator, and compression only sees `T` through `T p`. Atkinson's theorem then gives a
Fredholm criterion: `compress p q T` is Fredholm as soon as `compress q p S` inverts it modulo
compact operators, which holds when `p S q T p - p` and `q T p S q - q` are compact
(`ContinuousLinearMap.isFredholm_compress`). In particular, if `T` is
invertible and commutes with an idempotent `p` modulo compact operators, then `p T p` is Fredholm
on the range of `p` (`ContinuousLinearMap.isFredholm_compress_self`), which is the abstract form of
the Fredholm property of Toeplitz operators with invertible symbol.

The same argument with small defects in place of compact ones inverts a compression outright.
The compression of `S` inverts that of `T` up to the compressions of `p S q T p - p` and
`q T p S q - q` (`ContinuousLinearMap.compress_comp_compress_sub_one`), so when both defects have
norm less than one, `compress p q T` is invertible on a Banach space
(`ContinuousLinearMap.isInvertible_compress`), with inverse of norm at most
`‖p S q‖ / (1 - ‖p S q T p - p‖)` and within a corresponding distance of `compress q p S`
(`ContinuousLinearMap.norm_inverse_compress_le`,
`ContinuousLinearMap.norm_inverse_compress_sub_compress_le`). An invertible operator need not have
an invertible compression: the coordinate swap of `𝕜 × 𝕜` compresses to zero on either factor.
What is needed is control of the blocks that leave the range of `p`. For an invertible `T` with
inverse `S`, the defects are `p S [p, T] p` and `p T [p, S] p`, so a compression `p T p` is
invertible once the commutator `[p, T]` is small against `‖p‖² ‖S‖ (1 + ‖T‖ ‖S‖)`
(`ContinuousLinearMap.isInvertible_compress_self`). Invertibility of compressions is also stable:
when `compress q p R` inverts `compress p q T` exactly, the compressions of every `T'` by
idempotents `p'` and `q'` close to `T`, `p` and `q` are invertible, with uniformly bounded
inverses (`ContinuousLinearMap.eventually_isInvertible_compress_and_norm_inverse_le`). This is
how the compression of an operator to the moving ranges of a family of idempotents, such as the
complements of the kernels of a family of Fredholm operators, is inverted with uniform bounds.

## Main definitions

* `ContinuousLinearMap.compress p q T`: the compression `q T p : range p → range q`.

## Main results

* `ContinuousLinearMap.compress_comp_compress`, `ContinuousLinearMap.compress_one`: composition
  of compressions, and the compression of the identity by an idempotent.
* `ContinuousLinearMap.compress_mul_self`: compression only depends on `T p`.
* `IsCompactOperator.compress`: compressions of compact operators are compact.
* `ContinuousLinearMap.isCompactOperator_compress_mul_sub`: if `T` commutes with an idempotent
  `p` modulo compact operators, then compressing `S T` by `p` is the product of the compressions
  modulo compact operators.
* `ContinuousLinearMap.isFredholm_compress`: Atkinson's criterion for compressions.
* `ContinuousLinearMap.isFredholm_compress_self`: the compression of an invertible operator by an
  idempotent commuting with it modulo compact operators is Fredholm.
* `ContinuousLinearMap.isFredholm_compress_add_of_isCompactOperator`,
  `ContinuousLinearMap.index_compress_add_of_isCompactOperator`: perturbing `T` by an operator `K`
  with `K p` compact preserves the Fredholm property and the index of the compression.
* `ContinuousLinearMap.index_compress_mul`: if `T` commutes with an idempotent `p` modulo compact
  operators, the index of the compression of `S T` by `p` is the sum of the indices.
* `ContinuousLinearMap.index_compress_conj`, `ContinuousLinearMap.index_compress_conjStarAlgEquiv`:
  conjugating by an isomorphism, or by a unitary of Hilbert spaces, preserves the index of the
  compression.
* `ContinuousLinearMap.index_compress_eq_zero`: a compression with a two-sided inverse among the
  compressions has index zero.
* `ContinuousLinearMap.compress_prodMap`, `ContinuousLinearMap.index_compress_prodMap`,
  `ContinuousLinearMap.index_compress_withLpProdMap`: compressions of products and block sums are
  the products of the compressions, and their indices add.
* `ContinuousLinearMap.compress_comp_compress_sub_one`: the defect of a compressed left inverse.
* `ContinuousLinearMap.isInvertible_compress`, `ContinuousLinearMap.norm_inverse_compress_le`,
  `ContinuousLinearMap.norm_inverse_compress_sub_compress_le`: a compression is invertible when
  the compression of `S` inverts it up to defects of norm less than one, with bounds on the
  inverse.
* `ContinuousLinearMap.isInvertible_compress_self`,
  `ContinuousLinearMap.norm_inverse_compress_self_le`: the compression of an invertible operator
  by an idempotent nearly commuting with it is invertible.
* `ContinuousLinearMap.eventually_isInvertible_compress_and_norm_inverse_le`: invertible
  compressions stay invertible, with bounded inverses, when the idempotents and the operator
  move.

## References

* R. G. Douglas, *Banach Algebra Techniques in Operator Theory*, second edition, Springer GTM 179,
  Chapter 7.
* N. Higson, J. Roe, *Analytic K-Homology*, Oxford Mathematical Monographs (2000), Chapter 8,
  §8.7.
-/

public section

namespace ContinuousLinearMap

section Semiring

variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]

/-- The **compression** of `T` by `p` and `q`: the operator `x ↦ q (T x)` from the range of `p`
to the range of `q`. For idempotents `p` and `q` it is the operator `q T p` regarded as a map
between these ranges. -/
def compress (p q T : M →L[R] M) : p.range →L[R] q.range :=
  (q * T).restrict fun x _ ↦ ⟨T x, rfl⟩

/-- The compression of `T` by `p` and `q` applies `q ∘ T`. -/
@[simp]
theorem coe_compress_apply (p q T : M →L[R] M) (x : p.range) :
    (compress p q T x : M) = q (T x) :=
  (rfl)

/-- **Composition of compressions.** Compressing `T` by `p` and `q` and then `S` by `q` and `r`
is compressing `S q T` by `p` and `r`. -/
theorem compress_comp_compress (p q r S T : M →L[R] M) :
    compress q r S ∘L compress p q T = compress p r (S * q * T) := by
  ext x
  simp

/-- The compression of the zero operator is zero. -/
@[simp]
theorem compress_zero (p q : M →L[R] M) : compress p q 0 = 0 := by
  ext x
  simp

end Semiring

section CommSemiring

variable {R M : Type*} [CommSemiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [ContinuousConstSMul R M]

/-- Compression commutes with scalar multiplication. -/
@[simp]
theorem compress_smul (c : R) (p q T : M →L[R] M) : compress p q (c • T) = c • compress p q T := by
  ext x
  simp

end CommSemiring

section Ring

variable {R M : Type*} [Ring R] [TopologicalSpace M] [AddCommGroup M] [Module R M]

/-- The compression of the identity by an idempotent `p` is the identity of its range. -/
@[simp]
theorem compress_one {p : M →L[R] M} (hp : IsIdempotentElem p) : compress p p 1 = 1 := by
  ext x
  simp [IsIdempotentElem.apply_coe_range hp]

/-- The compression by an idempotent `p` only depends on `T p`. -/
theorem compress_mul_self {p : M →L[R] M} (hp : IsIdempotentElem p) (q T : M →L[R] M) :
    compress p q (T * p) = compress p q T := by
  ext x
  simp [IsIdempotentElem.apply_coe_range hp]

/-- The compression into the range of an idempotent `q` only depends on `q T`. -/
theorem compress_self_mul {q : M →L[R] M} (hq : IsIdempotentElem q) (p T : M →L[R] M) :
    compress p q (q * T) = compress p q T := by
  ext x
  simpa using congr($hq.eq (T x))

/-- If `S q T p = p` for an idempotent `p`, then the compression of `S` by `q` and `p` is a left
inverse of the compression of `T` by `p` and `q`. -/
theorem compress_comp_compress_eq_one {p q S T : M →L[R] M} (hp : IsIdempotentElem p)
    (h : S * q * T * p = p) : compress q p S ∘L compress p q T = 1 := by
  rw [compress_comp_compress, ← compress_mul_self hp, h, ← compress_one hp,
    ← compress_mul_self hp p 1, one_mul]

/-- **Invertible compressions have index zero.** If `S q T p = p` and `T p S q = q` for
idempotents `p` and `q`, then the compression of `T` from the range of `p` to the range of `q` is
invertible, with inverse the compression of `S`, so its index is zero. -/
theorem index_compress_eq_zero {p q S T : M →L[R] M} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hpq : S * q * T * p = p) (hqp : T * p * S * q = q) :
    (compress p q T).index = 0 := by
  have hl := compress_comp_compress_eq_one hp hpq
  have hr := compress_comp_compress_eq_one hq hqp
  refine index_eq_zero_of_bijective _
    ⟨Function.LeftInverse.injective (g := compress q p S) fun x ↦ ?_,
      Function.RightInverse.surjective (g := compress q p S) fun y ↦ ?_⟩
  · simpa using congr($hl x)
  · simpa using congr($hr y)

variable [IsTopologicalAddGroup M]

/-- Compression is additive. -/
@[simp]
theorem compress_add (p q S T : M →L[R] M) :
    compress p q (S + T) = compress p q S + compress p q T := by
  ext x
  simp

/-- Compression commutes with negation. -/
@[simp]
theorem compress_neg (p q T : M →L[R] M) : compress p q (-T) = -compress p q T := by
  ext x
  simp

/-- Compression commutes with subtraction. -/
@[simp]
theorem compress_sub (p q S T : M →L[R] M) :
    compress p q (S - T) = compress p q S - compress p q T := by
  ext x
  simp

/-- **The defect of a compressed left inverse.** For an idempotent `p`, composing the compression
of `T` by `p` and `q` with the compression of `S` by `q` and `p` differs from the identity of the
range of `p` by the compression of `p S q T p - p`. -/
theorem compress_comp_compress_sub_one {p : M →L[R] M} (hp : IsIdempotentElem p)
    (q S T : M →L[R] M) :
    compress q p S ∘L compress p q T - 1 = compress p p (p * S * q * T * p - p) := by
  have hpp (y : M) : p (p y) = p y := congr($hp.eq y)
  ext x
  simp [hpp, IsIdempotentElem.apply_coe_range hp x]

/-- The compression of a compact operator, with values in a closed range, is compact. -/
theorem _root_.IsCompactOperator.compress [T1Space M] {T : M →L[R] M} (hT : IsCompactOperator T)
    (p : M →L[R] M) {q : M →L[R] M} (hq : IsIdempotentElem q) :
    IsCompactOperator (compress p q T) :=
  ((hT.clm_comp q).comp_clm p.range.subtypeL).codRestrict _
    (IsIdempotentElem.isClosed_range hq)

/-- If `K p` is compact for an idempotent `p`, then the compression of `K` by `p` and an
idempotent `q` is compact. -/
theorem isCompactOperator_compress_of_isCompactOperator_mul [T1Space M] {p q K : M →L[R] M}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hK : IsCompactOperator (K * p)) :
    IsCompactOperator (compress p q K) := by
  rw [← compress_mul_self hp]
  exact hK.compress p hq

/-- **Compressions of products.** If `T p - p T` is compact for an idempotent `p`, then the
compression of `S T` by `p` is the product of the compressions of `S` and `T` modulo compact
operators: `p S T p - (p S p) (p T p) = p S (T p - p T) p`. -/
theorem isCompactOperator_compress_mul_sub [T1Space M] {p : M →L[R] M} (hp : IsIdempotentElem p)
    (S : M →L[R] M) {T : M →L[R] M} (hT : IsCompactOperator (T * p - p * T)) :
    IsCompactOperator (compress p p (S * T) - compress p p S ∘L compress p p T) := by
  have h : compress p p (S * T) - compress p p S ∘L compress p p T =
      compress p p (S * (T * p - p * T) * p) := by
    rw [compress_comp_compress, ← compress_sub, ← compress_mul_self hp p (S * T - S * p * T)]
    congr 1
    rw [show S * (T * p - p * T) * p = S * T * (p * p) - S * p * T * p by noncomm_ring, hp.eq]
    noncomm_ring
  rw [h]
  exact ((hT.mul_left S).mul_right p).compress p hp

end Ring

section Conj

variable {R M N : Type*} [Ring R] [TopologicalSpace M] [AddCommGroup M] [Module R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] (U : M ≃L[R] N)

/-- An isomorphism `U` carries the range of `p` onto the range of `U p U⁻¹`. -/
theorem _root_.ContinuousLinearEquiv.map_range_eq_range_conj (p : M →L[R] M) :
    p.range.map (U : M →ₗ[R] N) = ((U : M →L[R] N) ∘L p ∘L (U.symm : N →L[R] M)).range := by
  rw [toLinearMap_comp, toLinearMap_comp, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  exact LinearMap.range_eq_top.2 U.symm.surjective

/-- **Conjugation of compressions.** Conjugating `p`, `q` and `T` by an isomorphism `U`
conjugates the compression of `T` by the isomorphisms of ranges induced by `U`. -/
theorem compress_conj (p q T : M →L[R] M) :
    compress ((U : M →L[R] N) ∘L p ∘L (U.symm : N →L[R] M))
        ((U : M →L[R] N) ∘L q ∘L (U.symm : N →L[R] M))
        ((U : M →L[R] N) ∘L T ∘L (U.symm : N →L[R] M)) =
      (ContinuousLinearEquiv.ofSubmodules U q.range
          ((U : M →L[R] N) ∘L q ∘L (U.symm : N →L[R] M)).range (U.map_range_eq_range_conj q) :
          q.range →L[R] _) ∘L compress p q T ∘L
        ((ContinuousLinearEquiv.ofSubmodules U p.range
          ((U : M →L[R] N) ∘L p ∘L (U.symm : N →L[R] M)).range
            (U.map_range_eq_range_conj p)).symm : _ →L[R] p.range) := by
  ext x
  simp only [coe_compress_apply, coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.ofSubmodules_apply, ContinuousLinearEquiv.ofSubmodules_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply]

/-- Conjugating `p`, `q` and `T` by an isomorphism does not change the index of the
compression. -/
@[simp]
theorem index_compress_conj (p q T : M →L[R] M) :
    (compress ((U : M →L[R] N) ∘L p ∘L (U.symm : N →L[R] M))
        ((U : M →L[R] N) ∘L q ∘L (U.symm : N →L[R] M))
        ((U : M →L[R] N) ∘L T ∘L (U.symm : N →L[R] M))).index = (compress p q T).index := by
  rw [compress_conj, index_equiv_comp, index_comp_equiv]

end Conj

section ConjStarAlgEquiv

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Conjugating `p`, `q` and `T` by a unitary `U` of Hilbert spaces does not change the index of
the compression. -/
@[simp]
theorem index_compress_conjStarAlgEquiv (U : H ≃ₗᵢ[𝕜] K) (p q T : H →L[𝕜] H) :
    (compress (U.conjStarAlgEquiv p) (U.conjStarAlgEquiv q) (U.conjStarAlgEquiv T)).index =
      (compress p q T).index := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply, LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    index_compress_conj]

end ConjStarAlgEquiv

section Prod

variable {R M₁ M₂ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]

/-- **Compressions of Cartesian products.** Compressing a product `T₁ × T₂` by products of
endomorphisms is the product of the compressions, read through the identification
`ContinuousLinearMap.rangeProdMapEquiv` of the range of a product with the product of the
ranges. -/
theorem compress_prodMap (p₁ q₁ T₁ : M₁ →L[R] M₁) (p₂ q₂ T₂ : M₂ →L[R] M₂) :
    compress (p₁.prodMap p₂) (q₁.prodMap q₂) (T₁.prodMap T₂) =
      ((rangeProdMapEquiv q₁ q₂).symm : q₁.range × q₂.range →L[R] (q₁.prodMap q₂).range) ∘L
        (compress p₁ q₁ T₁).prodMap (compress p₂ q₂ T₂) ∘L
          (rangeProdMapEquiv p₁ p₂ : (p₁.prodMap p₂).range →L[R] p₁.range × p₂.range) := by
  ext x
  · simp only [coe_compress_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
      coe_rangeProdMapEquiv_symm_apply, coe_prodMap', Prod.map_fst,
      coe_rangeProdMapEquiv_apply_fst]
  · simp only [coe_compress_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
      coe_rangeProdMapEquiv_symm_apply, coe_prodMap', Prod.map_snd,
      coe_rangeProdMapEquiv_apply_snd]

end Prod

section IndexProd

open scoped ENNReal

variable {K M₁ M₂ : Type*} [NontriviallyNormedField K]
  [TopologicalSpace M₁] [AddCommGroup M₁] [Module K M₁]
  [TopologicalSpace M₂] [AddCommGroup M₂] [Module K M₂]
  {p₁ q₁ T₁ : M₁ →L[K] M₁} {p₂ q₂ T₂ : M₂ →L[K] M₂}

/-- **The index of a compressed product** is the sum of the indices of the compressions, when
these are Fredholm. -/
theorem index_compress_prodMap (h₁ : (compress p₁ q₁ T₁).IsFredholm)
    (h₂ : (compress p₂ q₂ T₂).IsFredholm) :
    (compress (p₁.prodMap p₂) (q₁.prodMap q₂) (T₁.prodMap T₂)).index =
      (compress p₁ q₁ T₁).index + (compress p₂ q₂ T₂).index := by
  rw [compress_prodMap, index_equiv_comp, index_comp_equiv, h₁.index_prodMap h₂]

/-- **The index of a compressed block sum** on an `L^r` product is the sum of the indices of the
compressions of the blocks, when these are Fredholm. -/
theorem index_compress_withLpProdMap (r : ℝ≥0∞) (h₁ : (compress p₁ q₁ T₁).IsFredholm)
    (h₂ : (compress p₂ q₂ T₂).IsFredholm) :
    (compress (p₁.withLpProdMap r p₂) (q₁.withLpProdMap r q₂) (T₁.withLpProdMap r T₂)).index =
      (compress p₁ q₁ T₁).index + (compress p₂ q₂ T₂).index := by
  have h := index_compress_conj (WithLp.prodContinuousLinearEquiv r K M₁ M₂).symm
    (p₁.prodMap p₂) (q₁.prodMap q₂) (T₁.prodMap T₂)
  rw [ContinuousLinearEquiv.symm_symm] at h
  rw [withLpProdMap_def, withLpProdMap_def, withLpProdMap_def, h, index_compress_prodMap h₁ h₂]

end IndexProd

/-- For a two-sided inverse `S` of `T` in a ring, the commutator `[S, p]` is `S [p, T] S`. -/
private theorem mul_sub_mul_eq_of_mul_eq_one {R : Type*} [Ring R] {p S T : R} (hST : S * T = 1)
    (hTS : T * S = 1) : S * p - p * S = S * (p * T - T * p) * S :=
  calc S * p - p * S = S * p * (T * S) - S * T * p * S := by rw [hST, hTS, one_mul, mul_one]
    _ = S * (p * T - T * p) * S := by noncomm_ring

/-- For a left inverse `S` of `T` and an idempotent `p` of a ring, the defect `p S p T p - p` is
`p S [p, T] p`. -/
private theorem mul_inv_mul_compress_sub_eq {R : Type*} [Ring R] {p S T : R}
    (hp : IsIdempotentElem p) (hST : S * T = 1) :
    p * S * p * T * p - p = p * S * (p * T - T * p) * p :=
  calc p * S * p * T * p - p = p * S * p * T * p - p * (S * T) * p * p := by
        rw [hST, mul_one, hp.eq, hp.eq]
    _ = p * S * (p * T - T * p) * p := by noncomm_ring

section Fredholm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {p q : E →L[𝕜] E}

omit [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜] [CompleteSpace E] in
/-- `compress q p S` inverts `compress p q T` on the left modulo compact operators when
`p S q T p - p` is compact. -/
private theorem isCompactOperator_compress_comp_compress_sub_one (hp : IsIdempotentElem p)
    {S T : E →L[𝕜] E} (h : IsCompactOperator (p * S * q * T * p - p)) :
    IsCompactOperator (compress q p S ∘L compress p q T - 1 : p.range →L[𝕜] p.range) := by
  rw [compress_comp_compress_sub_one hp]
  exact h.compress p hp

/-- **Atkinson's criterion for compressions.** Let `p` and `q` be idempotents of a Banach space.
If `p S q T p - p` and `q T p S q - q` are compact, then the compression of `T`, from the range of
`p` to the range of `q`, is Fredholm, with parametrix the compression of `S`. -/
theorem isFredholm_compress (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) {S T : E →L[𝕜] E}
    (hpq : IsCompactOperator (p * S * q * T * p - p))
    (hqp : IsCompactOperator (q * T * p * S * q - q)) :
    (compress p q T).IsFredholm := by
  have := IsIdempotentElem.completeSpace_range hp
  have := IsIdempotentElem.completeSpace_range hq
  exact .of_isCompactOperator_comp_sub_one (S := compress q p S)
    (isCompactOperator_compress_comp_compress_sub_one hp hpq)
    (isCompactOperator_compress_comp_compress_sub_one hq hqp)

/-- **Compressions of invertible operators.** If `T` is invertible and commutes with an idempotent
`p` modulo compact operators, then the compression `p T p` of `T` to the range of `p` is Fredholm,
with parametrix the compression of `T⁻¹`. -/
theorem isFredholm_compress_self (hp : IsIdempotentElem p) {S T : E →L[𝕜] E} (hST : S * T = 1)
    (hTS : T * S = 1) (hT : IsCompactOperator (p * T - T * p)) :
    (compress p p T).IsFredholm := by
  -- `[S, p] = S [p, T] S` is compact as well.
  have hS : IsCompactOperator (p * S - S * p) := by
    rw [isCompactOperator_sub_comm, mul_sub_mul_eq_of_mul_eq_one hST hTS]
    exact (hT.mul_left S).mul_right S
  refine isFredholm_compress hp hp (S := S) ?_ ?_
  · rw [mul_inv_mul_compress_sub_eq hp hST]
    exact (hT.mul_left (p * S)).mul_right p
  · rw [mul_inv_mul_compress_sub_eq hp hTS]
    exact (hS.mul_left (p * T)).mul_right p

/-- **Relatively compact perturbations of compressions.** If the compression of `T` is Fredholm
and `K p` is compact, then the compression of `T + K` is Fredholm. -/
theorem isFredholm_compress_add_of_isCompactOperator (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) {T K : E →L[𝕜] E} (hT : (compress p q T).IsFredholm)
    (hK : IsCompactOperator (K * p)) : (compress p q (T + K)).IsFredholm := by
  have := IsIdempotentElem.completeSpace_range hp
  have := IsIdempotentElem.completeSpace_range hq
  rw [compress_add]
  exact hT.add_of_isCompactOperator (isCompactOperator_compress_of_isCompactOperator_mul hp hq hK)

/-- **Relatively compact perturbations of compressions.** If the compression of `T` is Fredholm
and `K p` is compact, then the compression of `T + K` has the same index. -/
theorem index_compress_add_of_isCompactOperator (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) {T K : E →L[𝕜] E} (hT : (compress p q T).IsFredholm)
    (hK : IsCompactOperator (K * p)) : (compress p q (T + K)).index = (compress p q T).index := by
  have := IsIdempotentElem.completeSpace_range hp
  have := IsIdempotentElem.completeSpace_range hq
  rw [compress_add]
  exact index_add_of_isCompactOperator hT
    (isCompactOperator_compress_of_isCompactOperator_mul hp hq hK)

/-- **Index of a compressed product.** If the compressions of `S` and `T` by an idempotent `p` are
Fredholm and `T p - p T` is compact, then the index of the compression of `S T` is the sum of
their indices. -/
theorem index_compress_mul (hp : IsIdempotentElem p) {S T : E →L[𝕜] E}
    (hS : (compress p p S).IsFredholm) (hT : (compress p p T).IsFredholm)
    (hTc : IsCompactOperator (T * p - p * T)) :
    (compress p p (S * T)).index = (compress p p S).index + (compress p p T).index := by
  have := IsIdempotentElem.completeSpace_range hp
  rw [← add_sub_cancel (compress p p S ∘L compress p p T) (compress p p (S * T)),
    index_add_of_isCompactOperator (hS.comp hT) (isCompactOperator_compress_mul_sub hp S hTc)]
  exact index_comp hS hT

end Fredholm

section Invertible

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p q : E →L[𝕜] E}

/-- The norm of the compression of `T` by `p` and `q` is at most the norm of `q T`. -/
theorem norm_compress_le (p q T : E →L[𝕜] E) : ‖compress p q T‖ ≤ ‖q * T‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun x ↦ (q * T).le_opNorm x

/-- The norm of the compression of `T` by an idempotent `p` and by `q` is at most the norm of
`q T p`. -/
theorem norm_compress_le_of_isIdempotentElem (hp : IsIdempotentElem p) (q T : E →L[𝕜] E) :
    ‖compress p q T‖ ≤ ‖q * T * p‖ := by
  rw [← compress_mul_self hp, mul_assoc]
  exact norm_compress_le p q (T * p)

/-- The compression of the defect `p S q T p - p` has norm at most that of the defect. -/
private theorem norm_compress_defect_le (hp : IsIdempotentElem p) (S T : E →L[𝕜] E) :
    ‖compress p p (p * S * q * T * p - p)‖ ≤ ‖p * S * q * T * p - p‖ := by
  have h : p * (p * S * q * T * p - p) = p * S * q * T * p - p := by
    simp only [mul_sub, ← mul_assoc, hp.eq]
  simpa only [h] using norm_compress_le p p (p * S * q * T * p - p)

/-- **Invertibility of compressions from approximate inverses.** Let `p` and `q` be idempotents of
a Banach space. If `p S q T p - p` and `q T p S q - q` have norm less than one, then the
compression of `T`, from the range of `p` to the range of `q`, is invertible: the compression of
`S` inverts it up to these defects. This is the norm analogue of Atkinson's criterion
`ContinuousLinearMap.isFredholm_compress`, with compact defects replaced by small ones. -/
theorem isInvertible_compress [CompleteSpace E] (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) {S T : E →L[𝕜] E} (hpq : ‖p * S * q * T * p - p‖ < 1)
    (hqp : ‖q * T * p * S * q - q‖ < 1) :
    (compress p q T).IsInvertible := by
  have := IsIdempotentElem.completeSpace_range hp
  have := IsIdempotentElem.completeSpace_range hq
  refine isInvertible_of_norm_one_sub_comp_lt_one (R := compress q p S) ?_ ?_
  · rw [norm_sub_rev, compress_comp_compress_sub_one hp]
    exact (norm_compress_defect_le hp S T).trans_lt hpq
  · rw [norm_sub_rev, compress_comp_compress_sub_one hq]
    exact (norm_compress_defect_le hq T S).trans_lt hqp

/-- **The inverse of an invertible compression is bounded by an approximate inverse.** If the
compression of `T` by an idempotent `p` and an idempotent `q` is invertible and
`‖p S q T p - p‖ < 1`, its inverse has norm at most `‖p S q‖ / (1 - ‖p S q T p - p‖)`. -/
theorem norm_inverse_compress_le (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    {S T : E →L[𝕜] E} (hT : (compress p q T).IsInvertible) (hpq : ‖p * S * q * T * p - p‖ < 1) :
    ‖(compress p q T).inverse‖ ≤ ‖p * S * q‖ / (1 - ‖p * S * q * T * p - p‖) := by
  have hd : ‖(1 : p.range →L[𝕜] p.range) - compress q p S ∘L compress p q T‖ ≤
      ‖p * S * q * T * p - p‖ := by
    rw [norm_sub_rev, compress_comp_compress_sub_one hp]
    exact norm_compress_defect_le hp S T
  refine (norm_inverse_le_of_norm_one_sub_comp_lt_one hT _ (hd.trans_lt hpq)).trans ?_
  exact div_le_div₀ (norm_nonneg _) (norm_compress_le_of_isIdempotentElem hq p S)
    (sub_pos.2 hpq) (sub_le_sub_left hd 1)

/-- **The compression of an approximate inverse approximates the inverse of a compression.** If
the compression of `T` by an idempotent `p` and an idempotent `q` is invertible and
`‖p S q T p - p‖ < 1`, its inverse is within `‖p S q T p - p‖ ‖p S q‖ / (1 - ‖p S q T p - p‖)` of
the compression of `S` by `q` and `p`. -/
theorem norm_inverse_compress_sub_compress_le (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    {S T : E →L[𝕜] E} (hT : (compress p q T).IsInvertible) (hpq : ‖p * S * q * T * p - p‖ < 1) :
    ‖(compress p q T).inverse - compress q p S‖ ≤
      ‖p * S * q * T * p - p‖ * ‖p * S * q‖ / (1 - ‖p * S * q * T * p - p‖) := by
  have hd : ‖(1 : p.range →L[𝕜] p.range) - compress q p S ∘L compress p q T‖ ≤
      ‖p * S * q * T * p - p‖ := by
    rw [norm_sub_rev, compress_comp_compress_sub_one hp]
    exact norm_compress_defect_le hp S T
  refine (norm_inverse_sub_le_of_norm_one_sub_comp_lt_one hT _ (hd.trans_lt hpq)).trans ?_
  exact div_le_div₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul hd (norm_compress_le_of_isIdempotentElem hq p S) (norm_nonneg _)
      (norm_nonneg _)) (sub_pos.2 hpq) (sub_le_sub_left hd 1)

variable [CompleteSpace E]

/-- **Compressions of operators nearly commuting with an idempotent.** Let `T` be invertible, with
inverse `S`, and let `p` be an idempotent. If the commutator `[p, T]` is so small that
`‖p‖² ‖S‖ (1 + ‖T‖ ‖S‖) ‖p T - T p‖ < 1`, then the compression `p T p` of `T` to the range of `p`
is invertible. This is the norm analogue of `ContinuousLinearMap.isFredholm_compress_self`; with no
bound on the commutator it fails, as for the coordinate swap of `𝕜 × 𝕜`, whose compression to
either factor is zero. -/
theorem isInvertible_compress_self (hp : IsIdempotentElem p) {S T : E →L[𝕜] E} (hST : S * T = 1)
    (hTS : T * S = 1) (h : ‖p‖ ^ 2 * ‖S‖ * (1 + ‖T‖ * ‖S‖) * ‖p * T - T * p‖ < 1) :
    (compress p p T).IsInvertible := by
  set δ := ‖p * T - T * p‖
  refine isInvertible_compress hp hp (S := S) (lt_of_le_of_lt ?_ h) (lt_of_le_of_lt ?_ h)
  · -- `p S p T p - p = p S [p, T] p`.
    rw [mul_inv_mul_compress_sub_eq hp hST]
    calc ‖p * S * (p * T - T * p) * p‖ ≤ ‖p‖ * ‖S‖ * δ * ‖p‖ := by
          grw [norm_mul_le, norm_mul_le, norm_mul_le]
      _ ≤ ‖p‖ ^ 2 * ‖S‖ * (1 + ‖T‖ * ‖S‖) * δ := by
          have : 0 ≤ ‖p‖ ^ 2 * ‖S‖ * δ * (‖T‖ * ‖S‖) := by positivity
          nlinarith
  · -- `p T p S p - p = p T [p, S] p` and `[p, S] = -S [p, T] S`.
    rw [mul_inv_mul_compress_sub_eq hp hTS, ← neg_sub (S * p),
      mul_sub_mul_eq_of_mul_eq_one hST hTS]
    calc ‖p * T * -(S * (p * T - T * p) * S) * p‖ ≤ ‖p‖ * ‖T‖ * (‖S‖ * δ * ‖S‖) * ‖p‖ := by
          grw [norm_mul_le, norm_mul_le, norm_mul_le, norm_neg, norm_mul_le, norm_mul_le]
      _ ≤ ‖p‖ ^ 2 * ‖S‖ * (1 + ‖T‖ * ‖S‖) * δ := by
          have : 0 ≤ ‖p‖ ^ 2 * ‖S‖ * δ := by positivity
          nlinarith

omit [CompleteSpace E] in
/-- **The inverse of the compression of an operator nearly commuting with an idempotent.** If `S`
is a left inverse of `T`, the compression `p T p` of `T` to the range of an idempotent `p` is
invertible, and `‖p‖² ‖S‖ ‖p T - T p‖ < 1`, then the inverse of the compression has norm at most
`‖p‖² ‖S‖ / (1 - ‖p‖² ‖S‖ ‖p T - T p‖)`. -/
theorem norm_inverse_compress_self_le (hp : IsIdempotentElem p) {S T : E →L[𝕜] E}
    (hST : S * T = 1) (hT : (compress p p T).IsInvertible)
    (h : ‖p‖ ^ 2 * ‖S‖ * ‖p * T - T * p‖ < 1) :
    ‖(compress p p T).inverse‖ ≤ ‖p‖ ^ 2 * ‖S‖ / (1 - ‖p‖ ^ 2 * ‖S‖ * ‖p * T - T * p‖) := by
  have hd : ‖p * S * p * T * p - p‖ ≤ ‖p‖ ^ 2 * ‖S‖ * ‖p * T - T * p‖ := by
    rw [mul_inv_mul_compress_sub_eq hp hST]
    calc ‖p * S * (p * T - T * p) * p‖ ≤ ‖p‖ * ‖S‖ * ‖p * T - T * p‖ * ‖p‖ := by
          grw [norm_mul_le, norm_mul_le, norm_mul_le]
      _ = ‖p‖ ^ 2 * ‖S‖ * ‖p * T - T * p‖ := by ring
  refine (norm_inverse_compress_le hp hp hT (hd.trans_lt h)).trans ?_
  refine div_le_div₀ (by positivity) ?_ (sub_pos.2 h) (sub_le_sub_left hd 1)
  calc ‖p * S * p‖ ≤ ‖p‖ * ‖S‖ * ‖p‖ := by grw [norm_mul_le, norm_mul_le]
    _ = ‖p‖ ^ 2 * ‖S‖ := by ring

open Filter Topology in
/-- **Invertible compressions persist when the idempotents and the operator move.** Let the
compression of `T` by idempotents `p` and `q` be inverted by the compression of `R`, in that
`R q T p = p` and `T p R q = q`. Then for all idempotents `p'` and `q'` and operators `T'` close
enough to `p`, `q` and `T`, the compression of `T'`, from the range of `p'` to the range of `q'`,
is invertible, with inverse of norm at most `2 (‖p R q‖ + 1)`. -/
theorem eventually_isInvertible_compress_and_norm_inverse_le (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) {R T : E →L[𝕜] E} (hpq : R * q * T * p = p)
    (hqp : T * p * R * q = q) :
    ∀ᶠ x : (E →L[𝕜] E) × (E →L[𝕜] E) × (E →L[𝕜] E) in 𝓝 (p, q, T),
      IsIdempotentElem x.1 → IsIdempotentElem x.2.1 →
        (compress x.1 x.2.1 x.2.2).IsInvertible ∧
          ‖(compress x.1 x.2.1 x.2.2).inverse‖ ≤ 2 * (‖p * R * q‖ + 1) := by
  -- The two defects vanish at `(p, q, T)` and depend continuously on the data.
  have h₁ : ∀ᶠ x : (E →L[𝕜] E) × (E →L[𝕜] E) × (E →L[𝕜] E) in 𝓝 (p, q, T),
      ‖x.1 * R * x.2.1 * x.2.2 * x.1 - x.1‖ < 1 / 2 := by
    have hc : Continuous fun x : (E →L[𝕜] E) × (E →L[𝕜] E) × (E →L[𝕜] E) ↦
        x.1 * R * x.2.1 * x.2.2 * x.1 - x.1 := by fun_prop
    have h0 : p * R * q * T * p - p = 0 := by
      rw [show p * R * q * T * p = p * (R * q * T * p) by simp only [mul_assoc], hpq, hp.eq,
        sub_self]
    have := (hc.tendsto (p, q, T)).norm
    rw [h0, norm_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have h₂ : ∀ᶠ x : (E →L[𝕜] E) × (E →L[𝕜] E) × (E →L[𝕜] E) in 𝓝 (p, q, T),
      ‖x.2.1 * x.2.2 * x.1 * R * x.2.1 - x.2.1‖ < 1 / 2 := by
    have hc : Continuous fun x : (E →L[𝕜] E) × (E →L[𝕜] E) × (E →L[𝕜] E) ↦
        x.2.1 * x.2.2 * x.1 * R * x.2.1 - x.2.1 := by fun_prop
    have h0 : q * T * p * R * q - q = 0 := by
      rw [show q * T * p * R * q = q * (T * p * R * q) by simp only [mul_assoc], hqp, hq.eq,
        sub_self]
    have := (hc.tendsto (p, q, T)).norm
    rw [h0, norm_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have h₃ : ∀ᶠ x : (E →L[𝕜] E) × (E →L[𝕜] E) × (E →L[𝕜] E) in 𝓝 (p, q, T),
      ‖x.1 * R * x.2.1‖ < ‖p * R * q‖ + 1 := by
    have hc : Continuous fun x : (E →L[𝕜] E) × (E →L[𝕜] E) × (E →L[𝕜] E) ↦
        ‖x.1 * R * x.2.1‖ := by fun_prop
    exact (hc.tendsto (p, q, T)).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h₁, h₂, h₃] with x h₁ h₂ h₃ hp' hq'
  have hT := isInvertible_compress hp' hq' (h₁.trans (by norm_num)) (h₂.trans (by norm_num))
  refine ⟨hT, (norm_inverse_compress_le hp' hq' hT (h₁.trans (by norm_num))).trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (x.1 * R * x.2.1), norm_nonneg (p * R * q)]

end Invertible

end ContinuousLinearMap
