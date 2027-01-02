/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Range

import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Normed.Operator.ApproximateInverse

/-!
# Compressions of operators between ranges of idempotents

For endomorphisms `p` of `M` and `q` of `N` and a continuous linear map `T : M → N`, the
*compression* `ContinuousLinearMap.compress p q T` is the operator `x ↦ q (T x)` from the range of
`p` to the range of `q`. When `p` and `q` are idempotent these ranges are closed complemented
subspaces, and `compress p q T` is the operator `q T p` regarded as a map between them. Toeplitz
operators, the compressions `P u P` of an invertible operator by a projection, and the
compressions `e F e` of the operator of a Fredholm module by an idempotent, from which the index
pairing of a Fredholm module with K-theory is built, are all of this form. The idempotents need
not be self-adjoint, or even defined on a Hilbert space.

Compression is linear in `T` and composes as
`compress q r S ∘ compress p q T = compress p r (S q T)`. A compact operator compresses to a
compact operator. For idempotent `p`, compression only sees `T` through `T p`. Atkinson's theorem
then gives a Fredholm criterion: `compress p q T` is Fredholm as soon as `compress q p S` inverts it
modulo compact operators, which holds when `p S q T p - p` and `q T p S q - q` are compact
(`IsIdempotentElem.isFredholm_compress`). In particular, if `T` is invertible and `q T - T p` is
compact, then `q T p` is Fredholm between the ranges. This includes Toeplitz operators with
continuous invertible symbol, whose multiplication operators commute with the Hardy projection
modulo compact operators.

The compression of `S` inverts that of `T` up to the compressions of `p S q T p - p` and
`q T p S q - q`. If both defects have norm less than one, `compress p q T` is invertible between
the ranges in Banach spaces, with inverse of norm at most `‖p S q‖ / (1 - ‖p S q T p - p‖)`.
When `p S T p = p` and `q T S q = q`, for instance for an inverse pair `T` and `S`, the defects
factor as `p S D p` and `-q D S q`, with `D = q T - T p`. Thus control on `D` alone can give
invertibility on the ranges.

Invertibility of compressions is also stable:
when `compress q p R` inverts `compress p q T` exactly, the compressions of every `T'` by
idempotents `p'` and `q'` close to `T`, `p` and `q` are invertible, with uniformly bounded
inverses (`ContinuousLinearMap.eventually_isInvertible_compress_and_norm_inverse_le`). This is
how the compression of an operator to the moving ranges of a family of idempotents, such as the
complements of the kernels of a family of Fredholm operators, is inverted with uniform bounds.

## Main definitions

* `ContinuousLinearMap.compress p q T`: the compression `q T p : range p → range q`.

## Main results

* `ContinuousLinearMap.compress_def` describes compression as restriction.
* `ContinuousLinearMap.compress_comp_compress` and `IsIdempotentElem.compress_one_eq_one` give the
  composition and identity laws.
* `IsIdempotentElem.compress_comp_self` and `IsIdempotentElem.compress_self_comp` absorb
  idempotents at the endpoints of the compression.
* `ContinuousLinearMap.index_compress_one_one` recovers the index of an uncompressed operator.
* `IsStarProjection.adjoint_compress` identifies the adjoint between orthogonal ranges.
* `IsStarProjection.index_compress_eq_finrank_sub_finrank` computes the index by the two
  kernels for compressions with closed range.
* `IsCompactOperator.compress` states that compressions of compact operators are compact.
* `IsIdempotentElem.isCompactOperator_compress_comp_sub` and `IsIdempotentElem.index_compress_comp`
  give composition modulo compacts and index additivity when `r S (T - q T) p` is compact.
* `IsIdempotentElem.isFredholm_compress` gives Atkinson's criterion for compressions.
* `IsIdempotentElem.isFredholm_compress_of_isCompactOperator_comp_sub` applies when
  `S T - p` and `T S - q` are compact, even for operators between different Banach spaces.
* `IsIdempotentElem.isFredholm_compress_of_isCompactOperator_comp_comp_sub_one_comp` treats
  pairs with `p (S T - 1) p`, `q (T S - 1) q` and `q T - T p` compact, such as inverses modulo
  compact operators.
* `IsIdempotentElem.isFredholm_compress_add_of_isCompactOperator` and
  `IsIdempotentElem.index_compress_add_of_isCompactOperator` treat perturbations by `K`
  with `q K p` compact.
* `ContinuousLinearEquiv.index_compress_conj` and
  `LinearIsometryEquiv.index_compress_conjStarAlgEquiv` give invariance under independent
  changes of coordinates.
* `ContinuousLinearMap.IsFredholm.exists_ker_eq_and_range_eq_and_isCompactOperator_sub_of_index_compress_eq_zero`
  gives a compact perturbation of `q T p` with kernel `ker p` and range `range q` at index zero.
* `ContinuousLinearMap.index_compress_eq_zero` gives index zero for inverse compressions.
* `ContinuousLinearMap.compress_prodMap`, `ContinuousLinearMap.IsFredholm.index_compress_prodMap`
  and `ContinuousLinearMap.index_compress_withLpProdMap` treat products and block sums.
* `IsIdempotentElem.isInvertible_compress` gives invertibility of `compress p q T` when both
  defects `p S q T p - p` and `q T p S q - q` have norm less than one.
* `IsIdempotentElem.norm_inverse_compress_le` and
  `IsIdempotentElem.norm_inverse_compress_sub_compress_le` then bound the inverse and its distance
  from the compression of `S`.
* `IsIdempotentElem.isInvertible_compress_of_comp_comp_comp_eq_self` and
  `IsIdempotentElem.norm_inverse_compress_le_of_comp_comp_comp_eq_self` apply when
  `p S T p = p` and `q T S q = q` (the first suffices for the norm bound) and `q T - T p` is small
  relative to `‖S‖`, `‖p‖` and `‖q‖`.
* `ContinuousLinearMap.eventually_isInvertible_compress_and_norm_inverse_le` gives stability
  of invertibility under perturbations of the idempotents and the operator.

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

variable {N : Type*} [TopologicalSpace N] [AddCommMonoid N] [Module R N]

/-- The **compression** of `T` by `p` and `q`: the operator `x ↦ q (T x)` from the range of `p`
to the range of `q`. For idempotents `p` and `q` it is the operator `q T p` regarded as a map
between these ranges. -/
def compress (p : M →L[R] M) (q : N →L[R] N) (T : M →L[R] N) : p.range →L[R] q.range :=
  (q ∘L T).restrict fun x _ ↦ ⟨T x, rfl⟩

/-- The bundled compression is the restriction of `q ∘L T` to the two ranges. -/
theorem compress_def (p : M →L[R] M) (q : N →L[R] N) (T : M →L[R] N) :
    compress p q T = (q ∘L T).restrict (p := p.range) (q := q.range)
      fun x _ ↦ ⟨T x, rfl⟩ :=
  (rfl)

/-- The compression of `T` by `p` and `q` applies `q ∘ T`. -/
@[simp]
theorem coe_compress_apply (p : M →L[R] M) (q : N →L[R] N) (T : M →L[R] N) (x : p.range) :
    (compress p q T x : N) = q (T x) :=
  (rfl)

/-- The kernel of the compression consists of the vectors in the range of `p` annihilated by
`q ∘L T`. -/
theorem ker_compress (p : M →L[R] M) (q : N →L[R] N) (T : M →L[R] N) :
    (compress p q T).ker = (q ∘L T).ker.comap p.range.subtype := by
  ext x
  rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, coe_coe, coe_coe,
    ← Submodule.coe_eq_zero, coe_compress_apply, comp_apply, Submodule.subtype_apply]

/-- **Composition of compressions.** Compressing `T` by `p` and `q` and then `S` by `q` and `r`
is compressing `S q T` by `p` and `r`. -/
theorem compress_comp_compress {P : Type*} [TopologicalSpace P] [AddCommMonoid P] [Module R P]
    (p : M →L[R] M) (q : N →L[R] N) (r : P →L[R] P) (S : N →L[R] P) (T : M →L[R] N) :
    compress q r S ∘L compress p q T = compress p r (S ∘L q ∘L T) := by
  ext x
  simp

/-- The compression of the zero operator is zero. -/
@[simp]
theorem compress_zero (p : M →L[R] M) (q : N →L[R] N) : compress p q 0 = 0 := by
  ext x
  simp

/-- The compression of the identity by an idempotent `p` is the identity of its range. -/
@[simp]
theorem _root_.IsIdempotentElem.compress_one_eq_one {p : M →L[R] M}
    (hp : IsIdempotentElem p) : compress p p 1 = 1 := by
  ext x
  simp [IsIdempotentElem.apply_coe_range hp]

/-- The compression by an idempotent `p` only depends on `T p`. -/
@[simp]
theorem _root_.IsIdempotentElem.compress_comp_self {p : M →L[R] M} (hp : IsIdempotentElem p)
    (q : N →L[R] N) (T : M →L[R] N) : compress p q (T ∘L p) = compress p q T := by
  ext x
  simp [IsIdempotentElem.apply_coe_range hp]

/-- The compression into the range of an idempotent `q` only depends on `q T`. -/
@[simp]
theorem _root_.IsIdempotentElem.compress_self_comp {q : N →L[R] N} (hq : IsIdempotentElem q)
    (p : M →L[R] M) (T : M →L[R] N) : compress p q (q ∘L T) = compress p q T := by
  ext x
  simpa using congr($hq.eq (T x))

/-- The compressions of `S` and `T` compose to the identity when `p S q T p = p`. -/
theorem compress_comp_compress_eq_one {p : M →L[R] M} {q : N →L[R] N}
    {S : N →L[R] M} {T : M →L[R] N} (h : p ∘L S ∘L q ∘L T ∘L p = p) :
    compress q p S ∘L compress p q T = 1 := by
  refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
  obtain ⟨y, hy⟩ := x.property
  rw [comp_apply, coe_compress_apply, coe_compress_apply, one_apply_eq_self, ← hy]
  simpa only [comp_apply, coe_coe] using DFunLike.congr_fun h y

/-- The compression of any compact operator is compact. -/
theorem _root_.IsCompactOperator.compress {T : M →L[R] N} (hT : IsCompactOperator T)
    (p : M →L[R] M) (q : N →L[R] N) : IsCompactOperator (compress p q T) := by
  have he : ContinuousLinearMap.compress p q T = q.rangeRestrict ∘L T ∘L p.range.subtypeL := by
    ext x
    rw [coe_compress_apply, comp_apply, comp_apply, Submodule.subtypeL_apply, coe_rangeRestrict,
      Set.subtypeVal_rangeFactorization]
  rw [he]
  exact (hT.comp_clm p.range.subtypeL).clm_comp q.rangeRestrict

/-- If `K p` is compact for an idempotent `p`, the compression of `K` by `p` and any `q`
is compact. -/
theorem _root_.IsIdempotentElem.isCompactOperator_compress_of_isCompactOperator_comp
    {p : M →L[R] M} (hp : IsIdempotentElem p) (q : N →L[R] N) {K : M →L[R] N}
    (hK : IsCompactOperator (K ∘L p)) : IsCompactOperator (compress p q K) := by
  rw [← hp.compress_comp_self]
  exact hK.compress p q

/-- Compression is additive. -/
@[simp]
theorem compress_add [ContinuousAdd N] (p : M →L[R] M) (q : N →L[R] N) (S T : M →L[R] N) :
    compress p q (S + T) = compress p q S + compress p q T := by
  ext x
  simp

end Semiring

section CommSemiring

variable {R M : Type*} [CommSemiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  {N : Type*} [TopologicalSpace N] [AddCommMonoid N] [Module R N] [ContinuousConstSMul R N]

/-- Compression commutes with scalar multiplication. -/
@[simp]
theorem compress_smul (c : R) (p : M →L[R] M) (q : N →L[R] N) (T : M →L[R] N) :
    compress p q (c • T) = c • compress p q T := by
  ext x
  simp

end CommSemiring

section Ring

variable {R M : Type*} [Ring R] [TopologicalSpace M] [AddCommGroup M] [Module R M]

variable {N : Type*} [TopologicalSpace N] [AddCommGroup N] [Module R N]

-- Simplify the index before `toLinearMap_one` rewrites the range types in its arguments.
/-- The compression by the two identity operators has the index of the original map. -/
@[simp↓]
theorem index_compress_one_one (T : M →L[R] N) : (compress 1 1 T).index = T.index := by
  let eM : (1 : M →L[R] M).range ≃L[R] M :=
    (ContinuousLinearEquiv.ofEq _ ⊤ LinearMap.range_id).trans Submodule.topContEquiv
  let eN : (1 : N →L[R] N).range ≃L[R] N :=
    (ContinuousLinearEquiv.ofEq _ ⊤ LinearMap.range_id).trans Submodule.topContEquiv
  have h : compress 1 1 T =
      (eN.symm : N →L[R] (1 : N →L[R] N).range) ∘L
        T ∘L (eM : (1 : M →L[R] M).range →L[R] M) := by
    refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    rw [coe_compress_apply, one_apply_eq_self, comp_apply, comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    -- Both equivalences only change the subtype proof of membership in the full range.
    rfl
  rw [h, index_equiv_comp, index_comp_equiv]

/-- **Inverse compressions have index zero.** If `p S q T p = p` and `q T p S q = q`, then the
compression of `T` from the range of `p` to that of `q` has index zero. -/
theorem index_compress_eq_zero {p : M →L[R] M} {q : N →L[R] N}
    {S : N →L[R] M} {T : M →L[R] N}
    (hpq : p ∘L S ∘L q ∘L T ∘L p = p) (hqp : q ∘L T ∘L p ∘L S ∘L q = q) :
    (compress p q T).index = 0 := by
  have hl := compress_comp_compress_eq_one hpq
  have hr := compress_comp_compress_eq_one hqp
  refine index_eq_zero_of_bijective _
    ⟨Function.LeftInverse.injective (g := compress q p S) fun x ↦ ?_,
      Function.RightInverse.surjective (g := compress q p S) fun y ↦ ?_⟩
  · simpa using congr($hl x)
  · simpa using congr($hr y)

/-- Compression commutes with negation. -/
@[simp]
theorem compress_neg [IsTopologicalAddGroup N] (p : M →L[R] M) (q : N →L[R] N) (T : M →L[R] N) :
    compress p q (-T) = -compress p q T := by
  ext x
  simp

/-- Compression commutes with subtraction. -/
@[simp]
theorem compress_sub [IsTopologicalAddGroup N] (p : M →L[R] M) (q : N →L[R] N) (S T : M →L[R] N) :
    compress p q (S - T) = compress p q S - compress p q T := by
  ext x
  simp

/-- **The defect of a compressed left inverse.** For an idempotent `p`, composing the compression
of `T` by `p` and `q` with the compression of `S` by `q` and `p` differs from the identity of the
range of `p` by the compression of `p S q T p - p`. -/
theorem _root_.IsIdempotentElem.compress_comp_compress_sub_one [IsTopologicalAddGroup M]
    {p : M →L[R] M}
    (hp : IsIdempotentElem p) (q : N →L[R] N) (S : N →L[R] M) (T : M →L[R] N) :
    compress q p S ∘L compress p q T - 1 = compress p p (p ∘L S ∘L q ∘L T ∘L p - p) := by
  have hpp (y : M) : p (p y) = p y := congr($hp.eq y)
  ext x
  simp [hpp, IsIdempotentElem.apply_coe_range hp x]

variable [IsTopologicalAddGroup N]

/-- If `r S (T - q T) p` is compact, the compression of `S T` agrees with the composite of the
compressions modulo compact operators. This holds when `T` intertwines `p` and `q` modulo
compact operators, and also when `S` intertwines `q` and `r`. -/
theorem _root_.IsIdempotentElem.isCompactOperator_compress_comp_sub
    {P : Type*} [TopologicalSpace P] [AddCommGroup P]
    [Module R P] [IsTopologicalAddGroup P]
    {p : M →L[R] M} {q : N →L[R] N} {r : P →L[R] P} (hp : IsIdempotentElem p)
    (hr : IsIdempotentElem r) (S : N →L[R] P) {T : M →L[R] N}
    (hT : IsCompactOperator (r ∘L S ∘L (T - q ∘L T) ∘L p)) :
    IsCompactOperator (compress p r (S ∘L T) - compress q r S ∘L compress p q T) := by
  rw [compress_comp_compress, ← compress_sub, ← comp_sub, ← hr.compress_self_comp,
    ← hp.compress_comp_self]
  simpa only [comp_assoc] using hT.compress p r

/-- The left defect of the compressions of `T` and `S` splits into a term through `q T - T p`
and the compression `p (S T - 1) p` of the defect of `S T`. -/
private theorem left_compression_defect [IsTopologicalAddGroup M]
    {p : M →L[R] M} (hp : IsIdempotentElem p) (q : N →L[R] N) (S : N →L[R] M) (T : M →L[R] N) :
    p ∘L S ∘L q ∘L T ∘L p - p =
      p ∘L S ∘L (q ∘L T - T ∘L p) ∘L p + p ∘L (S ∘L T - 1) ∘L p := by
  have hpx (x : M) : p (p x) = p x := congr($hp.eq x)
  ext x
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub,
    hpx]
  abel

/-- The right defect of the compressions of `T` and `S` splits into the compression
`q (T S - 1) q` of the defect of `T S` and a term through `q T - T p`. -/
private theorem right_compression_defect
    (p : M →L[R] M) {q : N →L[R] N} (hq : IsIdempotentElem q) (S : N →L[R] M) (T : M →L[R] N) :
    q ∘L T ∘L p ∘L S ∘L q - q =
      q ∘L (T ∘L S - 1) ∘L q - q ∘L (q ∘L T - T ∘L p) ∘L S ∘L q := by
  have hqx (y : N) : q (q y) = q y := congr($hq.eq y)
  ext y
  simp only [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub, hqx]
  abel

end Ring

section Conj

variable {R M N : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [TopologicalSpace N] [AddCommMonoid N] [Module R N] (U : M ≃L[R] N)

/-- An isomorphism `U` carries the range of `p` onto the range of `U p U⁻¹`. -/
theorem _root_.ContinuousLinearEquiv.map_range_eq_range_conj (p : M →L[R] M) :
    p.range.map (U : M →ₗ[R] N) = ((U : M →L[R] N) ∘L p ∘L (U.symm : N →L[R] M)).range := by
  rw [toLinearMap_comp, toLinearMap_comp, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
  exact LinearMap.range_eq_top.2 U.symm.surjective

variable {P Q : Type*} [TopologicalSpace P] [AddCommMonoid P] [Module R P]
  [TopologicalSpace Q] [AddCommMonoid Q] [Module R Q] (V : P ≃L[R] Q)

/-- **Conjugation of compressions.** Transporting the source and target by `U` and `V` transports
the compression by the induced isomorphisms of the two ranges. -/
theorem _root_.ContinuousLinearEquiv.compress_conj (p : M →L[R] M) (q : P →L[R] P) (T : M →L[R] P) :
    compress ((U : M →L[R] N) ∘L p ∘L (U.symm : N →L[R] M))
        ((V : P →L[R] Q) ∘L q ∘L (V.symm : Q →L[R] P))
        ((V : P →L[R] Q) ∘L T ∘L (U.symm : N →L[R] M)) =
      (ContinuousLinearEquiv.ofSubmodules V q.range
          ((V : P →L[R] Q) ∘L q ∘L (V.symm : Q →L[R] P)).range (V.map_range_eq_range_conj q) :
          q.range →L[R] _) ∘L compress p q T ∘L
        ((ContinuousLinearEquiv.ofSubmodules U p.range
          ((U : M →L[R] N) ∘L p ∘L (U.symm : N →L[R] M)).range
            (U.map_range_eq_range_conj p)).symm : _ →L[R] p.range) := by
  ext x
  simp only [coe_compress_apply, coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.ofSubmodules_apply, ContinuousLinearEquiv.ofSubmodules_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply]

end Conj

section IndexConj

variable {R M N : Type*} [Ring R] [TopologicalSpace M] [AddCommGroup M] [Module R M]
  [TopologicalSpace N] [AddCommGroup N] [Module R N] (U : M ≃L[R] N)

variable {P Q : Type*} [TopologicalSpace P] [AddCommGroup P] [Module R P]
  [TopologicalSpace Q] [AddCommGroup Q] [Module R Q] (V : P ≃L[R] Q)

/-- Transport by independent isomorphisms of the source and target preserves the index. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.index_compress_conj
    (p : M →L[R] M) (q : P →L[R] P) (T : M →L[R] P) :
    (compress ((U : M →L[R] N) ∘L p ∘L (U.symm : N →L[R] M))
        ((V : P →L[R] Q) ∘L q ∘L (V.symm : Q →L[R] P))
        ((V : P →L[R] Q) ∘L T ∘L (U.symm : N →L[R] M))).index = (compress p q T).index := by
  rw [U.compress_conj V, index_equiv_comp, index_comp_equiv]

end IndexConj

section ConjStarAlgEquiv

variable {𝕜 H K : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

variable {H' K' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] [CompleteSpace H']
  [NormedAddCommGroup K'] [InnerProductSpace 𝕜 K'] [CompleteSpace K']

/-- Unitary changes of coordinates on the source and target preserve the compression index. -/
@[simp]
theorem _root_.LinearIsometryEquiv.index_compress_conjStarAlgEquiv
    (U : H ≃ₗᵢ[𝕜] H') (V : K ≃ₗᵢ[𝕜] K')
    (p : H →L[𝕜] H) (q : K →L[𝕜] K) (T : H →L[𝕜] K) :
    (compress (U.conjStarAlgEquiv p) (V.conjStarAlgEquiv q)
      ((V.toContinuousLinearEquiv : K →L[𝕜] K') ∘L T ∘L
        (U.toContinuousLinearEquiv.symm : H' →L[𝕜] H))).index = (compress p q T).index := by
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    LinearIsometryEquiv.toContinuousLinearEquiv_symm,
    ContinuousLinearEquiv.index_compress_conj]

end ConjStarAlgEquiv

section Adjoint

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {p : H →L[𝕜] H} {q : K →L[𝕜] K} {T : H →L[𝕜] K}

/-- Taking adjoints reverses the compression between two orthogonal projections. -/
@[simp]
theorem _root_.IsStarProjection.adjoint_compress
    (hp : IsStarProjection p) (hq : IsStarProjection q) (T : H →L[𝕜] K) :
    letI := IsIdempotentElem.completeSpace_range hp.isIdempotentElem
    letI := IsIdempotentElem.completeSpace_range hq.isIdempotentElem
    adjoint (compress p q T) = compress q p (adjoint T) := by
  let := IsIdempotentElem.completeSpace_range hp.isIdempotentElem
  let := IsIdempotentElem.completeSpace_range hq.isIdempotentElem
  symm
  rw [eq_adjoint_iff]
  intro y x
  rw [Submodule.coe_inner, Submodule.coe_inner, coe_compress_apply, coe_compress_apply,
    hp.isSelfAdjoint.isSymmetric.apply_clm, IsIdempotentElem.apply_coe_range hp.isIdempotentElem x,
    adjoint_inner_left, ← hq.isSelfAdjoint.isSymmetric.apply_clm (y : K),
    IsIdempotentElem.apply_coe_range hq.isIdempotentElem y]

/-- For a compression with closed range between orthogonal projections the index is the
difference of the kernel dimensions of the compression and the reverse compression of the
adjoint. -/
theorem _root_.IsStarProjection.index_compress_eq_finrank_sub_finrank (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : IsClosed ((compress p q T).range : Set q.range)) :
    (compress p q T).index = Module.finrank 𝕜 (compress p q T).ker -
      (Module.finrank 𝕜 (compress q p (adjoint T)).ker : ℤ) := by
  have := IsIdempotentElem.completeSpace_range hp.isIdempotentElem
  have := IsIdempotentElem.completeSpace_range hq.isIdempotentElem
  rw [index_eq_finrank_sub, LinearEquiv.finrank_eq
    (cokerEquivKerAdjoint (compress p q T) h).toLinearEquiv, hp.adjoint_compress hq]

end Adjoint

section Prod

variable {R M₁ M₂ N₁ N₂ : Type*} [Semiring R]
  [TopologicalSpace M₁] [AddCommMonoid M₁] [Module R M₁]
  [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  [TopologicalSpace N₁] [AddCommMonoid N₁] [Module R N₁]
  [TopologicalSpace N₂] [AddCommMonoid N₂] [Module R N₂]

/-- **Compressions of Cartesian products.** Compressing a product `T₁ × T₂` by products of
endomorphisms is the product of the compressions, read through the identification
`ContinuousLinearMap.rangeProdMapEquiv` of the range of a product with the product of the
ranges. -/
theorem compress_prodMap (p₁ : M₁ →L[R] M₁) (q₁ : N₁ →L[R] N₁) (T₁ : M₁ →L[R] N₁)
    (p₂ : M₂ →L[R] M₂) (q₂ : N₂ →L[R] N₂) (T₂ : M₂ →L[R] N₂) :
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

variable {K M₁ M₂ N₁ N₂ : Type*} [NontriviallyNormedField K]
  [TopologicalSpace M₁] [AddCommGroup M₁] [Module K M₁]
  [TopologicalSpace M₂] [AddCommGroup M₂] [Module K M₂]
  [TopologicalSpace N₁] [AddCommGroup N₁] [Module K N₁]
  [TopologicalSpace N₂] [AddCommGroup N₂] [Module K N₂]
  {p₁ : M₁ →L[K] M₁} {q₁ : N₁ →L[K] N₁} {T₁ : M₁ →L[K] N₁}
  {p₂ : M₂ →L[K] M₂} {q₂ : N₂ →L[K] N₂} {T₂ : M₂ →L[K] N₂}

/-- **The index of a compressed product** is the sum of the indices of the compressions, when
these are Fredholm. -/
theorem IsFredholm.index_compress_prodMap (h₁ : (compress p₁ q₁ T₁).IsFredholm)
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
  have h := (WithLp.prodContinuousLinearEquiv r K M₁ M₂).symm.index_compress_conj
    (WithLp.prodContinuousLinearEquiv r K N₁ N₂).symm (p₁.prodMap p₂) (q₁.prodMap q₂)
    (T₁.prodMap T₂)
  simp only [ContinuousLinearEquiv.symm_symm] at h
  rw [withLpProdMap_def, withLpProdMap_def, withLpProdMap_def]
  exact h.trans (h₁.index_compress_prodMap h₂)

end IndexProd

section Fredholm

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] {p : E →L[𝕜] E}

section Parametrix

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {q : F →L[𝕜] F} {S : F →L[𝕜] E} {T : E →L[𝕜] F}

/-- **Atkinson's criterion for compressions.** Let `p` and `q` be idempotents on Banach spaces.
If `p S q T p - p` and `q T p S q - q` are compact, then the compression of `T` from the range
of `p` to the range of `q` is Fredholm, with parametrix the compression of `S`. -/
theorem _root_.IsIdempotentElem.isFredholm_compress [CompleteSpace F]
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hpq : IsCompactOperator (p ∘L S ∘L q ∘L T ∘L p - p))
    (hqp : IsCompactOperator (q ∘L T ∘L p ∘L S ∘L q - q)) : (compress p q T).IsFredholm := by
  let := IsRCLikeNormedField.rclike 𝕜
  have := IsIdempotentElem.completeSpace_range hp
  have := IsIdempotentElem.completeSpace_range hq
  refine .of_isCompactOperator_comp_sub_one (S := compress q p S) ?_ ?_
  · rw [hp.compress_comp_compress_sub_one]
    exact hpq.compress p p
  · rw [hq.compress_comp_compress_sub_one]
    exact hqp.compress q q

/-- The compression of `T` between Banach spaces is Fredholm if `T` intertwines the two
idempotents modulo compact operators and `S` inverts `T` modulo compact operators on the ranges of
`p` and `q`: `p (S T - 1) p` and `q (T S - 1) q` are compact. -/
theorem _root_.IsIdempotentElem.isFredholm_compress_of_isCompactOperator_comp_comp_sub_one_comp
    [CompleteSpace F] (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hST : IsCompactOperator (p ∘L (S ∘L T - 1) ∘L p))
    (hTS : IsCompactOperator (q ∘L (T ∘L S - 1) ∘L q))
    (hT : IsCompactOperator (q ∘L T - T ∘L p)) : (compress p q T).IsFredholm := by
  refine hp.isFredholm_compress hq (S := S) ?_ ?_
  · rw [left_compression_defect hp q S T]
    exact (((hT.comp_clm p).clm_comp S).clm_comp p).add hST
  · rw [right_compression_defect p hq S T]
    exact hTS.sub ((hT.comp_clm (S ∘L q)).clm_comp q)

/-- Let `p` and `q` be idempotents on Banach spaces `E` and `F`. If `S : F → E` is such that
`S T - p` and `T S - q` are compact, then the compression of `T` from the range of `p` to the
range of `q` is Fredholm. Neither `S` nor `T` has to be supported on those ranges. On Hilbert
spaces one can take `S = T⋆` when `T⋆ T - p` and `T T⋆ - q` are compact. -/
theorem _root_.IsIdempotentElem.isFredholm_compress_of_isCompactOperator_comp_sub [CompleteSpace F]
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hST : IsCompactOperator (S ∘L T - p))
    (hTS : IsCompactOperator (T ∘L S - q)) : (compress p q T).IsFredholm := by
  have hpx (x : E) : p (p x) = p x := congr($hp.eq x)
  have hqx (y : F) : q (q y) = q y := congr($hq.eq y)
  -- `p (S T - 1) p = p (S T - p) p`, `q (T S - 1) q = q (T S - q) q` and
  -- `q T - T p = T (S T - p) - (T S - q) T`.
  have h₁ : p ∘L (S ∘L T - 1) ∘L p = p ∘L (S ∘L T - p) ∘L p := by
    ext x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub, hpx]
  have h₂ : q ∘L (T ∘L S - 1) ∘L q = q ∘L (T ∘L S - q) ∘L q := by
    ext y
    simp only [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub, hqx]
  have h₃ : q ∘L T - T ∘L p = T ∘L (S ∘L T - p) - (T ∘L S - q) ∘L T := by
    ext x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  refine hp.isFredholm_compress_of_isCompactOperator_comp_comp_sub_one_comp hq (S := S) ?_ ?_ ?_
  · rw [h₁]
    exact (hST.comp_clm p).clm_comp p
  · rw [h₂]
    exact (hTS.comp_clm q).clm_comp q
  · rw [h₃]
    exact (hST.clm_comp T).sub (hTS.comp_clm T)

end Parametrix

section Perturbation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {q : F →L[𝕜] F}

/-- **Relatively compact perturbations of compressions.** If the compression of `T` is Fredholm
and `q K p` is compact, then the compression of `T + K` is Fredholm. -/
theorem _root_.IsIdempotentElem.isFredholm_compress_add_of_isCompactOperator
    (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) {T K : E →L[𝕜] F} (hT : (compress p q T).IsFredholm)
    (hK : IsCompactOperator (q ∘L K ∘L p)) :
    (compress p q (T + K)).IsFredholm := by
  have := IsIdempotentElem.completeSpace_range hp
  have := IsIdempotentElem.completeSpace_range hq
  let := IsRCLikeNormedField.rclike 𝕜
  rw [compress_add]
  apply hT.add_of_isCompactOperator
  simpa only [hq.compress_self_comp, hp.compress_comp_self] using hK.compress p q

/-- **Relatively compact perturbations of compressions.** If the compression of `T` is Fredholm
and `q K p` is compact, then the compression of `T + K` has the same index. -/
theorem _root_.IsIdempotentElem.index_compress_add_of_isCompactOperator (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) {T K : E →L[𝕜] F} (hT : (compress p q T).IsFredholm)
    (hK : IsCompactOperator (q ∘L K ∘L p)) :
    (compress p q (T + K)).index = (compress p q T).index := by
  have := IsIdempotentElem.completeSpace_range hp
  have := IsIdempotentElem.completeSpace_range hq
  let := IsRCLikeNormedField.rclike 𝕜
  rw [compress_add]
  apply index_add_of_isCompactOperator hT
  simpa only [hq.compress_self_comp, hp.compress_comp_self] using hK.compress p q

omit [CompleteSpace F] in
/-- **Index of a compressed composite.** If the compressions of `S` and `T` are Fredholm and
`r S (T - q T) p` is compact, the index of the compression of `S T` is the sum of their
indices. The middle endpoint `q` need not be idempotent. -/
theorem _root_.IsIdempotentElem.index_compress_comp {G : Type*}
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    {r : G →L[𝕜] G} {S : F →L[𝕜] G} {T : E →L[𝕜] F}
    (hp : IsIdempotentElem p) (hr : IsIdempotentElem r)
    (hS : (compress q r S).IsFredholm) (hT : (compress p q T).IsFredholm)
    (hTc : IsCompactOperator (r ∘L S ∘L (T - q ∘L T) ∘L p)) :
    (compress p r (S ∘L T)).index = (compress q r S).index + (compress p q T).index := by
  have := IsIdempotentElem.completeSpace_range hp
  have := IsIdempotentElem.completeSpace_range hr
  let := IsRCLikeNormedField.rclike 𝕜
  rw [← add_sub_cancel (compress q r S ∘L compress p q T) (compress p r (S ∘L T)),
    index_add_of_isCompactOperator (hS.comp hT) (hp.isCompactOperator_compress_comp_sub hr S hTc)]
  exact index_comp hS hT

end Perturbation

end Fredholm

/-- If the compression of `T` has index zero and is Fredholm, then `q T p` has a compact
perturbation with kernel equal to that of `p` and range equal to that of `q`. The operators
`p` and `q` need not be idempotent. -/
theorem IsFredholm.exists_ker_eq_and_range_eq_and_isCompactOperator_sub_of_index_compress_eq_zero
    {𝕜 H K : Type*}
    [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    {p : H →L[𝕜] H} {q : K →L[𝕜] K} {T : H →L[𝕜] K} (hF : (compress p q T).IsFredholm)
    (h0 : (compress p q T).index = 0) :
    ∃ S : H →L[𝕜] K, S.ker = p.ker ∧ S.range = q.range ∧ IsCompactOperator (S - q ∘L T ∘L p) := by
  obtain ⟨C, ⟨e, rfl⟩, hCT⟩ :=
    hF.exists_isInvertible_sub_isCompactOperator_of_index_eq_zero h0
  let S : H →L[𝕜] K := q.range.subtypeL ∘L (e : p.range →L[𝕜] q.range) ∘L p.rangeRestrict
  have hS (x : H) : S x = (e (p.rangeRestrict x) : K) := by simp [S]
  have hrr (x : H) : (p.rangeRestrict x : H) = p x := by
    rw [coe_rangeRestrict, Set.subtypeVal_rangeFactorization]
  refine ⟨S, ?_, ?_, ?_⟩
  · simp only [S, toLinearMap_comp, Submodule.toLinearMap_subtypeL, toLinearMap_rangeRestrict,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (Submodule.ker_subtype _),
      LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr e.injective),
      LinearMap.ker_rangeRestrict]
  · simp only [S, toLinearMap_comp, Submodule.toLinearMap_subtypeL, toLinearMap_rangeRestrict,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
    rw [LinearMap.range_comp_of_range_eq_top _
      ((LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_rangeRestrict _)).trans
        (LinearMap.range_eq_top.mpr e.surjective)), Submodule.range_subtype]
  · have hST : S - q ∘L T ∘L p =
        q.range.subtypeL ∘L ((e : p.range →L[𝕜] q.range) - compress p q T) ∘L p.rangeRestrict := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [sub_apply, hS, comp_apply, map_sub, Submodule.subtypeL_apply, coe_compress_apply,
        hrr, ContinuousLinearEquiv.coe_coe]
    rw [hST]
    exact (hCT.comp_clm p.rangeRestrict).clm_comp q.range.subtypeL

section Bounds

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {p : E →L[𝕜] E} {q : F →L[𝕜] F}

/-- The norm of the compression of `T` by `p` and `q` is at most the norm of `q T`. -/
theorem norm_compress_le (p : E →L[𝕜] E) (q : F →L[𝕜] F) (T : E →L[𝕜] F) :
    ‖compress p q T‖ ≤ ‖q ∘L T‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun x ↦ (q ∘L T).le_opNorm x

/-- The norm of the compression of `T` by an idempotent `p` and by `q` is at most the norm of
`q T p`. -/
theorem _root_.IsIdempotentElem.norm_compress_le (hp : IsIdempotentElem p)
    (q : F →L[𝕜] F) (T : E →L[𝕜] F) :
    ‖compress p q T‖ ≤ ‖q ∘L T ∘L p‖ := by
  rw [← hp.compress_comp_self]
  exact ContinuousLinearMap.norm_compress_le p q (T ∘L p)

/-- The compression of `S` inverts that of `T` on the left up to an operator of norm at most
`‖p S q T p - p‖`. -/
private theorem norm_one_sub_compress_comp_compress_le (hp : IsIdempotentElem p)
    (S : F →L[𝕜] E) (T : E →L[𝕜] F) :
    ‖(1 : p.range →L[𝕜] p.range) - compress q p S ∘L compress p q T‖ ≤
      ‖p ∘L S ∘L q ∘L T ∘L p - p‖ := by
  have h : p ∘L (p ∘L S ∘L q ∘L T ∘L p - p) = p ∘L S ∘L q ∘L T ∘L p - p := by
    rw [comp_sub, ← comp_assoc, IsIdempotentElem.comp_self hp]
  rw [norm_sub_rev, hp.compress_comp_compress_sub_one]
  simpa only [h] using norm_compress_le p p (p ∘L S ∘L q ∘L T ∘L p - p)

/-- **The inverse of an invertible compression is bounded by an approximate inverse.** If the
compression of `T` by an idempotent `p` and an idempotent `q` is invertible and
`‖p S q T p - p‖ < 1`, its inverse has norm at most `‖p S q‖ / (1 - ‖p S q T p - p‖)`. -/
theorem _root_.IsIdempotentElem.norm_inverse_compress_le
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    {S : F →L[𝕜] E} {T : E →L[𝕜] F} (hT : (compress p q T).IsInvertible)
    (hpq : ‖p ∘L S ∘L q ∘L T ∘L p - p‖ < 1) :
    ‖(compress p q T).inverse‖ ≤ ‖p ∘L S ∘L q‖ / (1 - ‖p ∘L S ∘L q ∘L T ∘L p - p‖) := by
  have hd := norm_one_sub_compress_comp_compress_le (q := q) hp S T
  refine (norm_inverse_le_of_norm_one_sub_comp_lt_one hT _ (hd.trans_lt hpq)).trans ?_
  exact div_le_div₀ (norm_nonneg _) (hq.norm_compress_le p S)
    (sub_pos.2 hpq) (sub_le_sub_left hd 1)

/-- **The compression of an approximate inverse approximates the inverse of a compression.** If
the compression of `T` by an idempotent `p` and an idempotent `q` is invertible and
`‖p S q T p - p‖ < 1`, its inverse is within `‖p S q T p - p‖ ‖p S q‖ / (1 - ‖p S q T p - p‖)` of
the compression of `S` by `q` and `p`. -/
theorem _root_.IsIdempotentElem.norm_inverse_compress_sub_compress_le
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    {S : F →L[𝕜] E} {T : E →L[𝕜] F} (hT : (compress p q T).IsInvertible)
    (hpq : ‖p ∘L S ∘L q ∘L T ∘L p - p‖ < 1) :
    ‖(compress p q T).inverse - compress q p S‖ ≤
      ‖p ∘L S ∘L q ∘L T ∘L p - p‖ * ‖p ∘L S ∘L q‖ / (1 - ‖p ∘L S ∘L q ∘L T ∘L p - p‖) := by
  have hd := norm_one_sub_compress_comp_compress_le (q := q) hp S T
  refine (norm_inverse_sub_le_of_norm_one_sub_comp_lt_one hT _ (hd.trans_lt hpq)).trans ?_
  exact div_le_div₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul hd (hq.norm_compress_le p S) (norm_nonneg _)
      (norm_nonneg _)) (sub_pos.2 hpq) (sub_le_sub_left hd 1)

/-- If `p S T p = p`, the left compression defect is controlled by `q T - T p`. -/
private theorem norm_left_compression_defect_le (hp : IsIdempotentElem p) (q : F →L[𝕜] F)
    {S : F →L[𝕜] E} {T : E →L[𝕜] F} (hST : p ∘L S ∘L T ∘L p = p) :
    ‖p ∘L S ∘L q ∘L T ∘L p - p‖ ≤ ‖p‖ ^ 2 * ‖S‖ * ‖q ∘L T - T ∘L p‖ := by
  have h : p ∘L (S ∘L T - 1) ∘L p = 0 := by
    simp only [sub_comp, comp_sub, one_def, id_comp, comp_assoc, IsIdempotentElem.comp_self hp,
      hST, sub_self]
  rw [left_compression_defect hp q S T, h, add_zero]
  calc ‖p ∘L S ∘L (q ∘L T - T ∘L p) ∘L p‖ ≤ ‖p‖ * (‖S‖ * (‖q ∘L T - T ∘L p‖ * ‖p‖)) := by
        grw [opNorm_comp_le, opNorm_comp_le, opNorm_comp_le]
    _ = ‖p‖ ^ 2 * ‖S‖ * ‖q ∘L T - T ∘L p‖ := by ring

/-- If `q T S q = q`, the right compression defect is controlled by `q T - T p`. -/
private theorem norm_right_compression_defect_le (p : E →L[𝕜] E) (hq : IsIdempotentElem q)
    {S : F →L[𝕜] E} {T : E →L[𝕜] F} (hTS : q ∘L T ∘L S ∘L q = q) :
    ‖q ∘L T ∘L p ∘L S ∘L q - q‖ ≤ ‖q‖ ^ 2 * ‖S‖ * ‖q ∘L T - T ∘L p‖ := by
  have h : q ∘L (T ∘L S - 1) ∘L q = 0 := by
    simp only [sub_comp, comp_sub, one_def, id_comp, comp_assoc, IsIdempotentElem.comp_self hq,
      hTS, sub_self]
  rw [right_compression_defect p hq S T, h, zero_sub, norm_neg]
  calc ‖q ∘L (q ∘L T - T ∘L p) ∘L S ∘L q‖ ≤ ‖q‖ * (‖q ∘L T - T ∘L p‖ * (‖S‖ * ‖q‖)) := by
        grw [opNorm_comp_le, opNorm_comp_le, opNorm_comp_le]
    _ = ‖q‖ ^ 2 * ‖S‖ * ‖q ∘L T - T ∘L p‖ := by ring

/-- Let `p S T p = p`, so that `p S T` is the identity on the range of `p`, and let the
compression of `T` be invertible. If `‖p‖² ‖S‖ ‖q T - T p‖ < 1`, the inverse of the compression
has norm at most `‖p S‖ / (1 - ‖p‖² ‖S‖ ‖q T - T p‖)`. Only `p` needs to be idempotent. -/
theorem _root_.IsIdempotentElem.norm_inverse_compress_le_of_comp_comp_comp_eq_self
    (hp : IsIdempotentElem p) {S : F →L[𝕜] E} {T : E →L[𝕜] F} (hST : p ∘L S ∘L T ∘L p = p)
    (hT : (compress p q T).IsInvertible)
    (h : ‖p‖ ^ 2 * ‖S‖ * ‖q ∘L T - T ∘L p‖ < 1) :
    ‖(compress p q T).inverse‖ ≤ ‖p ∘L S‖ / (1 - ‖p‖ ^ 2 * ‖S‖ * ‖q ∘L T - T ∘L p‖) := by
  have hd := (norm_one_sub_compress_comp_compress_le (q := q) hp S T).trans
    (norm_left_compression_defect_le hp q hST)
  refine (norm_inverse_le_of_norm_one_sub_comp_lt_one hT _ (hd.trans_lt h)).trans ?_
  exact div_le_div₀ (norm_nonneg _) (norm_compress_le q p S) (sub_pos.2 h) (sub_le_sub_left hd 1)

end Bounds

section Invertible

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {p : E →L[𝕜] E} {q : F →L[𝕜] F}

/-- **Invertibility of compressions from approximate inverses.** Let `p` and `q` be idempotents of
two Banach spaces. If `p S q T p - p` and `q T p S q - q` have norm less than one, then the
compression of `T`, from the range of `p` to the range of `q`, is invertible: the compression of
`S` inverts it up to these defects. This is the norm analogue of Atkinson's criterion
`IsIdempotentElem.isFredholm_compress`, with compact defects replaced by small ones. -/
theorem _root_.IsIdempotentElem.isInvertible_compress (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) {S : F →L[𝕜] E} {T : E →L[𝕜] F}
    (hpq : ‖p ∘L S ∘L q ∘L T ∘L p - p‖ < 1)
    (hqp : ‖q ∘L T ∘L p ∘L S ∘L q - q‖ < 1) :
    (compress p q T).IsInvertible := by
  have := IsIdempotentElem.completeSpace_range hp
  have := IsIdempotentElem.completeSpace_range hq
  refine isInvertible_of_norm_one_sub_comp_lt_one (R := compress q p S) ?_ ?_
  · exact (norm_one_sub_compress_comp_compress_le hp S T).trans_lt hpq
  · exact (norm_one_sub_compress_comp_compress_le hq T S).trans_lt hqp

/-- Let `p S T p = p` and `q T S q = q` for idempotents `p` and `q`, so that `p S T` and `q T S`
are the identity on the ranges of `p` and `q`. The compression of `T` between these ranges is
invertible when `‖p‖² ‖S‖ ‖q T - T p‖` and `‖q‖² ‖S‖ ‖q T - T p‖` are below one. This applies
in particular when `S` is the inverse of `T`, but `E` and `F` need not be isomorphic. -/
theorem _root_.IsIdempotentElem.isInvertible_compress_of_comp_comp_comp_eq_self
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    {S : F →L[𝕜] E} {T : E →L[𝕜] F} (hST : p ∘L S ∘L T ∘L p = p)
    (hTS : q ∘L T ∘L S ∘L q = q)
    (h₁ : ‖p‖ ^ 2 * ‖S‖ * ‖q ∘L T - T ∘L p‖ < 1)
    (h₂ : ‖q‖ ^ 2 * ‖S‖ * ‖q ∘L T - T ∘L p‖ < 1) : (compress p q T).IsInvertible :=
  hp.isInvertible_compress hq ((norm_left_compression_defect_le hp q hST).trans_lt h₁)
    ((norm_right_compression_defect_le p hq hTS).trans_lt h₂)

open Filter Topology in
/-- **Invertible compressions persist when the idempotents and the operator move.** Let
`p R q T p = p` and `q T p R q = q`; for idempotents `p` and `q`, this says that the compression
of `R` inverts the compression of `T`. Then for all idempotents `p'` and `q'` and operators `T'`
close enough to `p`, `q` and `T`, the compression of `T'`, from the range of `p'` to the range of
`q'`, is invertible, with inverse of norm at most `2 (‖p R q‖ + 1)`. -/
theorem eventually_isInvertible_compress_and_norm_inverse_le {R : F →L[𝕜] E}
    {T : E →L[𝕜] F}
    (hpq : p ∘L R ∘L q ∘L T ∘L p = p) (hqp : q ∘L T ∘L p ∘L R ∘L q = q) :
    ∀ᶠ x : (E →L[𝕜] E) × (F →L[𝕜] F) × (E →L[𝕜] F) in 𝓝 (p, q, T),
      IsIdempotentElem x.1 → IsIdempotentElem x.2.1 →
        (compress x.1 x.2.1 x.2.2).IsInvertible ∧
          ‖(compress x.1 x.2.1 x.2.2).inverse‖ ≤ 2 * (‖p ∘L R ∘L q‖ + 1) := by
  -- The two defects vanish at `(p, q, T)` and depend continuously on the data.
  have hsmall {f : (E →L[𝕜] E) × (F →L[𝕜] F) × (E →L[𝕜] F) → ℝ} (hf : Continuous f)
      (h0 : f (p, q, T) = 0) : ∀ᶠ x in 𝓝 (p, q, T), f x < 1 / 2 := by
    have := hf.tendsto (p, q, T)
    rw [h0] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have h₁ := hsmall (f := fun x ↦ ‖x.1 ∘L R ∘L x.2.1 ∘L x.2.2 ∘L x.1 - x.1‖) (by fun_prop)
    (by simp [hpq])
  have h₂ := hsmall (f := fun x ↦ ‖x.2.1 ∘L x.2.2 ∘L x.1 ∘L R ∘L x.2.1 - x.2.1‖) (by fun_prop)
    (by simp [hqp])
  have h₃ : ∀ᶠ x : (E →L[𝕜] E) × (F →L[𝕜] F) × (E →L[𝕜] F) in 𝓝 (p, q, T),
      ‖x.1 ∘L R ∘L x.2.1‖ < ‖p ∘L R ∘L q‖ + 1 := by
    have hc : Continuous fun x : (E →L[𝕜] E) × (F →L[𝕜] F) × (E →L[𝕜] F) ↦
        ‖x.1 ∘L R ∘L x.2.1‖ := by fun_prop
    exact (hc.tendsto (p, q, T)).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h₁, h₂, h₃] with x h₁ h₂ h₃ hp' hq'
  have hT := hp'.isInvertible_compress hq' (h₁.trans (by norm_num)) (h₂.trans (by norm_num))
  refine ⟨hT, (hp'.norm_inverse_compress_le hq' hT (h₁.trans (by norm_num))).trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (x.1 ∘L R ∘L x.2.1), norm_nonneg (p ∘L R ∘L q)]

end Invertible

end ContinuousLinearMap
