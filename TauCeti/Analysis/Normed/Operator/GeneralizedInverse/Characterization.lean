/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Maps.Strict.Module
public import TauCeti.Analysis.Normed.Operator.RingOpNorm.OpenMapping
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.GeneralizedInverse
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

/-!
# Characterizations of operators with a generalized inverse

A continuous linear map `T : E →L[R] F` has a generalized inverse
(`ContinuousLinearMap.HasGeneralizedInverse`) when there is a continuous linear `S` with
`T ∘ S ∘ T = T`. This file characterizes such maps by their kernel and range.

For any such `S`, the continuous idempotents `S ∘ T` and `T ∘ S` split off the kernel and the
range: `S ∘ T` has kernel `ker T`, so its range is a topological complement of `ker T`, and
`T ∘ S` has range `range T`, so its kernel is a topological complement of `range T`. Moreover
`T` is a strict map, since `y ↦ S y` is a continuous section of `T` over its range. Conversely,
for a strict map the restriction of `T` to a topological complement of its kernel is an
isomorphism onto the range, and composing its inverse with a projection onto the range gives a
generalized inverse. Over Banach spaces strictness is automatic: a closed complemented range is
closed, so the open mapping theorem applies
(`ContinuousLinearMap.isStrictMap_of_isClosed_range_of_isTate`).

## Main results

* `ContinuousLinearMap.hasGeneralizedInverse_iff`: over a ring, `T` has a generalized inverse
  if and only if it is a strict map with closed complemented kernel and range.
* `ContinuousLinearMap.hasGeneralizedInverse_iff_closedComplemented`: between Banach spaces,
  over a nontrivially normed field or a Tate normed ring, `T` has a generalized inverse if and
  only if its kernel and range are closed complemented.
* `ContinuousLinearMap.hasGeneralizedInverse_and_injective_iff`,
  `ContinuousLinearMap.hasGeneralizedInverse_and_surjective_iff`,
  `ContinuousLinearMap.hasGeneralizedInverse_and_bijective_iff`: an injective, surjective or
  bijective map has a generalized inverse if and only if it has a continuous left inverse, a
  continuous right inverse, or is an isomorphism.
* `ContinuousLinearMap.isTopCompl_ker_range_comp_of_comp_comp_eq_self`,
  `ContinuousLinearMap.isTopCompl_ker_comp_range_of_comp_comp_eq_self`: if `T ∘ S ∘ T = T`, the
  range of `S ∘ T` is a topological complement of `ker T`, and the kernel of `T ∘ S` one of
  `range T`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), §2.1, Corollary 2.6 and Remark 2.7.
-/

public section

open Function Topology

namespace ContinuousLinearMap

section Semiring

variable {R E F : Type*} [Semiring R]
  [TopologicalSpace E] [AddCommMonoid E] [Module R E]
  [TopologicalSpace F] [AddCommMonoid F] [Module R F]
  {T : E →L[R] F} {S : F →L[R] E}

/-- If `T ∘ S ∘ T = T`, then `S ∘ T` and `T` have the same kernel. -/
theorem ker_comp_of_comp_comp_eq_self (hS : T ∘L S ∘L T = T) : (S ∘L T).ker = T.ker := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx : S (T x) = 0 := LinearMap.mem_ker.mp hx
    have h := congr($hS x)
    simp only [comp_apply, hx, map_zero] at h
    exact LinearMap.mem_ker.mpr h.symm
  · simp_all

/-- If `T ∘ S ∘ T = T`, then `T ∘ S` and `T` have the same range. -/
theorem range_comp_of_comp_comp_eq_self (hS : T ∘L S ∘L T = T) : (T ∘L S).range = T.range := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨T x, congr($hS x)⟩

/-- If `T ∘ S ∘ T = T`, then `T` is a strict map. -/
theorem isStrictMap_of_comp_comp_eq_self (hS : T ∘L S ∘L T = T) : IsStrictMap T := by
  refine isStrictMap_iff_isQuotientMap_rangeFactorization.mpr <|
    IsQuotientMap.of_inverse (f := fun y : Set.range T ↦ S y)
      (S.continuous.comp continuous_subtypeVal) T.continuous.rangeFactorization ?_
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext congr($hS x)

/-- A continuous linear map with a generalized inverse is a strict map. -/
theorem HasGeneralizedInverse.isStrictMap (hT : T.HasGeneralizedInverse) : IsStrictMap T :=
  let ⟨_, hS⟩ := hT
  isStrictMap_of_comp_comp_eq_self hS

/-- If `T ∘ S ∘ T = T` and `T` is injective, then `S` is a left inverse of `T`. -/
theorem leftInverse_of_comp_comp_eq_self (hS : T ∘L S ∘L T = T) (hT : Injective T) :
    LeftInverse S T :=
  fun x ↦ hT congr($hS x)

/-- If `T ∘ S ∘ T = T` and `T` is surjective, then `S` is a right inverse of `T`. -/
theorem rightInverse_of_comp_comp_eq_self (hS : T ∘L S ∘L T = T) (hT : Surjective T) :
    RightInverse S T := by
  intro y
  obtain ⟨x, rfl⟩ := hT y
  exact congr($hS x)

/-- An injective continuous linear map has a generalized inverse if and only if it has a
continuous left inverse. -/
theorem hasGeneralizedInverse_and_injective_iff :
    T.HasGeneralizedInverse ∧ Injective T ↔ T.HasLeftInverse := by
  refine ⟨fun ⟨⟨S, hS⟩, hT⟩ ↦ ⟨S, leftInverse_of_comp_comp_eq_self hS hT⟩, fun hT ↦ ?_⟩
  exact ⟨hT.hasGeneralizedInverse, hT.injective⟩

/-- A surjective continuous linear map has a generalized inverse if and only if it has a
continuous right inverse. -/
theorem hasGeneralizedInverse_and_surjective_iff :
    T.HasGeneralizedInverse ∧ Surjective T ↔ T.HasRightInverse := by
  refine ⟨fun ⟨⟨S, hS⟩, hT⟩ ↦ ⟨S, rightInverse_of_comp_comp_eq_self hS hT⟩, fun hT ↦ ?_⟩
  exact ⟨hT.hasGeneralizedInverse, hT.surjective⟩

/-- A bijective continuous linear map has a generalized inverse if and only if it is an
isomorphism. -/
theorem hasGeneralizedInverse_and_bijective_iff :
    T.HasGeneralizedInverse ∧ Bijective T ↔ T.IsInvertible := by
  refine ⟨fun ⟨⟨S, hS⟩, hT⟩ ↦ ?_, fun hT ↦ ⟨hT.hasGeneralizedInverse, hT.bijective⟩⟩
  exact IsInvertible.of_inverse (ext <| rightInverse_of_comp_comp_eq_self hS hT.surjective)
    (ext <| leftInverse_of_comp_comp_eq_self hS hT.injective)

end Semiring

section Ring

variable {R E F : Type*} [Ring R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F]
  {T : E →L[R] F} {S : F →L[R] E}

/-- If `T ∘ S ∘ T = T`, then the range of the idempotent `S ∘ T` is a topological complement of
the kernel of `T`. -/
theorem isTopCompl_ker_range_comp_of_comp_comp_eq_self [ContinuousSub E]
    (hS : T ∘L S ∘L T = T) : T.ker.IsTopCompl (S ∘L T).range := by
  have h := IsIdempotentElem.isTopCompl (isIdempotentElem_comp_of_comp_comp_eq_self hS)
  rw [ker_comp_of_comp_comp_eq_self hS] at h
  exact h.symm

/-- If `T ∘ S ∘ T = T`, then the kernel of the idempotent `T ∘ S` is a topological complement of
the range of `T`. -/
theorem isTopCompl_ker_comp_range_of_comp_comp_eq_self [ContinuousSub F]
    (hS : T ∘L S ∘L T = T) : (T ∘L S).ker.IsTopCompl T.range := by
  have h := IsIdempotentElem.isTopCompl (isIdempotentElem_comp_of_comp_comp_eq_self' hS)
  rw [range_comp_of_comp_comp_eq_self hS] at h
  exact h.symm

/-- The kernel of a continuous linear map with a generalized inverse is closed complemented. -/
theorem HasGeneralizedInverse.closedComplemented_ker [ContinuousSub E]
    (hT : T.HasGeneralizedInverse) : T.ker.ClosedComplemented :=
  let ⟨_, hS⟩ := hT
  (isTopCompl_ker_range_comp_of_comp_comp_eq_self hS).closedComplemented

/-- The range of a continuous linear map with a generalized inverse is closed complemented. -/
theorem HasGeneralizedInverse.closedComplemented_range (hT : T.HasGeneralizedInverse) :
    T.range.ClosedComplemented := by
  obtain ⟨_, hS⟩ := hT
  rw [← range_comp_of_comp_comp_eq_self hS]
  exact (IsIdempotentElem.isTopCompl
    (isIdempotentElem_comp_of_comp_comp_eq_self' hS)).closedComplemented

/-- A strict continuous linear map whose kernel and range are closed complemented has a
generalized inverse. -/
theorem _root_.Topology.IsStrictMap.hasGeneralizedInverse [IsTopologicalAddGroup E]
    (hT : IsStrictMap T) (hker : T.ker.ClosedComplemented) (hrange : T.range.ClosedComplemented) :
    T.HasGeneralizedInverse := by
  obtain ⟨C, hC⟩ := hker.exists_isTopCompl
  obtain ⟨q, hq⟩ := hrange
  -- `T` restricted to `C` is an isomorphism onto its range, through `E ⧸ ker T`.
  let e : C ≃L[R] T.range :=
    (Submodule.quotientEquivOfIsTopCompl _ C hC).symm.trans
      (ContinuousLinearEquiv.quotKerEquivRange (fₗ := (T : E →ₗ[R] F)) hT)
  have he (y : T.range) : T (e.symm y) = y := by
    obtain ⟨c, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, ContinuousLinearEquiv.trans_apply,
      Submodule.quotientEquivOfIsTopCompl_symm_apply]
    -- Mathlib has no apply lemma for `ContinuousLinearEquiv.quotKerEquivRange`; it is
    -- `LinearMap.quotKerEquivRange` with continuity data, so its apply lemma applies.
    exact (LinearMap.quotKerEquivRange_apply_mk (T : E →ₗ[R] F) c).symm
  refine ⟨C.subtypeL ∘L (e.symm : T.range →L[R] C) ∘L q, ext fun x ↦ ?_⟩
  simpa [hq ⟨T x, LinearMap.mem_range_self _ x⟩] using he ⟨T x, LinearMap.mem_range_self _ x⟩

/-- **Characterization of operators with a generalized inverse.** A continuous linear map
between topological modules over a ring, with a topological group as source, has a generalized
inverse if and only if it is a strict map whose kernel and range are closed complemented. -/
theorem hasGeneralizedInverse_iff [IsTopologicalAddGroup E] :
    T.HasGeneralizedInverse ↔
      IsStrictMap T ∧ T.ker.ClosedComplemented ∧ T.range.ClosedComplemented :=
  ⟨fun hT ↦ ⟨hT.isStrictMap, hT.closedComplemented_ker, hT.closedComplemented_range⟩,
    fun ⟨hT, hker, hrange⟩ ↦ hT.hasGeneralizedInverse hker hrange⟩

end Ring

section Banach

variable {R E F : Type*} [SeminormedRing R] [TauCeti.NormedRing.IsTate R]
  [SeminormedAddCommGroup E] [CompleteSpace E] [Module R E] [IsBoundedSMul R E]
  [NormedAddCommGroup F] [CompleteSpace F] [Module R F] [IsBoundedSMul R F]
  {T : E →L[R] F}

/-- **Characterization of operators with a generalized inverse between Banach spaces.** A
continuous linear map from a complete seminormed module to a complete normed module, over a
nontrivially normed field or more generally a Tate normed ring, has a generalized inverse if and
only if its kernel and range are closed complemented. -/
theorem hasGeneralizedInverse_iff_closedComplemented :
    T.HasGeneralizedInverse ↔ T.ker.ClosedComplemented ∧ T.range.ClosedComplemented := by
  refine ⟨fun hT ↦ ⟨hT.closedComplemented_ker, hT.closedComplemented_range⟩,
    fun ⟨hker, hrange⟩ ↦ IsStrictMap.hasGeneralizedInverse ?_ hker hrange⟩
  exact T.isStrictMap_of_isClosed_range_of_isTate
    (LinearMap.coe_range (T : E →ₗ[R] F) ▸ hrange.isClosed)

end Banach

end ContinuousLinearMap
