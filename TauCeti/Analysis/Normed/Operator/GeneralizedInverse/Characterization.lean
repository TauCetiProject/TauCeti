/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RingOpNorm.OpenMapping
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.GeneralizedInverse
import TauCeti.Topology.Algebra.Module.Complement

/-!
# Operators with a generalized inverse between Banach spaces

A continuous linear map `T : E →L[R] F` has a generalized inverse
(`ContinuousLinearMap.HasGeneralizedInverse`) if and only if it is a strict map with closed
complemented kernel and range (`ContinuousLinearMap.hasGeneralizedInverse_iff`). Between Banach
spaces strictness is automatic, by the open mapping theorem
(`ContinuousLinearMap.isStrictMap_of_isClosed_range_of_isTate`), since a closed complemented range
is closed.

## Main results

* `ContinuousLinearMap.hasGeneralizedInverse_iff_closedComplemented`: between Banach spaces,
  over a nontrivially normed field or a Tate normed ring, `T` has a generalized inverse if and
  only if its kernel and range are closed complemented.
* `ContinuousLinearMap.hasRightInverse_projectionOntoL_comp_iff`: between Banach spaces, for a
  topological complement `p` of `q` in the target, the component of `T` in `p` along `q` has a
  continuous right inverse if and only if the range of `T` and `q` span the target and the
  preimage of `q` under `T` is closed complemented. This is linear transversality of `T` to `q`
  with a split preimage.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), §2.1, Corollary 2.6, Remark 2.7 and Theorem 3.15.
-/

public section

open Topology

namespace ContinuousLinearMap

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

/-- **Linear transversality with a split preimage.** Let `p` be a topological complement of `q` in
the target. Between Banach spaces, the component `p.projectionOntoL q h ∘L T` of `T` in `p` along
`q` has a continuous right inverse if and only if the range of `T` and `q` span the target and the
preimage of `q` under `T`, which is the kernel of this component, is closed complemented
([Diez–Rudolph, Theorem 3.15]). -/
theorem hasRightInverse_projectionOntoL_comp_iff {p q : Submodule R F} (h : p.IsTopCompl q) :
    (p.projectionOntoL q h ∘L T).HasRightInverse ↔
      T.range ⊔ q = ⊤ ∧ (q.comap (T : E →ₗ[R] F)).ClosedComplemented := by
  have : CompleteSpace p := h.isClosed.completeSpace_coe
  rw [← hasGeneralizedInverse_and_surjective_iff, hasGeneralizedInverse_iff_closedComplemented,
    ← T.projectionOntoL_comp_surjective_iff h, ← T.ker_projectionOntoL_comp h]
  refine ⟨fun ⟨⟨hker, _⟩, hsurj⟩ ↦ ⟨hsurj, hker⟩, fun ⟨hsurj, hker⟩ ↦ ⟨⟨hker, ?_⟩, hsurj⟩⟩
  rw [LinearMap.range_eq_top.2 hsurj]
  exact Submodule.closedComplemented_top

end ContinuousLinearMap
