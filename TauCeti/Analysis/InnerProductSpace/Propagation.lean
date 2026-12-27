/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Propagation
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Finite propagation on Hilbert sums

The block calculation originally used for
`ContinuousLinearMap.propagation_starProjection_singleton` extends to rank-one operators
with distinct input and output supports. For a nonzero rank-one operator, finite propagation
is equivalent to boundedness of both supports.

The projection onto a line has propagation equal to the extended diameter of the
spanning vector’s support. Thus even rank-one projections can have infinite propagation.

For Hilbert spaces the adjoint interchanges the two indices of each block and preserves
propagation. Thus finite propagation defines a star-subalgebra.

## References

* J. Špakula and R. Willett, *On rigidity of Roe algebras*, Definitions 1.3 and 2.1.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

section

open InnerProductSpace

variable {X : Type*} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
  (𝕜 : Type*) [RCLike 𝕜] [∀ x, InnerProductSpace 𝕜 (E x)] (u v : lp E 2)

/-- A propagation bound for a rank-one operator bounds exactly the distances from
the support of the input functional to the support of the output vector. -/
theorem propagation_rankOne_le_iff [EDist X] {r : ℝ≥0∞} :
    (rankOne 𝕜 u v).propagation ≤ r ↔ ∀ x, v x ≠ 0 → ∀ y, u y ≠ 0 → edist x y ≤ r := by
  classical
  constructor
  · intro h x hx y hy
    refine le_trans (edist_le_propagation (v := v x) ?_) h
    rw [rankOne_apply, lp.inner_single_right, FunLike.coe_smul, Pi.smul_apply]
    exact smul_ne_zero (inner_self_ne_zero.mpr hx) hy
  · intro h
    refine propagation_le_iff.mpr fun x y w hxy => ?_
    rw [rankOne_apply, lp.inner_single_right, FunLike.coe_smul, Pi.smul_apply]
    by_cases hx : v x = 0
    · simp [hx]
    have hy : u y = 0 := Classical.byContradiction fun hy => hxy.not_ge (h x hx y hy)
    rw [hy, smul_zero]

/-- A rank-one operator has finite propagation precisely when one factor vanishes
or both factors have bounded support. -/
theorem propagation_rankOne_lt_top_iff [PseudoMetricSpace X] :
    (rankOne 𝕜 u v).propagation < ⊤ ↔ u = 0 ∨ v = 0 ∨
      Bornology.IsBounded {y | u y ≠ 0} ∧ Bornology.IsBounded {x | v x ≠ 0} := by
  constructor
  · intro h
    by_cases hu : u = 0
    · exact Or.inl hu
    by_cases hv : v = 0
    · exact Or.inr (Or.inl hv)
    obtain ⟨a, ha⟩ := DFunLike.exists_ne hv
    obtain ⟨b, hb⟩ := DFunLike.exists_ne hu
    have bound := (propagation_rankOne_le_iff 𝕜 u v).mp le_rfl
    refine Or.inr (Or.inr ⟨(Metric.isBounded_closedBall (x := a)
      (r := (rankOne 𝕜 u v).propagation.toReal)).subset ?_,
      (Metric.isBounded_closedBall (x := b)
      (r := (rankOne 𝕜 u v).propagation.toReal)).subset ?_⟩)
    · intro y hy
      rw [Metric.mem_closedBall, dist_comm, dist_edist]
      exact ENNReal.toReal_mono h.ne (bound a ha y hy)
    · intro x hx
      rw [Metric.mem_closedBall, dist_edist]
      exact ENNReal.toReal_mono h.ne (bound x hx b hb)
  · rintro (rfl | rfl | ⟨hu, hv⟩)
    · simp
    · simp
    refine lt_of_le_of_lt ((propagation_rankOne_le_iff 𝕜 u v).mpr ?_)
      (lt_top_iff_ne_top.mpr (hv.union hu).ediam_ne_top)
    exact fun x hx y hy => Metric.edist_le_ediam_of_mem (Or.inl hx) (Or.inr hy)

end

/-- The orthogonal projection onto the span of `v` has propagation equal to the extended
diameter of the support of `v`. Both sides vanish for the zero vector. -/
@[simp]
theorem propagation_starProjection_singleton {X : Type*} [EDist X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] (𝕜 : Type*) [RCLike 𝕜] [∀ x, InnerProductSpace 𝕜 (E x)]
    (v : lp E 2) :
    (𝕜 ∙ v).starProjection.propagation = Metric.ediam {x | v x ≠ 0} := by
  rw [Submodule.starProjection_span_singleton_eq_inv_norm_sq_smul_rankOne]
  by_cases hv : v = 0
  · simp [hv, Metric.ediam]
  rw [propagation_smul (by simp [hv])]
  exact eq_of_forall_ge_iff fun r => by
    simp only [propagation_rankOne_le_iff, Metric.ediam, iSup_le_iff, Set.mem_ofPred_eq]

variable {X 𝕜 : Type*} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]

variable [PseudoEMetricSpace X] [RCLike 𝕜] [∀ x, InnerProductSpace 𝕜 (E x)]
  [∀ x, CompleteSpace (E x)]

private theorem propagation_adjoint_le (T : lp E 2 →L[𝕜] lp E 2) :
    (adjoint T).propagation ≤ T.propagation := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  apply ext_inner_left 𝕜
  intro w
  rw [← lp.inner_single_left (𝕜 := 𝕜) (G := E) y w,
    adjoint_inner_right, lp.inner_single_right (𝕜 := 𝕜),
    T.apply_lp_single_eq_zero_of_propagation_lt w (by rwa [edist_comm]),
    inner_zero_right, inner_zero_left]

/-- Taking the Hilbert space adjoint preserves propagation. -/
@[simp]
theorem propagation_adjoint (T : lp E 2 →L[𝕜] lp E 2) :
    (adjoint T).propagation = T.propagation := by
  refine le_antisymm (propagation_adjoint_le T) ?_
  simpa using propagation_adjoint_le (adjoint T)

/-- The star operation on Hilbert sum endomorphisms preserves propagation. -/
@[simp]
theorem propagation_star (T : lp E 2 →L[𝕜] lp E 2) : (star T).propagation = T.propagation := by
  rw [star_eq_adjoint, propagation_adjoint]

variable (𝕜 E) in
/-- The star-subalgebra of operators of finite propagation on a Hilbert sum. -/
def finitePropagationStarSubalgebra : StarSubalgebra 𝕜 (lp E 2 →L[𝕜] lp E 2) where
  carrier := {T | T.propagation < ⊤}
  add_mem' {T S} hT hS := (propagation_add_le T S).trans_lt (max_lt hT hS)
  mul_mem' {T S} hT hS :=
    (propagation_mul_le (by norm_num) T S).trans_lt (ENNReal.add_lt_top.mpr ⟨hT, hS⟩)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (propagation_smul_le c _).trans_lt (by simp)
  star_mem' {T} hT := by
    simpa only [Set.mem_ofPred_eq, propagation_star] using hT

@[simp]
theorem mem_finitePropagationStarSubalgebra (T : lp E 2 →L[𝕜] lp E 2) :
    T ∈ finitePropagationStarSubalgebra 𝕜 E ↔ T.propagation < ⊤ :=
  Iff.rfl

end ContinuousLinearMap
