/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Propagation

/-!
# Finite propagation on Hilbert sums

The projection onto a line has propagation equal to the extended diameter of the
spanning vector’s support. Thus even rank-one projections can have infinite propagation.

For Hilbert spaces the adjoint interchanges the two indices of each block and preserves
propagation. Thus finite propagation defines a star-subalgebra.

For scalar Hilbert sums, a propagation bound is equivalent to vanishing of matrix
coefficients beyond the given radius.

## References

* J. Špakula and R. Willett, *On rigidity of Roe algebras*, Definitions 1.3 and 2.1.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

/-- The orthogonal projection onto the span of `v` has propagation equal to the extended
diameter of the support of `v`. Both sides vanish for the zero vector. -/
@[simp]
theorem propagation_starProjection_singleton {X : Type*} [EDist X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] (𝕜 : Type*) [RCLike 𝕜] [∀ x, InnerProductSpace 𝕜 (E x)]
    (v : lp E 2) :
    (𝕜 ∙ v).starProjection.propagation = Metric.ediam {x | v x ≠ 0} := by
  classical
  apply le_antisymm
  · refine propagation_le_iff.mpr fun x y w h => ?_
    rw [Submodule.starProjection_singleton, lp.inner_single_right, FunLike.coe_smul, Pi.smul_apply]
    by_cases hx : v x = 0
    · simp [hx]
    by_cases hy : v y = 0
    · simp [hy]
    have hxy : edist x y ≤ Metric.ediam {x | v x ≠ 0} := by
      simp only [Metric.ediam, Set.mem_ofPred_eq]
      exact le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le y (le_iSup_of_le hy le_rfl)))
    exact (h.not_ge hxy).elim
  · simp only [Metric.ediam, iSup_le_iff, Set.mem_ofPred_eq]
    intro x hx y hy
    have hv : v ≠ 0 := fun h => hx (by simp [h])
    apply edist_le_propagation (v := v x)
    rw [Submodule.starProjection_singleton, lp.inner_single_right, FunLike.coe_smul, Pi.smul_apply]
    exact smul_ne_zero (div_ne_zero (inner_self_ne_zero.mpr hx)
      (by simp [hv])) hy

open Classical in
open scoped InnerProductSpace in
/-- A scalar operator has propagation at most a given radius exactly when its matrix
coefficients vanish beyond that radius. The input index is the column index. -/
theorem propagation_le_iff_inner_single_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    {X : Type*} [EDist X]
    {T : lp (fun _ : X => 𝕜) 2 →L[𝕜] lp (fun _ : X => 𝕜) 2} {r : ℝ≥0∞} :
    T.propagation ≤ r ↔ ∀ i j : X, r < edist j i →
      ⟪lp.single 2 i (1 : 𝕜), T (lp.single 2 j 1)⟫_𝕜 = 0 := by
  simp only [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  rw [propagation_le_iff_single_one_eq_zero]
  exact forall_comm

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
