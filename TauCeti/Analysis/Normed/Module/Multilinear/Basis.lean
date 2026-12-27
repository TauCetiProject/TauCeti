/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.LinearAlgebra.Multilinear.Basis

/-!
# The norm of a multilinear map from its values on bases

On finite-dimensional spaces `E j` with bases `b j`, a continuous multilinear map `T` is
determined by its values `T (b j (r j))_j` on tuples of basis vectors, and its operator norm is
controlled by them:

`‖T‖ ≤ (∏ j, ‖(b j).equivFunL‖) ∑_r ‖T (b j (r j))_j‖`,

where `(b j).equivFunL` is the coordinate isomorphism. This is the multilinear counterpart of
`Module.Basis.opNorm_le`. For the iterated derivative `D^n u (x)` of a function, with the same
basis in every slot, it bounds the full derivative by its partial derivatives along the basis
directions. For orthonormal bases the coordinate isomorphisms have norm at most one, which gives
`ContinuousMultilinearMap.opNorm_le_sum_norm_apply_orthonormalBasis`.

## Main results

* `ContinuousMultilinearMap.opNorm_le_prod_mul_sum_norm_apply_basis`: the bound above.
* `Module.Basis.continuous_sum_prod_repr_smul`: continuous coefficients and varying vectors
  give a continuous basis expansion.
-/

public section

/-- A finite multilinear basis expansion is continuous when its coefficients and each
vector argument vary continuously. -/
theorem Module.Basis.continuous_sum_prod_repr_smul
    {𝕜 X G κ : Type*} {E ι : κ → Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [TopologicalSpace X] [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)]
    [∀ j, FiniteDimensional 𝕜 (E j)] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    [∀ j, Fintype (ι j)] [Fintype κ] [DecidableEq κ]
    (b : ∀ j, Module.Basis (ι j) 𝕜 (E j)) {v : ∀ j, X → E j} (hv : ∀ j, Continuous (v j))
    {c : (∀ j, ι j) → X → G} (hc : ∀ r, Continuous (c r)) :
    Continuous (fun x ↦ ∑ r : ∀ j, ι j, (∏ j, (b j).repr (v j x) (r j)) • c r x) := by
  classical
  refine continuous_finsetSum _ fun r _ ↦ (continuous_finsetProd _ fun j _ ↦ ?_).smul (hc r)
  exact ((b j).coord (r j)).continuous_of_finiteDimensional.comp (hv j)

namespace ContinuousMultilinearMap

variable {𝕜 G κ : Type*} {E ι : κ → Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] [∀ j, Fintype (ι j)] [Fintype κ] [DecidableEq κ]

/-- The operator norm of a continuous multilinear map is at most the product of the norms of the
coordinate isomorphisms `(b j).equivFunL` of bases `b j`, one for each argument, times the sum of
the norms of its values on all tuples of basis vectors. -/
theorem opNorm_le_prod_mul_sum_norm_apply_basis (T : ContinuousMultilinearMap 𝕜 E G)
    (b : ∀ j, Module.Basis (ι j) 𝕜 (E j)) :
    ‖T‖ ≤ (∏ j, ‖((b j).equivFunL : E j →L[𝕜] ι j → 𝕜)‖) *
      ∑ r : ∀ j, ι j, ‖T fun j ↦ b j (r j)‖ := by
  refine T.opNorm_le_bound (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun m ↦ ?_
  -- Expand each argument in the basis and use multilinearity.
  rw [← coe_coe, T.toMultilinearMap.apply_eq_sum_prod_repr_smul b m, coe_coe, Finset.mul_sum,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [norm_smul, norm_prod, mul_right_comm, ← Finset.prod_mul_distrib]
  gcongr with j
  -- The coordinates `(b j).repr (m j)` are the values of the coordinate isomorphism.
  rw [← Module.Basis.equivFunL_apply]
  exact (norm_le_pi_norm ((b j).equivFunL (m j)) (r j)).trans
    (((b j).equivFunL : E j →L[𝕜] ι j → 𝕜).le_opNorm (m j))

end ContinuousMultilinearMap
