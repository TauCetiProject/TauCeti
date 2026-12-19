/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-!
# Determinant bounds using semilinear maps

A bound for an endomorphism measured in a norm after an injective semilinear map bounds
all the images of its eigenvalues, and hence the image of its determinant when its
characteristic polynomial splits. The source need not have a norm. In particular, this
applies to a norm measured after applying a field automorphism to coordinates, without
requiring that automorphism to be continuous or to preserve absolute values.

This is the determinant estimate in `New.Data.norm_map_det_le_pow` from
[lsernau/grh-lean, `New/OneLift/LiftVolumeHeight.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean
-/

public section

namespace LinearMap

/-- If the characteristic polynomial of `T` splits and the image of each eigenvalue under
`σ` has norm at most `r`, then the image of the determinant has norm at most `r ^ dim V`. -/
theorem norm_map_det_le_pow_of_norm_eigenvalue_le
    {K L V : Type*} [Field K] [NormedField L] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) (σ : K →+* L) (hsplit : T.charpoly.Splits)
    {r : ℝ} (h : ∀ a : K, Module.End.HasEigenvalue T a → ‖σ a‖ ≤ r) :
    ‖σ T.det‖ ≤ r ^ Module.finrank K V := by
  have heigen (a : K) (ha : a ∈ T.charpoly.roots) : ‖σ a‖ ≤ r :=
    h a ((Module.End.hasEigenvalue_iff_isRoot_charpoly T a).mpr (Polynomial.isRoot_of_mem_roots ha))
  calc
    ‖σ T.det‖ = (T.charpoly.roots.map (fun a ↦ ‖σ a‖)).prod := by
      rw [Module.End.det_eq_prod_roots_charpoly_of_splits hsplit]
      exact map_multiset_prod ((normHom : L →*₀ ℝ).comp σ.toMonoidWithZeroHom) _
    _ ≤ r ^ T.charpoly.roots.card :=
      Multiset.prod_map_le_pow_card (f := (normHom : L →*₀ ℝ).comp σ.toMonoidWithZeroHom)
        (fun a _ ↦ norm_nonneg (σ a)) heigen
    _ = _ := by rw [← hsplit.natDegree_eq_card_roots, LinearMap.charpoly_natDegree]

/-- If `T` has split characteristic polynomial and expands the norm measured after an
injective semilinear map `f` by at most `r`, then the image of `det T` under the scalar
homomorphism has norm at most `r ^ dim V`. -/
theorem norm_map_det_le_pow_of_norm_apply_le
    {K L V W : Type*} [Field K] [NormedField L] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [NormedAddCommGroup W] [NormedSpace L W]
    (T : V →ₗ[K] V) {σ : K →+* L} (f : V →ₛₗ[σ] W) (hf : Function.Injective f)
    (hsplit : T.charpoly.Splits) {r : ℝ} (h : ∀ x, ‖f (T x)‖ ≤ r * ‖f x‖) :
    ‖σ T.det‖ ≤ r ^ Module.finrank K V := by
  refine T.norm_map_det_le_pow_of_norm_eigenvalue_le σ hsplit fun a ha ↦ ?_
  obtain ⟨x, hx, hx₀⟩ := ha.exists_hasEigenvector
  have hx' : 0 < ‖f x‖ := norm_pos_iff.mpr fun hz ↦ hx₀ (hf (hz.trans (map_zero f).symm))
  have hTx := h x
  rw [Module.End.mem_eigenspace_iff.mp hx, map_smulₛₗ, norm_smul] at hTx
  exact le_of_mul_le_mul_right hTx hx'

end LinearMap
