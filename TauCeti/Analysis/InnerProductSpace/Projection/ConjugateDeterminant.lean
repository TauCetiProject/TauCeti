/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Projection.NormalKernels
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Normed.Operator.Semilinear

/-!
# Conjugate determinant bounds for orthogonal compressions

Suppose a trial subspace lies in a joint kernel of normal operators. On vectors orthogonal
to the complement of this subspace inside the joint kernel, its orthogonal projection is
contractive even after a semilinear transport intertwining the normal operators. Thus a bound
on the transported size of an operator on the trial subspace gives a determinant bound for
its compression. For the comparison operator of a theta lift, the complement inside the
joint kernel is the space of false lifts.

This is the estimate `New.Data.IsComparisonOperator.norm_map_det_liftCompression_le` in
[lsernau/grh-lean, `New/OneLift/LiftVolumeHeight.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean
-/

public section

namespace LinearMap

/-- Let `Z` lie in the joint kernel of normal operators `A i`, and let `f` be an injective
`σ`-semilinear map intertwining them with normal operators `B i`. If `U` sends `Z` into the
orthogonal complement of the unwanted part of the joint kernel and expands the transported
norm on `Z` by at most `r`, then `‖σ (det (pr_Z U |_Z))‖ ≤ r ^ dim Z`. The map `f` need not
be an isometry. -/
theorem norm_map_det_compression_le_of_intertwining_normal
    {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (U : E →ₗ[ℂ] E) {σ : ℂ →+* ℂ} (f : E →ₛₗ[σ] F) (hf : Function.Injective f)
    {A : ι → E →ₗ[ℂ] E} {B : ι → F →ₗ[ℂ] F}
    (hA : ∀ i, IsStarNormal (A i)) (hB : ∀ i, IsStarNormal (B i))
    (hcomm : ∀ i x, f (A i x) = B i (f x)) {Z : Submodule ℂ E}
    (hZ : Z ≤ ⨅ i, (A i).ker) (hU : ∀ z : Z, U z ∈ ((⨅ i, (A i).ker) ⊓ Zᗮ)ᗮ)
    {r : ℝ} (hnorm : ∀ z : Z, ‖f (U z)‖ ≤ r * ‖f z‖) :
    ‖σ (Z.orthogonalProjectionOnto.toLinearMap ∘ₗ U ∘ₗ Z.subtype).det‖ ≤
      r ^ Module.finrank ℂ Z := by
  refine norm_map_det_le_pow_of_norm_apply_le _ (f ∘ₛₗ Z.subtype)
    (hf.comp Subtype.val_injective) (IsAlgClosed.splits _) fun z ↦ ?_
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply, ContinuousLinearMap.coe_coe,
    Submodule.coe_orthogonalProjectionOnto_apply] using
    (f.norm_map_starProjection_le_of_intertwining_normal hA hB hcomm hZ (hU z)).trans (hnorm z)

end LinearMap
