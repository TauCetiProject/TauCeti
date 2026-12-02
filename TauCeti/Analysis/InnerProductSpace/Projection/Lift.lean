/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lifting the projection onto a finite-dimensional range

Let `ι : V →L[ℝ] H` map a normed space into a real inner product space and `S : W →L[ℝ] V` be a
continuous linear map from a finite-dimensional space. The orthogonal projection `Q` of `H` onto
the finite-dimensional range `ι(S(W))` lifts along `ι ∘ S` to a continuous linear map
`P : V →L[ℝ] W` with `ι (S (P v)) = Q (ι v)`, and `Q` satisfies `⟪Q h, ι (S k)⟫ = ⟪h, ι (S k)⟫`.
These are the two identities a Galerkin method needs of its projections, as in
`TauCeti.HasWeakLineDerivOn.norm_sq_add_mul_integral_le_of_galerkin`.

## Main declarations

* `ContinuousLinearMap.exists_apply_eq_and_inner_eq`: such `P` and `Q` exist.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V W H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Projections onto a finite-dimensional range.** For `ι : V →L[ℝ] H` and `S : W →L[ℝ] V`
with `W` finite-dimensional, there are `P : V →L[ℝ] W` and `Q : H →L[ℝ] H` with
`ι (S (P v)) = Q (ι v)` for `v ∈ V` and `⟪Q h, ι (S k)⟫ = ⟪h, ι (S k)⟫` for `h ∈ H` and `k ∈ W`.
The proof takes for `Q` the orthogonal projection of `H` onto `ι(S(W))` and for `P` a lift of it
to `W`; the statement records only the two identities, which do not determine `Q`. -/
theorem exists_apply_eq_and_inner_eq [FiniteDimensional ℝ W] (ι : V →L[ℝ] H) (S : W →L[ℝ] V) :
    ∃ (P : V →L[ℝ] W) (Q : H →L[ℝ] H), (∀ v, ι (S (P v)) = Q (ι v)) ∧
      ∀ h k, ⟪Q h, ι (S k)⟫_ℝ = ⟪h, ι (S k)⟫_ℝ := by
  set T : W →ₗ[ℝ] H := ((ι ∘L S : W →L[ℝ] H) : W →ₗ[ℝ] H) with hT
  have hTv (k : W) : T k = ι (S k) := by
    rw [hT, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  set M : Submodule ℝ H := LinearMap.range T
  -- `T` maps `W` onto `M`; a linear right inverse `s : M → W` is continuous, `M` being
  -- finite-dimensional.
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective T.rangeRestrict
    T.range_rangeRestrict
  set sL : M →L[ℝ] W := ⟨s, s.continuous_of_finiteDimensional⟩ with hsL
  refine ⟨sL ∘L M.orthogonalProjectionOnto ∘L ι, M.starProjection, fun v ↦ ?_, fun h k ↦ ?_⟩
  · set x := M.orthogonalProjectionOnto (ι v)
    -- `T` factors as the inclusion of `M` after `T.rangeRestrict`, and `T.rangeRestrict ∘ s = id`.
    calc ι (S (sL x)) = T (s x) := by simp only [hsL, ContinuousLinearMap.coe_mk', hTv]
      _ = (T.rangeRestrict ∘ₗ s) x := by
          rw [LinearMap.comp_apply, ← Submodule.subtype_apply,
            ← LinearMap.comp_apply T.range.subtype, T.subtype_comp_rangeRestrict]
      _ = x := by rw [hs, LinearMap.id_apply]
      _ = M.starProjection (ι v) := (Submodule.starProjection_apply _ _).symm
  · have := Submodule.starProjection_inner_eq_zero h (ι (S k)) (LinearMap.mem_range_self T k)
    rw [inner_sub_left, sub_eq_zero] at this
    exact this.symm

end ContinuousLinearMap
