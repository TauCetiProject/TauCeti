/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HyperbolicSet.Closed
import TauCeti.Topology.VectorBundle.Riemannian.ComplementBound

/-!
# Uniformly bounded projections of a hyperbolic splitting

Let `Λ` be a compact hyperbolic set of a `C¹` diffeomorphism `f` of a Hausdorff manifold modelled
on a finite-dimensional space, for a continuous Riemannian metric, with splitting
`T_xM = E^s_x ⊕ E^u_x`. The projections onto `E^s_x` along `E^u_x` and onto `E^u_x` along
`E^s_x` have norms bounded uniformly in `x ∈ Λ`
(`TauCeti.HyperbolicSplitting.exists_norm_projection_le`): equivalently, the angle between
`E^s_x` and `E^u_x` is bounded below on `Λ`, `‖v‖, ‖w‖ ≤ C ‖v + w‖` for `v ∈ E^s_x`,
`w ∈ E^u_x` (`TauCeti.HyperbolicSplitting.exists_norm_le_mul_norm_add`).

The stable and unstable bundles are closed in the tangent bundle
(`TauCeti.HyperbolicSplitting.isClosed_stableBundle`,
`TauCeti.HyperbolicSplitting.isClosed_unstableBundle`), so the bound is the uniform bound on the
projections onto closed complementary families of subspaces over a compact set,
`TauCeti.BundleSubspace.exists_norm_projection_le`. The angle bound follows by projecting
`v + w`.

## Main results

* `TauCeti.HyperbolicSplitting.exists_norm_projection_le`,
  `TauCeti.IsHyperbolicSet.exists_norm_projection_le`: the uniform bound on the projections.
* `TauCeti.HyperbolicSplitting.exists_norm_le_mul_norm_add`,
  `TauCeti.IsHyperbolicSet.exists_norm_le_mul_norm_add`: the uniform angle bound.

## References

* A. Katok, B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems* (1995),
  §6.4.
-/

public section

noncomputable section

open Bundle Function Set
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

namespace HyperbolicSplitting

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M} (S : HyperbolicSplitting I f Λ)

/-- **Uniformly bounded projections.** Over a compact set `Λ` with `f⁻¹(Λ) ⊆ Λ`, the projections
onto `E^s_x` along `E^u_x` and onto `E^u_x` along `E^s_x` are bounded by one constant `C` for
all `x ∈ Λ`. -/
theorem exists_norm_projection_le (hΛ : IsCompact Λ) (hf : MapsTo f.symm Λ Λ) :
    ∃ C, 0 < C ∧ ∀ x : Λ, ∀ u : TangentSpace I (x : M),
      ‖(S.stable x).projection (S.unstable x) (S.isCompl x) u‖ ≤ C * ‖u‖ ∧
        ‖(S.unstable x).projection (S.stable x) (S.isCompl x).symm u‖ ≤ C * ‖u‖ := by
  have hs : IsClosed {v : {v : TangentBundle I M // v.proj ∈ Λ} |
      v.val.snd ∈ S.stable ⟨v.val.proj, v.property⟩} := by
    convert (S.isClosed_stableBundle hΛ.isClosed).preimage continuous_subtypeVal using 1
    exact Set.ext fun v ↦ (S.mem_stableBundle.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨v.property, h⟩⟩).symm
  have hu : IsClosed {v : {v : TangentBundle I M // v.proj ∈ Λ} |
      v.val.snd ∈ S.unstable ⟨v.val.proj, v.property⟩} := by
    convert (S.isClosed_unstableBundle hΛ.isClosed hf).preimage continuous_subtypeVal using 1
    exact Set.ext fun v ↦
      (S.mem_unstableBundle.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨v.property, h⟩⟩).symm
  obtain ⟨C₁, hC₁, h₁⟩ :=
    BundleSubspace.exists_norm_projection_le S.stable S.unstable S.isCompl hs hu hΛ
  obtain ⟨C₂, -, h₂⟩ := BundleSubspace.exists_norm_projection_le S.unstable S.stable
    (fun x ↦ (S.isCompl x).symm) hu hs hΛ
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun x u ↦ ⟨?_, ?_⟩⟩
  · exact (h₁ x u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (h₂ x u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **Uniform angle bound for a hyperbolic splitting.** Over a compact set `Λ` with
`f⁻¹(Λ) ⊆ Λ`, there is `C > 0` with `‖v‖ ≤ C ‖v + w‖` and `‖w‖ ≤ C ‖v + w‖` for every `x ∈ Λ`,
`v ∈ E^s_x` and `w ∈ E^u_x`. -/
theorem exists_norm_le_mul_norm_add (hΛ : IsCompact Λ) (hf : MapsTo f.symm Λ Λ) :
    ∃ C, 0 < C ∧ ∀ x : Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x,
      ‖v‖ ≤ C * ‖v + w‖ ∧ ‖w‖ ≤ C * ‖v + w‖ := by
  obtain ⟨C, hC, h⟩ := S.exists_norm_projection_le hΛ hf
  refine ⟨C, hC, fun x v hv w hw ↦ ?_⟩
  -- The two projections of `v + w` are `v` and `w`.
  have := h x (v + w)
  rwa [map_add, map_add, Submodule.projection_apply_of_mem_left _ hv,
    Submodule.projection_apply_of_mem_right _ hw, Submodule.projection_apply_of_mem_left _ hw,
    Submodule.projection_apply_of_mem_right _ hv, add_zero, zero_add] at this

end HyperbolicSplitting

variable {f : M ≃ₘ^1⟮I, I⟯ M} {Λ : Set M}

/-- **Uniform angle bound on a hyperbolic set.** For every hyperbolic splitting of a hyperbolic
set `Λ` there is `C > 0` with `‖v‖ ≤ C ‖v + w‖` and `‖w‖ ≤ C ‖v + w‖` for every `x ∈ Λ`,
`v ∈ E^s_x` and `w ∈ E^u_x`. -/
theorem IsHyperbolicSet.exists_norm_le_mul_norm_add (h : IsHyperbolicSet I f Λ)
    (S : HyperbolicSplitting I f Λ) :
    ∃ C, 0 < C ∧ ∀ x : Λ, ∀ v ∈ S.stable x, ∀ w ∈ S.unstable x,
      ‖v‖ ≤ C * ‖v + w‖ ∧ ‖w‖ ≤ C * ‖v + w‖ :=
  have := h.isContinuousRiemannianBundle
  S.exists_norm_le_mul_norm_add h.isCompact h.mapsTo_symm

/-- **Uniformly bounded projections on a hyperbolic set.** For every hyperbolic splitting of a
hyperbolic set `Λ`, the projections onto `E^s_x` along `E^u_x` and onto `E^u_x` along `E^s_x`
are bounded by one constant for all `x ∈ Λ`. -/
theorem IsHyperbolicSet.exists_norm_projection_le (h : IsHyperbolicSet I f Λ)
    (S : HyperbolicSplitting I f Λ) :
    ∃ C, 0 < C ∧ ∀ x : Λ, ∀ u : TangentSpace I (x : M),
      ‖(S.stable x).projection (S.unstable x) (S.isCompl x) u‖ ≤ C * ‖u‖ ∧
        ‖(S.unstable x).projection (S.stable x) (S.isCompl x).symm u‖ ≤ C * ‖u‖ :=
  have := h.isContinuousRiemannianBundle
  S.exists_norm_projection_le h.isCompact h.mapsTo_symm

end TauCeti
