/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ExitTime.Basic

/-!
# Non-trapping manifolds

A Riemannian manifold `M`, possibly with boundary, is **non-trapping**
(`TauCeti.Manifold.IsNonTrapping`) when every unit tangent vector has finite exit time
`τ = TauCeti.Manifold.exitTime`; by homogeneity of the exit time, equivalently every nonzero
tangent vector does. Like the exit time, the property is intrinsic: a Riemannian isometry
preserves it.

At a point of geodesic completeness every exit time is infinite. Hence a nonempty compact
Hausdorff manifold with boundaryless model, in positive dimension, is not non-trapping: there
every geodesic is defined for all time. A manifold modelled on the half-space whose boundary
happens to be empty is not covered by this statement.

## Main results

* `TauCeti.Manifold.IsNonTrapping` and `TauCeti.Manifold.isNonTrapping_iff_forall_ne_zero`:
  non-trapping manifolds, through unit or through nonzero tangent vectors.
* `TauCeti.RiemannianIsometry.isNonTrapping_iff`: a Riemannian isometry preserves the
  non-trapping property.
* `TauCeti.Manifold.exitTime_eq_top_of_isGeodesicallyCompleteAt`,
  `TauCeti.Manifold.exitTime_eq_top_of_compactSpace` and
  `TauCeti.Manifold.not_isNonTrapping_of_compactSpace`: every exit time at a point of geodesic
  completeness is infinite, so on a compact Hausdorff manifold with boundaryless model every exit
  time is infinite, and such a manifold is not non-trapping when it is nonempty and of positive
  dimension.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Definition 3.1.3.
-/

public section

open Bundle Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section NonTrapping

variable [IsManifold I 2 M] [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- A Riemannian manifold is **non-trapping** when every unit tangent vector has finite exit
time: every unit-speed geodesic leaves `M` in finite time. -/
def IsNonTrapping : Prop :=
  ∀ z : TangentBundle I M, ‖z.snd‖ = 1 → exitTime I z < ⊤

/-- Non-trapping restated: every unit tangent vector has finite exit time. -/
theorem isNonTrapping_iff :
    IsNonTrapping I M ↔ ∀ z : TangentBundle I M, ‖z.snd‖ = 1 → exitTime I z < ⊤ :=
  Iff.rfl

/-- A manifold is non-trapping exactly when every nonzero tangent vector has finite exit time,
by homogeneity of the exit time. -/
theorem isNonTrapping_iff_forall_ne_zero :
    IsNonTrapping I M ↔ ∀ z : TangentBundle I M, z.snd ≠ 0 → exitTime I z < ⊤ := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ h z fun h0 ↦ by simp [h0] at hz⟩
  have hn : 0 < ‖z.snd‖ := norm_pos_iff.2 hz
  have hunit := h (TotalSpace.mk' E z.proj (‖z.snd‖⁻¹ • z.snd))
    (by simp [norm_smul, inv_mul_cancel₀ hn.ne'])
  rw [exitTime_mk_smul (inv_pos.2 hn)] at hunit
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hunit
  exact lt_irrefl _ hunit

end NonTrapping

section Complete

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A tangent vector at a point of geodesic completeness has infinite exit time: its geodesic is
defined on an open interval containing `0` and `T`, for every `T`. -/
theorem exitTime_eq_top_of_isGeodesicallyCompleteAt {z : TangentBundle I M}
    (h : IsGeodesicallyCompleteAt I M z.proj) : exitTime I z = ⊤ := by
  refine exitTime_eq_top_iff.2 fun T hT ↦ ?_
  obtain ⟨γ, a, b, hγ, hT'⟩ :=
    mem_geodesicInterval_iff.1 (h.geodesicInterval_eq_univ z.snd ▸ mem_univ T)
  exact ⟨γ, hγ.mono (uniqueDiffOn_Icc hT)
    (Icc_subset_Ioo hγ.zero_mem.1 hT'.2) ⟨le_rfl, hT.le⟩⟩

variable [I.Boundaryless] [T2Space M]

/-- **A compact Hausdorff manifold with boundaryless model traps every geodesic**: every tangent
vector has infinite exit time. -/
theorem exitTime_eq_top_of_compactSpace [CompactSpace M] (z : TangentBundle I M) :
    exitTime I z = ⊤ :=
  exitTime_eq_top_of_isGeodesicallyCompleteAt (isGeodesicallyCompleteAt_of_compactSpace z.proj)

/-- A nonempty compact Hausdorff manifold with boundaryless model, of positive dimension, is not
non-trapping. -/
theorem not_isNonTrapping_of_compactSpace [CompactSpace M] [Nonempty M] [Nontrivial E] :
    ¬ IsNonTrapping I M := fun h ↦ by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hlt := isNonTrapping_iff_forall_ne_zero.1 h (TotalSpace.mk' E x v) hv
  rw [exitTime_eq_top_of_compactSpace] at hlt
  exact lt_irrefl _ hlt

end Complete

end TauCeti.Manifold

namespace TauCeti.RiemannianIsometry

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- The target of a Riemannian isometry is non-trapping only if its source is: the differential
carries unit vectors to unit vectors and preserves exit times. -/
private theorem isNonTrapping_of_isNonTrapping (Φ : RiemannianIsometry I J M N)
    (h : IsNonTrapping J N) : IsNonTrapping I M := fun z hz ↦ by
  rw [← Φ.exitTime_tangentMap z]
  exact h _ ((Φ.norm_mfderiv z.proj z.snd).trans hz)

/-- **Non-trapping is intrinsic.** A Riemannian isometry `Φ : M → N` identifies the
non-trapping property of `N` with that of `M`. -/
theorem isNonTrapping_iff (Φ : RiemannianIsometry I J M N) :
    IsNonTrapping J N ↔ IsNonTrapping I M :=
  ⟨Φ.isNonTrapping_of_isNonTrapping, Φ.symm.isNonTrapping_of_isNonTrapping⟩

end TauCeti.RiemannianIsometry
