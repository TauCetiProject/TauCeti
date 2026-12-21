/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Total Riemannian volume

The Riemannian volume measure of a compact manifold has finite mass. Its total mass is
therefore a real number, `TauCeti.riemannianTotalVolume`, and the integral of a constant `c` is
`c * riemannianTotalVolume I M` (`TauCeti.integral_const_riemannianVolume`), so a nonnegative
function bounded by `c` has integral at most that (`TauCeti.integral_le_mul_riemannianTotalVolume`).
This is the volume associated to the chosen Riemannian metric, and is preserved by isometries. The
construction also applies to compact manifolds with boundary or corners.

The volume is the total mass of the Riemannian density of J. M. Lee, *Introduction to
Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 2.

The `RiemannianIsometry` namespace packages measure and total-volume invariance at the bundled
isometry API.
-/

public section

open Bundle MeasureTheory Set
open scoped InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The total volume of a compact Riemannian manifold, as a real number. -/
def riemannianTotalVolume (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] : ℝ :=
  (riemannianVolume I M).real univ

/-- Total Riemannian volume is the real mass of the whole manifold. -/
theorem riemannianTotalVolume_def :
    riemannianTotalVolume I M = (riemannianVolume I M).real univ :=
  (rfl)

/-- An empty Riemannian manifold has total volume zero. -/
@[simp]
theorem riemannianTotalVolume_of_isEmpty [IsEmpty M] : riemannianTotalVolume I M = 0 := by
  rw [riemannianTotalVolume_def, Set.univ_eq_empty_iff.mpr inferInstance, measureReal_empty]

/-- The total volume recovers the finite mass of the Riemannian volume measure. -/
@[simp]
theorem ofReal_riemannianTotalVolume :
    ENNReal.ofReal (riemannianTotalVolume I M) = riemannianVolume I M univ := by
  rw [riemannianTotalVolume_def]
  exact ofReal_measureReal (by finiteness)

/-- The integral of a constant against the Riemannian volume is the constant times the total
volume. -/
theorem integral_const_riemannianVolume (c : ℝ) :
    ∫ _ : M, c ∂riemannianVolume I M = c * riemannianTotalVolume I M := by
  rw [integral_const, smul_eq_mul, mul_comm, riemannianTotalVolume_def]

/-- A nonnegative function bounded by `c` has integral at most `c` times the total volume. -/
theorem integral_le_mul_riemannianTotalVolume {f : M → ℝ} {c : ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : ∀ x, f x ≤ c) : ∫ x, f x ∂riemannianVolume I M ≤ c * riemannianTotalVolume I M :=
  (integral_mono_of_nonneg (.of_forall hf0) (integrable_const c) (.of_forall hf)).trans_eq
    (integral_const_riemannianVolume c)

/-- Total Riemannian volume is nonnegative. -/
theorem riemannianTotalVolume_nonneg : 0 ≤ riemannianTotalVolume I M :=
  measureReal_nonneg

/-- A nonempty compact Riemannian manifold has positive total volume. -/
theorem riemannianTotalVolume_pos [Nonempty M] :
    0 < riemannianTotalVolume I M := by
  obtain ⟨α⟩ := ‹Nonempty M›
  rw [riemannianTotalVolume_def]
  apply ENNReal.toReal_pos
  · have hsource : 0 < riemannianVolume I M (chartAt H α).source := by
      rw [riemannianVolume_apply_of_subset (α := α) (s := (chartAt H α).source) subset_rfl]
      exact chartRiemannianVolume_pos α
    have hmono : (chartAt H α).source ⊆ (Set.univ : Set M) := subset_univ _
    exact (lt_of_lt_of_le hsource (measure_mono hmono)).ne'
  · finiteness

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N]
  [IsManifold I' 1 N]
  [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace I' y)]

/-- A homeomorphism between compact Riemannian manifolds whose tangent maps preserve the inner
products preserves total volume. -/
theorem _root_.Homeomorph.riemannianTotalVolume_eq (Φ : M ≃ₜ N)
    (hinner : ∀ x (v w : TangentSpace I x),
      ⟪mfderiv I I' Φ x v, mfderiv I I' Φ x w⟫_ℝ = ⟪v, w⟫_ℝ) :
    riemannianTotalVolume I M = riemannianTotalVolume I' N := by
  rw [riemannianTotalVolume_def, riemannianTotalVolume_def]
  have h := Φ.measurePreserving_riemannianVolume hinner
  apply congrArg ENNReal.toReal
  calc
    (riemannianVolume I M) univ = ((riemannianVolume I M).map Φ) univ := by
      rw [Measure.map_apply Φ.measurable MeasurableSet.univ, preimage_univ]
    _ = (riemannianVolume I' N) univ := congrArg (· univ) h.map_eq

namespace RiemannianIsometry

variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N]
  [IsManifold J 1 N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace J y)]

/-- A Riemannian isometry between compact manifolds preserves total Riemannian volume. -/
theorem riemannianTotalVolume_eq
    (Φ : RiemannianIsometry I J M N) :
    riemannianTotalVolume I M = riemannianTotalVolume J N := by
  refine Φ.toDiffeomorph.toHomeomorph.riemannianTotalVolume_eq fun x v w ↦ ?_
  rw [Diffeomorph.coe_toHomeomorph, coe_toDiffeomorph]
  exact Φ.inner_mfderiv x v w

end RiemannianIsometry

end TauCeti
