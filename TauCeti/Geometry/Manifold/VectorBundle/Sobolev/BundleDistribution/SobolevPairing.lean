/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.MetricDuality
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth

/-!
# The `L²` pairing of Sobolev spaces of sections

Let `V → M` be a smooth real vector bundle with a smooth fibre metric `g` over a compact Riemannian
manifold without boundary. The `L²` inner product `∫ g(φ, ψ) dV` of smooth sections, for the
Riemannian volume, extends to a continuous bilinear pairing

`H^s(V) × H^t(V) → ℝ`, `0 ≤ s + t`,

of the Sobolev spaces of distributional sections
(`TauCeti.SquareChartPartition.sobolevMetricPairing`). One of the orders may be negative. The
pairing is obtained from the metric duality `H^{-s}(V) ≃ (H^s(V))*`
(`TauCeti.SquareChartPartition.exists_besselPotentialDualEquiv_of_contMDiffRiemannianMetric`) and
the inclusion `H^t ⊆ H^{-s}`. Smooth sections are dense, so it is determined by its values on them.
Hence it is symmetric, it is compatible with the inclusions of the Sobolev spaces, and on `H^s`,
`s ≥ 0`, it is positive semidefinite.

The pairing is nondegenerate: an element of `H^s` that pairs to zero with every smooth section
vanishes (`TauCeti.SquareChartPartition.eq_zero_of_forall_sobolevMetricPairing_eq_zero`). With the
Cauchy–Schwarz inequality it follows that the pairing is positive definite on `H^s` for `s ≥ 0`
(`TauCeti.SquareChartPartition.sobolevMetricPairing_self_eq_zero_iff`).

## Main definitions

* `TauCeti.SquareChartPartition.sobolevMetricPairing`: the pairing `H^s(V) × H^t(V) → ℝ` for
  `0 ≤ s + t`.

## Main results

* `TauCeti.SquareChartPartition.sobolevMetricPairing_ofContMDiffSection`: on smooth sections it is
  `∫ g(φ, ψ) dV`.
* `TauCeti.SquareChartPartition.sobolevMetricPairing_comm`,
  `TauCeti.SquareChartPartition.sobolevMetricPairing_inclusion_left`,
  `TauCeti.SquareChartPartition.sobolevMetricPairing_inclusion_right`: symmetry, and compatibility
  with the inclusions.
* `TauCeti.SquareChartPartition.eq_zero_of_forall_sobolevMetricPairing_eq_zero`: nondegeneracy.
* `TauCeti.SquareChartPartition.sobolevMetricPairing_self_nonneg`,
  `TauCeti.SquareChartPartition.sobolevMetricPairing_self_eq_zero_iff`: positive definiteness.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds and the duality of `H^s` and `H^{-s}` through the `L²`
  pairing).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ENNReal Manifold ContDiff

universe u

namespace TauCeti.SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ κ' : Type*} [Fintype κ] [Fintype κ']
  (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (C : SquareChartPartition κ' 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {r s t : ℝ}

/-- Two continuous functions on `H^s × H^t` that agree on pairs of smooth sections are equal. -/
theorem eq_of_forall_ofContMDiffSection {X : Type*} [TopologicalSpace X] [T2Space X]
    {f f' : B.sobolevSpace s → C.sobolevSpace t → X}
    (hf : Continuous fun p : B.sobolevSpace s × C.sobolevSpace t ↦ f p.1 p.2)
    (hf' : Continuous fun p : B.sobolevSpace s × C.sobolevSpace t ↦ f' p.1 p.2)
    (hff' : ∀ φ ψ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯, f (B.ofContMDiffSection s φ) (C.ofContMDiffSection t ψ) =
      f' (B.ofContMDiffSection s φ) (C.ofContMDiffSection t ψ))
    (u : B.sobolevSpace s) (v : C.sobolevSpace t) : f u v = f' u v :=
  congrFun (((B.denseRange_ofContMDiffSection s).prodMap
    (C.denseRange_ofContMDiffSection t)).equalizer hf hf' (funext fun p ↦ hff' p.1 p.2)) (u, v)

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [MeasurableSpace M] [BorelSpace M] (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevMetricPairing :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- The metric duality in Hilbert exponents, on the Sobolev spaces of distributional sections: an
isomorphism of `H^{-s}(V)` with the dual of `H^s(V)` that extends `∫ g(φ, ψ) dV`. -/
private theorem exists_sobolevDualEquiv (s : ℝ) :
    ∃ e : C.sobolevSpace (-s) ≃L[ℝ] StrongDual ℝ (B.sobolevSpace s),
      ∀ φ ψ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯, e (C.ofContMDiffSection (-s) ψ) (B.ofContMDiffSection s φ) =
        ∫ x, g.inner x (φ x) (ψ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
  obtain ⟨e, -, he⟩ := exists_besselPotentialDualEquiv_of_contMDiffRiemannianMetric (s := s)
    (p := 2) (q := 2) g (riemannianDensitySection_ne_zero (I := 𝓘(ℝ, E)) (M := M)) B C
    ENNReal.one_lt_two ENNReal.ofNat_ne_top
  refine ⟨((C.besselPotentialSpaceTwoEquivSobolevSpace (-s)).symm.trans e).trans
    ((B.besselPotentialSpaceTwoEquivSobolevSpace s).arrowCongr (.refl ℝ ℝ)), fun φ ψ ↦ ?_⟩
  have h := he ((C.besselPotentialSpaceTwoEquivSobolevSpace (-s)).symm
    (C.ofContMDiffSection (-s) ψ)) ((B.besselPotentialSpaceTwoEquivSobolevSpace s).symm
      (B.ofContMDiffSection s φ)) (BundleTest.ofCompactSpace 𝓘(ℝ, E) F V φ) (ψ := ψ)
    (ψ.contMDiff.continuous.locallyIntegrableSection 𝓘(ℝ, E)) (by simp) (by simp)
  have hd := integralDensity_dualDensitySectionEquiv_riemannianDensitySection g (t := φ) (s := ψ)
    (.inl φ.isClosed_tsupport.isCompact)
  simp only [dualDensitySectionEquiv_apply_apply] at hd
  simpa using h.trans (by simpa using hd)

/-- The `L²` inner product of smooth sections extends to `H^s × H^t` for `0 ≤ s + t`: apply the
metric duality after the inclusion `H^t ⊆ H^{-s}`. -/
private theorem exists_sobolevMetricPairing (h : 0 ≤ s + t) :
    ∃ β : B.sobolevSpace s →L[ℝ] C.sobolevSpace t →L[ℝ] ℝ,
      ∀ φ ψ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯, β (B.ofContMDiffSection s φ) (C.ofContMDiffSection t ψ) =
        ∫ x, g.inner x (φ x) (ψ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
  obtain ⟨e, he⟩ := B.exists_sobolevDualEquiv C g s
  exact ⟨(e.toContinuousLinearMap ∘L C.inclusion (neg_le_iff_add_nonneg'.2 h)).flip, fun φ ψ ↦ by
    simp [he]⟩

/-- **The `L²` pairing of Sobolev spaces of sections.** For a smooth fibre metric `g` on `V` over a
compact Riemannian manifold and real orders with `0 ≤ s + t`, the continuous bilinear pairing
`H^s(V) × H^t(V) → ℝ` extending the `L²` inner product `∫ g(φ, ψ) dV` of smooth sections
(`TauCeti.SquareChartPartition.sobolevMetricPairing_ofContMDiffSection`). -/
def sobolevMetricPairing (h : 0 ≤ s + t) :
    B.sobolevSpace s →L[ℝ] C.sobolevSpace t →L[ℝ] ℝ :=
  (B.exists_sobolevMetricPairing C g h).choose

/-- On smooth sections the pairing is the `L²` inner product. -/
@[simp]
theorem sobolevMetricPairing_ofContMDiffSection (h : 0 ≤ s + t) (φ ψ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    B.sobolevMetricPairing C g h (B.ofContMDiffSection s φ) (C.ofContMDiffSection t ψ) =
      ∫ x, g.inner x (φ x) (ψ x) ∂riemannianVolume 𝓘(ℝ, E) M :=
  (B.exists_sobolevMetricPairing C g h).choose_spec φ ψ

/-- The pairing is symmetric. -/
theorem sobolevMetricPairing_comm (h : 0 ≤ s + t) (u : B.sobolevSpace s) (v : C.sobolevSpace t) :
    B.sobolevMetricPairing C g h u v = C.sobolevMetricPairing B g (add_comm s t ▸ h) v u := by
  refine B.eq_of_forall_ofContMDiffSection C (f := fun u v ↦ B.sobolevMetricPairing C g h u v)
    (f' := fun u v ↦ C.sobolevMetricPairing B g _ v u) (by fun_prop) (by fun_prop)
    (fun φ ψ ↦ ?_) u v
  simp [g.symm _ (φ _)]

/-- Lowering the order of the first argument does not change the pairing. -/
@[simp]
theorem sobolevMetricPairing_inclusion_left (h : 0 ≤ r + t) (hrs : r ≤ s) (u : B.sobolevSpace s)
    (v : C.sobolevSpace t) :
    B.sobolevMetricPairing C g h (B.inclusion hrs u) v =
      B.sobolevMetricPairing C g (h.trans (add_le_add_left hrs t)) u v := by
  refine B.eq_of_forall_ofContMDiffSection C
    (f := fun u v ↦ B.sobolevMetricPairing C g h (B.inclusion hrs u) v)
    (f' := fun u v ↦ B.sobolevMetricPairing C g _ u v) (by fun_prop) (by fun_prop)
    (fun φ ψ ↦ ?_) u v
  simp

/-- Lowering the order of the second argument does not change the pairing. -/
@[simp]
theorem sobolevMetricPairing_inclusion_right (h : 0 ≤ s + r) (hrt : r ≤ t) (u : B.sobolevSpace s)
    (v : C.sobolevSpace t) :
    B.sobolevMetricPairing C g h u (C.inclusion hrt v) =
      B.sobolevMetricPairing C g (h.trans (add_le_add_right hrt s)) u v := by
  rw [sobolevMetricPairing_comm, sobolevMetricPairing_inclusion_left, sobolevMetricPairing_comm]

/-- **Nondegeneracy.** An element of `H^s`, for any real order `s`, that pairs to zero with every
smooth section vanishes. -/
theorem eq_zero_of_forall_sobolevMetricPairing_eq_zero (h : 0 ≤ s + t) {u : B.sobolevSpace s}
    (hu : ∀ ψ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯,
      B.sobolevMetricPairing C g h u (C.ofContMDiffSection t ψ) = 0) : u = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s', s = -s' := ⟨-s, (neg_neg s).symm⟩
  obtain ⟨e, he⟩ := C.exists_sobolevDualEquiv B g s
  -- On smooth sections the pairing is the duality, by density in `u`.
  have heq (ψ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) (u : B.sobolevSpace (-s)) :
      e u (C.ofContMDiffSection s ψ) =
        B.sobolevMetricPairing C g h u (C.ofContMDiffSection t ψ) := by
    refine (B.denseRange_ofContMDiffSection (-s)).induction_on
      (p := fun u ↦ e u (C.ofContMDiffSection s ψ) =
        B.sobolevMetricPairing C g h u (C.ofContMDiffSection t ψ)) u
      (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
    simp [he, g.symm _ (φ _)]
  refine e.injective ((ContinuousLinearMap.ext fun v ↦ ?_).trans (map_zero e).symm)
  exact (C.denseRange_ofContMDiffSection s).induction_on (p := fun v ↦ e u v = 0) v
    (isClosed_eq (by fun_prop) continuous_const) fun ψ ↦ (heq ψ u).trans (hu ψ)

/-- The pairing of an element of `H^s`, `s ≥ 0`, with itself is nonnegative. -/
theorem sobolevMetricPairing_self_nonneg (h : 0 ≤ s + s) (u : B.sobolevSpace s) :
    0 ≤ B.sobolevMetricPairing B g h u u := by
  refine (B.denseRange_ofContMDiffSection s).induction_on
    (p := fun u ↦ 0 ≤ B.sobolevMetricPairing B g h u u) u
    (isClosed_le continuous_const (by fun_prop)) fun φ ↦ ?_
  rw [sobolevMetricPairing_ofContMDiffSection]
  refine integral_nonneg fun x ↦ ?_
  rcases eq_or_ne (φ x) 0 with hx | hx
  · simp [hx]
  · exact (g.pos x _ hx).le

/-- **Positive definiteness.** The pairing of an element of `H^s`, `s ≥ 0`, with itself vanishes
only for zero: by the Cauchy–Schwarz inequality, such an element pairs to zero with every smooth
section. -/
@[simp]
theorem sobolevMetricPairing_self_eq_zero_iff (h : 0 ≤ s + s) {u : B.sobolevSpace s} :
    B.sobolevMetricPairing B g h u u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ B.eq_zero_of_forall_sobolevMetricPairing_eq_zero B g h fun ψ ↦ ?_,
    fun hu ↦ by simp [hu]⟩
  have hCS := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le
    (B.sobolevMetricPairing B g h).toLinearMap₁₂ (B.sobolevMetricPairing_self_nonneg g h) u
    (B.ofContMDiffSection s ψ)
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, hu, zero_mul,
    B.sobolevMetricPairing_comm B g h (B.ofContMDiffSection s ψ) u] at hCS
  exact mul_self_eq_zero.1 (hCS.antisymm (mul_self_nonneg _))

end TauCeti.SquareChartPartition
