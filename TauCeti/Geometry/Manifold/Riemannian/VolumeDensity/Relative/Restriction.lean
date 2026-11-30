/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Restriction
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
public import TauCeti.Geometry.Manifold.Boundary.Interior

/-!
# Relative volume on open domains

The relative volume of the restricted metrics is the integral of the ambient relative-volume
integrand over the open domain. This gives localization to any open domain containing the
support of the volume change. Families supported in the manifold interior are uniformly fixed
near the boundary.
-/

public section

open Bundle Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [SecondCountableTopology M] {n n' : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
  (g' : ContMDiffRiemannianMetric I n' E (fun x : M ↦ TangentSpace I x)) (U : Opens M)

/-- The relative volume on an open submanifold is the integral of the ambient relative-volume
integrand over that domain. -/
theorem relativeVolume_restrictOpenTangentSpace_eq_setIntegral :
    relativeVolume (g.restrictOpenTangentSpace U) (g'.restrictOpenTangentSpace U) =
      ∫ x in WithMetric.ofWithMetric ⁻¹' (U : Set M),
        (relativeVolumeDensity g g' x.ofWithMetric - 1) ∂riemannianVolume I (WithMetric g) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let gU := g.restrictOpenTangentSpace U
  let : RiemannianBundle (fun x : U ↦ TangentSpace I x) := ⟨gU.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : U ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle gU.toContinuousRiemannianMetric
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  let φ : M → ℝ := fun x ↦ relativeVolumeDensity g g' x - 1
  calc
    _ = ∫ x : U, φ x.val ∂riemannianVolume I U := by
      rw [relativeVolume_def]
      simp only [relativeVolumeDensity_restrictOpenTangentSpace]
      exact WithMetric.integral_comp_ofWithMetric gU fun x : U ↦ φ x.val
    _ = ∫ x in (U : Set M), φ x ∂riemannianVolume I M := by
      rw [g.riemannianVolume_restrictOpenTangentSpace U]
      exact integral_subtype_comap (μ := riemannianVolume I M) U.isOpen.measurableSet φ
    _ = _ := by
      have hmap : (riemannianVolume I (WithMetric g)).map WithMetric.ofWithMetric =
          riemannianVolume I M := (WithMetric.measurePreserving_ofWithMetric g).map_eq
      rw [← hmap,
        (WithMetric.measurableEmbedding_ofWithMetric g).restrict_map,
        (WithMetric.measurableEmbedding_ofWithMetric g).integral_map]

/-- Restriction preserves the relative volume if the ambient relative density is one outside
the domain. -/
theorem relativeVolume_restrictOpenTangentSpace_of_eq_one
    (hU : ∀ x ∉ (U : Set M), relativeVolumeDensity g g' x = 1) :
    relativeVolume (g.restrictOpenTangentSpace U) (g'.restrictOpenTangentSpace U) =
      relativeVolume g g' := by
  rw [relativeVolume_restrictOpenTangentSpace_eq_setIntegral, relativeVolume_def]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    sub_eq_zero.mpr (hU x.ofWithMetric hx)

end Bundle.ContMDiffRiemannianMetric

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {T N : Type*}

/-- If a family agrees with one map away from a fixed closed subset of the manifold interior,
one open neighborhood of the boundary works for the whole family. -/
theorem exists_isOpen_eqOn_family_of_eqOn_compl {K : Set M} {S : Set T}
    (hK : IsClosed K) (hKi : K ⊆ I.interior M) {F : T → M → N} {f : M → N}
    (hF : ∀ t ∈ S, EqOn (F t) f Kᶜ) :
    ∃ U : Set M, IsOpen U ∧ I.boundary M ⊆ U ∧ ∀ t ∈ S, EqOn (F t) f U := by
  refine ⟨Kᶜ, hK.isOpen_compl, ?_, hF⟩
  exact fun _ hx hxK ↦ Set.disjoint_left.mp (I.disjoint_interior_boundary (M := M)) (hKi hxK) hx

/-- An open submanifold containing a common compact interior support retains a common compact
interior support for the restricted family. -/
theorem exists_isCompact_subset_interior_eqOn_restrictOpen {K : Set M} {S : Set T}
    (U : Opens M) (hK : IsCompact K) (hKU : K ⊆ (U : Set M)) (hKi : K ⊆ I.interior M)
    {F : T → M → N} {f : M → N} (hF : ∀ t ∈ S, EqOn (F t) f Kᶜ) :
    ∃ K' : Set U, IsCompact K' ∧ K' ⊆ I.interior U ∧
      ∀ t ∈ S, EqOn (F t ∘ Subtype.val) (f ∘ Subtype.val) (K')ᶜ := by
  refine ⟨(Subtype.val : U → M) ⁻¹' K, ?_, ?_, fun t ht x hx ↦ hF t ht hx⟩
  · apply Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
    rwa [Subtype.range_coe]
  · rw [I.interior_open]
    exact fun _ hx ↦ hKi hx

end TauCeti.Manifold
