/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Image.Bound
import TauCeti.MeasureTheory.Integral.FiberCardinality
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic
import TauCeti.Data.Set.Card

/-!
# Riemannian volume and the multiplicity of a locally injective parametrization

Partition a measurable carrier into countably many measurable pieces where the map
is injective. The sum of the image indicators counts each fiber, so the integral of
the fiber cardinality is the integral of the Riemannian Jacobian. A differential
bound then bounds the volume of a target set with a given minimum multiplicity.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Bundle Filter Function MeasureTheory Set
open scoped ENNReal Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- On a null-measurable carrier, the integral of the fiber cardinality of a
locally injective, differentiable parametrization equals its Jacobian integral
with respect to Riemannian volume on the target and Euclidean volume on the source. -/
theorem lintegral_encard_fiber_eq_lintegral_riemannianJacobian
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) {f : V → M} {s : Set V}
    (hs : NullMeasurableSet s volume) (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, V) I f x)
    (hlocal : ∀ x ∈ s, ∃ U ∈ 𝓝 x, InjOn f (s ∩ U)) :
    (∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂riemannianVolume I M) =
      ∫⁻ x in s, ENNReal.ofReal
        (riemannianJacobian (I := I) (stdOrthonormalBasis ℝ V).toBasis f x) := by
  have h := tsum_fiber_comparison_of_forall_mem_exists_isOpen
    (ν := riemannianVolume I M) (f := f) (w := fun _ ↦ 1)
    (J := fun x ↦ ENNReal.ofReal
      (riemannianJacobian (I := I) (stdOrthonormalBasis ℝ V).toBasis f x))
    (k := 1) hs (HereditarilyLindelofSpace.isLindelof s) ?_
  · simp only [ENNReal.tsum_set_one, one_mul] at h
    exact le_antisymm h.2.1 h.2.2
  · intro x hx
    obtain ⟨W, hW, hWi⟩ := hlocal x hx
    obtain ⟨U, hUW, hUo, hxU⟩ := mem_nhds_iff.mp hW
    refine ⟨U, hUo, hxU, fun D hDU hD ↦ ?_⟩
    have hsD : NullMeasurableSet (s ∩ D) volume := hs.inter hD.nullMeasurableSet
    have hi : InjOn f (s ∩ D) := hWi.mono (inter_subset_inter_right s (hDU.trans hUW))
    have hd (z) (hz : z ∈ s ∩ D) := hf z hz.1
    have hm := nullMeasurableSet_image_of_mdifferentiableOn hdim.le hsD
      (fun z hz ↦ (hd z hz).mdifferentiableWithinAt)
    have hc (y : M) : (∑' _ : ↥(s ∩ D ∩ f ⁻¹' {y}), (1 : ℝ≥0∞)) =
        (f '' (s ∩ D)).indicator 1 y := by
      rw [ENNReal.tsum_set_one, hi.encard_inter_preimage_singleton]
      by_cases hy : y ∈ f '' (s ∩ D) <;> simp [hy]
    simp_rw [hc, lintegral_indicator_one₀ hm, one_mul,
      riemannianVolume_image_eq_setLIntegral_riemannianJacobian_of_injOn hdim hsD hi hd]
    exact ⟨aemeasurable_const.indicator₀ hm, le_rfl, le_rfl⟩

/-- A locally injective parametrization whose differential is bounded almost everywhere
controls the volume of a null-measurable target set with an almost-everywhere lower
bound on the fiber cardinality. -/
theorem mul_riemannianVolume_le_of_norm_mfderiv_le_of_le_encard_fiber
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E) {f : V → M} {s : Set V} {t : Set M}
    (hs : NullMeasurableSet s volume) (ht : NullMeasurableSet t (riemannianVolume I M))
    (hf : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, V) I f x)
    (hlocal : ∀ x ∈ s, ∃ U ∈ 𝓝 x, InjOn f (s ∩ U))
    {C : ℝ} (hC : ∀ᵐ x ∂volume.restrict s,
      ∀ v : V, ‖mfderiv 𝓘(ℝ, V) I f x v‖ ≤ C * ‖v‖)
    {k : ℝ≥0∞} (hk : ∀ᵐ y ∂(riemannianVolume I M).restrict t,
      k ≤ ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞)) :
    k * riemannianVolume I M t ≤ ENNReal.ofReal (C ^ Module.finrank ℝ V) * volume s := by
  calc
    _ = ∫⁻ y, t.indicator (fun _ ↦ k) y ∂riemannianVolume I M :=
      (lintegral_indicator_const₀ ht k).symm
    _ ≤ ∫⁻ y, ((s ∩ f ⁻¹' {y}).encard : ℝ≥0∞) ∂riemannianVolume I M := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_imp_of_ae_restrict hk] with y hy'
      by_cases hy : y ∈ t
      · rw [indicator_of_mem hy]
        exact hy' hy
      · rw [indicator_of_notMem hy]
        exact zero_le
    _ ≤ _ := by
      rw [lintegral_encard_fiber_eq_lintegral_riemannianJacobian hdim hs hf hlocal]
      rw [← setLIntegral_const]
      refine lintegral_mono_ae (hC.mono fun x hx ↦ ?_)
      rw [riemannianJacobian_eq_normDet]
      exact ENNReal.ofReal_le_ofReal (LinearMap.normDet_le_pow_finrank_of_norm_le _ hx)

end TauCeti
