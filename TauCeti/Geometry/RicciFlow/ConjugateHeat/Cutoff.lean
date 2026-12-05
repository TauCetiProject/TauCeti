/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ConjugateHeat.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.CompactSupport
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Conjugate heat and compact spatial cutoffs

Testing the conjugate heat equation with a fixed compactly supported spatial function
gives an exact derivative of its mass pairing. The derivative is the negative flux
against the Laplacian of the cutoff, with the Laplacian and volume on the actual time
slice. This applies on noncompact manifolds. Exhausting cutoffs with uniformly vanishing
flux give conservation of the total mass between endpoints where the density is integrable.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.

Formalization references: https://github.com/frenzymath/lean-eval-submissions and
https://github.com/frenzymath/PoincareConjecture.
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Riemannian.Tensor Set
open scoped ContDiff Manifold Topology

namespace TauCeti

open Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [LindelofSpace M]
  [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  {u : ℝ → M → ℝ}

section Flux

variable {t₀ : ℝ} {χ : M → ℝ}

/-- The derivative of a conjugate-heat mass tested against a fixed spatial cutoff equals
the negative Laplacian flux against the density. -/
theorem hasDerivAt_integral_mul_riemannianVolume_of_conjugateHeat_of_compact_test
    (hχ : ContMDiff I 𝓘(ℝ) 2 χ) (hχc : HasCompactSupport χ)
    (hg : ∀ x ∈ tsupport χ,
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
          ((g p.1).inner p.2)) (t₀, x))
    (hflow : ∀ x ∈ tsupport χ, ∀ v w, HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g t₀).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v w)) t₀)
    (hu : ∀ x ∈ tsupport χ, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t₀, x))
    (hu₂ : ContMDiff I 𝓘(ℝ) 2 (u t₀))
    (hheat : ∀ x : WithMetric (g t₀), x.ofWithMetric ∈ tsupport χ →
      deriv (fun t ↦ u t x.ofWithMetric) t₀ =
        -Manifold.laplaceBeltrami I (u t₀ ∘ WithMetric.ofWithMetric) x +
          (g t₀).scalarCurvature x.ofWithMetric * u t₀ x.ofWithMetric) :
    HasDerivAt (fun t ↦ ∫ x, χ x.ofWithMetric * u t x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t)))
      (-(∫ x, Manifold.laplaceBeltrami I (χ ∘ WithMetric.ofWithMetric) x * u t₀ x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t₀)))) t₀ := by
  have hχzero : ∀ x ∉ tsupport χ, χ x = 0 := fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hvar := hasDerivAt_integral_riemannianVolume_of_ricciFlow_of_isCompact
    (g := g) (u := fun t x ↦ χ x * u t x) hχc.isCompact
    (Eventually.of_forall fun _ x hx ↦ by rw [hχzero x hx, zero_mul]) hg hflow
    (fun x hx ↦ ((hχ.of_le (by norm_num)).contMDiffAt.comp _ contMDiffAt_snd).mul (hu x hx))
  have hχ' := hχ.comp (WithMetric.contMDiff_ofWithMetric (g := g t₀))
  have hu₂' := hu₂.comp (WithMetric.contMDiff_ofWithMetric (g := g t₀))
  have hχc' := hχc.comp_ofWithMetric (g := g t₀)
  have hgreen := Manifold.integral_mul_laplaceBeltrami_right_eq_left hχ' hχc' hu₂'
  simp only [Function.comp_apply] at hgreen
  have hpt (x : WithMetric (g t₀)) :
      deriv (fun t ↦ χ x.ofWithMetric * u t x.ofWithMetric) t₀ -
        (g t₀).scalarCurvature x.ofWithMetric * (χ x.ofWithMetric * u t₀ x.ofWithMetric) =
      -(χ x.ofWithMetric * Manifold.laplaceBeltrami I (u t₀ ∘ WithMetric.ofWithMetric) x) := by
    by_cases hx : x.ofWithMetric ∈ tsupport χ
    · rw [deriv_const_mul _ ((hu _ hx).differentiableAt_slice_fst one_ne_zero), hheat x hx]
      ring
    · simp [hχzero _ hx]
  simp_rw [hpt, integral_neg] at hvar
  simpa only [Function.comp_apply, hgreen] using hvar

end Flux

variable {a b : ℝ}

/-- A conjugate-heat solution integrable at times `a ≤ b` has equal total masses at those
endpoints if the spatial Laplacian flux is bounded uniformly for times in `(a, b)` by
constants tending to zero along `C²` compactly supported cutoffs bounded in absolute
value by one and converging pointwise to one. -/
theorem integral_riemannianVolume_eq_of_conjugateHeat_of_cutoff
    (hab : a ≤ b)
    (hρ : ContinuousOn (fun p : ℝ × M ↦ relativeVolumeDensity (g a) (g p.1) p.2)
      (Icc a b ×ˢ univ))
    (huc : ContinuousOn (uncurry u) (Icc a b ×ˢ univ))
    (hg : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
          ((g p.1).inner p.2)) (t, x))
    (hflow : ∀ t ∈ Ioo a b, ∀ x v w, HasDerivAt (fun τ ↦ (g τ).inner x v w)
      (-2 * (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) :=
          ⟨(g t).toRiemannianMetric⟩;
        (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v w)) t)
    (hu : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t, x))
    (hu₂ : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hheat : ∀ t ∈ Ioo a b, ∀ x : WithMetric (g t), deriv (fun τ ↦ u τ x.ofWithMetric) t =
      -Manifold.laplaceBeltrami I (u t ∘ WithMetric.ofWithMetric) x +
        (g t).scalarCurvature x.ofWithMetric * u t x.ofWithMetric)
    (hia : Integrable (fun x ↦ u a x.ofWithMetric) (riemannianVolume I (WithMetric (g a))))
    (hib : Integrable (fun x ↦ u b x.ofWithMetric) (riemannianVolume I (WithMetric (g b))))
    {χ : ℕ → M → ℝ} (hχ : ∀ j, ContMDiff I 𝓘(ℝ) 2 (χ j)) (hχc : ∀ j, HasCompactSupport (χ j))
    (hχbound : ∀ j x, |χ j x| ≤ 1) (hχlim : ∀ x, Tendsto (fun j ↦ χ j x) atTop (𝓝 1))
    {B : ℕ → ℝ} (hBlim : Tendsto B atTop (𝓝 0))
    (hflux : ∀ j t, t ∈ Ioo a b →
      |∫ x, Manifold.laplaceBeltrami I (χ j ∘ WithMetric.ofWithMetric) x * u t x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t))| ≤ B j) :
    (∫ x, u b x.ofWithMetric ∂riemannianVolume I (WithMetric (g b))) =
      ∫ x, u a x.ofWithMetric ∂riemannianVolume I (WithMetric (g a)) := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  let mass (j : ℕ) (t : ℝ) := ∫ x, χ j x.ofWithMetric * u t x.ofWithMetric
    ∂riemannianVolume I (WithMetric (g t))
  have hcont (j : ℕ) : ContinuousOn (mass j) (Icc a b) := by
    apply continuousOn_integral_riemannianVolume_of_isCompact
      (u := fun t x ↦ χ j x * u t x) (g a) (hχc j).isCompact hρ
    · exact ((hχ j).continuous.comp continuous_snd).continuousOn.mul huc
    · intro t _ x hx
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hderiv (j : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (mass j)
        (-(∫ x, Manifold.laplaceBeltrami I (χ j ∘ WithMetric.ofWithMetric) x * u t x.ofWithMetric
          ∂riemannianVolume I (WithMetric (g t)))) t :=
    hasDerivAt_integral_mul_riemannianVolume_of_conjugateHeat_of_compact_test
      (hχ j) (hχc j) (fun x _ ↦ hg t ht x) (fun x _ ↦ hflow t ht x)
      (fun x _ ↦ hu t ht x) (hu₂ t ht) (fun x _ ↦ hheat t ht x)
  have hbound (j : ℕ) : |mass j b - mass j a| ≤ B j * (b - a) := by
    obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope (mass j) hab (hcont j)
      (fun t ht ↦ (hderiv j t ht).differentiableAt.differentiableWithinAt)
    rw [(hderiv j t ht).deriv] at heq
    have h := hflux j t ht
    rw [← abs_neg, heq, abs_div, abs_of_pos (sub_pos.mpr hab)] at h
    exact (div_le_iff₀ (sub_pos.mpr hab)).mp h
  have hmass {t : ℝ} (hi : Integrable (fun x : WithMetric (g t) ↦ u t x.ofWithMetric)
      (riemannianVolume I (WithMetric (g t)))) :
      Tendsto (fun j ↦ mass j t) atTop
        (𝓝 (∫ x, u t x.ofWithMetric ∂riemannianVolume I (WithMetric (g t)))) :=
    tendsto_integral_mul_of_bounded_cutoff hi
      (fun j ↦ ((hχ j).continuous.comp WithMetric.continuous_ofWithMetric).aestronglyMeasurable)
      (fun j x ↦ hχbound j x.ofWithMetric) (fun x ↦ hχlim x.ofWithMetric)
  have ha := hmass hia
  have hb := hmass hib
  have hlim : Tendsto (fun j ↦ B j * (b - a)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hBlim.mul_const (b - a)
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (le_of_tendsto_of_tendsto (hb.sub ha).abs hlim (Eventually.of_forall hbound))
      (abs_nonneg _)))

end TauCeti
