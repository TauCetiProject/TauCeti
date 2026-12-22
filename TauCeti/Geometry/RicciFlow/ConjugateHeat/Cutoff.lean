/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ConjugateHeat.Basic
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.CompactSupport
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Conjugate heat and compact spatial cutoffs

For a fixed compactly supported cutoff, the derivative of the conjugate-heat pairing
is the negative Laplacian flux. This specializes the common-support pairing derivative
in `ConjugateHeat.Basic`. Exhausting cutoffs with uniformly vanishing integrated heat
residual give equality of the pairings at integrable endpoints. For a forward heat
solution, it suffices that the integrated cutoff Laplacian and gradient flux tends
uniformly to zero.
For a backward conjugate-heat subsolution, total mass is nondecreasing between
integrable endpoints under a vanishing upper bound on the Laplacian cutoff flux.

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
      (-2 * (g t₀).ricciTensor x v w) t₀)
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
  simpa only [deriv_const, zero_sub, neg_mul, integral_neg] using
    hasDerivAt_integral_mul_riemannianVolume_of_conjugateHeat_of_common_compact_support
      (v := fun _ ↦ χ) hχc.isCompact
      (Eventually.of_forall fun _ _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
      hg hflow hu (fun _ _ ↦ (hχ.of_le (by norm_num)).contMDiffAt.comp _ contMDiffAt_snd)
      hu₂ hχ hheat

end Flux

variable {a b : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]

omit [I.Boundaryless] [T2Space M] in
private theorem continuousOn_cutoff_integral_riemannianVolume
    {w : ℝ → M → ℝ} {χ : M → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hweighted : ContinuousOn (fun p : ℝ × M ↦
      relativeVolumeDensity (g a) (g p.1) p.2 * w p.1 p.2) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun t ↦ ∫ x, χ x.ofWithMetric * w t x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))) (Icc a b) := by
  apply continuousOn_integral_riemannianVolume_of_isCompact
    (u := fun t x ↦ χ x * w t x) (g a) hχc.isCompact
  · exact ((hχ.comp continuous_snd).continuousOn.mul hweighted).congr
      (fun p _ ↦ mul_left_comm _ (χ p.2) _)
  · intro t _ x hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

omit [I.Boundaryless] [T2Space M] [l.NeBot] in
private theorem tendsto_cutoff_integral_riemannianVolume
    {w : ℝ → M → ℝ} {χ : ι → M → ℝ} {t : ℝ}
    (hχ : ∀ j, Continuous (χ j)) (hχbound : ∀ j x, |χ j x| ≤ 1)
    (hχlim : ∀ x, Tendsto (fun j ↦ χ j x) l (𝓝 1))
    (hi : Integrable (fun x : WithMetric (g t) ↦ w t x.ofWithMetric)
      (riemannianVolume I (WithMetric (g t)))) :
    Tendsto (fun j ↦ ∫ x, χ j x.ofWithMetric * w t x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))) l
      (𝓝 (∫ x, w t x.ofWithMetric ∂riemannianVolume I (WithMetric (g t)))) :=
  tendsto_integral_mul_of_bounded_cutoff hi
    (fun j ↦ ((hχ j).comp WithMetric.continuous_ofWithMetric).aestronglyMeasurable)
    (fun j x ↦ hχbound j x.ofWithMetric) (fun x ↦ hχlim x.ofWithMetric)

/-- The pairing of a conjugate-heat solution with a moving test is conserved between two
times if compactly supported `C²` cutoffs bounded in absolute value by one
exhaust the constant one and their integrated forward heat residual vanishes uniformly.
The full pairing must be integrable at the endpoints. -/
theorem integral_mul_riemannianVolume_eq_of_conjugateHeat_of_cutoff
    {v : ℝ → M → ℝ} (hab : a ≤ b)
    (hweighted : ContinuousOn (fun p : ℝ × M ↦
      relativeVolumeDensity (g a) (g p.1) p.2 * (v p.1 p.2 * u p.1 p.2)) (Icc a b ×ˢ univ))
    (hg : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
          ((g p.1).inner p.2)) (t, x))
    (hflow : ∀ t ∈ Ioo a b, IsRicciFlowAt g t)
    (hu : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t, x))
    (hv : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry v) (t, x))
    (hu₂ : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hv₂ : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ) 2 (v t))
    (hheat : ∀ t ∈ Ioo a b, ∀ x : WithMetric (g t), deriv (fun τ ↦ u τ x.ofWithMetric) t =
      -Manifold.laplaceBeltrami I (u t ∘ WithMetric.ofWithMetric) x +
        (g t).scalarCurvature x.ofWithMetric * u t x.ofWithMetric)
    (hia : Integrable (fun x ↦ v a x.ofWithMetric * u a x.ofWithMetric)
      (riemannianVolume I (WithMetric (g a))))
    (hib : Integrable (fun x ↦ v b x.ofWithMetric * u b x.ofWithMetric)
      (riemannianVolume I (WithMetric (g b))))
    {χ : ι → M → ℝ} (hχ : ∀ j, ContMDiff I 𝓘(ℝ) 2 (χ j)) (hχc : ∀ j, HasCompactSupport (χ j))
    (hχbound : ∀ j x, |χ j x| ≤ 1) (hχlim : ∀ x, Tendsto (fun j ↦ χ j x) l (𝓝 1))
    {B : ι → ℝ} (hBlim : Tendsto B l (𝓝 0))
    (hflux : ∀ j t, t ∈ Ioo a b →
      |∫ x, (χ j x.ofWithMetric * deriv (fun τ ↦ v τ x.ofWithMetric) t -
        Manifold.laplaceBeltrami I ((fun y ↦ χ j y * v t y) ∘ WithMetric.ofWithMetric) x) *
        u t x.ofWithMetric ∂riemannianVolume I (WithMetric (g t))| ≤ B j) :
    (∫ x, v b x.ofWithMetric * u b x.ofWithMetric ∂riemannianVolume I (WithMetric (g b))) =
      ∫ x, v a x.ofWithMetric * u a x.ofWithMetric ∂riemannianVolume I (WithMetric (g a)) := by
  let mass (j : ι) (t : ℝ) := ∫ x, χ j x.ofWithMetric *
      (v t x.ofWithMetric * u t x.ofWithMetric) ∂riemannianVolume I (WithMetric (g t))
  have hcont (j : ι) : ContinuousOn (mass j) (Icc a b) :=
    continuousOn_cutoff_integral_riemannianVolume (g := g) (a := a) (b := b)
      (w := fun t x ↦ v t x * u t x) (hχ j).continuous (hχc j) hweighted
  have hderiv (j : ι) (t : ℝ) (ht : t ∈ Ioo a b) :
      DifferentiableAt ℝ (mass j) t ∧ |deriv (mass j) t| ≤ B j := by
    have hd := hasDerivAt_integral_mul_riemannianVolume_of_conjugateHeat_of_common_compact_support
      (v := fun t x ↦ χ j x * v t x) (hχc j).isCompact
      (Eventually.of_forall fun _ _ hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
      (fun x _ ↦ hg t ht x) (fun x _ ↦ (hflow t ht).hasDerivAt x) (fun x _ ↦ hu t ht x)
      (fun x _ ↦ ((hχ j).of_le (by norm_num)).contMDiffAt.comp _ contMDiffAt_snd
        |>.mul (hv t ht x)) (hu₂ t ht) ((hχ j).mul (hv₂ t ht)) (fun x _ ↦ hheat t ht x)
    simp only [deriv_const_mul _
      ((hv t ht _).differentiableAt_slice_fst one_ne_zero), mul_assoc] at hd
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    exact hflux j t ht
  have hmass {t : ℝ} (hi : Integrable (fun x : WithMetric (g t) ↦
      v t x.ofWithMetric * u t x.ofWithMetric) (riemannianVolume I (WithMetric (g t)))) :
      Tendsto (fun j ↦ mass j t) l
        (𝓝 (∫ x, v t x.ofWithMetric * u t x.ofWithMetric
          ∂riemannianVolume I (WithMetric (g t)))) :=
    tendsto_cutoff_integral_riemannianVolume (g := g) (w := fun t x ↦ v t x * u t x)
      (fun j ↦ (hχ j).continuous) hχbound hχlim hi
  apply le_antisymm
  · exact neg_le_neg_iff.mp (le_of_tendsto_endpoints_of_deriv_ge hab
      (f := fun j t ↦ -mass j t) (fun j ↦ (hcont j).neg)
      (fun j t ht ↦ ⟨(hderiv j t ht).1.neg, by
        have hneg : deriv (fun s ↦ -mass j s) t = -deriv (mass j) t :=
          (hderiv j t ht).1.hasDerivAt.neg.deriv
        rw [hneg]
        exact neg_le_neg (abs_le.mp (hderiv j t ht).2).2⟩)
      (hmass hia).neg (hmass hib).neg hBlim)
  · exact le_of_tendsto_endpoints_of_deriv_ge hab hcont
      (fun j t ht ↦ ⟨(hderiv j t ht).1, (abs_le.mp (hderiv j t ht).2).1⟩)
      (hmass hia) (hmass hib) hBlim

/-- For a bounded exhaustion by compactly supported cutoffs, the pairings of forward and
conjugate heat solutions agree at integrable endpoints when the spatial integral of the
combined cutoff Laplacian and gradient terms against the density tends uniformly to zero. -/
theorem integral_mul_riemannianVolume_eq_of_heat_conjugateHeat_of_cutoff
    {v : ℝ → M → ℝ} (hab : a ≤ b)
    (hweighted : ContinuousOn (fun p : ℝ × M ↦
      relativeVolumeDensity (g a) (g p.1) p.2 * (v p.1 p.2 * u p.1 p.2)) (Icc a b ×ˢ univ))
    (hg : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
          ((g p.1).inner p.2)) (t, x))
    (hflow : ∀ t ∈ Ioo a b, IsRicciFlowAt g t)
    (hu : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t, x))
    (hv : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry v) (t, x))
    (hu₂ : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hv₂ : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ) 2 (v t))
    (hheat : ∀ t ∈ Ioo a b, ∀ x : WithMetric (g t), deriv (fun τ ↦ u τ x.ofWithMetric) t =
      -Manifold.laplaceBeltrami I (u t ∘ WithMetric.ofWithMetric) x +
        (g t).scalarCurvature x.ofWithMetric * u t x.ofWithMetric)
    (hforward : ∀ t ∈ Ioo a b, ∀ x : WithMetric (g t), deriv (fun τ ↦ v τ x.ofWithMetric) t =
      Manifold.laplaceBeltrami I (v t ∘ WithMetric.ofWithMetric) x)
    (hia : Integrable (fun x ↦ v a x.ofWithMetric * u a x.ofWithMetric)
      (riemannianVolume I (WithMetric (g a))))
    (hib : Integrable (fun x ↦ v b x.ofWithMetric * u b x.ofWithMetric)
      (riemannianVolume I (WithMetric (g b))))
    {χ : ι → M → ℝ} (hχ : ∀ j, ContMDiff I 𝓘(ℝ) 2 (χ j)) (hχc : ∀ j, HasCompactSupport (χ j))
    (hχbound : ∀ j x, |χ j x| ≤ 1) (hχlim : ∀ x, Tendsto (fun j ↦ χ j x) l (𝓝 1))
    {B : ι → ℝ} (hBlim : Tendsto B l (𝓝 0))
    (hflux : ∀ j t, t ∈ Ioo a b →
      |∫ x, (2 * inner ℝ (Manifold.mgradient I (χ j ∘ WithMetric.ofWithMetric) x)
          (Manifold.mgradient I (v t ∘ WithMetric.ofWithMetric) x) +
        v t x.ofWithMetric * Manifold.laplaceBeltrami I (χ j ∘ WithMetric.ofWithMetric) x) *
        u t x.ofWithMetric ∂riemannianVolume I (WithMetric (g t))| ≤ B j) :
    (∫ x, v b x.ofWithMetric * u b x.ofWithMetric ∂riemannianVolume I (WithMetric (g b))) =
      ∫ x, v a x.ofWithMetric * u a x.ofWithMetric ∂riemannianVolume I (WithMetric (g a)) := by
  apply integral_mul_riemannianVolume_eq_of_conjugateHeat_of_cutoff
    hab hweighted hg hflow hu hv hu₂ hv₂ hheat hia hib hχ hχc hχbound hχlim hBlim
  intro j t ht
  let c : WithMetric (g t) → ℝ := χ j ∘ WithMetric.ofWithMetric
  let w : WithMetric (g t) → ℝ := v t ∘ WithMetric.ofWithMetric
  have hc := (hχ j).comp (WithMetric.contMDiff_ofWithMetric (g := g t))
  have hw := (hv₂ t ht).comp (WithMetric.contMDiff_ofWithMetric (g := g t))
  have hmul : (fun y ↦ χ j y * v t y) ∘ WithMetric.ofWithMetric = c * w := rfl
  have hres (x : WithMetric (g t)) :
      χ j x.ofWithMetric * deriv (fun τ ↦ v τ x.ofWithMetric) t -
        Manifold.laplaceBeltrami I ((fun y ↦ χ j y * v t y) ∘ WithMetric.ofWithMetric) x =
      -(2 * inner ℝ (Manifold.mgradient I c x) (Manifold.mgradient I w x) +
        w x * Manifold.laplaceBeltrami I c x) := by
    rw [hforward t ht x, hmul, Manifold.laplaceBeltrami_mul I hc hw]
    simp only [c, w, Function.comp_apply]
    ring
  simpa only [hres, neg_mul, integral_neg, abs_neg, c, w, Function.comp_apply]
    using hflux j t ht

/-- A conjugate-heat solution integrable at times `a ≤ b` has equal total masses at those
endpoints if the spatial Laplacian flux is bounded uniformly for times in `(a, b)` by
constants tending to zero along `C²` compactly supported cutoffs bounded in absolute
value by one and converging pointwise to one. -/
theorem integral_riemannianVolume_eq_of_conjugateHeat_of_cutoff
    (hab : a ≤ b)
    (hweighted : ContinuousOn (fun p : ℝ × M ↦
      relativeVolumeDensity (g a) (g p.1) p.2 * u p.1 p.2) (Icc a b ×ˢ univ))
    (hg : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
          ((g p.1).inner p.2)) (t, x))
    (hflow : ∀ t ∈ Ioo a b, IsRicciFlowAt g t)
    (hu : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t, x))
    (hu₂ : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hheat : ∀ t ∈ Ioo a b, ∀ x : WithMetric (g t), deriv (fun τ ↦ u τ x.ofWithMetric) t =
      -Manifold.laplaceBeltrami I (u t ∘ WithMetric.ofWithMetric) x +
        (g t).scalarCurvature x.ofWithMetric * u t x.ofWithMetric)
    (hia : Integrable (fun x ↦ u a x.ofWithMetric) (riemannianVolume I (WithMetric (g a))))
    (hib : Integrable (fun x ↦ u b x.ofWithMetric) (riemannianVolume I (WithMetric (g b))))
    {χ : ι → M → ℝ} (hχ : ∀ j, ContMDiff I 𝓘(ℝ) 2 (χ j)) (hχc : ∀ j, HasCompactSupport (χ j))
    (hχbound : ∀ j x, |χ j x| ≤ 1) (hχlim : ∀ x, Tendsto (fun j ↦ χ j x) l (𝓝 1))
    {B : ι → ℝ} (hBlim : Tendsto B l (𝓝 0))
    (hflux : ∀ j t, t ∈ Ioo a b →
      |∫ x, Manifold.laplaceBeltrami I (χ j ∘ WithMetric.ofWithMetric) x * u t x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t))| ≤ B j) :
    (∫ x, u b x.ofWithMetric ∂riemannianVolume I (WithMetric (g b))) =
      ∫ x, u a x.ofWithMetric ∂riemannianVolume I (WithMetric (g a)) := by
  simpa only [one_mul] using
    integral_mul_riemannianVolume_eq_of_conjugateHeat_of_cutoff (v := fun _ _ ↦ 1)
      hab (by simpa only [one_mul] using hweighted) hg hflow hu (fun _ _ _ ↦ contMDiffAt_const)
      hu₂ (fun _ _ ↦ contMDiff_const) hheat (by simpa only [one_mul] using hia)
      (by simpa only [one_mul] using hib) hχ hχc hχbound hχlim hBlim
      (fun j t ht ↦ by
        have hχone : (fun y ↦ χ j y * (1 : ℝ)) = χ j := funext fun y ↦ mul_one _
        simpa only [deriv_const, mul_zero, zero_sub, hχone, one_mul, neg_mul,
          integral_neg, abs_neg] using hflux j t ht)

/-- A backward conjugate-heat subsolution has nondecreasing total mass in the forward time
coordinate between integrable endpoints, provided the integrated Laplacian flux has a uniformly
vanishing upper bound along nonnegative compact cutoffs exhausting one. The subsolution
inequality is written as `-Δu + Scal * u ≤ ∂ₜu`. -/
theorem integral_riemannianVolume_le_of_conjugateHeat_subsolution_of_cutoff
    (hab : a ≤ b)
    (hweighted : ContinuousOn (fun p : ℝ × M ↦
      relativeVolumeDensity (g a) (g p.1) p.2 * u p.1 p.2) (Icc a b ×ˢ univ))
    (hg : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
        (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) p.2
          ((g p.1).inner p.2)) (t, x))
    (hflow : ∀ t ∈ Ioo a b, IsRicciFlowAt g t)
    (hu : ∀ t ∈ Ioo a b, ∀ x : M,
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry u) (t, x))
    (hu₂ : ∀ t ∈ Ioo a b, ContMDiff I 𝓘(ℝ) 2 (u t))
    (hsub : ∀ t ∈ Ioo a b, ∀ x : WithMetric (g t),
      -Manifold.laplaceBeltrami I (u t ∘ WithMetric.ofWithMetric) x +
        (g t).scalarCurvature x.ofWithMetric * u t x.ofWithMetric ≤
        deriv (fun τ ↦ u τ x.ofWithMetric) t)
    (hia : Integrable (fun x ↦ u a x.ofWithMetric) (riemannianVolume I (WithMetric (g a))))
    (hib : Integrable (fun x ↦ u b x.ofWithMetric) (riemannianVolume I (WithMetric (g b))))
    {χ : ι → M → ℝ} (hχ : ∀ j, ContMDiff I 𝓘(ℝ) 2 (χ j)) (hχc : ∀ j, HasCompactSupport (χ j))
    (hχnonneg : ∀ j x, 0 ≤ χ j x) (hχle : ∀ j x, χ j x ≤ 1)
    (hχlim : ∀ x, Tendsto (fun j ↦ χ j x) l (𝓝 1))
    {B : ι → ℝ} (hBlim : Tendsto B l (𝓝 0))
    (hflux : ∀ j t, t ∈ Ioo a b →
      (∫ x, Manifold.laplaceBeltrami I (χ j ∘ WithMetric.ofWithMetric) x * u t x.ofWithMetric
        ∂riemannianVolume I (WithMetric (g t))) ≤ B j) :
    (∫ x, u a x.ofWithMetric ∂riemannianVolume I (WithMetric (g a))) ≤
      ∫ x, u b x.ofWithMetric ∂riemannianVolume I (WithMetric (g b)) := by
  let mass (j : ι) (t : ℝ) := ∫ x, χ j x.ofWithMetric * u t x.ofWithMetric
      ∂riemannianVolume I (WithMetric (g t))
  have hderiv (j : ι) (t : ℝ) (ht : t ∈ Ioo a b) :
      DifferentiableAt ℝ (mass j) t ∧ -B j ≤ deriv (mass j) t := by
    have hd := hasDerivAt_integral_mul_riemannianVolume_of_ricciFlow_of_common_compact_support
      (v := fun _ ↦ χ j) (hχc j).isCompact
      (Eventually.of_forall fun _ _ hx ↦ image_eq_zero_of_notMem_tsupport hx)
      (fun x _ ↦ hg t ht x) (fun x _ ↦ (hflow t ht).hasDerivAt x)
      (fun x _ ↦ hu t ht x) (fun _ _ ↦
        ((hχ j).of_le (by norm_num)).contMDiffAt.comp _ contMDiffAt_snd)
      (hu₂ t ht) (hχ j)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    simp only [deriv_const, zero_sub, neg_mul, integral_neg]
    have hres : 0 ≤ ∫ x, χ j x.ofWithMetric * (deriv (fun τ ↦ u τ x.ofWithMetric) t +
        Manifold.laplaceBeltrami I (u t ∘ WithMetric.ofWithMetric) x -
        (g t).scalarCurvature x.ofWithMetric * u t x.ofWithMetric)
        ∂riemannianVolume I (WithMetric (g t)) :=
      integral_nonneg fun x ↦ mul_nonneg (hχnonneg j _) (by linarith [hsub t ht x])
    linarith [hflux j t ht]
  have hcont (j : ι) : ContinuousOn (mass j) (Icc a b) :=
    continuousOn_cutoff_integral_riemannianVolume (g := g) (a := a) (b := b)
      (w := u) (hχ j).continuous (hχc j) hweighted
  have hmass {t : ℝ} (hi : Integrable (fun x : WithMetric (g t) ↦ u t x.ofWithMetric)
      (riemannianVolume I (WithMetric (g t)))) :
      Tendsto (fun j ↦ mass j t) l
        (𝓝 (∫ x, u t x.ofWithMetric ∂riemannianVolume I (WithMetric (g t)))) :=
    tendsto_cutoff_integral_riemannianVolume (g := g) (w := u) (fun j ↦ (hχ j).continuous)
      (fun j x ↦ (abs_of_nonneg (hχnonneg j x)).trans_le (hχle j x)) hχlim hi
  exact le_of_tendsto_endpoints_of_deriv_ge hab hcont hderiv (hmass hia) (hmass hib) hBlim

end TauCeti
