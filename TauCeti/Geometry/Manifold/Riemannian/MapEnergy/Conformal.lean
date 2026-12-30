/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MapEnergy.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Rescale

/-!
# The energy of a map under a conformal change of the source metric

Let `u : M → N` be a map from a manifold of dimension `m` to a Riemannian manifold, let `g` be a
Riemannian metric on `M`, and let `f` be a positive function. Replacing `g` by the conformal metric
`f g` divides the energy density `e(u) = ½ |du|²` by `f` and multiplies the Riemannian volume by
`f ^ (m / 2)`, so that

`E_{f g}(u; K) = ∫_K f ^ (m / 2 - 1) e_g(u) dV_g`.

For the constant factor `c²` the energy is multiplied by `c ^ (m - 2)`. On a surface the exponent
vanishes: **the energy of a map from a surface depends only on the conformal class of the metric**
of the surface, which is why the energy of maps from Riemann surfaces is defined without choosing a
metric.

The metrics `g` and `f g` are carried by the copies `TauCeti.WithMetric g` and
`TauCeti.WithMetric (g.rescale f _ _)` of `M`; a map `u` out of `M` is read on them as
`u ∘ ofWithMetric`, and a set `K` as `ofWithMetric ⁻¹' K`.

## Main results

* `TauCeti.WithMetric.energyDensity_rescale`: `e_{f g}(u) = f⁻¹ e_g(u)`.
* `TauCeti.WithMetric.energyOn_rescale`: the energy for the metric `f g`.
* `TauCeti.WithMetric.energyOn_rescale_const_sq`: `E_{c² g}(u; K) = c ^ (m - 2) E_g(u; K)`.
* `TauCeti.WithMetric.energyOn_rescale_of_finrank_eq_two`: conformal invariance in dimension two.

## References

* J. Eells, J. H. Sampson, *Harmonic mappings of Riemannian manifolds*, Amer. J. Math. 86 (1964),
  109–160, Chapter I.
-/

public section

open Bundle MeasureTheory Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace TauCeti.WithMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  {f : M → ℝ} {hf : ContMDiff I 𝓘(ℝ) n f} {hf_pos : ∀ x, 0 < f x}

/-- Rescaling the metric of the source by `f` divides the energy density of a map by `f`. -/
theorem energyDensity_rescale (u : M → N) (x : M) :
    energyDensity I J (u ∘ ofWithMetric) (toWithMetric (g.rescale f hf hf_pos) x) =
      (f x)⁻¹ * energyDensity I J (u ∘ ofWithMetric) (toWithMetric g x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I (toWithMetric g x))
  obtain ⟨b', hb'⟩ := exists_orthonormalBasis_rescale (hf := hf) (hf_pos := hf_pos) b
  have hnorm (i) :
      ‖mfderiv I J (u ∘ ofWithMetric) (toWithMetric (g.rescale f hf hf_pos) x) (b' i)‖ ^ 2 =
        (f x)⁻¹ * ‖mfderiv I J (u ∘ ofWithMetric) (toWithMetric g x) (b i)‖ ^ 2 := by
    rw [mfderiv_comp_ofWithMetric, mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hb', map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (hf_pos x).le]
  rw [energyDensity_eq_sum _ b', energyDensity_eq_sum _ b, Finset.sum_congr rfl fun i _ ↦ hnorm i,
    ← Finset.mul_sum, mul_div_assoc]

variable [LindelofSpace M]

/-- **The energy under a conformal change of the source metric.** For a source of dimension `m`,
`E_{f g}(u; K) = ∫_K f ^ (m / 2 - 1) e_g(u) dV_g`. -/
theorem energyOn_rescale (u : M → N) (K : Set M) :
    energyOn I J (u ∘ (ofWithMetric : WithMetric (g.rescale f hf hf_pos) → M))
        (ofWithMetric ⁻¹' K) =
      ∫⁻ x in ofWithMetric ⁻¹' K, ENNReal.ofReal (f x.ofWithMetric ^
        ((Module.finrank ℝ E : ℝ) / 2 - 1) * energyDensity I J (u ∘ ofWithMetric) x)
          ∂riemannianVolume I (WithMetric g) := by
  -- A Lindelöf manifold is second countable, so its volume, being locally finite, is `σ`-finite.
  have : SecondCountableTopology H := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof H (WithMetric g)
  have hmeas : Measurable fun x : WithMetric g ↦
      ENNReal.ofReal (f x.ofWithMetric ^ ((Module.finrank ℝ E : ℝ) / 2)) :=
    (((hf.continuous.comp continuous_ofWithMetric).rpow_const
      fun x ↦ .inl (hf_pos x.ofWithMetric).ne').measurable).ennreal_ofReal
  have hemb := measurableEmbedding_toWithMetric_ofWithMetric g (g.rescale f hf hf_pos)
  rw [energyOn_def, riemannianVolume_rescale, hemb.restrict_map, hemb.lintegral_map,
    restrict_withDensity', lintegral_withDensity_eq_lintegral_mul_non_measurable _ hmeas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun x ↦ ?_
  have hx := hf_pos x.ofWithMetric
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), energyDensity_rescale,
    toWithMetric_ofWithMetric, Real.rpow_sub_one hx.ne']
  congr 1
  ring

/-- **Scaling of the energy.** Multiplying the metric of an `m`-dimensional source by `c²`, with
`c > 0`, multiplies the energy by `c ^ (m - 2)`. -/
theorem energyOn_rescale_const_sq {c : ℝ} (hc : 0 < c) (u : M → N) (K : Set M) :
    energyOn I J (u ∘ (ofWithMetric : WithMetric (g.rescale (fun _ ↦ c ^ 2) contMDiff_const
        fun _ ↦ sq_pos_of_pos hc) → M)) (ofWithMetric ⁻¹' K) =
      ENNReal.ofReal (c ^ ((Module.finrank ℝ E : ℝ) - 2)) *
        energyOn I J (u ∘ (ofWithMetric : WithMetric g → M)) (ofWithMetric ⁻¹' K) := by
  have hpow : (c ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2 - 1) =
      c ^ ((Module.finrank ℝ E : ℝ) - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1
    push_cast
    ring
  rw [energyOn_rescale, energyOn_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [hpow, ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _)]

/-- **Conformal invariance of the energy in dimension two.** The energy of a map from a surface is
the same for the metrics `g` and `f g`. -/
theorem energyOn_rescale_of_finrank_eq_two (hE : Module.finrank ℝ E = 2) (u : M → N) (K : Set M) :
    energyOn I J (u ∘ (ofWithMetric : WithMetric (g.rescale f hf hf_pos) → M))
        (ofWithMetric ⁻¹' K) =
      energyOn I J (u ∘ (ofWithMetric : WithMetric g → M)) (ofWithMetric ⁻¹' K) := by
  rw [energyOn_rescale, energyOn_def]
  simp [hE]

end TauCeti.WithMetric

end
