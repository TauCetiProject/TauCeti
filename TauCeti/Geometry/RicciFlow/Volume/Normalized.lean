/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AverageScalarCurvature
public import TauCeti.Geometry.RicciFlow.Volume.FixedSet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal

/-!
# The volume-normalized Ricci flow

On a compact manifold of dimension `n`, write
`ρ(g) = Vol(g)⁻¹ ∫ Scal(g) dμ_g` for the average scalar curvature of a metric `g`
(`Bundle.ContMDiffRiemannianMetric.averageScalarCurvature`). The volume-normalized Ricci flow is
the equation

`∂_τ g = -2 Ric(g) + (2 / n) ρ(g) g`.

The Ricci tensor is unchanged and `ρ` is divided by `c` under a constant rescaling `g ↦ c g`,
while the volume is multiplied by `c ^ (n / 2)`. This lets one pass from the unnormalized flow to
the normalized one by rescaling the metric and changing time. Given a Ricci flow `g(t)` on an open
interval `J` containing `t₀`, put

`a(t) = (Vol(g(t₀)) / Vol(g(t))) ^ (2 / n)`, `τ(t) = ∫_{t₀}^t a(s) ds`.

Since `d Vol(g(t)) / dt = -ρ(g(t)) Vol(g(t))`, the factor satisfies `a' = (2 / n) ρ a`. The
normalized time `τ` is strictly increasing on `J`, with derivative `a`, and its inverse `σ` on the
open set `τ(J)` has derivative `1 / a(σ)`. The family `ĝ(τ(t)) = a(t) g(t)` starts at
`ĝ(0) = g(t₀)`, has constant volume `Vol(g(t₀))`, and solves the volume-normalized equation at
every normalized time in `τ(J)`.

In dimension zero Lean's `2 / 0 = 0` makes the normalized equation the unnormalized one; both are
stationary there, since the Ricci tensor vanishes.

## Main definitions

* `TauCeti.IsVolumeNormalizedRicciFlowAt`: the volume-normalized Ricci-flow equation at one time.
* `TauCeti.volumeNormalizationFactor`: the factor `a(t)`.
* `TauCeti.volumeNormalizedTime`: the normalized time `τ(t)`.
* `TauCeti.volumeNormalizedFlow`: the normalized family `ĝ`, indexed by normalized time.

## Main results

* `TauCeti.isVolumeNormalizedRicciFlowAt_const`: an Einstein metric is a stationary solution of
  the normalized flow.
* `TauCeti.IsRicciFlowOn.hasDerivAt_volumeNormalizationFactor`: `a' = (2 / n) ρ a`.
* `TauCeti.IsRicciFlowOn.strictMonoOn_volumeNormalizedTime`: the normalized time is strictly
  increasing.
* `TauCeti.riemannianTotalVolume_volumeNormalizedFlow`: the normalized family has volume
  `Vol(g(t₀))`.
* `TauCeti.IsRicciFlowOn.volumeNormalizedFlow_zero`: the normalized family starts at `g(t₀)`.
* `TauCeti.IsRicciFlowOn.isVolumeNormalizedRicciFlowAt_volumeNormalizedFlow`: the normalized family
  solves the volume-normalized Ricci-flow equation.

## References

* R. S. Hamilton, *Three-manifolds with positive Ricci curvature*, J. Differential Geom. 17
  (1982), 255–306.
* P. Topping, *Lectures on the Ricci flow*, London Math. Soc. Lecture Note Ser. 325, Cambridge
  Univ. Press (2006), §1.2.3.
-/

public noncomputable section

open Bundle Filter Function MeasureTheory Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

section Equation

variable [T2Space M]

variable (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

/-- A family satisfies the volume-normalized Ricci-flow equation at `t` when its metric derivative
is `-2 Ric(g t) + (2 / n) ρ(g t) g t`, where `n` is the dimension and `ρ` the average scalar
curvature. -/
def IsVolumeNormalizedRicciFlowAt (t : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    HasDerivAt (fun s ↦ (g s).inner x u v)
      (-2 * (g t).ricciTensor x u v +
        2 / (finrank ℝ E : ℝ) * (g t).averageScalarCurvature * (g t).inner x u v) t

/-- The pointwise metric derivative criterion for the volume-normalized Ricci-flow equation. -/
theorem isVolumeNormalizedRicciFlowAt_iff {t : ℝ} :
    IsVolumeNormalizedRicciFlowAt g t ↔ ∀ (x : M) (u v : TangentSpace I x),
      HasDerivAt (fun s ↦ (g s).inner x u v)
        (-2 * (g t).ricciTensor x u v +
          2 / (finrank ℝ E : ℝ) * (g t).averageScalarCurvature * (g t).inner x u v) t :=
  Iff.rfl

variable {g} in
/-- The metric derivative of a volume-normalized Ricci flow at a fixed time and tangent pair. -/
theorem IsVolumeNormalizedRicciFlowAt.hasDerivAt {t : ℝ} (h : IsVolumeNormalizedRicciFlowAt g t)
    (x : M) (u v : TangentSpace I x) :
    HasDerivAt (fun s ↦ (g s).inner x u v)
      (-2 * (g t).ricciTensor x u v +
        2 / (finrank ℝ E : ℝ) * (g t).averageScalarCurvature * (g t).inner x u v) t :=
  (isVolumeNormalizedRicciFlowAt_iff g).mp h x u v

/-- **Einstein metrics are stationary normalized flows.** If `Ric(g₀) = c g₀` on a nonempty compact
manifold, then the constant family at `g₀` solves the volume-normalized Ricci-flow equation at
every time: its average scalar curvature is `n c`, so `-2 Ric(g₀) + (2 / n) ρ(g₀) g₀ = 0`. -/
theorem isVolumeNormalizedRicciFlowAt_const [Nonempty M]
    {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {c : ℝ}
    (hRic : ∀ x, letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g₀.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x =
        c • innerₗ (TangentSpace I x)) (t : ℝ) :
    IsVolumeNormalizedRicciFlowAt (fun _ ↦ g₀) t := by
  have hscal (x : M) : g₀.scalarCurvature x = finrank ℝ E * c := by
    simpa using
      ContMDiffRiemannianMetric.scalarCurvature_eq_of_inner_eq_smul_of_ricciTensor_eq_smul_inner
        (g' := g₀) (g := g₀) (a := 1) (fun y ↦ (one_smul ℝ _).symm) (hRic x)
  intro x u v
  rw [g₀.averageScalarCurvature_eq_of_forall_scalarCurvature_eq hscal]
  convert hasDerivAt_const t (g₀.inner x u v) using 1
  rw [ContMDiffRiemannianMetric.ricciTensor_def, hRic x]
  simp only [LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
    ContMDiffRiemannianMetric.inner_riemannianBundle]
  rcases eq_or_ne (finrank ℝ E) 0 with hn | hn
  · -- In dimension zero the tangent space `TangentSpace I x = E` is trivial.
    have : Subsingleton E := finrank_zero_iff.mp hn
    have hu : u = 0 := @Subsingleton.elim (TangentSpace I x) this u 0
    simp [hu]
  · field_simp
    ring

end Equation

section Normalization

variable (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (t₀ : ℝ)

/-- The volume normalization factor `a(t) = (Vol(g(t₀)) / Vol(g(t))) ^ (2 / n)`, which rescales
`g(t)` to the volume of `g(t₀)`. -/
def volumeNormalizationFactor (t : ℝ) : ℝ :=
  (riemannianTotalVolume I (WithMetric (g t₀)) / riemannianTotalVolume I (WithMetric (g t))) ^
    (2 / (finrank ℝ E : ℝ))

/-- The volume normalization factor is `(Vol(g(t₀)) / Vol(g(t))) ^ (2 / n)`. -/
theorem volumeNormalizationFactor_def (t : ℝ) :
    volumeNormalizationFactor g t₀ t =
      (riemannianTotalVolume I (WithMetric (g t₀)) /
        riemannianTotalVolume I (WithMetric (g t))) ^ (2 / (finrank ℝ E : ℝ)) :=
  (rfl)

/-- The normalized time `τ(t) = ∫_{t₀}^t a(s) ds` of a metric family, where `a` is the volume
normalization factor. -/
def volumeNormalizedTime (t : ℝ) : ℝ :=
  ∫ s in t₀..t, volumeNormalizationFactor g t₀ s

/-- The normalized time is the integral of the normalization factor from the base time. -/
theorem volumeNormalizedTime_def (t : ℝ) :
    volumeNormalizedTime g t₀ t = ∫ s in t₀..t, volumeNormalizationFactor g t₀ s :=
  (rfl)

/-- The normalized time vanishes at the base time. -/
@[simp]
theorem volumeNormalizedTime_self : volumeNormalizedTime g t₀ t₀ = 0 :=
  intervalIntegral.integral_same

variable [Nonempty M]

/-- The volume normalization factor is positive. -/
theorem volumeNormalizationFactor_pos (t : ℝ) : 0 < volumeNormalizationFactor g t₀ t :=
  Real.rpow_pos_of_pos (div_pos riemannianTotalVolume_pos riemannianTotalVolume_pos) _

/-- The volume normalization factor is one at the base time. -/
@[simp]
theorem volumeNormalizationFactor_self : volumeNormalizationFactor g t₀ t₀ = 1 := by
  simp [volumeNormalizationFactor_def, div_self riemannianTotalVolume_pos.ne']

/-- In positive dimension, rescaling `g(t)` by the normalization factor gives it the volume of
`g(t₀)`. -/
theorem riemannianTotalVolume_rescale_volumeNormalizationFactor (hn : finrank ℝ E ≠ 0)
    (t : ℝ) :
    riemannianTotalVolume I (WithMetric ((g t).rescale (fun _ ↦ volumeNormalizationFactor g t₀ t)
      contMDiff_const fun _ ↦ volumeNormalizationFactor_pos g t₀ t)) =
      riemannianTotalVolume I (WithMetric (g t₀)) := by
  have hV : 0 < riemannianTotalVolume I (WithMetric (g t)) := riemannianTotalVolume_pos
  have hexp : 2 / (finrank ℝ E : ℝ) * ((finrank ℝ E : ℝ) / 2) = 1 := by
    field_simp
  rw [WithMetric.riemannianTotalVolume_rescale_const, volumeNormalizationFactor_def,
    ← Real.rpow_mul (div_pos riemannianTotalVolume_pos hV).le, hexp, Real.rpow_one,
    div_mul_cancel₀ _ hV.ne']

/-- The volume-normalized family `ĝ(τ) = a(σ(τ)) g(σ(τ))`, indexed by normalized time `τ`. Here
`a` is the volume normalization factor and `σ` is the inverse of the normalized time on the time
set `J`, chosen by `Function.invFunOn`. -/
def volumeNormalizedFlow (J : Set ℝ) (τ : ℝ) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) :=
  (g (invFunOn (volumeNormalizedTime g t₀) J τ)).rescale
    (fun _ ↦ volumeNormalizationFactor g t₀ (invFunOn (volumeNormalizedTime g t₀) J τ))
    contMDiff_const fun _ ↦ volumeNormalizationFactor_pos g t₀ _

/-- The normalized family at `τ` rescales the slice at the inverse normalized time `σ(τ)` by the
normalization factor there. -/
theorem volumeNormalizedFlow_def (J : Set ℝ) (τ : ℝ) :
    volumeNormalizedFlow g t₀ J τ =
      (g (invFunOn (volumeNormalizedTime g t₀) J τ)).rescale
        (fun _ ↦ volumeNormalizationFactor g t₀ (invFunOn (volumeNormalizedTime g t₀) J τ))
        contMDiff_const fun _ ↦ volumeNormalizationFactor_pos g t₀ _ :=
  (rfl)

/-- **The normalized family has constant volume.** In positive dimension, every slice of the
volume-normalized family has the volume of `g(t₀)`. -/
theorem riemannianTotalVolume_volumeNormalizedFlow (hn : finrank ℝ E ≠ 0) (J : Set ℝ)
    (τ : ℝ) :
    riemannianTotalVolume I (WithMetric (volumeNormalizedFlow g t₀ J τ)) =
      riemannianTotalVolume I (WithMetric (g t₀)) := by
  rw [volumeNormalizedFlow_def]
  exact riemannianTotalVolume_rescale_volumeNormalizationFactor g t₀ hn _

variable {g} [T2Space M] {J : Set ℝ}

/-- **Derivative of the normalization factor.** Along a Ricci flow on a nonempty compact
manifold, the volume normalization factor satisfies `a' = (2 / n) ρ a` at every interior time,
where `ρ` is the average scalar curvature. -/
theorem IsRicciFlowOn.hasDerivAt_volumeNormalizationFactor (hflow : IsRicciFlowOn g J)
    {t : ℝ} (ht : t ∈ interior J) :
    HasDerivAt (volumeNormalizationFactor g t₀)
      (2 / (finrank ℝ E : ℝ) * (g t).averageScalarCurvature * volumeNormalizationFactor g t₀ t)
      t := by
  have hV : 0 < riemannianTotalVolume I (WithMetric (g t)) := riemannianTotalVolume_pos
  have hV₀ : 0 < riemannianTotalVolume I (WithMetric (g t₀)) := riemannianTotalVolume_pos
  -- The volume derivative is stated on a manifold with its Borel `σ`-algebra.
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have hd := hflow.hasDerivAt_riemannianTotalVolume ht
  rw [(g t).integral_scalarCurvature_eq_averageScalarCurvature_mul] at hd
  have hq := ((hd.inv hV.ne').const_mul (riemannianTotalVolume I (WithMetric (g t₀)))).rpow_const
    (p := 2 / (finrank ℝ E : ℝ)) (Or.inl (mul_pos hV₀ (inv_pos.mpr hV)).ne')
  convert hq using 1
  · funext s
    simp only [volumeNormalizationFactor_def, Pi.inv_apply, div_eq_mul_inv]
  · simp only [volumeNormalizationFactor_def, Pi.inv_apply]
    rw [Real.rpow_sub_one (mul_pos hV₀ (inv_pos.mpr hV)).ne']
    field_simp

variable (hflow : IsRicciFlowOn g J) (hJ : IsOpen J) (hJc : J.OrdConnected) (ht₀ : t₀ ∈ J)
include hflow hJ hJc ht₀

/-- **Derivative of the normalized time.** On an open interval `J` of a Ricci flow containing
the base time, the normalized time is strictly differentiable with derivative the normalization
factor. -/
theorem IsRicciFlowOn.hasStrictDerivAt_volumeNormalizedTime {t : ℝ} (ht : t ∈ J) :
    HasStrictDerivAt (volumeNormalizedTime g t₀) (volumeNormalizationFactor g t₀ t) t := by
  have hc : ContinuousOn (volumeNormalizationFactor g t₀) J := fun s hs ↦
    (hflow.hasDerivAt_volumeNormalizationFactor t₀ (hJ.interior_eq.symm ▸ hs)).continuousAt
      |>.continuousWithinAt
  exact intervalIntegral.integral_hasStrictDerivAt_right
    ((hc.mono (hJc.uIcc_subset ht₀ ht)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter hJ t ht) (hc.continuousAt (hJ.mem_nhds ht))

/-- On an open interval of a Ricci flow containing the base time, the normalized time is strictly
increasing. -/
theorem IsRicciFlowOn.strictMonoOn_volumeNormalizedTime :
    StrictMonoOn (volumeNormalizedTime g t₀) J := by
  have hd (t : ℝ) (ht : t ∈ J) :=
    (hflow.hasStrictDerivAt_volumeNormalizedTime t₀ hJ hJc ht₀ ht).hasDerivAt
  exact strictMonoOn_of_deriv_pos hJc.convex
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).deriv ▸ volumeNormalizationFactor_pos g t₀ t)

/-- The inverse of the normalized time on `J` inverts it at every time of `J`. -/
private theorem IsRicciFlowOn.invFunOn_volumeNormalizedTime {t : ℝ} (ht : t ∈ J) :
    invFunOn (volumeNormalizedTime g t₀) J (volumeNormalizedTime g t₀ t) = t :=
  (hflow.strictMonoOn_volumeNormalizedTime t₀ hJ hJc ht₀).injOn.leftInvOn_invFunOn ht

/-- **The inverse time change.** On an open interval `J` of a Ricci flow containing the base time,
the inverse `σ` of the normalized time on `J` has derivative `1 / a(t)` at `τ(t)`. -/
private theorem IsRicciFlowOn.hasDerivAt_invFunOn_volumeNormalizedTime {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (invFunOn (volumeNormalizedTime g t₀) J) (volumeNormalizationFactor g t₀ t)⁻¹
      (volumeNormalizedTime g t₀ t) := by
  have hmono := hflow.strictMonoOn_volumeNormalizedTime t₀ hJ hJc ht₀
  have hleft : LeftInvOn (invFunOn (volumeNormalizedTime g t₀) J) (volumeNormalizedTime g t₀) J :=
    hmono.injOn.leftInvOn_invFunOn
  have hstrict := hflow.hasStrictDerivAt_volumeNormalizedTime t₀ hJ hJc ht₀ ht
  -- A nonzero strict derivative makes the image of `J` a neighbourhood of `τ(t)`.
  have hnhds : volumeNormalizedTime g t₀ '' J ∈ 𝓝 (volumeNormalizedTime g t₀ t) := by
    rw [← hstrict.map_nhds_eq (volumeNormalizationFactor_pos g t₀ t).ne']
    exact image_mem_map (hJ.mem_nhds ht)
  have hright (y : ℝ) (hy : y ∈ volumeNormalizedTime g t₀ '' J) :
      volumeNormalizedTime g t₀ (invFunOn (volumeNormalizedTime g t₀) J y) = y :=
    invFunOn_eq hy
  -- The inverse is monotone on the image, so it is continuous at the interior point `τ(t)`.
  have hσmono : MonotoneOn (invFunOn (volumeNormalizedTime g t₀) J)
      (volumeNormalizedTime g t₀ '' J) := fun y₁ hy₁ y₂ hy₂ hle ↦
    (hmono.le_iff_le (invFunOn_mem hy₁) (invFunOn_mem hy₂)).mp
      (by rwa [hright y₁ hy₁, hright y₂ hy₂])
  have hcont := continuousAt_of_monotoneOn_of_image_mem_nhds hσmono hnhds
    (by rw [hleft.image_image, hleft ht]; exact hJ.mem_nhds ht)
  exact HasDerivAt.of_local_left_inverse hcont (by rw [hleft ht]; exact hstrict.hasDerivAt)
    (volumeNormalizationFactor_pos g t₀ t).ne' (eventually_of_mem hnhds hright)

/-- At the normalized time `τ(t)` of a time `t ∈ J`, the normalized family is `a(t) g(t)`. -/
theorem IsRicciFlowOn.volumeNormalizedFlow_volumeNormalizedTime {t : ℝ} (ht : t ∈ J) :
    volumeNormalizedFlow g t₀ J (volumeNormalizedTime g t₀ t) =
      (g t).rescale (fun _ ↦ volumeNormalizationFactor g t₀ t) contMDiff_const
        fun _ ↦ volumeNormalizationFactor_pos g t₀ t := by
  rw [volumeNormalizedFlow_def, hflow.invFunOn_volumeNormalizedTime t₀ hJ hJc ht₀ ht]

/-- **Initial normalization.** The normalized family starts at `ĝ(0) = g(t₀)`. -/
theorem IsRicciFlowOn.volumeNormalizedFlow_zero : volumeNormalizedFlow g t₀ J 0 = g t₀ := by
  rw [← volumeNormalizedTime_self g t₀,
    hflow.volumeNormalizedFlow_volumeNormalizedTime t₀ hJ hJc ht₀ ht₀]
  ext x u v
  simp

/-- **From the Ricci flow to the volume-normalized Ricci flow.** Let `g` be a Ricci flow on an
open interval `J` of a nonempty compact manifold, and let `t₀ ∈ J`. Then the volume-normalized
family `ĝ(τ(t)) = a(t) g(t)` solves the volume-normalized Ricci-flow equation
`∂_τ ĝ = -2 Ric(ĝ) + (2 / n) ρ(ĝ) ĝ` at every normalized time `τ(t)`, `t ∈ J`. -/
theorem IsRicciFlowOn.isVolumeNormalizedRicciFlowAt_volumeNormalizedFlow {τ : ℝ}
    (hτ : τ ∈ volumeNormalizedTime g t₀ '' J) :
    IsVolumeNormalizedRicciFlowAt (volumeNormalizedFlow g t₀ J) τ := by
  obtain ⟨t, ht, rfl⟩ := hτ
  have htJ : t ∈ interior J := hJ.interior_eq.symm ▸ ht
  have hσ := hflow.hasDerivAt_invFunOn_volumeNormalizedTime t₀ hJ hJc ht₀ ht
  have hleft := (hflow.invFunOn_volumeNormalizedTime t₀ hJ hJc ht₀ ht).symm
  have ha := (hflow.hasDerivAt_volumeNormalizationFactor t₀ htJ).comp_of_eq _ hσ hleft
  have hpos := volumeNormalizationFactor_pos g t₀ t
  intro x u v
  have hg := ((hflow.isRicciFlowAt htJ).hasDerivAt x u v).comp_of_eq _ hσ hleft
  rw [hflow.volumeNormalizedFlow_volumeNormalizedTime t₀ hJ hJc ht₀ ht]
  simp only [ContMDiffRiemannianMetric.ricciTensor_rescale_const,
    ContMDiffRiemannianMetric.averageScalarCurvature_rescale_const,
    ContMDiffRiemannianMetric.rescale_inner]
  convert ha.mul hg using 1
  · funext s
    simp only [volumeNormalizedFlow_def, ContMDiffRiemannianMetric.rescale_inner, Pi.mul_apply,
      comp_apply]
  · simp only [comp_apply, ← hleft]
    field_simp
    ring

end Normalization

end TauCeti
