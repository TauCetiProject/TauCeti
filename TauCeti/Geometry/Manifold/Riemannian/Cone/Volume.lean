/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Cone
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.InnerProductSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Restriction

/-!
# Volume in cone coordinates

The Riemannian volume of the positive-radius cone metric is the product of
Lebesgue measure on the radius domain and the link volume weighted by the
radius to the dimension of the link.
-/

public noncomputable section

open Bundle MeasureTheory Module TauCeti TauCeti.Manifold.Cone
open scoped ContDiff Manifold TauCeti

namespace Bundle.ContMDiffRiemannianMetric

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- In the positive-radius domain, the cone volume is the measure
`r ^ dim(M) dr dV_g` on radial and link coordinates. -/
theorem riemannianVolume_cone
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) :
    letI : RiemannianBundle
        (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
      ⟨(cone g).toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle (ℝ × E)
        (fun p : radiusDomain × M ↦ TangentSpace (𝓘(ℝ).prod I) p) :=
      instIsContinuousRiemannianBundle (cone g).toContinuousRiemannianMetric
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    riemannianVolume (𝓘(ℝ).prod I) (radiusDomain × M) =
      (((volume : Measure ℝ).comap (Subtype.val : radiusDomain → ℝ)).prod
        (riemannianVolume I M)).withDensity
        fun p ↦ ENNReal.ofReal ((p.1 : ℝ) ^ finrank ℝ E) := by
  let g₀ := (riemannianMetricVectorSpace ℝ).ofLE (m := n) le_top
  have h := (g₀.restrictOpenTangentSpace radiusDomain).riemannianVolume_warpedProdTangentSpace g
    Subtype.val contMDiff_subtypeVal (fun r ↦ (coe_radiusDomain_pos r).ne')
  have h_cone : g.cone = warpedProdTangentSpace (g₀.restrictOpenTangentSpace radiusDomain)
      Subtype.val contMDiff_subtypeVal
        (fun r ↦ (coe_radiusDomain_pos r).ne') g := g.cone_eq_warpedProdTangentSpace
  rw [← h_cone, g₀.riemannianVolume_restrictOpenTangentSpace radiusDomain] at h
  have h_real :
      letI : RiemannianBundle (fun r : ℝ ↦ TangentSpace 𝓘(ℝ) r) := ⟨g₀.toRiemannianMetric⟩
      letI : IsContinuousRiemannianBundle ℝ (fun r : ℝ ↦ TangentSpace 𝓘(ℝ) r) :=
        instIsContinuousRiemannianBundle g₀.toContinuousRiemannianMetric
      riemannianVolume 𝓘(ℝ) ℝ = (volume : Measure ℝ) := by
    have h_bundle : (⟨g₀.toRiemannianMetric⟩ :
        RiemannianBundle (fun r : ℝ ↦ TangentSpace 𝓘(ℝ) r)) =
        inferInstanceAs (RiemannianBundle (fun r : ℝ ↦ TangentSpace 𝓘(ℝ) r)) := by
      apply congrArg RiemannianBundle.mk
      simp only [g₀, toRiemannianMetric_ofLE]
    convert riemannianVolume_eq_volume (E := ℝ) using 1
    congr 1
    exact proof_irrel_heq _ _
  simpa only [h_real, abs_of_pos (coe_radiusDomain_pos _)] using h

end Bundle.ContMDiffRiemannianMetric
