/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Lefschetz
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.OrbitTorus.Label

/-!
# Taubes's count on a symplectic suspension with the weights of the normal operators

Let `φ` be a diffeomorphism of a compact surface `M` preserving a closed nondegenerate two-form `σ`,
and let `X_φ = (ℝ / ℤ)_s × Y_φ` be its symplectic suspension, with an almost complex structure `J`
of block form whose vertical restriction is tamed by the vertical form. Taubes weights an embedded
square-zero torus of `X_φ`, taken with multiplicity `m`, by the local weight `w_(ε, i)(m)` of its
label `(ε, i)`, which is read off from the determinant signs of its normal operator twisted by the
four real line bundles of the torus (`TauCeti.embeddedTorusWeight`). This file computes the count
of embedded `J`-holomorphic curves in the cross classes `χ c = -[ℝ / ℤ] × c` with these weights.

The orbit torus of a periodic point `x` of least period `d` has the label that its linearized return
map `D = d(φ^[d])_x` prescribes, `ε = sgn det (1 - D)` and `i = 1` or `0` according as
`det (1 + D) < 0` or not, when the vertical restriction of `J` does not depend on `s` along the
torus (`TauCeti.SmoothMappingTorus.embeddedTorusWeight_range_orbitTorus_of_block`). The counts of
`TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.EmbeddedCount` and
`TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Lefschetz` assume that a weight function
takes these values on the orbit tori. This file restates three of them for the weights of the normal
operators, with no hypothesis on the weights: the Euler-product and orbit-zeta counts of
`EmbeddedCount` and the Lefschetz count below a period cutoff of `Lefschetz` (listed below). The
other counts of those files are not restated with these weights.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `configurationCount_embeddedTorusWeight_circleCrossHom_eq_coeff_eulerProduct`: the count in the
  class `χ c` is the coefficient at `c` of the integral Euler product of the closed orbits.
* `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_embeddedTorusWeight_circleCrossHom_eq_coeff_orbitZeta`: it is the
  coefficient at `c` of the zeta function of the closed orbits.
* `TauCeti.SmoothMappingTorus.`
  `finsum_configurationCount_embeddedTorusWeight_circleCrossHom_eq_coeff_lefschetzZeta_of_le`:
  summed over the classes `c` of a given time period, it is a coefficient of the Lefschetz zeta
  function.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158 (the tori of the periodic orbits of a surface map and the zeta function).
-/

public section

open Bundle Function Module Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus φ ↦
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
    (fun y : UnitAddCircle × SmoothMappingTorus φ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
  (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
  (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
    0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
      (fiberForm φ σ hσ)) q v (J q v))
  {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
  (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  (hW : finrank ℝ (ℝ × (ℝ × E)) = 4) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)

private theorem finrank_eq_two (hW : finrank ℝ (ℝ × (ℝ × E)) = 4) : finrank ℝ E = 2 := by
  simp only [finrank_prod, finrank_self] at hW
  omega

section AllPeriods

variable (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N)
  (hJx : ∀ i s t, verticalFamily J hJV ((s, t), x i) = verticalFamily J hJV ((0, t), x i))

include hJs hJtame hd hmin hrep hφ hJx hσc hσn in
/-- **Taubes's count in the class `χ c`, with the weights of the normal operators, is a coefficient
of the Euler product of the closed orbits.** Let `φ` be a diffeomorphism of a compact surface
preserving a closed nondegenerate two-form `σ`, nondegenerate up to every period, and let `J` be an
almost complex structure on `X_φ = (ℝ / ℤ) × Y_φ` of block form everywhere with vertical
restriction tamed by `ω_v`. Let `x i` be points of least periods `d i > 0`, one on each periodic
orbit of `φ`, and suppose that along the orbit torus of each `x i` the vertical restriction of `J`
does not depend on `s`. Weight each embedded torus by the label that the determinant signs of its
twisted normal operators define. Then for every class `c ∈ H₁(Y_φ; ℤ)`, torsion classes included,
the weighted count of the configurations of embedded `J`-holomorphic curves in the class
`χ c = -[ℝ / ℤ] × c` is the coefficient at `c` of the Euler product
`∏ᵢ (1 - σ' i e^[γ_(x i)]) ^ (-(ε i σ' i))`, with `D i = d(φ^[d i])_(x i)`,
`ε i = sgn det (1 - D i)` and `σ' i = -1` if `det (1 + D i) < 0`, `σ' i = 1` otherwise. -/
theorem configurationCount_embeddedTorusWeight_circleCrossHom_eq_coeff_eulerProduct
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    configurationCount Disjoint (embeddedCurveClass J) (embeddedTorusWeight J hW)
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) =
      (eulerProduct (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
          (fun i ↦ if LinearMap.det
              (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
            then -1 else 1)
          (fun i ↦ -(SignType.sign (LinearMap.det
              (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)) *
            if LinearMap.det
                (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
              then -1 else 1))).coeff c :=
  configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct hJs hJV
    hJtame hxd hφ hd hmin hrep (fun i ↦ embeddedTorusWeight_range_orbitTorus_of_block hJs hJV hJtame
      hW (hxd i) (hd i) (hmin i) (hJx i)) (finrank_eq_two hW) hσc hσn c

include hJs hJtame hd hmin hrep hφ hJx hσc hσn in
/-- **Taubes's count in the class `χ c`, with the weights of the normal operators, is a coefficient
of the zeta function.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`configurationCount_embeddedTorusWeight_circleCrossHom_eq_coeff_eulerProduct`,
over any `ℚ`-algebra `K` and for every class `c ∈ H₁(Y_φ; ℤ)`, the weighted count of the
configurations of embedded `J`-holomorphic curves in the class `χ c` is the coefficient at `c` of
the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)`. -/
theorem intCast_configurationCount_embeddedTorusWeight_circleCrossHom_eq_coeff_orbitZeta
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((configurationCount Disjoint (embeddedCurveClass J) (embeddedTorusWeight J hW)
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c :=
  intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta hJs
    hJV hJtame hxd hφ hd hmin hrep (fun i ↦ embeddedTorusWeight_range_orbitTorus_of_block hJs hJV
      hJtame hW (hxd i) (hd i) (hmin i) (hJx i)) (finrank_eq_two hW) hσc hσn K c

end AllPeriods

end TauCeti.SmoothMappingTorus

namespace TauCeti.SmoothMappingTorus

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {ψ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ}
  [RiemannianBundle (fun y : UnitAddCircle × SmoothMappingTorus ψ ↦
    TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ).prod (𝓘(ℝ).prod I)) ∞ (ℝ × (ℝ × E))
    (fun y : UnitAddCircle × SmoothMappingTorus ψ ↦ TangentSpace (𝓘(ℝ).prod (𝓘(ℝ).prod I)) y)]
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus ψ)}

/-- **Taubes's count on a suspension, with the weights of the normal operators, is the Lefschetz
zeta function.** Let `ψ` be a diffeomorphism of a compact surface preserving a closed nondegenerate
two-form, nondegenerate up to period `T`, homotopic to a continuous map `f`, and let `J` be an
almost complex structure on `X_ψ = (ℝ / ℤ) × Y_ψ` of block form everywhere with vertical restriction
tamed by `ω_v`. Let `x i` be points of least periods `d i > 0`, one on each periodic orbit of `ψ`,
and suppose that along the orbit torus of each `x i` with `d i ≤ T` the vertical restriction of `J`
does not depend on `s`. Weight each embedded torus by the label that the determinant signs of its
twisted normal operators define. Then over a field `k` of characteristic zero, for every `a ≤ T`,
the sum of the weighted counts of the configurations of embedded `J`-holomorphic curves in the
classes `χ c = -[ℝ / ℤ] × c`, over the classes `c ∈ H₁(Y_ψ; ℤ)` of time period `a`, is the
coefficient of `tᵃ` in the Lefschetz zeta function `exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)` of `f`. For `ψ`
nondegenerate up to every period, `T = a` gives every coefficient. -/
theorem finsum_configurationCount_embeddedTorusWeight_circleCrossHom_eq_coeff_lefschetzZeta_of_le
    (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField ψ q.2))
    (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ q, J q v ∈ suspensionVerticalSubspace ψ q)
    (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ q, v ≠ 0 →
      0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
        (fiberForm ψ σ hσ)) q v (J q v))
    {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i))
    (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    (hW : finrank ℝ (ℝ × (ℝ × E)) = 4) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (k : Type) [Field k] [Algebra ℚ k] {f : C(M, M)}
    (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f)
    {T : ℕ} (hψT : IsNondegenerateUpToPeriod I ψ T)
    (hJx : ∀ i, d i ≤ T → ∀ s t,
      verticalFamily J hJV ((s, t), x i) = verticalFamily J hJV ((0, t), x i))
    {a : ℕ} (ha : a ≤ T) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {(a : ℤ)},
        ((configurationCount Disjoint (embeddedCurveClass J) (embeddedTorusWeight J hW)
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (f.lefschetzZeta k) :=
  finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le hJs hJV
    hJtame hxd hd hmin hrep (finrank_eq_two hW) hσc hσn k hf hψT (fun i hi ↦
      embeddedTorusWeight_range_orbitTorus_of_block hJs hJV hJtame hW (hxd i) (hd i) (hmin i)
        (hJx i hi)) ha

end TauCeti.SmoothMappingTorus
