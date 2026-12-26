/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Configuration
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.PoincareDual
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Zeta

import TauCeti.Dynamics.PeriodicPts.PeriodicPair

/-!
# Taubes's count of embedded curves in the cross classes of a symplectic suspension

Let `φ` be a diffeomorphism of a surface `M` preserving a closed two-form `σ`, let `Y_φ` be its
mapping torus and let `X_φ = (ℝ / ℤ)_s × Y_φ` carry `Ω = ds ∧ dt + ω_v`. Let `J` be an almost
complex structure on `X_φ` of block form everywhere: `J ∂_s = T`, `J` preserves the vertical
subbundle `V`, and `ω_v` tames the restriction of `J` to `V`. Taubes's weighted count `Gr_J(A)` of
embedded `J`-holomorphic curves in a class `A ∈ H₂(X_φ; ℤ)` runs over all configurations of
pairwise disjoint embedded `J`-holomorphic images in class `A`
(`TauCeti.embeddedCurveConfigurations`): its candidates are all embedded pseudoholomorphic images
`{S | IsEmbeddedPseudoholomorphicImage J S}`. This file computes it in the classes
`χ c = -[ℝ / ℤ] × c` of the cross summand, for `c ∈ H₁(Y_φ; ℤ)`
(`TauCeti.SmoothMappingTorus.circleCrossHom`), torsion classes included.

**Reduction to chosen orbit tori.** Let `x i` be points of least periods `d i > 0` such that every
periodic point of `φ` lies on the orbit of some `x i`. If `ω_v` has zero period on `A`, every
component of a configuration of embedded curves in class `A` is the orbit torus `(ℝ / ℤ) × γ` over
a closed orbit `γ` of positive period
(`TauCeti.SmoothMappingTorus.eq_range_orbitTorus_of_mem_embeddedCurveConfigurations`,
`TauCeti.SmoothMappingTorus.minimalPeriod_pos_of_mem_embeddedCurveConfigurations`), and that orbit
passes through some `x i`, so the component is the orbit torus of `x i`. Hence the configurations
of embedded curves in class `A` are exactly the configurations of the orbit tori of the `x i`
(`TauCeti.SmoothMappingTorus.`
`embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus`),
and for all weights Taubes's count in class `A` is the count of these orbit tori
(`TauCeti.SmoothMappingTorus.configurationCount_range_orbitTorus_eq`). The vertical form has zero
period on every cross class `χ c`
(`TauCeti.SmoothMappingTorus.closedFormHomologyPeriod_verticalForm_circleCrossHom`).

**The count is the zeta function.** Let `M` be a compact surface, `σ` nondegenerate and `φ`
nondegenerate up to every period, let the `x i` be one point on each periodic orbit, and let each
orbit torus carry the four-twist weights of the label read off from its linearized return map
`D i = d(φ^[d i])_(x i)`. The counts of the orbit tori of the `x i` in the classes `χ c` are the
coefficients of the Euler product and of the zeta function of the closed orbits
(`TauCeti.SmoothMappingTorus.configurationCount_circleCrossHom_eq_coeff_eulerProduct`,
`TauCeti.SmoothMappingTorus.intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta`). With the
reduction above, Taubes's count of all embedded curves in the class `χ c` is the coefficient at `c`
of the integral Euler product
`∏ᵢ (1 - σ' i e^[γ_(x i)]) ^ (-(ε i σ' i))`, with `ε i = sgn det (1 - D i)` and `σ' i = -1` if
`det (1 + D i) < 0`, `σ' i = 1` otherwise
(`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct`),
and over every `ℚ`-algebra the coefficient at `c` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)` in
`Nov(K, H₁(Y_φ; ℤ), N)`
(`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta`).
Since every closed orbit has period at least one, the count vanishes in every nonzero class `c`
of nonpositive integral time period
(`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos`).
In a class of zero vertical period off the range of `χ`, the count vanishes whatever the weights
(`configurationCount_isEmbeddedPseudoholomorphicImage_eq_zero_of_notMem_range_circleCrossHom`),
with no hypothesis on the periodic points.

**Pulled-back classes.** For a homological orientation of the closed three-manifold `Y_φ` and the
product orientation of `X_φ`, the Poincaré dual of a class `pr₂^* ψ` pulled back from
`ψ ∈ H²(Y_φ; ℤ)` is `-χ (PD_Y(ψ))`
(`TauCeti.SmoothMappingTorus.`
`secondPoincareDualEquiv_singularCohomologyMap_snd_eq_neg_circleCrossHom`).
So Taubes's count in the class `PD_X(pr₂^* ψ)` of a pulled-back label is the coefficient at
`-PD_Y(ψ)` of the zeta function
(`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta`).

These are the counts at a block almost complex structure, for any weights that take on the orbit
tori the values prescribed by their return maps. When the vertical restriction of the structure
does not depend on `s` along the orbit tori, the Euler-product and orbit-zeta counts are restated
with the weights defined by the determinant signs of the twisted normal operators in
`TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.TorusWeight`
(`TauCeti.SmoothMappingTorus.`
`configurationCount_embeddedTorusWeight_circleCrossHom_eq_coeff_eulerProduct`,
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_embeddedTorusWeight_circleCrossHom_eq_coeff_orbitZeta`); the other
counts of this file are not restated with these weights.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus`:
  in a class of zero vertical period, the configurations of embedded curves are the configurations
  of the orbit tori of points meeting every periodic orbit.
* `TauCeti.SmoothMappingTorus.configurationCount_range_orbitTorus_eq`: so is the weighted count.
* `TauCeti.SmoothMappingTorus.`
  `configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct`,
  `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta`:
  Taubes's count of embedded curves in the class `χ c` is the coefficient at `c` of the Euler
  product and of the zeta function of the closed orbits.
* `TauCeti.SmoothMappingTorus.`
  `configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos`:
  it vanishes in every nonzero class `χ c` of nonpositive integral time period.
* `TauCeti.SmoothMappingTorus.`
  `configurationCount_isEmbeddedPseudoholomorphicImage_eq_zero_of_notMem_range_circleCrossHom`:
  it vanishes in every class of zero vertical period off the range of `χ`.
* `TauCeti.SmoothMappingTorus.`
  `secondPoincareDualEquiv_singularCohomologyMap_snd_eq_neg_circleCrossHom`:
  `PD_X(pr₂^* ψ) = -χ (PD_Y(ψ))`.
* `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta`:
  Taubes's count in the class `PD_X(pr₂^* ψ)` is the coefficient at `-PD_Y(ψ)` of the zeta
  function.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158 (the tori of the periodic orbits of a surface map and the zeta function).
-/

public section

open Function Module Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}
  (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField φ q.2))
  (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, J q v ∈ suspensionVerticalSubspace φ q)
  (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace φ q, v ≠ 0 →
    0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
      (fiberForm φ σ hσ)) q v (J q v))

/-! ### Reduction to chosen orbit tori -/

section Reduction

variable {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
  (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hcov : ∀ y ∈ periodicPts φ, ∃ i, ∃ j, (⇑φ)^[j] (x i) = y) {hσc : σ.IsClosed}
  {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
  (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
    ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0)

include hJs hJV hJtame hd hmin hcov hA in
/-- **The configurations of zero vertical period are configurations of chosen orbit tori.** Let
`J` be an almost complex structure on `X_φ = (ℝ / ℤ) × Y_φ` of block form everywhere with vertical
restriction tamed by `ω_v`, let `ω_v` have zero period on `A ∈ H₂(X_φ; ℤ)`, and let `x i` be points
of least periods `d i > 0` such that every periodic point of `φ` lies on the orbit of some `x i`.
Then the configurations of embedded `J`-holomorphic curves in class `A` are exactly the
configurations in class `A` of the orbit tori `(ℝ / ℤ) × γ_(x i)` of the `x i`. -/
theorem embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus :
    embeddedCurveConfigurations J A =
      compatibleConfigurations Disjoint (embeddedCurveClass J)
        (range fun i ↦ range (orbitTorus φ (hxd i))) A := by
  ext l
  have himage (i : ι) : IsEmbeddedPseudoholomorphicImage J (range (orbitTorus φ (hxd i))) :=
    have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
    isEmbeddedPseudoholomorphicImage_range_orbitTorus (hxd i) (hmin i) fun y _ ↦ hJs y
  rw [mem_compatibleConfigurations_range_orbitTorus_iff hxd himage, iff_self_and]
  intro hl S hS
  -- A point `(s, [t, y])` of the component `S` lies over a periodic point `y`, whose orbit passes
  -- through some `x i`; so `S` is the orbit torus of `y`, which is the orbit torus of `x i`.
  obtain ⟨⟨s, z⟩, hq⟩ := ((mem_embeddedCurveConfigurations.1 hl).1 S hS).nonempty
  obtain ⟨⟨t, y⟩, rfl⟩ := uncurry_mk_surjective φ z
  obtain ⟨i, j, hj⟩ := hcov y (minimalPeriod_pos_iff_mem_periodicPts.1
    (minimalPeriod_pos_of_mem_embeddedCurveConfigurations hσc hJs hJV hJtame hA hl hS hq rfl))
  have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
  rw [eq_range_orbitTorus_of_mem_embeddedCurveConfigurations hσc hJs hJV hJtame hA hl hS hq rfl]
  exact ⟨i, (range_orbitTorus_eq_iff (hxd i) (isPeriodicPt_minimalPeriod φ y)).2 ⟨j, hj⟩⟩

include hJs hJV hJtame hd hmin hcov hA in
/-- **Taubes's count in a class of zero vertical period is a count of chosen orbit tori.** Under
the hypotheses of
`TauCeti.SmoothMappingTorus.`
`embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus`,
for all weights `w`, the weighted count of the configurations of the orbit tori of the `x i` in
class `A` is the weighted count of all configurations of embedded `J`-holomorphic curves in class
`A`. -/
theorem configurationCount_range_orbitTorus_eq {R : Type*} [CommSemiring R]
    {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → R} :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) A =
      configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} A := by
  rw [configurationCount_def, configurationCount_def, ← embeddedCurveConfigurations_def,
    embeddedCurveConfigurations_eq_compatibleConfigurations_range_orbitTorus hJs hJV hJtame hxd hd
      hmin hcov hA]

end Reduction

include hJs hJV hJtame in
/-- **Taubes's count vanishes off the cross classes.** Let `J` be an almost complex structure on
`X_φ = (ℝ / ℤ) × Y_φ` of block form everywhere with vertical restriction tamed by `ω_v`, and let
`ω_v` have zero period on `A ∈ H₂(X_φ; ℤ)`. If `A` is not of the form `χ c = -[ℝ / ℤ] × c` for a
class `c ∈ H₁(Y_φ; ℤ)`, that is (`TauCeti.SmoothMappingTorus.mem_range_circleCrossHom_iff`), if
its image in `H₂(Y_φ; ℤ)` does not vanish, then the weighted count of the configurations of
embedded `J`-holomorphic curves in class `A` vanishes, whatever the weights. -/
theorem configurationCount_isEmbeddedPseudoholomorphicImage_eq_zero_of_notMem_range_circleCrossHom
    {R : Type*} [CommSemiring R] {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → R}
    {hσc : σ.IsClosed} {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
    (hA : closedFormHomologyPeriod (verticalForm hσ hσc)
      ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) = 0)
    (hAχ : A ∉ range (circleCrossHom φ)) :
    configurationCount Disjoint (embeddedCurveClass J) w
      {S | IsEmbeddedPseudoholomorphicImage J S} A = 0 := by
  -- Index the orbit tori by all periodic points, each with its least period.
  have hxd (y : periodicPts φ) : IsPeriodicPt φ (minimalPeriod φ y) y :=
    isPeriodicPt_minimalPeriod φ y
  have hd (y : periodicPts φ) : 0 < minimalPeriod φ y :=
    minimalPeriod_pos_of_mem_periodicPts y.property
  rw [← configurationCount_range_orbitTorus_eq hJs hJV hJtame hxd hd (fun _ ↦ rfl)
    (fun y hy ↦ ⟨⟨y, hy⟩, 0, rfl⟩) hA]
  exact configurationCount_eq_zero_of_notMem_range_circleCrossHom hxd hd (fun _ ↦ rfl)
    (fun _ y _ ↦ hJs y) hAχ

/-! ### The count in the cross classes -/

section Count

variable {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
  (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
    torusWeight
      (decide (0 < LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det
          (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0))

include hJs hJV hJtame hd hmin hrep in
/-- With one point `x i` on each periodic orbit, the weighted count of the orbit tori of the `x i`
in a class `χ c` is Taubes's count of all embedded `J`-holomorphic curves in `χ c`. -/
private theorem configurationCount_range_orbitTorus_circleCrossHom_eq (hσc : σ.IsClosed)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ c) =
      configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) :=
  configurationCount_range_orbitTorus_eq hJs hJV hJtame hxd hd hmin (fun y hy ↦ (hrep y hy).exists)
    (closedFormHomologyPeriod_verticalForm_circleCrossHom hσ hσc c)

include hJs hJV hJtame hφ hd hmin hrep hw in
/-- **Taubes's count in the class `χ c` is a coefficient of the Euler product of the closed
orbits.** Let `φ` be a diffeomorphism of a compact surface preserving a closed nondegenerate
two-form `σ`, nondegenerate up to every period, and let `J` be an almost complex structure on
`X_φ = (ℝ / ℤ) × Y_φ` of block form everywhere with vertical restriction tamed by `ω_v`. Let `x i`
be points of least periods `d i > 0`, one on each periodic orbit of `φ`, and let the orbit torus of
each `x i` carry the four-twist weights of the label read off from its linearized return map
`D i = d(φ^[d i])_(x i)`, the other embedded images carrying arbitrary weights. Then for every class
`c ∈ H₁(Y_φ; ℤ)`, torsion classes included, the weighted count of the configurations of embedded
`J`-holomorphic curves in the class `χ c = -[ℝ / ℤ] × c` is the coefficient at `c` of the Euler
product `∏ᵢ (1 - σ' i e^[γ_(x i)]) ^ (-(ε i σ' i))` of the closed orbits in
`Nov(ℤ, H₁(Y_φ; ℤ), N)`, with `ε i = sgn det (1 - D i)` and `σ' i = -1` if `det (1 + D i) < 0`,
`σ' i = 1` otherwise. -/
theorem configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct
    [CompactSpace M] (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    configurationCount Disjoint (embeddedCurveClass J) w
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
              then -1 else 1))).coeff c := by
  -- Distinct `x i` lie on distinct orbits, since each periodic point lies on exactly one of them.
  have horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k := fun _ _ _ ↦
    eq_of_iterate_eq_of_existsUnique_iterate (fun k ↦ mk_mem_periodicPts (hd k) (hxd k)) hrep
  have hJ (i : ι) := fun y (_ : y ∈ range (orbitTorus φ (hxd i))) ↦ hJs y
  rw [← configurationCount_range_orbitTorus_circleCrossHom_eq hJs hJV hJtame hxd hd hmin hrep hσc c]
  exact configurationCount_circleCrossHom_eq_coeff_eulerProduct hxd hφ hd hmin horb hJ
    (areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_pos (hσ := hσ) (hσc := hσc)
      hxd hd hmin hJ)
    (finite_setOf_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_le (hσ := hσ)
      (hσc := hσc) hxd hφ hd hmin horb hJ)
    hE hσn hw c

include hJs hJV hJtame hφ hd hmin hrep hw in
/-- **Taubes's count in the class `χ c` is a coefficient of the zeta function.** Under the
hypotheses of
`TauCeti.SmoothMappingTorus.`
`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_eulerProduct`,
over any `ℚ`-algebra `K` and for every class `c ∈ H₁(Y_φ; ℤ)`, torsion classes included, the
weighted count of the configurations of embedded `J`-holomorphic curves in the class
`χ c = -[ℝ / ℤ] × c` is the coefficient at `c` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)` of the closed orbits in
`Nov(K, H₁(Y_φ; ℤ), N)`. -/
theorem
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta
    [CompactSpace M] (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c := by
  have horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k := fun _ _ _ ↦
    eq_of_iterate_eq_of_existsUnique_iterate (fun k ↦ mk_mem_periodicPts (hd k) (hxd k)) hrep
  have hJ (i : ι) := fun y (_ : y ∈ range (orbitTorus φ (hxd i))) ↦ hJs y
  rw [← configurationCount_range_orbitTorus_circleCrossHom_eq hJs hJV hJtame hxd hd hmin hrep hσc c]
  exact intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta hxd hφ hd hmin horb hJ
    (areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_pos (hσ := hσ) (hσc := hσc)
      hxd hd hmin hJ)
    (finite_setOf_areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_le (hσ := hσ)
      (hσc := hσc) hxd hφ hd hmin horb hJ)
    hE hσn hw K c

include hJs hJV hJtame hφ hd hmin hrep hw in
/-- **Taubes's count vanishes in nonpositive period.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta`,
the weighted count of the configurations of embedded `J`-holomorphic curves in the class `χ c`
vanishes for every nonzero class `c ∈ H₁(Y_φ; ℤ)` of integral time period
(`TauCeti.SmoothMappingTorus.intTimePeriodHom`) at most `0`: the orbit zeta function is `1` plus
classes of period at least `1`. -/
theorem configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos
    [CompactSpace M] (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hc : intTimePeriodHom φ c ≤ 0) (hc₀ : c ≠ 0) :
    configurationCount Disjoint (embeddedCurveClass J) w
      {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) = 0 := by
  classical
  have h :=
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta
      hJs hJV hJtame hxd hφ hd hmin hrep hw hE hσc hσn ℚ c
  -- Every closed orbit has period at least `1`, and `c` has period less than `1`.
  have hmem := mem_periodFiltration.1 (orbitZeta_sub_one_mem_periodFiltration (K := ℚ)
    (N := timePeriodHom φ) (γ := fun i ↦ closedOrbitHomologyClass (hxd i)) one_pos
    (fun i ↦ by simpa using Nat.one_le_iff_ne_zero.2 (hd i).ne')
    fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
      fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) c
    (by rw [← intCast_intTimePeriodHom]; exact_mod_cast hc.trans_lt one_pos)
  rw [coeff_sub, coeff_one] at hmem
  simp only [hc₀, ↓reduceIte, sub_zero] at hmem
  exact_mod_cast h.trans hmem

end Count

/-! ### Pulled-back classes -/

section PoincareDual

-- The cap product is developed over a commutative ring `k`, with the linear structure of
-- `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable [CompactSpace M] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [ChartedSpace F (SmoothMappingTorus φ)]
  [ChartedSpace (ℝ × F) (UnitAddCircle × SmoothMappingTorus φ)]
  (oN : HomologicalOrientation (SmoothMappingTorus φ) F 3) (hN : finrank ℝ F = 3)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [SigmaCompactSpace M] in
/-- **The Poincaré dual of a pulled-back class is a cross class.** For a homological orientation
of the closed three-manifold `Y_φ` and the product orientation of `X_φ = (ℝ / ℤ) × Y_φ`, the
Poincaré dual in `X_φ` of the pullback `pr₂^* ψ` of a class `ψ ∈ H²(Y_φ; ℤ)` is
`-χ (PD_Y(ψ)) = [ℝ / ℤ] × PD_Y(ψ)`. -/
theorem secondPoincareDualEquiv_singularCohomologyMap_snd_eq_neg_circleCrossHom
    (ψ : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    (HomologicalOrientation.prod (by simp)
        ((-AddCircle.orientation 1).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
          oN).secondPoincareDualEquiv (by rw [finrank_prod, hN]; simp) rfl
        (TopCat.singularCohomologyMap (TopCat.ofHom
          (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)))
            2 ψ) =
      -circleCrossHom φ ((TopCat.of (SmoothMappingTorus φ)).singularCapLinearMap ℤ (p := 2)
        (q := 1) rfl (oN.intFundamentalClass hN) ψ) := by
  rw [← Iso.hom_inv_id_apply (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ))
      2) (HomologicalOrientation.secondPoincareDualEquiv _ _ _ _),
    oN.uliftIntHomologyIso_hom_secondPoincareDualEquiv_singularCohomologyMap_snd_addCircle_prod hN]
  -- The cap product lands in `H₁(Y_φ; ℤ)` written through the singular homology functor, which is
  -- the domain of `χ` only up to unfolding, so `circleCrossHom_apply` is used as an equation.
  exact (neg_neg _).symm.trans (congrArg Neg.neg (circleCrossHom_apply _)).symm

variable {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N)
  (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
    torusWeight
      (decide (0 < LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det
          (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0))

include hJs hJV hJtame hφ hd hmin hrep hw in
/-- **Taubes's count in the Poincaré dual of a pulled-back class is a coefficient of the zeta
function.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta`,
give the closed three-manifold `Y_φ` a homological orientation and `X_φ = (ℝ / ℤ) × Y_φ` the
product orientation. Then over any `ℚ`-algebra `K` and for every class `ψ ∈ H²(Y_φ; ℤ)`, torsion
classes included, the weighted count of the configurations of embedded `J`-holomorphic curves in
the class `PD_X(pr₂^* ψ)` is the coefficient at `-PD_Y(ψ)` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)` of the closed orbits in
`Nov(K, H₁(Y_φ; ℤ), N)`. -/
theorem intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta
    (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (ψ : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S}
        ((HomologicalOrientation.prod (by simp)
          ((-AddCircle.orientation 1).toHomologicalOrientation (by simp : finrank ℝ ℝ = 0 + 1))
            oN).secondPoincareDualEquiv (by rw [finrank_prod, hN]; simp) rfl
          (TopCat.singularCohomologyMap (TopCat.ofHom
            (ContinuousMap.snd : C(UnitAddCircle × SmoothMappingTorus φ, SmoothMappingTorus φ)))
              2 ψ)) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff
        (-(TopCat.of (SmoothMappingTorus φ)).singularCapLinearMap ℤ (p := 2) (q := 1) rfl
          (oN.intFundamentalClass hN) ψ) := by
  -- Name `PD_Y(ψ)` as a class of `H₁(Y_φ; ℤ)`, the domain of `χ`: the cap product lands in the
  -- same group written through the singular homology functor, equal to it only up to unfolding.
  obtain ⟨c, hc⟩ : ∃ c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1,
      c = (TopCat.of (SmoothMappingTorus φ)).singularCapLinearMap ℤ (p := 2) (q := 1) rfl
        (oN.intFundamentalClass hN) ψ :=
    ⟨_, rfl⟩
  rw [secondPoincareDualEquiv_singularCohomologyMap_snd_eq_neg_circleCrossHom oN hN, ← hc,
    ← map_neg (circleCrossHom φ)]
  exact
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta
      hJs hJV hJtame hxd hφ hd hmin hrep hw hE hσc hσn K (-c)

end PoincareDual

end TauCeti.SmoothMappingTorus
