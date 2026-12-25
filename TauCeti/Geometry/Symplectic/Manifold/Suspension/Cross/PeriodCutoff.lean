/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.EmbeddedCount
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Dynamics.PeriodicPts.PeriodicPair

/-!
# Taubes's count on a symplectic suspension below a period cutoff

Let `φ` be a diffeomorphism of a surface `M` preserving a closed two-form `σ`, let `Y_φ` be its
mapping torus and let `X_φ = (ℝ / ℤ)_s × Y_φ` carry `Ω = ds ∧ dt + ω_v` and an almost complex
structure `J` of block form everywhere, with vertical restriction tamed by `ω_v`. In
`TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.EmbeddedCount` Taubes's weighted count
`Gr_J(χ c)` of embedded `J`-holomorphic curves in a cross class `χ c = -[ℝ / ℤ] × c`,
`c ∈ H₁(Y_φ; ℤ)`, is computed when `φ` is nondegenerate at every period: it is the coefficient at
`c` of the orbit zeta function of `φ`. The Hamiltonian perturbations that make the periodic
points of a degenerate map nondegenerate do so up to a prescribed period `T`, beyond which the
periodic points may stay degenerate and even infinite in number. This file proves the same
identity for maps nondegenerate only up to period `T`, at every class of time period at most `T`.

**Only the orbits of period at most `T` count.** A configuration of embedded curves in the class
`χ c` consists of orbit tori `(ℝ / ℤ) × γ` over closed orbits `γ`, and the area of such a torus is
the least period of `γ`, while the area of `χ c` is the time period `N(c) = ∫_c dt`. So the count
in `χ c` only involves orbits of least period at most `N(c)`: if `N(c) ≤ T`, it is the count of the
orbit tori of any periodic points `x i` meeting every periodic orbit of least period at most `T`
(`TauCeti.SmoothMappingTorus.`
`configurationCount_range_orbitTorus_circleCrossHom_eq_of_timePeriodHom_le`). This uses no
nondegeneracy.

**The count below the cutoff is the zeta function.** Let `M` be compact and `σ` nondegenerate, let
`φ` be nondegenerate up to period `T`, and let finitely many points `x i` on distinct periodic
orbits meet every periodic orbit of least period at most `T`; such a family exists, since the
periodic points of period at most `T` are isolated, hence finite in number
(`TauCeti.IsNondegenerateUpToPeriod.finite_ptsOfPeriod`). Let each orbit torus carry the
four-twist weights of the label read off from its linearized return map
`D i = d(φ^[d i])_(x i)`. Then over every `ℚ`-algebra `K`, for every class `c ∈ H₁(Y_φ; ℤ)` of time
period at most `T`, torsion classes included, Taubes's count of all embedded `J`-holomorphic curves
in the class `χ c` is the coefficient at `c` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)` of the `x i`
(`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_`
`circleCrossHom_eq_coeff_orbitZeta_of_le`).
It combines the reduction above with the same identity for the count of the orbit tori of the
`x i` alone
(`TauCeti.SmoothMappingTorus.intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_le`
in `TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Zeta`), which rests on the fact that
the count series of finitely many orbit tori is, with no nondegeneracy, the image under `χ` of
the product of their local series at the classes of the closed orbits
(`TauCeti.SmoothMappingTorus.`
`configurationCountSeries_range_orbitTorus_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries`).
The algebraic input is the agreement below the cutoff of the orbit-torus series labelled by the
return maps with the orbit zeta function,
`orbitZeta_closedOrbitHomologyClass_sub_mapRingHom_tprod_fixedPointDerivative_mem_periodFiltration`
in `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ClosedOrbit`.
Below the cutoff the labels need no control of the double covers: an orbit whose double cover is
degenerate has least period above `T / 2`, so only its own coefficient, which does not see the
twist, enters a class of period at most `T`.

For a homological orientation of `Y_φ` and the product orientation of `X_φ`, the Poincaré dual of
a class `pr₂^* ψ` pulled back from `Y_φ` is `-χ (PD_Y(ψ))`, so the same holds for Taubes's count in
the class `PD_X(pr₂^* ψ)` of a pulled-back label whose dual `-PD_Y(ψ)` has time period at most `T`
(`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta_of_le`).

As in `TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.EmbeddedCount`, the labels of the
orbit tori are those that their return maps prescribe; their comparison with the determinant signs
of the twisted normal operators is
`TauCeti.SmoothMappingTorus.embeddedTorusLabel_range_orbitTorus_of_block` when the vertical
restriction of `J` does not depend on `s` along the orbit torus, and is not done otherwise.

## Main results

* `TauCeti.SmoothMappingTorus.`
  `configurationCount_range_orbitTorus_circleCrossHom_eq_of_timePeriodHom_le`: below the period
  cutoff, Taubes's count in the class `χ c` is the count of the orbit tori of the orbits of least
  period at most the cutoff.
* `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_isEmbeddedPseudoholomorphicImage_`
  `circleCrossHom_eq_coeff_orbitZeta_of_le`:
  for a map nondegenerate up to period `T`, Taubes's count in the class `χ c` with `N(c) ≤ T` is
  the coefficient at `c` of the orbit zeta function.
* `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_orbitZeta_of_existsUnique_`
  `of_le`: the same for one point on each periodic orbit, possibly infinitely many, keeping the
  orbits of period at most `T`.
* `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta_of_le`: the same for the
  Poincaré duals of pulled-back classes.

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
  {T : ℕ} {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
  (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hcov : ∀ y ∈ periodicPts φ, minimalPeriod φ y ≤ T → ∃ i, ∃ j, (⇑φ)^[j] (x i) = y)

include hJs hJV hJtame hd hcov in
/-- **Below a period cutoff, Taubes's count only sees the orbits of period at most the cutoff.**
Let `J` be an almost complex structure on `X_φ = (ℝ / ℤ) × Y_φ` of block form everywhere with
vertical restriction tamed by `ω_v`, and let `x i` be points of periods `d i > 0` such that
every periodic point of `φ` of least period at most `T` lies on the orbit of some `x i`. Then for
every class `c ∈ H₁(Y_φ; ℤ)` of time period at most `T` and all weights `w`, Taubes's weighted
count of the configurations of embedded `J`-holomorphic curves in the class `χ c = -[ℝ / ℤ] × c` is
the weighted count of the configurations of the orbit tori of the `x i` in that class. No
nondegeneracy of `φ` is needed: the orbit tori of the other orbits have area above `T`. -/
theorem configurationCount_range_orbitTorus_circleCrossHom_eq_of_timePeriodHom_le
    {R : Type*} [CommSemiring R] {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → R}
    (hσc : σ.IsClosed) {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hc : timePeriodHom φ c ≤ T) :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ c) =
      configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) := by
  -- Index the orbit tori of all periodic orbits by all periodic points, each with its least
  -- period; Taubes's count is the count of these orbit tori.
  have hxd' (y : periodicPts φ) : IsPeriodicPt φ (minimalPeriod φ y) y :=
    isPeriodicPt_minimalPeriod φ y
  have hd' (y : periodicPts φ) : 0 < minimalPeriod φ y :=
    minimalPeriod_pos_of_mem_periodicPts y.property
  rw [← configurationCount_range_orbitTorus_eq hJs hJV hJtame hxd' hd' (fun _ ↦ rfl)
    (fun y hy ↦ ⟨⟨y, hy⟩, 0, rfl⟩) (closedFormHomologyPeriod_verticalForm_circleCrossHom hσ hσc c)]
  -- Discard the orbit tori of area above `N(c)`: those of the orbits of least period above `T`.
  refine configurationCount_eq_of_area_lt
    (fun S hS ↦ (areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus_pos (hσ := hσ)
      (hσc := hσc) hxd' hd' (fun _ ↦ rfl) (fun _ q _ ↦ hJs q) S hS).le) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    have : Fact (0 < (minimalPeriod φ (x i) : ℝ)) :=
      ⟨Nat.cast_pos.2 (minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts (hd i) (hxd i)))⟩
    exact ⟨⟨x i, mk_mem_periodicPts (hd i) (hxd i)⟩,
      (range_orbitTorus_eq_iff (hxd' _) (hxd i)).2 ⟨0, rfl⟩⟩
  · rintro _ ⟨y, rfl⟩ hy
    rw [areaHom_suspensionClosedForm_circleCrossHom,
      areaHom_suspensionClosedForm_embeddedCurveClass_range_orbitTorus (hxd' y) (hd' y) rfl
        (fun q _ ↦ hJs q)]
    by_contra! hle
    obtain ⟨i, j, hj⟩ := hcov y y.property (by exact_mod_cast hle.trans hc)
    have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
    exact hy ⟨i, (range_orbitTorus_eq_iff (hxd i) (hxd' y)).2 ⟨j, hj⟩⟩

/-! ### The count below the cutoff -/

section Finite

variable [Finite ι] (horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k)
  {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
    torusWeight
      (decide (0 < LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det
          (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0))

variable [CompactSpace M] (hφT : IsNondegenerateUpToPeriod I φ T)

include hJs hJV hJtame hd hmin hcov horb hφT hw in
/-- **Below a period cutoff, Taubes's count in the class `χ c` is a coefficient of the zeta
function.** Let `φ` be a diffeomorphism of a compact surface preserving a closed nondegenerate
two-form `σ`, nondegenerate up to period `T`, and let `J` be an almost complex structure on
`X_φ = (ℝ / ℤ) × Y_φ` of block form everywhere with vertical restriction tamed by `ω_v`. Let `x i`,
for `i` in a finite type, be points of least periods `d i > 0` on distinct periodic orbits, meeting
every periodic orbit of least period at most `T`, and let the orbit torus of each `x i` carry the
four-twist weights of the label read off from its linearized return map `D i = d(φ^[d i])_(x i)`,
the other embedded images carrying arbitrary weights. Then over any `ℚ`-algebra `K` and for every
class `c ∈ H₁(Y_φ; ℤ)` of time period at most `T`, torsion classes included, the weighted count of
the configurations of embedded `J`-holomorphic curves in the class `χ c = -[ℝ / ℤ] × c` is the
coefficient at `c` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)` of the `x i` in
`Nov(K, H₁(Y_φ; ℤ), N)`. Periodic points of period above `T` may be degenerate. -/
theorem
intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le
    (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (K : Type*) [CommRing K] [Algebra ℚ K]
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hc : timePeriodHom φ c ≤ T) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c := by
  rw [← configurationCount_range_orbitTorus_circleCrossHom_eq_of_timePeriodHom_le hJs hJV hJtame
    hxd hd hcov hσc hc]
  exact intCast_configurationCount_circleCrossHom_eq_coeff_orbitZeta_of_le hσ hxd hd hmin horb
    (fun _ y _ ↦ hJs y) hφT hE hσc hσn hw K hc

/-! ### Pulled-back classes -/

section PoincareDual

-- The cap product is developed over a commutative ring `k`, with the linear structure of
-- `ModuleCat k`; for `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead.
attribute [local instance 1100] ModuleCat.instLinear

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F (SmoothMappingTorus φ)]
  [ChartedSpace (ℝ × F) (UnitAddCircle × SmoothMappingTorus φ)]
  (oN : HomologicalOrientation (SmoothMappingTorus φ) F 3) (hN : finrank ℝ F = 3)

include hJs hJV hJtame hd hmin hcov horb hφT hw in
/-- **Below a period cutoff, Taubes's count in the Poincaré dual of a pulled-back class is a
coefficient of the zeta function.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_`
`circleCrossHom_eq_coeff_orbitZeta_of_le`,
give the closed three-manifold `Y_φ` a homological orientation and `X_φ = (ℝ / ℤ) × Y_φ` the
product orientation. Then over any `ℚ`-algebra `K` and for every class `ψ ∈ H²(Y_φ; ℤ)` whose dual
`-PD_Y(ψ)` has time period at most `T`, torsion classes included, the weighted count of the
configurations of embedded `J`-holomorphic curves in the class `PD_X(pr₂^* ψ)` is the coefficient
at `-PD_Y(ψ)` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)` of the `x i` in
`Nov(K, H₁(Y_φ; ℤ), N)`. -/
theorem intCast_configurationCount_secondPoincareDualEquiv_eq_coeff_orbitZeta_of_le
    (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
    (K : Type*) [CommRing K] [Algebra ℚ K]
    {ψ : (TopCat.of (SmoothMappingTorus φ)).singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
      (𝟙_ (ModuleCat.{0} ℤ)) 2}
    (hψ : timePeriodHom φ (-(TopCat.of (SmoothMappingTorus φ)).singularCapLinearMap ℤ (p := 2)
      (q := 1) rfl (oN.intFundamentalClass hN) ψ) ≤ T) :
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
  rw [← hc] at hψ
  exact
 intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le
      hJs hJV hJtame hxd hd hmin hcov horb hw hφT hE hσc hσn K hψ

end PoincareDual

end Finite

/-! ### The count for one point on each periodic orbit -/

include hJs hJV hJtame hd hmin in
/-- **Below a period cutoff, Taubes's count in the class `χ c` is a coefficient of the zeta
function of the orbits below the cutoff.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_`
`circleCrossHom_eq_coeff_orbitZeta_of_le`,
let the `x i` now be one point on each periodic orbit of `φ`, possibly infinitely many, with only
the orbit tori of those with `d i ≤ T` carrying the four-twist weights of their labels. Then for
every class `c ∈ H₁(Y_φ; ℤ)` of time period at most `T`, the weighted count of the configurations
of embedded `J`-holomorphic curves in the class `χ c` is the coefficient at `c` of the orbit zeta
function of the finitely many `x i` with `d i ≤ T`. -/
theorem
intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_orbitZeta_of_existsUnique_of_le
    [CompactSpace M] (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
    {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
    (hw : ∀ i, d i ≤ T → w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (hφT : IsNondegenerateUpToPeriod I φ T) (hE : Module.finrank ℝ E = 2) (hσc : σ.IsClosed)
    (hσn : σ.IsNondegenerate) (K : Type*) [CommRing K] [Algebra ℚ K]
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hc : timePeriodHom φ c ≤ T) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom φ c) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i : {i // d i ≤ T} ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c := by
  have hper (i : ι) : x i ∈ periodicPts φ := mk_mem_periodicPts (hd i) (hxd i)
  -- The orbits of period at most `T` are finitely many.
  have : Finite {i // d i ≤ T} := (finite_setOf_le_of_finite_ptsOfPeriod
    (fun _ hm hmT ↦ hφT.finite_ptsOfPeriod φ.continuous hm hmT)
    (injective_of_existsUnique_iterate hper hrep) hxd hd).to_subtype
  -- Every periodic point of least period at most `T` lies on the orbit of some `x i`, whose least
  -- period is that of the point.
  have hcov (y : M) (hy : y ∈ periodicPts φ) (hyT : minimalPeriod φ y ≤ T) :
      ∃ i : {i // d i ≤ T}, ∃ j, (⇑φ)^[j] (x i) = y := by
    obtain ⟨i, ⟨j, hj⟩, -⟩ := hrep y hy
    refine ⟨⟨i, ?_⟩, j, hj⟩
    rwa [← hmin i, ← minimalPeriod_apply_iterate (hper i) j, hj]
  exact
 intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le
      hJs hJV hJtame (fun i : {i // d i ≤ T} ↦ hxd i) (fun i ↦ hd i) (fun i ↦ hmin i) hcov
      (fun i k j h ↦ Subtype.ext (eq_of_iterate_eq_of_existsUnique_iterate hper hrep h))
      (fun i ↦ hw i i.property) hφT hE hσc hσn K hc

end TauCeti.SmoothMappingTorus
