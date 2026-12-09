/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ClosedOrbit
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.OrbitTorusCount
import TauCeti.AlgebraicTopology.Singular.Kunneth.AddCircle

/-!
# The orbit-torus count of a symplectic suspension as the image of the zeta function of `H₁`

Let `φ` be a diffeomorphism of a surface `M` preserving a closed two-form `σ`, let `Y_φ` be its
mapping torus and let `X_φ = (ℝ / ℤ)_s × Y_φ` carry `Ω = ds ∧ dt + ω_v`. Two Novikov completions
carry the series of Taubes's count on `X_φ`:

* the weighted counts `Gr(A)` of the configurations of embedded orbit tori, for
  `A ∈ H₂(X_φ; ℤ)`, are collected in `Nov(ℤ, H₂(X_φ; ℤ), area)`, along the area `A ↦ -⟨[Ω], A⟩`
  (`TauCeti.SmoothMappingTorus.suspensionAreaHom`), where they form the product of the local
  multiplicity series of the orbit tori
  (`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_eulerProduct`);
* the orbit zeta function of `φ`, with the classes `[γ] ∈ H₁(Y_φ; ℤ)` of its closed orbits, lives
  in `Nov(K, H₁(Y_φ; ℤ), N)`, along the time period `N(c) = ∫_c dt`
  (`TauCeti.SmoothMappingTorus.timePeriodHom`), where it is the product of the same local series
  substituted at `t = e^[γ]` (`SmoothMappingTorus.`
  `orbitZeta_closedOrbitHomologyClass_eq_mapRingHom_tprod_fixedPointDerivative`).

This file constructs the map of exponents between them and shows that it carries the second
series to the first.

**The cross map.** The cross product with the circuit class of the circle gives the additive map
(`TauCeti.SmoothMappingTorus.circleCrossHom`)

`χ : H₁(Y_φ; ℤ) → H₂(X_φ; ℤ)`,  `c ↦ -[ℝ / ℤ] × c`.

The sign is that of the complex orientation of the orbit tori: the embedded pseudoholomorphic
orbit torus `(ℝ / ℤ) × γ` over a closed orbit `γ` of least period has class `χ [γ]`
(`TauCeti.SmoothMappingTorus.circleCrossHom_closedOrbitHomologyClass`), since its class is minus
the class `[ℝ / ℤ] × [γ]` of the parametrized torus
(`TauCeti.SmoothMappingTorus.uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus`).

**Areas are time periods.** The area of `χ c` is the time period of `c`
(`TauCeti.SmoothMappingTorus.suspensionAreaHom_circleCrossHom`): the vertical form `ω_v` has zero
period on the cross summand, and the period of `ds ∧ dt` on `[ℝ / ℤ] × c` is `N(c)`
(`closedFormHomologyPeriod_wedgeTimeForm_singularHomologyCrossBilinear_fundamentalClass`). So
`χ` is compatible with the two period homomorphisms, and pushing forward along it is a continuous
ring map `Nov(K, H₁(Y_φ; ℤ), N) → Nov(K, H₂(X_φ; ℤ), area)` (`TauCeti.NovikovSeries.mapRingHom`).

**The count.** Let `x i` be points on distinct periodic orbits of `φ`, of least periods `d i`, and
let each orbit torus carry the four-twist weights of the label read off from its linearized return
map `D i = d(φ^[d i])_(x i)`. When `M` is a surface, `σ` is nondegenerate and `φ` is nondegenerate
up to every period, the generating series `∑_A Gr(A) e^A` of the counts of the configurations of
these orbit tori is the image under `χ` of the integral Euler product of the closed orbits in
`Nov(ℤ, H₁(Y_φ; ℤ), N)`
(`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct`),
and over a `ℚ`-algebra `K` the image under `χ` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)`
(`SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta`).
When the `x i` are one point on each periodic orbit and `M` is compact, this is the image under
`χ` of `exp (∑_{n > 0} ∑_{φ^[n] y = y} sgn det (1 - d(φ^[n])_y) / n · e^[γ_(y, n)])`, a sum over
the fixed points of the iterates of `φ`
(`SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_exp`).
In this form the series of the count of `X_φ` is the pushforward along `χ` of a series indexed by
the classes of `H₁(Y_φ; ℤ)`, torsion included, as the zeta function of `φ` is.

**The count of each class.** The cross map is injective, torsion classes included
(`TauCeti.SmoothMappingTorus.circleCrossHom_injective`), by the Künneth splitting of the homology
of `(ℝ / ℤ) × Y_φ`. So these identities of series are identities of the individual counts: for
every `c ∈ H₁(Y_φ; ℤ)` the count `Gr(χ c)` is the coefficient at `c` of the integral Euler product
(`SmoothMappingTorus.`
`configurationCount_range_orbitTorus_circleCrossHom_eq_coeff_eulerProduct`) and of the orbit zeta
function (`SmoothMappingTorus.`
`intCast_configurationCount_range_orbitTorus_circleCrossHom_eq_coeff_orbitZeta`). Every
configuration of orbit tori has its class in the image of `χ`, so the count vanishes at every
other class of `H₂(X_φ; ℤ)` (`SmoothMappingTorus.`
`configurationCount_range_orbitTorus_eq_zero_of_notMem_range_circleCrossHom`). The comparison of
the labels of the orbit tori with the determinant signs of their twisted normal operators is not
treated here.

## Main definitions

* `TauCeti.SmoothMappingTorus.circleCrossHom`: the cross map `c ↦ -[ℝ / ℤ] × c` from
  `H₁(Y_φ; ℤ)` to `H₂((ℝ / ℤ) × Y_φ; ℤ)`.

## Main results

* `TauCeti.SmoothMappingTorus.suspensionAreaHom_circleCrossHom`: the area of `χ c` is the time
  period of `c`.
* `TauCeti.SmoothMappingTorus.circleCrossHom_injective`: the cross map is injective.
* `TauCeti.SmoothMappingTorus.circleCrossHom_closedOrbitHomologyClass`: `χ` sends the class of a
  closed orbit of least period to the class of its embedded orbit torus.
* `TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct`:
  the count of the orbit tori is the image of the integral Euler product of the closed orbits.
* `SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta`,
  `SmoothMappingTorus.mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_exp`: it is
  the image of the orbit zeta function of `φ`, and of the exponential of the signed fixed points of
  its iterates.
* `TauCeti.SmoothMappingTorus.`
  `configurationCount_range_orbitTorus_eq_zero_of_notMem_range_circleCrossHom`: the count vanishes
  outside the image of the cross map.
* `SmoothMappingTorus.configurationCount_range_orbitTorus_circleCrossHom_eq_coeff_eulerProduct`,
  `SmoothMappingTorus.`
  `intCast_configurationCount_range_orbitTorus_circleCrossHom_eq_coeff_orbitZeta`:
  the count in the class `χ c` is the coefficient at `c` of the Euler product and of the orbit zeta
  function.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158 (the tori of the periodic orbits of a surface map and the zeta function).
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and
  Seiberg–Witten invariants of 3-manifolds*, Topology 38 (1999), 861--888 (the zeta function
  indexed by `H₁` of a mapping torus).
-/

public section

open Filter Function Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}

/-! ### The cross map -/

variable (φ) in
/-- The **cross map** `χ : H₁(Y_φ; ℤ) → H₂((ℝ / ℤ) × Y_φ; ℤ)`, `c ↦ -[ℝ / ℤ] × c`: minus the cross
product with the circuit class of the circle, read with coefficients `ℤ`. The sign makes `χ` send
the class of a closed orbit of least period to the class of its embedded pseudoholomorphic orbit
torus (`TauCeti.SmoothMappingTorus.circleCrossHom_closedOrbitHomologyClass`). -/
noncomputable def circleCrossHom :
    ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 →+
      secondHomology (UnitAddCircle × SmoothMappingTorus φ) :=
  -(((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).inv.hom
      |>.toAddMonoidHom).comp
    (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
      (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1)).toAddMonoidHom)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- The cross map is minus the cross product with the circuit class of the circle. -/
theorem circleCrossHom_apply
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    circleCrossHom φ c =
      -(uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).inv.hom
        (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
          (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1) c) :=
  (rfl)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- Read with integer coefficients, `χ c` is `-[ℝ / ℤ] × c`. -/
@[simp]
theorem uliftIntHomologyIso_hom_circleCrossHom
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom
        (circleCrossHom φ c) =
      -TopCat.singularHomologyCrossBilinear ℤ (TopCat.of UnitAddCircle)
        (TopCat.of (SmoothMappingTorus φ)) 1 1 2 rfl (AddCircle.fundamentalClass 1) c := by
  rw [circleCrossHom_apply, map_neg]
  exact congrArg Neg.neg (CategoryTheory.Iso.inv_hom_id_apply _ _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
/-- **The cross map is injective**, torsion classes included: a class `c ∈ H₁(Y_φ; ℤ)` is
determined by `χ c`, by the Künneth splitting of the homology of `(ℝ / ℤ) × Y_φ`
(`TopCat.injective_singularHomologyCrossBilinear_addCircleFundamentalClass`). -/
theorem circleCrossHom_injective : Injective (circleCrossHom φ) := by
  intro c c' h
  have h' := congrArg
    (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom h
  rw [uliftIntHomologyIso_hom_circleCrossHom, uliftIntHomologyIso_hom_circleCrossHom] at h'
  exact TopCat.injective_singularHomologyCrossBilinear_addCircleFundamentalClass
    (p := 1) (SmoothMappingTorus φ) 1 (neg_injective h')

/-- **The area of `χ c` is the time period of `c`.** For a class `c ∈ H₁(Y_φ; ℤ)`, the area
`-⟨[Ω], χ c⟩` of `χ c = -[ℝ / ℤ] × c` is the time period `N(c) = ∫_c dt`. -/
@[simp]
theorem suspensionAreaHom_circleCrossHom (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (hσc : σ.IsClosed)
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    suspensionAreaHom hσ hσc (circleCrossHom φ c) = timePeriodHom φ c := by
  rw [suspensionAreaHom_apply, uliftIntHomologyIso_hom_circleCrossHom, map_neg, neg_neg,
    closedFormHomologyPeriod_suspensionClosedForm_singularHomologyCrossBilinear_fundamentalClass]

/-- The cross map carries the time period to the area, so it induces maps of Novikov series. -/
theorem exists_period_rescale_circleCrossHom (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ)
    (hσc : σ.IsClosed) :
    ∃ c > 0, ∀ h, suspensionAreaHom hσ hσc (circleCrossHom φ h) = c * timePeriodHom φ h :=
  ⟨1, one_pos, fun h ↦ by rw [suspensionAreaHom_circleCrossHom, one_mul]⟩

/-! ### The classes of the orbit tori -/

variable {hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ} {hσc : σ.IsClosed}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus φ)}

omit [SigmaCompactSpace M] in
/-- **The cross map sends a closed orbit to its embedded orbit torus.** Let `x` be a periodic point
of `φ` of least period `d > 0`, and `J` an almost complex structure on `(ℝ / ℤ) × Y_φ` sending
`∂_s` to the suspension vector field `T` along the orbit torus of `x`. Then `χ` sends the class
`[γ_x]` of the closed orbit of `x` to the class of the embedded `J`-holomorphic image
`(ℝ / ℤ) × γ_x`. -/
theorem circleCrossHom_closedOrbitHomologyClass [I.Boundaryless] {d : ℕ} {x : M}
    (hx : IsPeriodicPt φ d x) (hd : 0 < d) (hmin : minimalPeriod φ x = d)
    (hJ : ∀ y ∈ range (orbitTorus φ hx),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    circleCrossHom φ (closedOrbitHomologyClass hx) =
      embeddedCurveClass J (range (orbitTorus φ hx)) := by
  have : Fact (0 < (d : ℝ)) := ⟨Nat.cast_pos.2 hd⟩
  rw [← CategoryTheory.Iso.hom_inv_id_apply
      (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2)
      (embeddedCurveClass J (range (orbitTorus φ hx))),
    uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus hx hmin hJ, circleCrossHom_apply,
    ← orbitTorusHomologyClass_def]
  exact (map_neg _ _).symm

omit [SigmaCompactSpace M] in
/-- **The orbit tori count nothing outside the cross classes.** Let `x i` be periodic points of
`φ`, of periods `d i > 0`, and `J` send `∂_s` to the suspension vector field `T` along their
orbit tori. Every configuration of these orbit tori has its class in the image of the cross map
`χ : H₁(Y_φ; ℤ) → H₂((ℝ / ℤ) × Y_φ; ℤ)`, so for any weights the count vanishes at every class
`A` outside that image. -/
theorem configurationCount_range_orbitTorus_eq_zero_of_notMem_range_circleCrossHom
    [I.Boundaryless] {R ι : Type*} [CommSemiring R] {x : ι → M} {d : ι → ℕ}
    (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hJ : ∀ i, ∀ y ∈ range (orbitTorus φ (hxd i)),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2))
    (w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → R)
    {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
    (hA : A ∉ range (circleCrossHom φ)) :
    configurationCount Disjoint (embeddedCurveClass J) w
      (range fun i ↦ range (orbitTorus φ (hxd i))) A = 0 := by
  refine configurationCount_eq_zero_of_notMem_closure fun hA' ↦
    hA (AddSubmonoid.closure_le (S := AddMonoidHom.mrange (circleCrossHom φ)) |>.2 ?_ hA')
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  -- The orbit torus of `x i` has the image of the embedded orbit torus of least period.
  have hmin := (hxd i).minimalPeriod_pos (hd i)
  have hx := isPeriodicPt_minimalPeriod φ (x i)
  have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
  have : Fact (0 < (minimalPeriod φ (x i) : ℝ)) := ⟨Nat.cast_pos.2 hmin⟩
  have hrange : range (orbitTorus φ (hxd i)) = range (orbitTorus φ hx) :=
    (range_orbitTorus_eq_iff (hxd i) hx).2 ⟨0, rfl⟩
  have hJi := hJ i
  rw [hrange] at hJi
  exact ⟨_, (circleCrossHom_closedOrbitHomologyClass hx hmin rfl hJi).trans
    (congrArg (embeddedCurveClass J) hrange.symm)⟩

/-! ### The count of the orbit tori -/

section Count

variable {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
  (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k)
  (hJ : ∀ i, ∀ y ∈ range (orbitTorus φ (hxd i)),
    J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2))
  {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hpos : ∀ S ∈ range fun i ↦ range (orbitTorus φ (hxd i)),
    0 < suspensionAreaHom hσ hσc (embeddedCurveClass J S))
  (hfin : ∀ C : ℝ, {S ∈ range fun i ↦ range (orbitTorus φ (hxd i)) |
    suspensionAreaHom hσ hσc (embeddedCurveClass J S) ≤ C}.Finite)

include hd horb hmin hJ hfin in
/-- When only finitely many orbit tori have area below each bound, the time periods of their
closed orbits tend to infinity. -/
private theorem tendsto_timePeriodHom_closedOrbitHomologyClass_of_finite [I.Boundaryless] :
    Tendsto (fun i ↦ timePeriodHom φ (closedOrbitHomologyClass (hxd i))) cofinite atTop := by
  refine (tendsto_suspensionAreaHom_embeddedCurveClass_range_orbitTorus hxd hd horb hfin).congr
    fun i ↦ ?_
  rw [← circleCrossHom_closedOrbitHomologyClass (hxd i) (hd i) (hmin i) (hJ i),
    suspensionAreaHom_circleCrossHom]

include hφ hd hmin horb hJ in
/-- **The count of the orbit tori is the image of the Euler product of the closed orbits.** Let `φ`
be a diffeomorphism of a surface preserving a closed nondegenerate two-form `σ`, nondegenerate up to
every period, and let `x i` be points on distinct periodic orbits, of least periods `d i > 0`, with
linearized return maps `D i = d(φ^[d i])_(x i)`. Let each orbit torus carry the four-twist weights
of the label read off from `D i`, and `J` send `∂_s` to `T` along the orbit tori. Then the
generating series `∑_A Gr(A) e^A` of the weighted counts of the configurations of these orbit
tori, in `Nov(ℤ, H₂(X_φ; ℤ), area)`, is the image under the cross map `χ` of the Euler product
`∏ᵢ (1 - σ' i e^[γ_(x i)]) ^ (-(ε i σ' i))` of the closed orbits in `Nov(ℤ, H₁(Y_φ; ℤ), N)`, with
`ε i = sgn det (1 - D i)` and `σ' i = -1` if `det (1 + D i) < 0`, `σ' i = 1` otherwise. -/
theorem configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct [I.Boundaryless]
    (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0)) :
    configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin =
      mapRingHom (RingHom.id ℤ) (circleCrossHom φ) (exists_period_rescale_circleCrossHom hσ hσc)
        (eulerProduct (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
          (fun i ↦ if LinearMap.det
              (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
            then -1 else 1)
          (fun i ↦ -(SignType.sign (LinearMap.det
              (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)) *
            if LinearMap.det
                (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
              then -1 else 1))) := by
  rw [configurationCountSeries_range_orbitTorus_eq_eulerProduct hxd hφ hd horb hpos hfin hE hσn hw,
    mapRingHom_eulerProduct _ _ _
      (fun i ↦ by
        rw [circleCrossHom_closedOrbitHomologyClass (hxd i) (hd i) (hmin i) (hJ i)]
        exact hpos _ ⟨i, rfl⟩)
      (tendsto_timePeriodHom_closedOrbitHomologyClass_of_finite hxd hd hmin horb hJ hfin)]
  -- The two Euler products differ only in how the classes of the orbit tori are written.
  congr 1
  funext i
  exact (circleCrossHom_closedOrbitHomologyClass (hxd i) (hd i) (hmin i) (hJ i)).symm

include hφ hd hmin horb hJ in
/-- **The count of the orbit tori is the image of the orbit zeta function.** Under the hypotheses
of
`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct`,
over any `ℚ`-algebra `K` the generating series `∑_A Gr(A) e^A` of the weighted counts of the
configurations of the orbit tori is the image under the cross map `χ` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)` of the closed orbits
in `Nov(K, H₁(Y_φ; ℤ), N)`. -/
theorem mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta
    [I.Boundaryless] (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (K : Type*) [CommRing K] [Algebra ℚ K] :
    mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩
        (configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin) =
      mapRingHom (RingHom.id K) (circleCrossHom φ) (exists_period_rescale_circleCrossHom hσ hσc)
        (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) := by
  rw [← orbitZeta_eq_mapRingHom_configurationCountSeries_range_orbitTorus hxd hφ hd horb hpos
      hfin hE hσn hw K,
    mapRingHom_orbitZeta _ _ _ (fun i ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
      (tendsto_timePeriodHom_closedOrbitHomologyClass_of_finite hxd hd hmin horb hJ hfin)]
  congr 1
  funext i
  exact (circleCrossHom_closedOrbitHomologyClass (hxd i) (hd i) (hmin i) (hJ i)).symm

include hφ hd hmin hJ in
/-- **The count of the orbit tori as the image of a sum over fixed points.** Let `φ` be a
diffeomorphism of a compact surface preserving a closed nondegenerate two-form `σ`, nondegenerate up
to every period, and let `x i` be points of least periods `d i > 0` such that every periodic point
of `φ` lies on the orbit of exactly one `x i`. Let each orbit torus carry the four-twist weights of
the label read off from its linearized return map, and `J` send `∂_s` to `T` along the orbit tori.
Then over any `ℚ`-algebra `K` the generating series `∑_A Gr(A) e^A` of the weighted counts of the
configurations of the orbit tori is the image under the cross map `χ` of
`exp (∑_{n > 0} ∑_{φ^[n] y = y} sgn det (1 - d(φ^[n])_y) / n · e^[γ_(y, n)])` in
`Nov(K, H₁(Y_φ; ℤ), N)`. -/
theorem mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_exp [CompactSpace M]
    [I.Boundaryless] (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
    (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (K : Type*) [CommRing K] [Algebra ℚ K] :
    mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩
        (configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin) =
      mapRingHom (RingHom.id K) (circleCrossHom φ) (exists_period_rescale_circleCrossHom hσ hσc)
        (NormedSpace.exp (∑' q : {q : ℕ × M // 0 < q.1 ∧ IsPeriodicPt φ q.1 q.2},
          (single (closedOrbitHomologyClass q.property.2) (algebraMap ℚ K
            ((SignType.sign (LinearMap.det (LinearMap.id -
              fixedPointDerivative I (⇑φ)^[q.val.1] ⟨q.val.2, q.property.2.eq⟩)) : ℤ) / q.val.1)) :
            NovikovSeries K _ (timePeriodHom φ)))) := by
  -- Distinct `x i` lie on distinct orbits, since each periodic point lies on exactly one of them.
  have horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k := fun i k j h ↦
    (hrep (x k) (mk_mem_periodicPts (hd k) (hxd k))).unique ⟨j, h⟩ ⟨0, rfl⟩
  rw [mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta hxd hφ hd hmin
      horb hJ hpos hfin hE hσn hw K,
    orbitZeta_eq_exp_tsum_single_sign_det_div
      (finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hφ φ.continuous) hxd hd hmin hrep K]

/-! ### The count of each class of `H₁(Y_φ; ℤ)` -/

include hφ hd hmin horb hJ hpos hfin in
/-- **The count of the orbit tori in each class is a coefficient of the Euler product.** Under the
hypotheses of
`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct`,
the weighted count `Gr(χ c)` of the configurations of the orbit tori in the class
`χ c = -[ℝ / ℤ] × c` is, for every `c ∈ H₁(Y_φ; ℤ)`, torsion classes included, the coefficient at
`c` of the integral Euler product `∏ᵢ (1 - σ' i e^[γ_(x i)]) ^ (-(ε i σ' i))` of the closed orbits,
with `ε i = sgn det (1 - D i)` and `σ' i = -1` if `det (1 + D i) < 0`, `σ' i = 1` otherwise. -/
theorem configurationCount_range_orbitTorus_circleCrossHom_eq_coeff_eulerProduct
    [I.Boundaryless] (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ c) =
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
  rw [← coeff_configurationCountSeries (hpos := hpos) (hfin := hfin),
    configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct hxd hφ hd hmin horb hJ hpos
      hfin hE hσn hw, mapRingHom_apply, coeff_map_of_injective _ _ _ circleCrossHom_injective,
    RingHom.toAddMonoidHom_id, AddMonoidHom.id_apply]

include hφ hd hmin horb hJ hpos hfin in
/-- **The count of the orbit tori in each class is a coefficient of the orbit zeta function.**
Under the hypotheses of
`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_mapRingHom_eulerProduct`,
over any `ℚ`-algebra `K` the weighted count `Gr(χ c)` of the configurations of the orbit tori in
the class `χ c = -[ℝ / ℤ] × c` is, for every `c ∈ H₁(Y_φ; ℤ)`, torsion classes included, the
coefficient at `c` of the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [γ_(x i)]) / n)` of the closed orbits.
Outside the image of `χ` the count vanishes
(`TauCeti.SmoothMappingTorus.`
`configurationCount_range_orbitTorus_eq_zero_of_notMem_range_circleCrossHom`). -/
theorem intCast_configurationCount_range_orbitTorus_circleCrossHom_eq_coeff_orbitZeta
    [I.Boundaryless] (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (K : Type*) [CommRing K] [Algebra ℚ K]
    (c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        (range fun i ↦ range (orbitTorus φ (hxd i))) (circleCrossHom φ c) : ℤ) : K) =
      (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff c := by
  have h := congrArg (coeff · (circleCrossHom φ c))
    (mapRingHom_configurationCountSeries_range_orbitTorus_eq_mapRingHom_orbitZeta hxd hφ hd hmin
      horb hJ hpos hfin hE hσn hw K)
  simp only [mapRingHom_apply] at h
  rwa [coeff_map_of_injective _ _ _ circleCrossHom_injective, coeff_map_id_right,
    coeff_configurationCountSeries] at h

end Count

end TauCeti.SmoothMappingTorus
