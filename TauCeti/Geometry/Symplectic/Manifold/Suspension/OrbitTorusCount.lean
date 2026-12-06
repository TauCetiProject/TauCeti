/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.ClosedOrbit
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.Period
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.EmbeddedTorus
import TauCeti.Dynamics.PeriodicPts.Finite

/-!
# The weighted count of the embedded orbit tori of a symplectic suspension

Let `φ` be a diffeomorphism of a surface `M` preserving a closed nondegenerate two-form `σ`,
nondegenerate up to every period, and let `X_φ = (ℝ / ℤ)_s × Y_φ` be its symplectic
suspension, with `Ω = ds ∧ dt + ω_v` (`TauCeti.SmoothMappingTorus.suspensionClosedForm`). For an
almost complex structure `J` on `X_φ` with `J ∂_s = T` along the orbit tori, the image
`(ℝ / ℤ) × γ` of the orbit torus of a point of least period `d` is an embedded `J`-holomorphic
image, a candidate of Taubes's weighted count of embedded curves
(`TauCeti.SmoothMappingTorus.isEmbeddedPseudoholomorphicImage_range_orbitTorus`), and its class in
`H₂(X_φ; ℤ)` is minus the class of the parametrized orbit torus
(`TauCeti.SmoothMappingTorus.uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus`).

This file runs the zeta assembly of `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Zeta` on
these actual candidates, with their actual classes in `H₂(X_φ; ℤ)`, rather than on an abstract
index with abstract classes.

**The area.** With the orientation conventions of singular homology used here, the class of an
embedded orbit torus has negative `Ω`-period: the parametrized orbit torus of a point of period
`d` has `Ω`-period `d` on its class `[ℝ / ℤ] × [γ]`
(`SmoothMappingTorus.closedFormHomologyPeriod_suspensionClosedForm_orbitTorusHomologyClass`),
and the class of the embedded image is minus that class. The area of a class `A ∈ H₂(X_φ; ℤ)` is
therefore taken to be `-⟨[Ω], A⟩`
(`TauCeti.SmoothMappingTorus.suspensionAreaHom`), and the embedded orbit torus over a point of
least period `d` has area `d`
(`TauCeti.SmoothMappingTorus.suspensionAreaHom_embeddedCurveClass_range_orbitTorus`). This area
is the period along which the counts of all classes are collected into a Novikov series.

**The candidates.** Let `x i` be one point on each periodic orbit of `φ`, of least period `d i`,
so that no `x i` lies on the orbit of another. The orbit tori of the `x i` are pairwise disjoint,
and distinct orbits give distinct images. They have positive area, and when `M` is compact only
finitely many of them have area below each bound
(`SmoothMappingTorus.finite_setOf_suspensionAreaHom_embeddedCurveClass_range_orbitTorus_le`),
which is what the generating series below needs. A configuration of these candidates in a class
`A` is exactly a configuration of embedded `J`-holomorphic images in class `A`
(`TauCeti.embeddedCurveConfigurations`) all of whose components are orbit tori of the `x i`
(`TauCeti.SmoothMappingTorus.mem_compatibleConfigurations_range_orbitTorus_iff`).

**The count.** Let each orbit torus carry the four-twist weights `TauCeti.torusWeight` of the label
read off from the linearized return map `D i = d(φ^[d i])_(x i)` of its orbit: `σ = +` when
`det (1 - D i) > 0`, and the number of negative twisted signs is `1` when `det (1 + D i) < 0` and
`0` otherwise. Then the generating series `∑_A Gr(A) e^A` of the weighted counts of these
configurations, a Novikov series on `H₂(X_φ; ℤ)` along the area, is the product over the orbits
of the local series of the orbit tori substituted at `t = e^[C_i]`, for the classes `[C_i]` of
the embedded tori
(`TauCeti.SmoothMappingTorus.hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries`).
It is therefore the integral Euler product
(`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_eulerProduct`), and over
any `ℚ`-algebra the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [C_i]) / n)`
(`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_configurationCountSeries_range_orbitTorus`),
whose signs are the local Lefschetz indices of the periodic points.

That the weights of the actual orbit tori, defined from the determinant signs of their twisted
normal operators, are the weights of these labels is a separate comparison, and so is the
statement that the configurations in a class with zero `ω_v`-period consist of orbit tori. The
weights here are an input on the candidates and are arbitrary elsewhere.

## Main definitions

* `TauCeti.SmoothMappingTorus.suspensionAreaHom`: the area `A ↦ -⟨[Ω], A⟩` of classes of
  `H₂(X_φ; ℤ)`.

## Main results

* `TauCeti.SmoothMappingTorus.suspensionAreaHom_embeddedCurveClass_range_orbitTorus`: the embedded
  orbit torus of a point of least period `d` has area `d`.
* `TauCeti.SmoothMappingTorus.mem_compatibleConfigurations_range_orbitTorus_iff`: the
  configurations of the orbit tori are the configurations of embedded curves made of orbit tori.
* `TauCeti.SmoothMappingTorus.hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries`:
  the generating series of their weighted counts is the product of their local series.
* `TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_eulerProduct`,
  `TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_configurationCountSeries_range_orbitTorus`:
  it is the integral Euler product and the orbit zeta function.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158 (the tori of the periodic orbits of a surface map and the zeta function).
-/

public section

noncomputable section

open Filter Function Set
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] [SigmaCompactSpace M]
  {φ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M}

/-! ### The area of classes of curves -/

variable (hσ : SmoothForm.mpullback φ φ.contMDiff σ = σ) (hσc : σ.IsClosed)

/-- The **area** of a class `A ∈ H₂((ℝ / ℤ) × Y_φ; ℤ)` of the symplectic suspension: minus the
period `⟨[Ω], A⟩` of the suspension form `Ω = ds ∧ dt + ω_v`, read with coefficients `ℤ`. The sign
makes the area of the class of an embedded pseudoholomorphic orbit torus positive
(`TauCeti.SmoothMappingTorus.suspensionAreaHom_embeddedCurveClass_range_orbitTorus`), since that
class is minus the class of the parametrized orbit torus, on which `Ω` has positive period. -/
def suspensionAreaHom : secondHomology (UnitAddCircle × SmoothMappingTorus φ) →+ ℝ :=
  -((closedFormHomologyPeriod (suspensionClosedForm hσ hσc)).comp <| LinearMap.toAddMonoidHom <|
    (uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom)

/-- The area of a class is minus the `Ω`-period of the class read with coefficients `ℤ`. -/
theorem suspensionAreaHom_apply (A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)) :
    suspensionAreaHom hσ hσc A =
      -closedFormHomologyPeriod (suspensionClosedForm hσ hσc)
        ((uliftIntHomologyIso (TopCat.of (UnitAddCircle × SmoothMappingTorus φ)) 2).hom.hom A) :=
  (rfl)

variable {hσ hσc}
variable {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
  (UnitAddCircle × SmoothMappingTorus φ)}

/-- **The area of an embedded orbit torus is its period.** Let `x` be a periodic point of `φ` of
least period `d > 0`, and `J` an almost complex structure on `(ℝ / ℤ) × Y_φ` sending `∂_s` to the
suspension vector field `T` along the orbit torus of `x`. Then the class of the embedded
`J`-holomorphic image `(ℝ / ℤ) × γ` of the orbit torus has area `d`. -/
theorem suspensionAreaHom_embeddedCurveClass_range_orbitTorus [I.Boundaryless] {d : ℕ} {x : M}
    (hx : IsPeriodicPt φ d x) (hd : 0 < d) (hmin : minimalPeriod φ x = d)
    (hJ : ∀ y ∈ range (orbitTorus φ hx),
      J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
        (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2)) :
    suspensionAreaHom hσ hσc (embeddedCurveClass J (range (orbitTorus φ hx))) = d := by
  have : Fact (0 < (d : ℝ)) := ⟨Nat.cast_pos.2 hd⟩
  rw [suspensionAreaHom_apply, uliftIntHomologyIso_embeddedCurveClass_range_orbitTorus hx hmin hJ,
    map_neg, closedFormHomologyPeriod_suspensionClosedForm_orbitTorusHomologyClass, neg_neg]

/-! ### The orbit tori of a family of periodic orbits -/

variable {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] in
include hxd in
/-- **Configurations of orbit tori are configurations of embedded curves.** If the orbit tori of the
points `x i` are embedded `J`-holomorphic images, a multiplicity assignment is a configuration of
these orbit tori in class `A` exactly when it is a configuration of embedded `J`-holomorphic images
in class `A` all of whose components are orbit tori of the `x i`. -/
theorem mem_compatibleConfigurations_range_orbitTorus_iff
    (himage : ∀ i, IsEmbeddedPseudoholomorphicImage J (range (orbitTorus φ (hxd i))))
    {A : secondHomology (UnitAddCircle × SmoothMappingTorus φ)}
    {l : Set (UnitAddCircle × SmoothMappingTorus φ) →₀ ℕ} :
    l ∈ compatibleConfigurations Disjoint (embeddedCurveClass J)
        (range fun i ↦ range (orbitTorus φ (hxd i))) A ↔
      l ∈ embeddedCurveConfigurations J A ∧
        ∀ S ∈ l.support, ∃ i, range (orbitTorus φ (hxd i)) = S := by
  have hsep : (range fun i ↦ range (orbitTorus φ (hxd i))) =
      {S ∈ {S | IsEmbeddedPseudoholomorphicImage J S} |
        S ∈ range fun i ↦ range (orbitTorus φ (hxd i))} := by
    ext S
    exact ⟨fun hS ↦ ⟨by obtain ⟨i, rfl⟩ := hS; exact himage i, hS⟩, And.right⟩
  rw [hsep, mem_compatibleConfigurations_sep_iff, embeddedCurveConfigurations_def]
  simp only [mem_range]

variable (hφ : ∀ N, IsNondegenerateUpToPeriod I φ N) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (horb : ∀ i k (j : ℕ), (⇑φ)^[j] (x i) = x k → i = k)
  (hJ : ∀ i, ∀ y ∈ range (orbitTorus φ (hxd i)),
    J y ((Manifold.tangentSpaceProdEquiv y).symm ((1 : ℝ), 0)) =
      (Manifold.tangentSpaceProdEquiv y).symm ((0 : ℝ), timeVectorField φ y.2))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
include hd horb in
/-- Points on distinct orbits have orbit tori with distinct images. -/
private theorem injective_range_orbitTorus : Injective fun i ↦ range (orbitTorus φ (hxd i)) := by
  intro i k h
  have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
  obtain ⟨j, hj⟩ := (range_orbitTorus_eq_iff (hxd i) (hxd k)).1 h
  exact horb i k j hj

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  [SigmaCompactSpace M] in
include hd horb in
/-- Points on distinct orbits have disjoint orbit tori. -/
private theorem pairwise_disjoint_range_orbitTorus :
    (range fun i ↦ range (orbitTorus φ (hxd i))).Pairwise Disjoint := by
  rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ hik
  have : Fact (0 < (d i : ℝ)) := ⟨Nat.cast_pos.2 (hd i)⟩
  refine (disjoint_range_orbitTorus_iff (hxd i) (hxd k)).2 fun ⟨j, hj⟩ ↦ hik ?_
  rw [horb i k j hj]

include hd hmin hJ in
/-- **The orbit tori have positive area.** -/
theorem suspensionAreaHom_embeddedCurveClass_range_orbitTorus_pos [I.Boundaryless] :
    ∀ S ∈ range fun i ↦ range (orbitTorus φ (hxd i)),
      0 < suspensionAreaHom hσ hσc (embeddedCurveClass J S) := by
  rintro _ ⟨i, rfl⟩
  rw [suspensionAreaHom_embeddedCurveClass_range_orbitTorus (hxd i) (hd i) (hmin i) (hJ i)]
  exact_mod_cast hd i

include hφ hd hmin horb hJ in
/-- **Finitely many orbit tori below each area.** For a diffeomorphism `φ` of a compact manifold,
nondegenerate up to every period, only finitely many of the orbit tori of points on distinct orbits
have area at most any bound. -/
theorem finite_setOf_suspensionAreaHom_embeddedCurveClass_range_orbitTorus_le [I.Boundaryless]
    [CompactSpace M] (C : ℝ) :
    {S ∈ range fun i ↦ range (orbitTorus φ (hxd i)) |
      suspensionAreaHom hσ hσc (embeddedCurveClass J S) ≤ C}.Finite := by
  have hx : Injective x := fun i k h ↦ horb i k 0 h
  have htend := tendsto_cofinite_atTop_of_finite_ptsOfPeriod
    (finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hφ φ.continuous) hx hxd hd
  have hfin : {i | (d i : ℝ) ≤ C}.Finite := by
    refine (eventually_cofinite.1 ((tendsto_natCast_atTop_atTop.comp htend).eventually
      (eventually_gt_atTop C))).subset fun i hi ↦ ?_
    simpa using hi
  refine (hfin.image fun i ↦ range (orbitTorus φ (hxd i))).subset ?_
  rintro _ ⟨⟨i, rfl⟩, hC⟩
  rw [suspensionAreaHom_embeddedCurveClass_range_orbitTorus (hxd i) (hd i) (hmin i) (hJ i)] at hC
  exact ⟨i, hC, rfl⟩

/-! ### The weighted count -/

variable {w : Set (UnitAddCircle × SmoothMappingTorus φ) → ℕ → ℤ}
  (hpos : ∀ S ∈ range fun i ↦ range (orbitTorus φ (hxd i)),
    0 < suspensionAreaHom hσ hσc (embeddedCurveClass J S))
  (hfin : ∀ C : ℝ, {S ∈ range fun i ↦ range (orbitTorus φ (hxd i)) |
    suspensionAreaHom hσ hσc (embeddedCurveClass J S) ≤ C}.Finite)

include hd horb in
/-- **The count of the orbit tori is the product of their local series.** Let `x i` be points on
distinct periodic orbits of `φ`, and let each orbit torus carry the four-twist weights of the label
read off from the linearized return map `D i = d(φ^[d i])_(x i)`. Then the product over the orbits
of the local series of the orbit tori, substituted at `t = e^[C_i]` for the classes `[C_i]` of the
embedded tori, converges in `Nov(ℤ, H₂(X_φ; ℤ), area)` to the generating series `∑_A Gr(A) e^A` of
the weighted counts of the configurations of these orbit tori. -/
theorem hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0)) :
    HasProd (fun i ↦ ofPowerSeries (embeddedCurveClass J (range (orbitTorus φ (hxd i))))
        (hpos _ ⟨i, rfl⟩)
        (torusWeightSeries
          (decide (0 < LinearMap.det
            (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
          (if LinearMap.det
              (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
            then 1 else 0)))
      (configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin) := by
  set e : ι → Set (UnitAddCircle × SmoothMappingTorus φ) := fun i ↦ range (orbitTorus φ (hxd i))
  have he : Injective e := injective_range_orbitTorus hxd hd horb
  -- The local series of the candidate `e i`, extended by `1` off the candidates.
  set f : Set (UnitAddCircle × SmoothMappingTorus φ) → PowerSeries ℤ := extend e
    (fun i ↦ torusWeightSeries
      (decide (0 < LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det
          (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0)) 1
  have hf : ∀ i, f (e i) = _ := fun i ↦ he.extend_apply _ _ i
  have key := hasProd_ofPowerSeries_configurationCountSeries (f := f) (w := w)
    (pairwise_disjoint_range_orbitTorus hxd hd horb) hpos hfin
    (by rintro _ ⟨i, rfl⟩ k; rw [hf, hw, torusWeight_def])
    (by rintro _ ⟨i, rfl⟩; rw [hf, constantCoeff_torusWeightSeries])
  refine ((Equiv.ofInjective e he).hasProd_iff.2 key).congr_fun fun i ↦ ?_
  simp only [comp_apply, Equiv.ofInjective_apply, hf]
  rfl

include hφ hd horb in
/-- **The count of the orbit tori is an integral Euler product.** Let `φ` be a diffeomorphism of a
surface preserving a closed nondegenerate two-form `σ`, nondegenerate up to every period, and let
`x i` be points on distinct periodic orbits, of periods `d i > 0`, with linearized return maps
`D i = d(φ^[d i])_(x i)`. Let each orbit torus carry the four-twist weights of the label read off
from `D i`. Then the generating series `∑_A Gr(A) e^A` of the weighted counts of the
configurations of these orbit tori, in `Nov(ℤ, H₂(X_φ; ℤ), area)`, is the Euler product
`∏ᵢ (1 - σ' i e^[C_i]) ^ (-(ε i σ' i))` over the classes `[C_i]` of the embedded tori, with
`ε i = sgn det (1 - D i)` and `σ' i = -1` if `det (1 + D i) < 0`, `σ' i = 1` otherwise. -/
theorem configurationCountSeries_range_orbitTorus_eq_eulerProduct (hE : Module.finrank ℝ E = 2)
    (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0)) :
    configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin =
      eulerProduct (fun i ↦ embeddedCurveClass J (range (orbitTorus φ (hxd i))))
        (fun i ↦ hpos _ ⟨i, rfl⟩)
        (fun i ↦ if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then -1 else 1)
        (fun i ↦ -(SignType.sign (LinearMap.det
            (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)) *
          if LinearMap.det
              (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
            then -1 else 1)) := by
  choose P hdet hPadd hPsub _ using
    fun i ↦ exists_matrix_fixedPointDerivative hE hσn hσ (hxd i)
  have hP (i : ι) : (1 - P i).det ≠ 0 := by
    rw [hPsub i]
    exact (isNondegenerateFixedPt_iff_det_id_sub_ne_zero ⟨x i, (hxd i).eq⟩
      ((φ.contMDiff.iterate (d i)).mdifferentiableAt (by simp))).1
      ((hφ (d i)).isNondegenerateFixedPt (hd i) le_rfl (hxd i))
  have hN : Tendsto (fun i ↦ suspensionAreaHom hσ hσc
      (embeddedCurveClass J (range (orbitTorus φ (hxd i))))) cofinite atTop :=
    (northcott_iff_tendsto _).1 ⟨fun C ↦ by
      simpa using (hfin C).preimage (injective_range_orbitTorus hxd hd horb).injOn⟩
  have key := TauCeti.hasProd_ofPowerSeries_torusWeightSeries (fun i ↦ hpos _ ⟨i, rfl⟩) hN hdet hP
  simp only [hPadd, hPsub] at key
  exact (hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries hxd hd horb hpos hfin
    hw).unique key

include hφ hd horb in
/-- **The count of the orbit tori is the orbit zeta function.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.configurationCountSeries_range_orbitTorus_eq_eulerProduct`, over any
`ℚ`-algebra `K` the generating series `∑_A Gr(A) e^A` of the weighted counts of the configurations
of the orbit tori is the orbit zeta function
`exp (∑ᵢ ∑_{n ≥ 1} sgn det (1 - d(φ^[d i * n])_(x i)) e^(n [C_i]) / n)` in
`Nov(K, H₂(X_φ; ℤ), area)`, over the classes `[C_i]` of the embedded tori. The sign
`sgn det (1 - d(φ^[d i * n])_(x i))` is the local Lefschetz index of `x i` as a fixed point of
`φ^[d i * n]`. -/
theorem orbitZeta_eq_mapRingHom_configurationCountSeries_range_orbitTorus
    (hE : Module.finrank ℝ E = 2) (hσn : σ.IsNondegenerate)
    (hw : ∀ i, w (range (orbitTorus φ (hxd i))) =
      torusWeight
        (decide (0 < LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩)))
        (if LinearMap.det
            (LinearMap.id + fixedPointDerivative I (⇑φ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
          then 1 else 0))
    (K : Type*) [CommRing K] [Algebra ℚ K] :
    orbitZeta K (suspensionAreaHom hσ hσc)
        (fun i ↦ embeddedCurveClass J (range (orbitTorus φ (hxd i))))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      mapRingHom (Int.castRingHom K) (AddMonoidHom.id _) ⟨1, one_pos, by simp⟩
        (configurationCountSeries Disjoint (embeddedCurveClass J) w hpos hfin) := by
  choose P hdet hPadd hPsub hPpow using
    fun i ↦ exists_matrix_fixedPointDerivative hE hσn hσ (hxd i)
  have hP (i : ι) (k : ℕ) (hk : k ≠ 0) : (1 - P i ^ k).det ≠ 0 := by
    rw [hPpow]
    exact (isNondegenerateFixedPt_iff_det_id_sub_ne_zero ⟨x i, ((hxd i).mul_const k).eq⟩
      ((φ.contMDiff.iterate _).mdifferentiableAt (by simp))).1
      ((hφ (d i * k)).isNondegenerateFixedPt (Nat.mul_pos (hd i) (Nat.pos_of_ne_zero hk)) le_rfl
        ((hxd i).mul_const k))
  have hN : Tendsto (fun i ↦ suspensionAreaHom hσ hσc
      (embeddedCurveClass J (range (orbitTorus φ (hxd i))))) cofinite atTop :=
    (northcott_iff_tendsto _).1 ⟨fun C ↦ by
      simpa using (hfin C).preimage (injective_range_orbitTorus hxd hd horb).injOn⟩
  have key := TauCeti.orbitZeta_eq_mapRingHom_tprod_ofPowerSeries_torusWeightSeries
    (fun i ↦ hpos _ ⟨i, rfl⟩) hN hdet hP K
  simp only [hPadd, hPsub, hPpow] at key
  rw [key, (hasProd_ofPowerSeries_torusWeightSeries_configurationCountSeries hxd hd horb hpos hfin
    hw).tprod_eq]

end TauCeti.SmoothMappingTorus
