/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Zeta
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Lefschetz
import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract
import TauCeti.Geometry.Manifold.FixedPointIndex

/-!
# The orbit zeta function of a nondegenerate perturbation and the fixed-point index

Let `M` be a compact boundaryless manifold and `f` a continuous self-map of `M`, possibly with
degenerate or nonisolated periodic points, such as the identity of a torus. Taubes's count for
the suspension of `f` is computed through a perturbation: a diffeomorphism `ψ` homotopic to `f`,
for instance a Hamiltonian perturbation of an area-preserving `f`, whose iterates have only
nondegenerate fixed points, up to a prescribed period `C` or in every period. The orbit zeta
function of `ψ`, specialized along the integral time period, has the coefficients
`a_n = ∑_{ψ^[n] y = y} sgn det (1 - d(ψ^[n])_y)`
(`TauCeti.SmoothMappingTorus.mapRingHom_intTimePeriodHom_orbitZeta`).

This file shows that these coefficients do not depend on the perturbation. When the fixed points
of `ψ^[n]` are nondegenerate, `a_n` is the fixed-point index of `ψ^[n]`
(`TauCeti.globalFixedPointIndex_eq_finsum_sign_det`), and the index is a homotopy invariant, so
`a_n = i(fⁿ)`. Hence:

* if every iterate of `ψ` has only nondegenerate fixed points, the specialized orbit zeta function
  of `ψ` is the fixed-point index zeta function `exp (∑_{n ≥ 1} i(fⁿ) tⁿ / n)` of `f`
  (`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta`);
* if the iterates `ψ^[n]`, `0 < n ≤ C`, have only nondegenerate fixed points, the specialized
  orbit zeta function of the periodic orbits of `ψ` of period at most `C` agrees with that of `f`
  in every period at most `C`
  (`TauCeti.SmoothMappingTorus.`
  `mapRingHom_orbitZeta_sub_ofPowerSeries_fixedPointIndexZeta_mem_periodFiltration`);
* so two such perturbations of `f` have specialized orbit zeta functions that agree in every
  period at most `C`
  (`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_sub_mapRingHom_orbitZeta_mem_periodFiltration`).

The fixed-point index zeta function `ContinuousMap.fixedPointIndexZeta` is defined for every
continuous map and needs no product over primitive periodic orbits, so it is the extension of the
dynamical zeta function to degenerate maps. No Lefschetz fixed-point theorem is used: that theorem
would identify `i(fⁿ)` with the Lefschetz number `L(fⁿ)`, and so the fixed-point index zeta
function with the Lefschetz zeta function `ContinuousMap.lefschetzZeta`
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff`).

## Main results

* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta`: the
  specialized orbit zeta function of a perturbation with nondegenerate periodic points is the
  fixed-point index zeta function of the unperturbed map.
* `TauCeti.SmoothMappingTorus.`
  `mapRingHom_orbitZeta_sub_ofPowerSeries_fixedPointIndexZeta_mem_periodFiltration`: the same
  below a period cutoff, for a perturbation that is nondegenerate up to the cutoff.
* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_sub_mapRingHom_orbitZeta_mem_periodFiltration`:
  independence of the perturbation below the cutoff.

## References

* A. Dold, *Fixed point indices of iterated maps*, Invent. Math. 74 (1983), 419–435.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, §3 (the zeta function of a symplectic map and its perturbations).
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff PowerSeries

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {ψ : M ≃ₘ⟮I, I⟯ M}
  {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
  (k : Type) [Field k] [Algebra ℚ k]

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The fixed points of an iterate of `ψ` are finitely many when they are nondegenerate, since
`M` is compact. -/
private theorem finite_ptsOfPeriod {n : ℕ}
    (hnd : ∀ y, (⇑ψ)^[n] y = y → IsNondegenerateFixedPt I (⇑ψ)^[n] y) :
    (ptsOfPeriod ψ n).Finite :=
  finite_fixedPoints_of_isNondegenerateFixedPt (ψ.continuous.iterate n) fun y hy ↦ hnd y hy

/-- When the fixed points of `ψ^[n]` are nondegenerate, their signed count is the fixed-point
index of `ψ^[n]`. -/
private theorem finsum_sign_det_eq_globalFixedPointIndex {n : ℕ}
    (hnd : ∀ y, (⇑ψ)^[n] y = y → IsNondegenerateFixedPt I (⇑ψ)^[n] y) :
    (∑ᶠ y : {y : M // (⇑ψ)^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑ψ)^[n] y)) : ℤ)) =
      (⟨(⇑ψ)^[n], ψ.continuous.iterate n⟩ : C(M, M)).globalFixedPointIndex := by
  have := IsEuclideanNeighborhoodRetract.of_isManifold (M := M) I
  exact (globalFixedPointIndex_eq_finsum_sign_det I (f := ⟨(⇑ψ)^[n], ψ.continuous.iterate n⟩)
    hnd).symm

include hxd hd hmin hrep in
/-- **The orbit zeta function of a nondegenerate perturbation.** Let `ψ` be a diffeomorphism of a
compact boundaryless manifold all of whose iterates have only nondegenerate fixed points, homotopic
to a continuous map `f`, and let `x i` be points of least periods `d i > 0` such that every periodic
point of `ψ` lies on the orbit of exactly one `x i`. Over a field `k` of characteristic zero, the
pushforward along the integral time period of the orbit zeta function of the periodic orbits of
`ψ` is the image at `t = e^1` of the fixed-point index zeta function
`exp (∑_{n ≥ 1} i(fⁿ) tⁿ / n)` of `f`. In particular it depends on `ψ` only through its homotopy
class. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta
    (hnd : ∀ n, 0 < n → ∀ y, (⇑ψ)^[n] y = y → IsNondegenerateFixedPt I (⇑ψ)^[n] y)
    {f : C(M, M)} (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) (f.fixedPointIndexZeta k) := by
  rw [← ContinuousMap.fixedPointIndexZeta_eq_of_homotopic hf, ContinuousMap.fixedPointIndexZeta_def]
  refine (mapRingHom_orbitZeta_eq_ofPowerSeries_subst_exp_iff
    (fun n hn ↦ finite_ptsOfPeriod (hnd n hn)) hxd hd hmin hrep k _).2 fun n hn ↦ ?_
  rw [finsum_sign_det_eq_globalFixedPointIndex (hnd n hn)]
  -- The iterate `⇑⟨ψ, _⟩^[n]` of the bundled map is `(⇑ψ)^[n]`.
  simp only [ContinuousMap.coe_mk]

include hxd hd hmin hrep in
/-- **The orbit zeta function of a perturbation that is nondegenerate up to a cutoff.** Let `ψ` be
a diffeomorphism of a compact boundaryless manifold whose iterates `ψ^[n]`, `0 < n ≤ C`, have only
nondegenerate fixed points, homotopic to a continuous map `f`, and let `x i` be points of least
periods `d i > 0` such that every periodic point of `ψ` lies on the orbit of exactly one `x i`. Over
a field `k` of characteristic zero, the pushforward along the integral time period of the orbit
zeta function of the periodic orbits of `ψ` of period at most `C` agrees with the image at
`t = e^1` of the fixed-point index zeta function `exp (∑_{n ≥ 1} i(fⁿ) tⁿ / n)` of `f` in every
period at most `C`. No condition is imposed on the iterates beyond `C`. -/
theorem mapRingHom_orbitZeta_sub_ofPowerSeries_fixedPointIndexZeta_mem_periodFiltration {C : ℕ}
    (hnd : ∀ n, 0 < n → n ≤ C → ∀ y, (⇑ψ)^[n] y = y → IsNondegenerateFixedPt I (⇑ψ)^[n] y)
    {f : C(M, M)} (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ)
          (fun i : {i // d i ≤ C} ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) -
        ofPowerSeries (1 : ℤ) (by simp) (f.fixedPointIndexZeta k) ∈
      periodFiltration k (Int.castAddHom ℝ) (C + 1) := by
  rw [← ContinuousMap.fixedPointIndexZeta_eq_of_homotopic hf, ContinuousMap.fixedPointIndexZeta_def]
  refine (mapRingHom_orbitZeta_sub_ofPowerSeries_subst_exp_mem_periodFiltration_iff
    (fun n hn hnC ↦ finite_ptsOfPeriod (hnd n hn hnC)) hxd hd hmin hrep k _).2 fun n hn hnC ↦ ?_
  rw [finsum_sign_det_eq_globalFixedPointIndex (hnd n hn hnC)]
  -- The iterate `⇑⟨ψ, _⟩^[n]` of the bundled map is `(⇑ψ)^[n]`.
  simp only [ContinuousMap.coe_mk]

include hxd hd hmin hrep in
/-- **Independence of the perturbation.** Let `ψ` and `ψ'` be homotopic diffeomorphisms of a
compact boundaryless manifold whose iterates up to the period `C` have only nondegenerate fixed
points, such as two perturbations of one map that are nondegenerate up to `C`, with orbit
representatives `x i` of least periods `d i` and `x' i` of least periods `d' i`. Over a field `k`
of characteristic zero, the pushforwards along the integral time periods of the orbit zeta
functions of their periodic orbits of period at most `C` agree in every period at most `C`: both
agree there with the fixed-point index zeta function of `ψ`. -/
theorem mapRingHom_orbitZeta_sub_mapRingHom_orbitZeta_mem_periodFiltration {C : ℕ}
    (hnd : ∀ n, 0 < n → n ≤ C → ∀ y, (⇑ψ)^[n] y = y → IsNondegenerateFixedPt I (⇑ψ)^[n] y)
    {ψ' : M ≃ₘ⟮I, I⟯ M} {ι' : Type*} {x' : ι' → M} {d' : ι' → ℕ}
    (hxd' : ∀ i, IsPeriodicPt ψ' (d' i) (x' i)) (hd' : ∀ i, 0 < d' i)
    (hmin' : ∀ i, minimalPeriod ψ' (x' i) = d' i)
    (hrep' : ∀ y ∈ periodicPts ψ', ∃! i, ∃ j, (⇑ψ')^[j] (x' i) = y)
    (hnd' : ∀ n, 0 < n → n ≤ C → ∀ y, (⇑ψ')^[n] y = y → IsNondegenerateFixedPt I (⇑ψ')^[n] y)
    (hψ : (⟨ψ', ψ'.continuous⟩ : C(M, M)).Homotopic ⟨ψ, ψ.continuous⟩) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ)
          (fun i : {i // d i ≤ C} ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) -
      mapRingHom (RingHom.id k) (intTimePeriodHom ψ') (exists_period_rescale_intTimePeriodHom ψ')
        (orbitZeta k (timePeriodHom ψ')
          (fun i : {i // d' i ≤ C} ↦ closedOrbitHomologyClass (hxd' i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ')^[d' i * n] ⟨x' i, ((hxd' i).mul_const n).eq⟩)))) ∈
      periodFiltration k (Int.castAddHom ℝ) (C + 1) := by
  have h := mapRingHom_orbitZeta_sub_ofPowerSeries_fixedPointIndexZeta_mem_periodFiltration hxd hd
    hmin hrep k hnd (.refl _)
  have h' := mapRingHom_orbitZeta_sub_ofPowerSeries_fixedPointIndexZeta_mem_periodFiltration hxd'
    hd' hmin' hrep' k hnd' hψ
  simpa using sub_mem h h'

end TauCeti.SmoothMappingTorus
