/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Hopf
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Lefschetz
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Perturbation
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract
import TauCeti.Geometry.Manifold.FixedPointIndex.Basic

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

**Classes in `H₁(Y_φ; ℤ)`.** Before specialization, the orbit zeta function is indexed by
homology classes. For a perturbation `ψ ∘ Φ₁ = φ` of a diffeomorphism `φ` along a diffeotopy `Φ`,
the diffeomorphism `Y_φ ≃ Y_ψ` induced by `Φ` lies over the circle, so it transports the orbit zeta
function of `ψ` to the Novikov completion of `H₁(Y_φ; ℤ)` without changing its specialization,
which is therefore the fixed-point index zeta function of `φ`
(`TauCeti.SmoothMappingTorus.`
`mapRingHom_orbitZeta_symm_congrDiffeotopy_eq_ofPowerSeries_fixedPointIndexZeta`, and below a
cutoff
`TauCeti.SmoothMappingTorus.`
`mapRingHom_orbitZeta_symm_congrDiffeotopy_sub_fixedPointIndexZeta_mem_periodFiltration`). When the
integral time period `H₁(Y_φ; ℤ) → ℤ` is injective, as for a surface diffeomorphism with
`det (1 - φ_*) = ±1` on `H₁`
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_isUnit_det`), the specialization is
injective, so the transported orbit zeta function is determined by its specialization: it is the
fixed-point index zeta function of `φ` at `t = e^g` for the class `g` of time period one
(`TauCeti.SmoothMappingTorus.orbitZeta_symm_congrDiffeotopy_eq_ofPowerSeries_fixedPointIndexZeta`),
and two perturbations have equal transported orbit zeta functions, in every period or in every
period up to a common cutoff of nondegeneracy
(`TauCeti.SmoothMappingTorus.orbitZeta_symm_congrDiffeotopy_eq_orbitZeta_symm_congrDiffeotopy`,
`TauCeti.SmoothMappingTorus.`
`orbitZeta_symm_congrDiffeotopy_sub_orbitZeta_symm_congrDiffeotopy_mem_periodFiltration`). When
the time period is not injective, the specialization forgets the components of the classes in its
kernel, the image of the fibre `H₁(M; ℤ) / (1 - φ_*)`: torsion classes, and also free classes when
`b₁(Y_φ) > 1`, as for the identity of a torus. These results say nothing about those components.

The fixed-point index zeta function `ContinuousMap.fixedPointIndexZeta` is defined for every
continuous map and needs no product over primitive periodic orbits, so it is the extension of the
dynamical zeta function to degenerate maps. The Lefschetz–Hopf theorem identifies `i(fⁿ)` with
the Lefschetz number `L(fⁿ)`, and so the fixed-point index zeta function with the Lefschetz zeta
function `ContinuousMap.lefschetzZeta`
(`ContinuousMap.fixedPointIndexZeta_eq_lefschetzZeta`). So the specialized orbit zeta function of
a perturbation with nondegenerate periodic points is the Lefschetz zeta function of the
unperturbed map
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta`), the
homological zeta function of a degenerate map.

## Main results

* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta`: the
  specialized orbit zeta function of a perturbation with nondegenerate periodic points is the
  fixed-point index zeta function of the unperturbed map.
* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta`: it is the
  Lefschetz zeta function of the unperturbed map.
* `TauCeti.SmoothMappingTorus.`
  `mapRingHom_orbitZeta_sub_ofPowerSeries_fixedPointIndexZeta_mem_periodFiltration`: the same
  below a period cutoff, for a perturbation that is nondegenerate up to the cutoff.
* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_sub_mapRingHom_orbitZeta_mem_periodFiltration`:
  independence of the perturbation below the cutoff.
* `TauCeti.SmoothMappingTorus.`
  `mapRingHom_orbitZeta_symm_congrDiffeotopy_eq_ofPowerSeries_fixedPointIndexZeta` and
  `TauCeti.SmoothMappingTorus.`
  `mapRingHom_orbitZeta_symm_congrDiffeotopy_sub_fixedPointIndexZeta_mem_periodFiltration`: the
  orbit zeta function of an isotopic perturbation, transported to `H₁(Y_φ; ℤ)`, specializes to the
  fixed-point index zeta function of `φ`, in every period or below a cutoff.
* `TauCeti.SmoothMappingTorus.orbitZeta_symm_congrDiffeotopy_eq_ofPowerSeries_fixedPointIndexZeta`:
  when the time period of `Y_φ` is injective, the transported orbit zeta function is the
  fixed-point index zeta function of `φ` at `e^g`, for the class `g` of time period one.
* `TauCeti.SmoothMappingTorus.orbitZeta_symm_congrDiffeotopy_eq_orbitZeta_symm_congrDiffeotopy` and
  `TauCeti.SmoothMappingTorus.`
  `orbitZeta_symm_congrDiffeotopy_sub_orbitZeta_symm_congrDiffeotopy_mem_periodFiltration`:
  independence of the perturbation in `H₁(Y_φ; ℤ)` when the time period is injective, in every
  period or below a cutoff.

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
    (hnd : ∀ N, IsNondegenerateUpToPeriod I ψ N)
    {f : C(M, M)} (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) (f.fixedPointIndexZeta k) := by
  rw [← ContinuousMap.fixedPointIndexZeta_eq_of_homotopic hf, ContinuousMap.fixedPointIndexZeta_def]
  refine (mapRingHom_orbitZeta_eq_ofPowerSeries_subst_exp_iff
    (finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hnd ψ.continuous) hxd hd hmin hrep k
    _).2 fun n hn ↦ ?_
  rw [finsum_sign_det_eq_globalFixedPointIndex fun _ hy ↦
    (hnd n).isNondegenerateFixedPt hn le_rfl hy]
  -- The iterate `⇑⟨ψ, _⟩^[n]` of the bundled map is `(⇑ψ)^[n]`.
  simp only [ContinuousMap.coe_mk]

include hxd hd hmin hrep in
/-- **The orbit zeta function of a nondegenerate perturbation is the Lefschetz zeta function.** Let
`ψ` be a diffeomorphism of a compact boundaryless manifold all of whose iterates have only
nondegenerate fixed points, homotopic to a continuous map `f`, and let `x i` be points of least
periods `d i > 0` such that every periodic point of `ψ` lies on the orbit of exactly one `x i`. Over
a field `k` of characteristic zero, the pushforward along the integral time period of the orbit
zeta function of the periodic orbits of `ψ` is the image at `t = e^1` of the Lefschetz zeta
function `exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)` of `f`, the homological zeta function. For a surface
diffeomorphism `f` of degree one acting by `P` on `H₁`, the Lefschetz zeta function is
`det (1 - t P) / (1 - t) ^ 2`
(`TauCeti.HomologicalOrientation.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one`). -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta
    (hnd : ∀ N, IsNondegenerateUpToPeriod I ψ N)
    {f : C(M, M)} (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) (f.lefschetzZeta k) := by
  have := IsEuclideanNeighborhoodRetract.of_isManifold (M := M) I
  rw [mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta hxd hd hmin hrep k hnd hf,
    f.fixedPointIndexZeta_eq_lefschetzZeta]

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
    (hnd : IsNondegenerateUpToPeriod I ψ C)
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
    (fun n hn hnC ↦ hnd.finite_ptsOfPeriod ψ.continuous hn hnC) hxd hd hmin hrep k _).2
    fun n hn hnC ↦ ?_
  rw [finsum_sign_det_eq_globalFixedPointIndex fun _ hy ↦ hnd.isNondegenerateFixedPt hn hnC hy]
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
    (hnd : IsNondegenerateUpToPeriod I ψ C)
    {ψ' : M ≃ₘ⟮I, I⟯ M} {ι' : Type*} {x' : ι' → M} {d' : ι' → ℕ}
    (hxd' : ∀ i, IsPeriodicPt ψ' (d' i) (x' i)) (hd' : ∀ i, 0 < d' i)
    (hmin' : ∀ i, minimalPeriod ψ' (x' i) = d' i)
    (hrep' : ∀ y ∈ periodicPts ψ', ∃! i, ∃ j, (⇑ψ')^[j] (x' i) = y)
    (hnd' : IsNondegenerateUpToPeriod I ψ' C)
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
  simpa only [sub_sub_sub_cancel_right] using sub_mem h h'

section Isotopy

variable {φ : M ≃ₘ⟮I, I⟯ M} (Φ : Diffeotopy I ∞ M) (hΦ : ψ * Φ.final = φ)

include hxd hd hmin hrep in
/-- **The specialization of the orbit zeta function of an isotopic perturbation.** Let `ψ ∘ Φ₁ = φ`
for a diffeotopy `Φ` of a compact boundaryless manifold, all iterates of `ψ` having only
nondegenerate fixed points, and let `x i` be points of least periods `d i > 0`, one on each
periodic orbit of `ψ`. Transport the orbit zeta function of `ψ` to the Novikov completion of
`H₁(Y_φ; ℤ)` through the diffeomorphism `Y_φ ≃ Y_ψ` induced by `Φ`. Over a field `k` of
characteristic zero, its pushforward along the integral time period of `φ` is the image at
`t = e^1` of the fixed-point index zeta function of `φ`. -/
theorem mapRingHom_orbitZeta_symm_congrDiffeotopy_eq_ofPowerSeries_fixedPointIndexZeta
    (hnd : ∀ N, IsNondegenerateUpToPeriod I ψ N) :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd i)))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) ((⟨φ, φ.continuous⟩ : C(M, M)).fixedPointIndexZeta k) := by
  rw [← mapRingHom_orbitZeta_symm_congrDiffeotopy Φ hΦ
    (finite_ptsOfPeriod_of_forall_isNondegenerateUpToPeriod hnd ψ.continuous) hxd hd hrep k,
    ← RingHom.comp_apply, mapRingHom_comp]
  simp only [intTimePeriodHom_comp_singularHomologyMap_symm_congrDiffeotopy,
    RingHomCompTriple.comp_eq]
  exact mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta hxd hd hmin hrep k hnd
    (Diffeotopy.continuousMap_homotopic_of_mul_final_eq Φ hΦ)

include hxd hd hmin hrep in
/-- **The specialization of the orbit zeta function of an isotopic perturbation, below a cutoff.**
Let `ψ ∘ Φ₁ = φ` for a diffeotopy `Φ` of a compact boundaryless manifold, the iterates `ψ^[n]`,
`0 < n ≤ C`, having only nondegenerate fixed points, and let `x i` be points of least periods
`d i > 0`, one on each periodic orbit of `ψ`. Transport the orbit zeta function of the periodic
orbits of `ψ` of period at most `C` to the Novikov completion of `H₁(Y_φ; ℤ)` through the
diffeomorphism `Y_φ ≃ Y_ψ` induced by `Φ`. Over a field `k` of characteristic zero, its pushforward
along the integral time period of `φ` agrees with the image at `t = e^1` of the fixed-point index
zeta function of `φ` in every period at most `C`. -/
theorem mapRingHom_orbitZeta_symm_congrDiffeotopy_sub_fixedPointIndexZeta_mem_periodFiltration
    {C : ℕ} (hnd : IsNondegenerateUpToPeriod I ψ C) :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ) (fun i : {i // d i ≤ C} ↦ ContinuousMap.singularHomologyMap
          ℤ 1 (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd i)))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) -
        ofPowerSeries (1 : ℤ) (by simp) ((⟨φ, φ.continuous⟩ : C(M, M)).fixedPointIndexZeta k) ∈
      periodFiltration k (Int.castAddHom ℝ) (C + 1) := by
  -- Only finitely many orbits have period at most `C`.
  have := (finite_setOf_le_of_finite_ptsOfPeriod
    (fun n hn hnC ↦ hnd.finite_ptsOfPeriod ψ.continuous hn hnC) (injective_of_existsUnique_iterate
      (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep) hxd hd).to_subtype
  rw [← mapRingHom_orbitZeta_symm_congrDiffeotopy_of_finite Φ hΦ (fun i : {i // d i ≤ C} ↦ hxd i)
    (fun i ↦ hd i) k, ← RingHom.comp_apply, mapRingHom_comp]
  simp only [intTimePeriodHom_comp_singularHomologyMap_symm_congrDiffeotopy,
    RingHomCompTriple.comp_eq]
  exact mapRingHom_orbitZeta_sub_ofPowerSeries_fixedPointIndexZeta_mem_periodFiltration hxd hd
    hmin hrep k hnd (Diffeotopy.continuousMap_homotopic_of_mul_final_eq Φ hΦ)

include hxd hd hmin hrep in
/-- **The orbit zeta function of a perturbation when `H₁(Y_φ; ℤ) ≅ ℤ`.** Let `ψ ∘ Φ₁ = φ` for a
diffeotopy `Φ` of a compact boundaryless manifold, all iterates of `ψ` having only nondegenerate
fixed points, and let `x i` be points of least periods `d i > 0`, one on each periodic orbit of `ψ`.
Suppose that the integral time period of `φ` is injective, as for a surface diffeomorphism with
`det (1 - φ_*) = ±1` on `H₁`
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_isUnit_det`), and let
`g ∈ H₁(Y_φ; ℤ)` have time period one. Then over a field `k` of characteristic zero the orbit zeta
function of `ψ`, transported to the Novikov completion of `H₁(Y_φ; ℤ)` through the diffeomorphism
`Y_φ ≃ Y_ψ` induced by `Φ`, is the image at `t = e^g` of the fixed-point index zeta function of
`φ`. In particular it does not depend on the perturbation, its classes included. -/
theorem orbitZeta_symm_congrDiffeotopy_eq_ofPowerSeries_fixedPointIndexZeta
    (hnd : ∀ N, IsNondegenerateUpToPeriod I ψ N) (hinj : Function.Injective (intTimePeriodHom φ))
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : intTimePeriodHom φ g = 1) :
    orbitZeta k (timePeriodHom φ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd i)))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      ofPowerSeries g (by rw [← intCast_intTimePeriodHom, hg]; norm_num)
        ((⟨φ, φ.continuous⟩ : C(M, M)).fixedPointIndexZeta k) := by
  have hpos : 0 < Int.castAddHom ℝ (intTimePeriodHom φ g) := by rw [hg]; norm_num
  refine mapRingHom_injective (RingHom.id k) (intTimePeriodHom φ)
    (exists_period_rescale_intTimePeriodHom φ) injective_id hinj ?_
  rw [mapRingHom_orbitZeta_symm_congrDiffeotopy_eq_ofPowerSeries_fixedPointIndexZeta hxd hd hmin
    hrep k Φ hΦ hnd, mapRingHom_ofPowerSeries (hφγ := hpos), PowerSeries.map_id]
  congr 2
  exact hg.symm

include hxd hd hmin hrep in
/-- **Independence of the perturbation in `H₁(Y_φ; ℤ)`.** Let `ψ ∘ Φ₁ = φ` and `ψ' ∘ Φ'₁ = φ` for
diffeotopies `Φ` and `Φ'` of a compact boundaryless manifold, all iterates of `ψ` and `ψ'` having
only nondegenerate fixed points, with orbit representatives `x i` of least periods `d i` and `x' i`
of least periods `d' i`. If the integral time period of `φ` is injective, as for a surface
diffeomorphism with `det (1 - φ_*) = ±1` on `H₁`
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_isUnit_det`), then over a field `k` of
characteristic zero the orbit zeta functions of `ψ` and `ψ'`, transported to the Novikov completion
of `H₁(Y_φ; ℤ)`, are equal: both push forward to the fixed-point index zeta function of `φ`. -/
theorem orbitZeta_symm_congrDiffeotopy_eq_orbitZeta_symm_congrDiffeotopy
    (hnd : ∀ N, IsNondegenerateUpToPeriod I ψ N)
    {ψ' : M ≃ₘ⟮I, I⟯ M} (Φ' : Diffeotopy I ∞ M) (hΦ' : ψ' * Φ'.final = φ)
    {ι' : Type*} {x' : ι' → M} {d' : ι' → ℕ}
    (hxd' : ∀ i, IsPeriodicPt ψ' (d' i) (x' i)) (hd' : ∀ i, 0 < d' i)
    (hmin' : ∀ i, minimalPeriod ψ' (x' i) = d' i)
    (hrep' : ∀ y ∈ periodicPts ψ', ∃! i, ∃ j, (⇑ψ')^[j] (x' i) = y)
    (hnd' : ∀ N, IsNondegenerateUpToPeriod I ψ' N)
    (hinj : Function.Injective (intTimePeriodHom φ)) :
    orbitZeta k (timePeriodHom φ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd i)))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      orbitZeta k (timePeriodHom φ) (fun i ↦ ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ' hΦ' le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd' i)))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ')^[d' i * n] ⟨x' i, ((hxd' i).mul_const n).eq⟩))) :=
  mapRingHom_injective (RingHom.id k) (intTimePeriodHom φ)
    (exists_period_rescale_intTimePeriodHom φ) injective_id hinj <| by
      rw [mapRingHom_orbitZeta_symm_congrDiffeotopy_eq_ofPowerSeries_fixedPointIndexZeta hxd hd
          hmin hrep k Φ hΦ hnd,
        mapRingHom_orbitZeta_symm_congrDiffeotopy_eq_ofPowerSeries_fixedPointIndexZeta hxd' hd'
          hmin' hrep' k Φ' hΦ' hnd']

include hxd hd hmin hrep in
/-- **Independence of the perturbation in `H₁(Y_φ; ℤ)`, below a cutoff.** Let `ψ ∘ Φ₁ = φ` and
`ψ' ∘ Φ'₁ = φ` for diffeotopies `Φ` and `Φ'` of a compact boundaryless manifold, the iterates of
`ψ` and `ψ'` up to the period `C` having only nondegenerate fixed points, with orbit
representatives `x i` of least periods `d i` and `x' i` of least periods `d' i`. If the integral
time period of `φ` is injective, as for a surface diffeomorphism with `det (1 - φ_*) = ±1` on `H₁`
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_isUnit_det`), then over a field `k` of
characteristic zero the orbit zeta functions of the periodic orbits of `ψ` and of `ψ'` of period at
most `C`, transported to the Novikov completion of `H₁(Y_φ; ℤ)`, agree in every period at most
`C`. -/
theorem orbitZeta_symm_congrDiffeotopy_sub_orbitZeta_symm_congrDiffeotopy_mem_periodFiltration
    {C : ℕ} (hnd : IsNondegenerateUpToPeriod I ψ C)
    {ψ' : M ≃ₘ⟮I, I⟯ M} (Φ' : Diffeotopy I ∞ M) (hΦ' : ψ' * Φ'.final = φ)
    {ι' : Type*} {x' : ι' → M} {d' : ι' → ℕ}
    (hxd' : ∀ i, IsPeriodicPt ψ' (d' i) (x' i)) (hd' : ∀ i, 0 < d' i)
    (hmin' : ∀ i, minimalPeriod ψ' (x' i) = d' i)
    (hrep' : ∀ y ∈ periodicPts ψ', ∃! i, ∃ j, (⇑ψ')^[j] (x' i) = y)
    (hnd' : IsNondegenerateUpToPeriod I ψ' C)
    (hinj : Function.Injective (intTimePeriodHom φ)) :
    orbitZeta k (timePeriodHom φ) (fun i : {i // d i ≤ C} ↦ ContinuousMap.singularHomologyMap ℤ 1
          (congrDiffeotopy Φ hΦ le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd i)))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))) -
      orbitZeta k (timePeriodHom φ) (fun i : {i // d' i ≤ C} ↦ ContinuousMap.singularHomologyMap
          ℤ 1 (congrDiffeotopy Φ' hΦ' le_rfl).symm.toHomeomorph.toContinuousMap
            (closedOrbitHomologyClass (hxd' i)))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative I (⇑ψ')^[d' i * n] ⟨x' i, ((hxd' i).mul_const n).eq⟩))) ∈
      periodFiltration k (timePeriodHom φ) (C + 1) := by
  have h :=
    mapRingHom_orbitZeta_symm_congrDiffeotopy_sub_fixedPointIndexZeta_mem_periodFiltration hxd hd
      hmin hrep k Φ hΦ hnd
  have h' :=
    mapRingHom_orbitZeta_symm_congrDiffeotopy_sub_fixedPointIndexZeta_mem_periodFiltration hxd'
      hd' hmin' hrep' k Φ' hΦ' hnd'
  -- The integral time period preserves periods, and pushing forward along it is injective.
  rw [← one_mul ((C : ℝ) + 1), ← map_mem_periodFiltration_iff (RingHom.id k : k →+ k)
    (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ) one_pos (fun _ ↦ by simp)
    injective_id hinj, ← mapRingHom_apply, map_sub]
  simpa only [sub_sub_sub_cancel_right, one_mul] using sub_mem h h'

end Isotopy

end TauCeti.SmoothMappingTorus
