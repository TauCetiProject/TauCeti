/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.TorusAutomorphism.FixedPointIndex
public import TauCeti.Dynamics.TorusAutomorphism.Torsion.Zeta
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.FixedPointIndex
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Lefschetz
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel.Torus
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.CokernelIndex

/-!
# The orbit zeta function of the mapping torus of a linear torus automorphism

Let `p > 0`, let `A ∈ GL(ι, ℤ)` act on the torus `Tⁿ = ι → AddCircle p`, let `φ` be a
diffeomorphism of `Tⁿ` with `φ(x) = A • x`, such as `Diffeomorph.constSmul _ _ A`
(`Diffeomorph.coe_constSmul`), and let `Y_φ` be its mapping torus. When no positive power of `A`
has eigenvalue `1`, that is `det (1 - Aⁿ) ≠ 0` for every `n ≥ 1`, each iterate `φⁿ` has finitely
many fixed points (`AddCircle.finite_ptsOfPeriod_generalLinearGroup_smul_iff`), so the periodic
orbits of `φ` define the orbit zeta function of the suspension flow of `Y_φ`
(`TauCeti.SmoothMappingTorus.orbitZeta_eq_exp_tsum_single_sign_det_div`). This file identifies its
univariate specialization along the integral time period `N : H₁(Y_φ; ℤ) → ℤ` with the Lefschetz
zeta function of `φ`
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul`):

`N_* ζ_orb = exp (∑_{n ≥ 1} L(φⁿ) tⁿ / n) = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`,

evaluated at `t = e^1`. The orbit zeta function and the Lefschetz zeta function agree exactly when
the Lefschetz fixed-point formula holds for every iterate
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff`), and for
`φ(x) = A • x` both sides of that formula are `det (1 - Aⁿ)` (`AddCircle.`
`finsum_sign_det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul_eq_lefschetzNumber`).

On the two-torus with `det A = 1`, an area-preserving linear map, the Lefschetz zeta function is
the homology determinant formula `det (1 - t A) / (1 - t)²`, so this is also the specialized orbit
zeta function (`TauCeti.SmoothMappingTorus.`
`mapRingHom_orbitZeta_eq_ofPowerSeries_charpolyRev_mul_of_coe_eq_smul`). For Arnold's cat map
`A = !![2, 1; 1, 1]`, every iterate of which is nondegenerate, it is
`(1 - 3 t + t²) / (1 - t)² = 1 - t - 2 t² - 3 t³ - ⋯`, with vacuum coefficient `1`
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul`).

**The orbit zeta function indexed by `H₁(Y_φ; ℤ)`.** Before the univariate specialization, the
orbit zeta function lives in the Novikov ring of `H₁(Y_φ; ℤ)` along the time period, and records
the integral class of every closed orbit, torsion included. Let `[γ₀]` be the class of the closed
orbit of period `1` through the fixed point `0`, and `j : T = ℤⁱ / (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` the
injective map induced by the inclusion of the fibre (`TauCeti.SmoothMappingTorus.fiberCokernelHom`).
The closed orbit through a point `y` of period `n` has class `n • [γ₀] - j (τₙ y)`, where `τₙ y` is
its torsion label (`TauCeti.SmoothMappingTorus.`
`closedOrbitHomologyClass_eq_nsmul_sub_fiberCokernelHom`), and `(c, n) ↦ n • [γ₀] - j c` is
an isomorphism `T × ℤ ≃ H₁(Y_φ; ℤ)` (`TauCeti.SmoothMappingTorus.torsionPeriodClassEquiv`). So the
orbit zeta function is the pushforward of the torsion-labelled one
(`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul`),
which `AddCircle.orbitZeta_torsionLabel_eq` computes, and

`ζ_orb = 1 + (∑_{c ∈ T} |det (1 - A)|⁻¹ e^(-j c)) (ζ_A (e^[γ₀]) - 1)`,
`ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`

(`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`). Its
coefficient at `n • [γ₀] - j c`, `n ≥ 1`, is `[tⁿ] ζ_A / |det (1 - A)|` for every `c ∈ T`
(`TauCeti.SmoothMappingTorus.coeff_orbitZeta_closedOrbitHomologyClass_of_coe_eq_smul`); that is,
at every class of time period `n ≥ 1`, whatever its torsion part
(`TauCeti.SmoothMappingTorus.coeff_orbitZeta_of_coe_eq_smul`). It vanishes at every class not of
the form `n • [γ₀] - j c` with `n ≥ 0`
(`TauCeti.SmoothMappingTorus.coeff_orbitZeta_closedOrbitHomologyClass_eq_zero_of_coe_eq_smul`).
The nonconstant coefficients of `ζ_A` are thus shared equally among the `|det (1 - A)|` classes
over each period, and the refined series is not the univariate one placed on the multiples of
`[γ₀]`, unless `det (1 - A) = ±1`. Then `T` is trivial, as for the cat map, and
`ζ_orb = ζ_A (e^[γ₀])` (`TauCeti.SmoothMappingTorus.`
`orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one`). For the cat map,
`det (1 - P) = -1`, and the refined series is `1 - e^[γ₀] - 2 e^(2 [γ₀]) - 3 e^(3 [γ₀]) - ⋯`,
with vacuum coefficient `1` (`TauCeti.SmoothMappingTorus.`
`orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul`).

**Perturbations.** A diffeomorphism `ψ` of the torus homotopic to `x ↦ A • x` whose iterates have
only nondegenerate fixed points, such as a generic perturbation of `x ↦ A • x`, has the same
univariate orbit zeta function `exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`, even when some `Aⁿ` has
eigenvalue `1` (`TauCeti.SmoothMappingTorus.`
`mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_homotopic_smul`): both are the fixed-point
index zeta function of `x ↦ A • x`, which is its Lefschetz zeta function
(`AddCircle.fixedPointIndexZeta_generalLinearGroup_smul_eq_lefschetzZeta`). For a perturbation of
the identity of a torus of positive dimension it is `1`
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_one_of_homotopic_id`).

The statements are about any choice of points `x i`, one on each periodic orbit of `φ`, of least
periods `d i`; such a choice exists
(`Function.exists_forall_mem_periodicPts_existsUnique_iterate_eq`).

## Main results

* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul`:
  the univariate orbit zeta function of the mapping torus of `x ↦ A • x` is its Lefschetz zeta
  function.
* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_subst_exp_of_coe_eq_smul`: it
  is `exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`.
* `TauCeti.SmoothMappingTorus.`
  `mapRingHom_orbitZeta_eq_ofPowerSeries_charpolyRev_mul_of_coe_eq_smul`: on the two-torus with
  `det A = 1` it is `det (1 - t A) / (1 - t)²`.
* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul`: for
  the cat map it is `1 - t - 2 t² - 3 t³ - ⋯`.
* `TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul`: the
  orbit zeta function indexed by `H₁(Y_φ; ℤ)` is the pushforward of the torsion-labelled one.
* `TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`: the orbit
  zeta function indexed by `H₁(Y_φ; ℤ)` is `1 + P (ζ_A (e^[γ₀]) - 1)`, with
  `P = ∑_{c ∈ T} |det (1 - A)|⁻¹ e^(-j c)`.
* `TauCeti.SmoothMappingTorus.coeff_orbitZeta_closedOrbitHomologyClass_of_coe_eq_smul`,
  `TauCeti.SmoothMappingTorus.coeff_orbitZeta_closedOrbitHomologyClass_eq_zero_of_coe_eq_smul`: its
  coefficients and its support.
* `TauCeti.SmoothMappingTorus.coeff_orbitZeta_of_coe_eq_smul`: its coefficient at any class of time
  period `n ≥ 1` is `[tⁿ] ζ_A / |det (1 - A)|`.
* `TauCeti.SmoothMappingTorus.`
  `orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one`: when
  `det (1 - A) = ±1` it is `ζ_A (e^[γ₀])`.
* `TauCeti.SmoothMappingTorus.`
  `orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul`: for the cat map
  it is the image at `e^[γ₀]` of `1 - t - 2 t² - 3 t³ - ⋯`.
* `TauCeti.SmoothMappingTorus.`
  `mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_homotopic_smul`: the univariate orbit
  zeta function of a nondegenerate perturbation of `x ↦ A • x` is the Lefschetz zeta function of
  `x ↦ A • x`.
* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_one_of_homotopic_id`: for a nondegenerate
  perturbation of the identity it is `1`.

## References

* S. Smale, *Differentiable dynamical systems*, Bull. Amer. Math. Soc. 73 (1967), 747–817.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, Lemma 3.1.
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, Section 1.8.
-/

public section

noncomputable section

open Function Module
open scoped Manifold ContDiff PowerSeries

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {p : ℝ} [Fact (0 < p)] {ι : Type} [Fintype ι] [DecidableEq ι] {A : GL ι ℤ}
  {φ : (ι → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}
  {κ : Type*} {x : κ → ι → AddCircle p} {d : κ → ℕ}

variable (hφ : ⇑φ = fun y ↦ A • y) (hA : ∀ n, 0 < n → (1 - (A : Matrix ι ι ℤ) ^ n).det ≠ 0)
  (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  (k : Type) [Field k] [Algebra ℚ k]

open AddCircle in
include hφ hA hxd hd hmin hrep in
/-- **The orbit zeta function of the mapping torus of a linear torus automorphism is its
Lefschetz zeta function.** Let `A ∈ GL(ι, ℤ)` act on the torus `ι → AddCircle p` by the
diffeomorphism `φ(x) = A • x`, with `det (1 - Aⁿ) ≠ 0` for every `n ≥ 1`, let `x i` be points of
least periods `d i`, one on each periodic orbit of `φ`, and let `k` be a field of characteristic
zero. The pushforward of the orbit zeta function of the mapping torus of `φ` along the integral
time period is the image at `t = e^1` of the Lefschetz zeta function
`exp (∑_{n ≥ 1} L(φⁿ) tⁿ / n)` of `φ`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp)
        ((⟨φ, φ.continuous⟩ : C(ι → AddCircle p, ι → AddCircle p)).lefschetzZeta k) := by
  have := algebraRat.charZero k
  refine (mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff
    (fun n hn ↦ hφ ▸ (finite_ptsOfPeriod_generalLinearGroup_smul_iff p A n).2 (hA n hn)) hxd hd
    hmin hrep k).2 fun n _ ↦ ?_
  -- Both sides of the Lefschetz formula for `φⁿ` only see the map `⇑φ = fun y ↦ A • y`.
  suffices key : ∀ (f : (ι → AddCircle p) → ι → AddCircle p) (hf : Continuous f),
      f = (fun y ↦ A • y) →
      ((∑ᶠ y : {y : ι → AddCircle p // f^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) f^[n] y)) :
          ℤ) : ℤ) : k) =
        (⟨f^[n], hf.iterate n⟩ : C(ι → AddCircle p, ι → AddCircle p)).lefschetzNumber k from
    key φ φ.continuous hφ
  rintro f hf rfl
  exact
    finsum_sign_det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul_eq_lefschetzNumber
      p k A n

include hφ hA hxd hd hmin hrep in
/-- **The orbit zeta function of the mapping torus of a linear torus automorphism.** Under the
hypotheses of
`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul`,
the pushforward of the orbit zeta function of the mapping torus of `φ(x) = A • x` along the integral
time period is the image at `t = e^1` of `exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_subst_exp_of_coe_eq_smul :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) ((PowerSeries.exp k).subst
        (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : k))) := by
  rw [mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul hφ hA hxd hd hmin hrep k,
    AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ]
  -- `continuousMap_eq_smulVecHom` produces `ContinuousMap.ofClass`, while
  -- `lefschetzZeta_smulVecHom` is stated with `toContinuousMap`; the two agree by unfolding.
  erw [Matrix.lefschetzZeta_smulVecHom _ k (Fact.out : 0 < p).ne']

/-- **The orbit zeta function of the mapping torus of an area-preserving linear map of the
two-torus.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul`
on the two-torus `Fin 2 → AddCircle p`, if moreover `det A = 1`, the pushforward of the orbit zeta
function of the mapping torus of `φ(x) = A • x` along the integral time period is the image at
`t = e^1` of the homology determinant formula `det (1 - t A) / (1 - t)²`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_charpolyRev_mul_of_coe_eq_smul {A : GL (Fin 2) ℤ}
    {φ : (Fin 2 → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ),
      ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯ (Fin 2 → AddCircle p)}
    (hφ : ⇑φ = fun y ↦ A • y) (hA : ∀ n, 0 < n → (1 - (A : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det ≠ 0)
    {x : κ → Fin 2 → AddCircle p} (hxd : ∀ i, IsPeriodicPt φ (d i) (x i))
    (hd : ∀ i, 0 < d i) (hmin : ∀ i, minimalPeriod φ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
    (hdet : (A : Matrix (Fin 2) (Fin 2) ℤ).det = 1) :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp)
        ((((A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom k)).charpolyRev : PowerSeries k) *
          PowerSeries.mk 1 ^ 2) := by
  rw [mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul hφ hA hxd hd hmin hrep k,
    AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ]
  -- As above, `ContinuousMap.ofClass` and `toContinuousMap` agree by unfolding.
  erw [Matrix.lefschetzZeta_smulVecHom_fin_two_of_det_eq_one hdet k (Fact.out : 0 < p).ne']

/-- **The orbit zeta function of the mapping torus of Arnold's cat map.** Let `φ` be the cat map
`x ↦ P • x` of the torus `Fin 2 → AddCircle p`, `P = !![2, 1; 1, 1]`, and let `x i` be points of
least periods `d i`, one on each periodic orbit of `φ`. The pushforward of the orbit zeta function
of the mapping torus of `φ` along the integral time period is the image at `t = e^1` of
`(1 - 3 t + t²) / (1 - t)² = 1 - t - 2 t² - 3 t³ - ⋯`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul
    {φ : (Fin 2 → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ),
      ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯ (Fin 2 → AddCircle p)}
    (hφ : ⇑φ = fun y ↦ catMapUnit • y) {x : κ → Fin 2 → AddCircle p}
    (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod φ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y) :
    mapRingHom (RingHom.id ℚ) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta ℚ (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) (PowerSeries.mk fun n ↦ if n = 0 then 1 else -(n : ℚ)) := by
  have hA (n : ℕ) (hn : 0 < n) : (1 - (catMapUnit : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det ≠ 0 := by
    rw [coe_catMapUnit]
    exact (det_one_sub_catMap_pow_neg hn.ne').ne
  rw [mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_coe_eq_smul hφ hA hxd hd hmin hrep ℚ,
    AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ, coe_catMapUnit]
  -- As above, `ContinuousMap.ofClass` and `toContinuousMap` agree by unfolding.
  erw [lefschetzZeta_smulVecHom_catMap]

/-! ### The orbit zeta function indexed by `H₁(Y_φ; ℤ)` -/

section Homology

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- The map `(c, n) ↦ n [γ₀] - ι c` rescales time periods by `1`: it is an exponent map along which
Novikov series indexed by torsion labels and periods push forward to series indexed by
`H₁(Y_φ; ℤ)`. -/
theorem exists_period_rescale_torsionPeriodClassHom (hφ : ⇑φ = fun y ↦ A • y) :
    ∃ c > 0, ∀ a, timePeriodHom φ (torsionPeriodClassHom φ hφ a) =
      c * (Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ) a :=
  ⟨1, one_pos, fun a ↦ by simp⟩

/-- The Lefschetz sign of a point of period `n` of `φ(x) = A • x` is `sgn det (1 - Aⁿ)`. -/
private theorem sign_det_id_sub_fixedPointDerivative_iterate (hφ : ⇑φ = fun y ↦ A • y) (n : ℕ)
    {y : ι → AddCircle p} (hy : (⇑φ)^[n] y = y) :
    SignType.sign (LinearMap.det (LinearMap.id -
        fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[n] ⟨y, hy⟩)) =
      SignType.sign (1 - (A : Matrix ι ι ℤ) ^ n).det := by
  -- The fixed-point equation mentions `⇑φ`, so it is rewritten along with the map.
  revert hy
  rw [hφ]
  intro hy
  rw [AddCircle.det_id_sub_fixedPointDerivative_iterate_generalLinearGroup_smul p A n ⟨y, hy⟩,
    sign_intCast]

include hφ hA hxd hd in
/-- **The orbit zeta function of the mapping torus as a pushforward of the torsion-labelled one.**
Let `A ∈ GL(ι, ℤ)` act on the torus `ι → AddCircle p` by the diffeomorphism `φ(x) = A • x`, with
`det (1 - Aⁿ) ≠ 0` for every `n ≥ 1`, and let `x i` be distinct points of periods `d i > 0`, such as
one point on each periodic orbit of `φ`. Over a commutative `ℚ`-algebra `K`, the orbit zeta function
of the mapping torus of `φ`, with the closed orbits labelled by their classes in `H₁(Y_φ; ℤ)` and
their iterates by their Lefschetz signs, is the pushforward along `(c, n) ↦ n [γ₀] - ι c` of the
orbit zeta function with the orbits labelled by their torsion labels and periods
(`AddCircle.orbitZeta_torsionLabel_eq`). -/
theorem orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul
    (hx : Function.Injective x) :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      mapRingHom (RingHom.id K) (torsionPeriodClassHom φ hφ)
        (exists_period_rescale_torsionPeriodClassHom hφ)
        (orbitZeta K ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
          (fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i))
            (Fact.out : 0 < p).ne' ⟨x i, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt
              (hφ ▸ hxd i)⟩, (d i : ℤ)))
          (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det)) := by
  have hfin := tendsto_timePeriodHom_closedOrbitHomologyClass
    (fun n hn ↦ hφ ▸ (AddCircle.finite_ptsOfPeriod_generalLinearGroup_smul_iff p A n).2 (hA n hn))
    hx hxd hd
  rw [mapRingHom_orbitZeta _ _ _ (fun i ↦ by simpa using hd i) (by simpa using hfin)]
  congr 1
  · funext i
    exact closedOrbitHomologyClass_eq_torsionPeriodClassHom hφ (hA _ (hd i)) (hxd i)
  · funext i n
    exact congrArg _ (sign_det_id_sub_fixedPointDerivative_iterate hφ _ _)

include hφ hA hxd hd hmin hrep in
/-- **The orbit zeta function of the mapping torus of a linear torus automorphism, indexed by
`H₁(Y_φ; ℤ)`.** Let `A ∈ GL(ι, ℤ)` act on the torus `ι → AddCircle p` by the diffeomorphism
`φ(x) = A • x`, with `det (1 - Aⁿ) ≠ 0` for every `n ≥ 1`, and let `x i` be points of least
periods `d i`, one on each periodic orbit of `φ`. Let `[γ₀] ∈ H₁(Y_φ; ℤ)` be the class of the
closed orbit of period `1` through `0`, and `j : ℤⁱ / (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` the map induced by
the inclusion of the fibre (`TauCeti.SmoothMappingTorus.fiberCokernelHom`). Over a commutative
`ℚ`-algebra `K`, the orbit zeta function of the closed orbits of the suspension flow, in
`Nov(K, H₁(Y_φ; ℤ))` along the time period, is

`1 + (∑_{c} |det (1 - A)|⁻¹ e^(-j c)) (ζ_A (e^[γ₀]) - 1)`,

where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)` is the univariate zeta function of `A`. -/
theorem orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      1 + (∑ᶠ c, single (-fiberCokernelHom φ hφ c)
          (algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹)) *
        (ofPowerSeries (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))
          (timePeriodHom_closedOrbitHomologyClass_pos (isPeriodicPt_zero_of_coe_eq_smul hφ 1)
            one_pos) ((PowerSeries.exp K).subst
            (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) - 1) := by
  have : Finite ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero
      (Matrix.det_one_sub_ne_zero_of_pow (hA 1 one_pos))
  rw [orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul hφ hA hxd hd K
      (injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep),
    AddCircle.orbitZeta_torsionLabel_eq (Fact.out : 0 < p).ne' hA K (hφ ▸ hxd) hd (hφ ▸ hmin)
      (hφ ▸ hrep), map_add, _root_.map_one, _root_.map_mul, map_sub, _root_.map_one,
    map_finsum _ (Set.toFinite _), mapRingHom_ofPowerSeries (hφγ := by simp)]
  simp [mapRingHom_apply, map_single]

include hφ hA hxd hd hmin hrep in
/-- **The coefficients of the orbit zeta function indexed by `H₁(Y_φ; ℤ)`, by time period.**
Under the hypotheses of
`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`, the
coefficient of the orbit zeta function of the mapping torus at a class `h ∈ H₁(Y_φ; ℤ)` of time
period `n ≥ 1` is `[tⁿ] ζ_A / |det (1 - A)|`, where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)` is
the univariate zeta function of `A`. It depends only on the period: every torsion class receives
the same share of the coefficient of `ζ_A`. -/
theorem coeff_orbitZeta_of_coe_eq_smul
    {h : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1} {n : ℕ}
    (hh : intTimePeriodHom φ h = n) (hn : 0 < n) :
    (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff h =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹ *
        PowerSeries.coeff n ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  obtain ⟨⟨c, m⟩, rfl⟩ := (torsionPeriodClassEquiv φ hφ).surjective h
  rw [coe_torsionPeriodClassEquiv] at hh ⊢
  -- The period of `m [γ₀] - ι c` is `m`.
  obtain rfl : m = n := by simpa only [intTimePeriodHom_torsionPeriodClassHom] using hh
  rw [orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul hφ hA hxd hd K
      (injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep),
    mapRingHom_apply, coeff_map_of_injective _ _ _ (torsionPeriodClassHom_injective hφ)]
  exact AddCircle.coeff_orbitZeta_torsionLabel (Fact.out : 0 < p).ne' hA K (hφ ▸ hxd) hd
    (hφ ▸ hmin) (hφ ▸ hrep) c hn

include hφ hA hxd hd hmin hrep in
/-- **The coefficients of the orbit zeta function indexed by `H₁(Y_φ; ℤ)`.** Under the hypotheses
of `TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`, for every
class `c ∈ ℤⁱ / (1 - A) ℤⁱ`, the coefficient of the orbit zeta function at
`k • [γ₀] - j c`, `k ≥ 1`, is `[tᵏ] ζ_A / |det (1 - A)|`, where
`j = TauCeti.SmoothMappingTorus.fiberCokernelHom` is induced by the inclusion of the fibre. -/
theorem coeff_orbitZeta_closedOrbitHomologyClass_of_coe_eq_smul
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) {k : ℕ}
    (hk : 0 < k) :
    (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff
        (k • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
          fiberCokernelHom φ hφ c) =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹ *
        PowerSeries.coeff k ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  have h := torsionPeriodClassHom_apply hφ c k
  rw [natCast_zsmul] at h
  rw [← h]
  exact coeff_orbitZeta_of_coe_eq_smul hφ hA hxd hd hmin hrep K
    (intTimePeriodHom_torsionPeriodClassHom hφ (c, k)) hk

include hφ hxd hd in
/-- **The support of the orbit zeta function indexed by `H₁(Y_φ; ℤ)`.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`, except that the
`d i` need not be least periods, the `x i` need not represent the periodic orbits, and no
nondegeneracy of the iterates of `A` is assumed, the orbit zeta function vanishes at every class
that is not of the form `n • [γ₀] - j c` with `n ≥ 0`, where
`j = TauCeti.SmoothMappingTorus.fiberCokernelHom`. -/
theorem coeff_orbitZeta_closedOrbitHomologyClass_eq_zero_of_coe_eq_smul
    {h : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hh : ∀ (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup)
      (n : ℕ), n • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
        fiberCokernelHom φ hφ c ≠ h) :
    (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff h = 0 := by
  classical
  -- Every class is `m [γ₀] - j c`, by `TauCeti.SmoothMappingTorus.torsionPeriodClassEquiv`.
  obtain ⟨⟨c, m⟩, rfl⟩ := torsionPeriodClassHom_surjective hφ h
  rcases lt_or_ge m 0 with hm | hm
  · -- A class of negative time period lies below the support of `ζ - 1` and is not `0`.
    have hf := (mem_periodFiltration.1 (orbitZeta_sub_one_mem_periodFiltration (K := K)
      (γ := fun i ↦ closedOrbitHomologyClass (hxd i)) one_pos
      (fun i ↦ by rw [timePeriodHom_closedOrbitHomologyClass]; exact_mod_cast hd i)
      (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
        fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
          ⟨x i, ((hxd i).mul_const n).eq⟩))))) (torsionPeriodClassHom φ hφ (c, m))
      (by
        rw [timePeriodHom_torsionPeriodClassHom]
        exact_mod_cast hm.trans zero_lt_one)
    have hne : torsionPeriodClassHom φ hφ (c, m) ≠ 0 := fun h ↦
      hm.ne (congrArg Prod.snd ((injective_iff_map_eq_zero _).1
        (torsionPeriodClassHom_injective hφ) _ h))
    simpa [coeff_sub, sub_eq_zero, coeff_one, hne, -torsionPeriodClassHom_apply] using hf
  · lift m to ℕ using hm
    exact absurd (by rw [torsionPeriodClassHom_apply, natCast_zsmul]) (hh c m)

include hφ hA hxd hd hmin hrep in
/-- **Unimodular `1 - A`.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`, if moreover
`det (1 - A) = ±1`, as for Arnold's cat map, then the orbit zeta function indexed by `H₁(Y_φ; ℤ)`
is the univariate zeta function `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)` at `t = e^[γ₀]`. -/
theorem orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one
    (hdet : (1 - (A : Matrix ι ι ℤ)).det.natAbs = 1) :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      ofPowerSeries (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))
        (timePeriodHom_closedOrbitHomologyClass_pos (isPeriodicPt_zero_of_coe_eq_smul hφ 1)
          one_pos) ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  -- `ℤⁱ / (1 - A) ℤⁱ` has `|det (1 - A)| = 1` element, so the average over it is `1`.
  have hsub : Subsingleton
      ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.subsingleton_quotient_range_mulVecLin_of_isUnit_det (Int.isUnit_iff_natAbs_eq.2 hdet)
  rw [orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul hφ hA hxd hd hmin hrep K,
    finsum_eq_single _ 0 fun c hc ↦ absurd (Subsingleton.elim c 0) hc, hdet]
  simp

end Homology

/-- **The orbit zeta function of the mapping torus of Arnold's cat map, indexed by `H₁`.** Let `φ`
be the cat map `x ↦ P • x` of the torus `Fin 2 → AddCircle p`, `P = !![2, 1; 1, 1]`, and let `x i`
be points of least periods `d i`, one on each periodic orbit of `φ`. Since `det (1 - P) = -1`, the
orbit zeta function of the mapping torus of `φ`, with each closed orbit at its class in
`H₁(Y_φ; ℤ)`, is the image at `e^[γ₀]` of `(1 - 3 t + t²) / (1 - t)² = 1 - t - 2 t² - 3 t³ - ⋯`,
where `[γ₀]` is the class of the closed orbit of period `1` through `0`. -/
theorem orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul
    {φ : (Fin 2 → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ),
      ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯ (Fin 2 → AddCircle p)}
    (hφ : ⇑φ = fun y ↦ catMapUnit • y) {x : κ → Fin 2 → AddCircle p}
    (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod φ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y) :
    orbitZeta ℚ (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      ofPowerSeries (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))
        (timePeriodHom_closedOrbitHomologyClass_pos (isPeriodicPt_zero_of_coe_eq_smul hφ 1) one_pos)
        (PowerSeries.mk fun n ↦ if n = 0 then 1 else -(n : ℚ)) := by
  have hA (n : ℕ) (hn : 0 < n) : (1 - (catMapUnit : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det ≠ 0 := by
    rw [coe_catMapUnit]
    exact (det_one_sub_catMap_pow_neg hn.ne').ne
  rw [orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one hφ hA hxd hd hmin
    hrep ℚ (by rw [coe_catMapUnit, det_one_sub_catMap]; rfl), coe_catMapUnit,
    ← subst_exp_two_sub_trace_catMap_pow]
  congr 3
  ext n
  rw [det_one_sub_catMap_pow, Int.cast_sub, Int.cast_ofNat]

/-! ### Perturbations of a linear map -/

/-- **The orbit zeta function of a perturbation of a linear torus map.** Let `ψ` be a
diffeomorphism of the torus `ι → AddCircle p` homotopic to the map `x ↦ A • x` of some
`A ∈ GL(ι, ℤ)`, all of whose iterates have only nondegenerate fixed points, such as a generic
perturbation of `x ↦ A • x`, and let `x i` be points of least periods `d i > 0`, one on each
periodic orbit of `ψ`. Over a field `k` of characteristic zero, the pushforward of the orbit zeta
function of the mapping torus of `ψ` along the integral time period is the image at `t = e^1` of the
Lefschetz zeta function `exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)` of `f(x) = A • x`, whose Lefschetz numbers
are `L(fⁿ) = det (1 - Aⁿ)` (`Matrix.lefschetzZeta_smulVecHom`). No iterate of `f` needs to be
nondegenerate. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_of_homotopic_smul
    {ψ : (ι → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
      ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    (hnd : ∀ N, IsNondegenerateUpToPeriod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ψ N)
    (hψ : (⟨ψ, ψ.continuous⟩ : C(ι → AddCircle p, ι → AddCircle p)).Homotopic
      ⟨fun y ↦ A • y, continuous_const_smul A⟩) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑ψ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp)
        ((⟨fun y ↦ A • y, continuous_const_smul A⟩ :
          C(ι → AddCircle p, ι → AddCircle p)).lefschetzZeta k) := by
  rw [mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta hxd hd hmin hrep k hnd hψ,
    AddCircle.fixedPointIndexZeta_generalLinearGroup_smul_eq_lefschetzZeta]

omit [DecidableEq ι] in
/-- **The orbit zeta function of a perturbation of the identity of a torus is `1`.** Let `ψ` be a
diffeomorphism of a torus `ι → AddCircle p` of positive dimension, homotopic to the identity, all of
whose iterates have only nondegenerate fixed points, such as a generic Hamiltonian perturbation of
the identity of the two-torus, and let `x i` be points of least periods `d i > 0`, one on each
periodic orbit of `ψ`. Over a field `k` of characteristic zero, the pushforward of the orbit zeta
function of the mapping torus of `ψ` along the integral time period is `1`: its coefficient in every
positive period vanishes. The identity itself has only degenerate, nonisolated periodic points, and
its contribution is computed through the fixed-point index (`AddCircle.fixedPointIndexZeta_id`). -/
theorem mapRingHom_orbitZeta_eq_one_of_homotopic_id [Nonempty ι]
    {ψ : (ι → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
      ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}
    (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i)) (hd : ∀ i, 0 < d i)
    (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
    (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
    (hnd : ∀ N, IsNondegenerateUpToPeriod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) ψ N)
    (hψ : (⟨ψ, ψ.continuous⟩ : C(ι → AddCircle p, ι → AddCircle p)).Homotopic
      (ContinuousMap.id _)) :
    mapRingHom (RingHom.id k) (intTimePeriodHom ψ) (exists_period_rescale_intTimePeriodHom ψ)
        (orbitZeta k (timePeriodHom ψ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑ψ)^[d i * n]
              ⟨x i, ((hxd i).mul_const n).eq⟩)))) = 1 := by
  rw [mapRingHom_orbitZeta_eq_ofPowerSeries_fixedPointIndexZeta hxd hd hmin hrep k hnd hψ,
    AddCircle.fixedPointIndexZeta_id, _root_.map_one]

end TauCeti.SmoothMappingTorus
