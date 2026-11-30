/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.TorusAutomorphism.Torsion.Zeta
public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.TimeClass
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Lefschetz
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel
import TauCeti.LinearAlgebra.FreeModule.Int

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

The statements are about any choice of points `x i`, one on each periodic orbit of `φ`, of least
periods `d i`; such a choice exists
(`Function.exists_forall_mem_periodicPts_existsUnique_iterate_eq`).

**The first homology of `Y_φ`.** Let `T = ℤⁱ ⧸ (1 - A) ℤⁱ`, let `ι : T → H₁(Y_φ; ℤ)` be induced by
the inclusion of the fibre (`TauCeti.SmoothMappingTorus.fiberCokernelHom`, injective by the Wang
sequence) and let `[γ₀]` be the class of the closed orbit of period `1` through the fixed point `0`.
The map `(c, n) ↦ n [γ₀] - ι c` is an isomorphism `T × ℤ ≃ H₁(Y_φ; ℤ)`
(`TauCeti.SmoothMappingTorus.torsionPeriodEquiv`): the time period `N` reads off `n`, and a class
of time period `0` comes from the fibre, since the torus is path-connected
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`). In these coordinates the
class of the closed orbit through a point `x` of period `d` is `(τ_d x, d)`, its torsion label
(`Matrix.torsionLabel`) and its period
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodHom`), by the comparison of
closed orbits of the same period
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero`).

**The zeta function indexed by `H₁(Y_φ; ℤ)`.** So the orbit zeta function of the mapping torus,
whose orbits are labelled by their classes in `H₁(Y_φ; ℤ)`, is the pushforward of the orbit zeta
function of `A` labelled by torsion labels and periods
(`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_torsionPeriodHom`), with the Lefschetz signs
`sgn det (1 - d(φⁿ)_x) = sgn det (1 - Aⁿ)`
(`TauCeti.SmoothMappingTorus.det_id_sub_fixedPointDerivative_iterate_of_coe_eq_smul`). By its
computation `AddCircle.orbitZeta_torsionLabel_eq`, the orbit zeta function is

`1 + (∑_{c ∈ T} |det (1 - A)|⁻¹ e^(-ι c)) (ζ_A (e^[γ₀]) - 1)`

with `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`
(`TauCeti.SmoothMappingTorus.orbitZeta_eq_one_add_finsum_single_mul_of_coe_eq_smul`). Every class
of `H₁(Y_φ; ℤ)` of time period `n ≥ 1` has the coefficient `[tⁿ] ζ_A / |det (1 - A)|`
(`TauCeti.SmoothMappingTorus.coeff_orbitZeta_of_intTimePeriodHom_eq`): the torsion refinement
divides each nonconstant coefficient of the univariate zeta function evenly among the classes of
that period.

## Main definitions

* `TauCeti.SmoothMappingTorus.torsionPeriodHom`, `TauCeti.SmoothMappingTorus.torsionPeriodEquiv`:
  the coordinates `(c, n) ↦ n [γ₀] - ι c` of `H₁(Y_φ; ℤ)` by torsion labels and periods.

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
* `TauCeti.SmoothMappingTorus.torsionPeriodEquiv`: `H₁(Y_φ; ℤ) ≃ ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ`.
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodHom`: in these coordinates
  the class of a closed orbit is its torsion label and its period.
* `TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_torsionPeriodHom`,
  `TauCeti.SmoothMappingTorus.orbitZeta_eq_one_add_finsum_single_mul_of_coe_eq_smul`: the orbit
  zeta function indexed by `H₁(Y_φ; ℤ)`.
* `TauCeti.SmoothMappingTorus.coeff_orbitZeta_of_intTimePeriodHom_eq`: its coefficient at every
  class of time period `n ≥ 1` is `[tⁿ] ζ_A / |det (1 - A)|`.

## References

* S. Smale, *Differentiable dynamical systems*, Bull. Amer. Math. Soc. 73 (1967), 747–817.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, Lemma 3.1.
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
    AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ,
    Matrix.lefschetzZeta_smulVecHom _ k (Fact.out : 0 < p).ne']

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
    AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ,
    Matrix.lefschetzZeta_smulVecHom_fin_two_of_det_eq_one hdet k (Fact.out : 0 < p).ne']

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
    AddCircle.continuousMap_eq_smulVecHom (f := ⟨φ, φ.continuous⟩) hφ, coe_catMapUnit,
    lefschetzZeta_smulVecHom_catMap]

end TauCeti.SmoothMappingTorus

/-! ### The orbit zeta function indexed by the first homology of the mapping torus -/

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {p : ℝ} [Fact (0 < p)] {ι : Type} [Fintype ι] [DecidableEq ι] {A : GL ι ℤ}
  {φ : (ι → AddCircle p) ≃ₘ⟮ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ),
    ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)⟯ (ι → AddCircle p)}

/-- The point `0` of the torus is a fixed point, so a point of every period, of a diffeomorphism
acting by `x ↦ A • x`. -/
theorem isPeriodicPt_zero_of_coe_eq_smul (hφ : ⇑φ = fun y ↦ A • y) (n : ℕ) :
    IsPeriodicPt φ n 0 :=
  hφ ▸ AddCircle.isPeriodicPt_generalLinearGroup_smul_zero p A n

/-- **The Lefschetz sign of a periodic point of a linear torus map.** If `φ` acts by
`x ↦ A • x`, then at every fixed point `x` of `φ^[n]`, `det (1 - d(φ^[n])_x) = det (1 - Aⁿ)`. -/
theorem det_id_sub_fixedPointDerivative_iterate_of_coe_eq_smul (hφ : ⇑φ = fun y ↦ A • y)
    {n : ℕ} {x : ι → AddCircle p} (hx : IsPeriodicPt φ n x) :
    LinearMap.det (LinearMap.id - fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
      (⇑φ)^[n] ⟨x, hx.eq⟩) = ((1 - (A : Matrix ι ι ℤ) ^ n).det : ℝ) := by
  -- `φ^[n]` acts by `Aⁿ`; generalize it to rewrite under the fixed-point subtype.
  suffices key : ∀ (f : (ι → AddCircle p) → ι → AddCircle p) (hf : f x = x),
      f = (fun y ↦ (A ^ n) • y) →
      LinearMap.det (LinearMap.id - fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))
        f ⟨x, hf⟩) = ((1 - (A : Matrix ι ι ℤ) ^ n).det : ℝ) from
    key _ hx.eq (by rw [hφ, smul_iterate])
  rintro f hf rfl
  rw [AddCircle.det_id_sub_fixedPointDerivative_generalLinearGroup_smul p (A ^ n) ⟨x, hf⟩,
    Units.val_pow_eq_pow_val]

variable (φ) in
/-- **The torsion and period coordinates of `H₁(Y_φ; ℤ)`.** For a diffeomorphism `φ` of the
torus acting by `x ↦ A • x`, the additive map `ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ → H₁(Y_φ; ℤ)`,
`(c, n) ↦ n [γ₀] - ι c`, where `[γ₀]` is the class of the closed orbit of period `1` through the
fixed point `0` and `ι` is induced by the inclusion of the fibre
(`TauCeti.SmoothMappingTorus.fiberCokernelHom`). It sends the torsion label and the period of a
periodic point to the class of its closed orbit
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodHom`), and it is bijective
(`TauCeti.SmoothMappingTorus.torsionPeriodEquiv`). -/
def torsionPeriodHom (hφ : ⇑φ = fun y ↦ A • y) :
    ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ →+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  (zmultiplesHom _ (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))).comp
      (AddMonoidHom.snd _ _) -
    (fiberCokernelHom φ hφ).comp (AddMonoidHom.fst _ _)

@[simp]
theorem torsionPeriodHom_apply (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) (n : ℤ) :
    torsionPeriodHom φ hφ (c, n) =
      n • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
        fiberCokernelHom φ hφ c :=
  (rfl)

/-- **The class of a closed orbit in torsion and period coordinates.** For a point `x` of period
`d` of `φ x = A • x` with `det (1 - Aᵈ) ≠ 0`, the class of its closed orbit is
`d [γ₀] - ι (τ_d x)`, the image under `TauCeti.SmoothMappingTorus.torsionPeriodHom` of its torsion
label `τ_d x` and its period `d`. -/
theorem closedOrbitHomologyClass_eq_torsionPeriodHom (hφ : ⇑φ = fun y ↦ A • y) {d : ℕ}
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {x : ι → AddCircle p}
    (hx : IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx = torsionPeriodHom φ hφ
      (Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
        ⟨x, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx)⟩, d) := by
  have h0 := isPeriodicPt_zero_of_coe_eq_smul hφ d
  -- The closed orbit of period `d` through `0` is `d` times the one of period `1`.
  have hmul : ∀ {m : ℕ} (h : IsPeriodicPt φ m 0), m = d * 1 →
      closedOrbitHomologyClass h = d • closedOrbitHomologyClass
        (isPeriodicPt_zero_of_coe_eq_smul hφ 1) := by
    rintro _ _ rfl
    exact closedOrbitHomologyClass_const_mul _ d
  have h := closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hx h0
  rw [sub_eq_iff_eq_add] at h
  rw [torsionPeriodHom_apply, natCast_zsmul, ← hmul h0 (mul_one d).symm, h]
  abel

/-- The classes of `H₁(Y_φ; ℤ)` coming from the fibre through
`TauCeti.SmoothMappingTorus.fiberCokernelHom` have time period `0`. -/
@[simp]
theorem intTimePeriodHom_fiberCokernelHom (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :
    intTimePeriodHom φ (fiberCokernelHom φ hφ c) = 0 := by
  induction c using QuotientAddGroup.induction_on with | H v => ?_
  rw [fiberCokernelHom_mk]
  exact (intTimePeriodHom_eq_zero_iff_mem_range φ _).2 ⟨_, rfl⟩

/-- The time period of the image of `(c, n)` under
`TauCeti.SmoothMappingTorus.torsionPeriodHom` is `n`: the classes coming from the fibre have time
period `0`, and the closed orbit through `0` of period `1` has time period `1`. -/
theorem intTimePeriodHom_torsionPeriodHom (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) (n : ℤ) :
    intTimePeriodHom φ (torsionPeriodHom φ hφ (c, n)) = n := by
  simp

/-- The coordinates `TauCeti.SmoothMappingTorus.torsionPeriodHom` of `H₁(Y_φ; ℤ)` are injective:
the time period recovers the period, and the inclusion of the fibre is injective on
`ℤⁱ ⧸ (1 - A) ℤⁱ` (`TauCeti.SmoothMappingTorus.fiberCokernelHom_injective`). -/
theorem torsionPeriodHom_injective (hφ : ⇑φ = fun y ↦ A • y) :
    Injective (torsionPeriodHom φ hφ) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, n⟩ h
  obtain rfl : n = 0 := by
    rw [← intTimePeriodHom_torsionPeriodHom hφ c n, h, map_zero]
  rw [torsionPeriodHom_apply, zero_smul, zero_sub, neg_eq_zero] at h
  rw [(fiberCokernelHom_injective hφ).eq_iff.1 (h.trans (map_zero _).symm), Prod.mk_zero_zero]

/-- The coordinates `TauCeti.SmoothMappingTorus.torsionPeriodHom` of `H₁(Y_φ; ℤ)` are surjective:
a class `h` differs from `N(h) [γ₀]` by a class of time period `0`, which comes from the fibre
since the torus is path-connected
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`). -/
theorem torsionPeriodHom_surjective (hφ : ⇑φ = fun y ↦ A • y) :
    Surjective (torsionPeriodHom φ hφ) := by
  intro h
  set γ₀ := closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1)
  obtain ⟨z, hz⟩ := (intTimePeriodHom_eq_zero_iff_mem_range φ (h - intTimePeriodHom φ h • γ₀)).1
    (by simp [γ₀])
  refine ⟨(-QuotientAddGroup.mk ((torusFirstHomologyEquiv (fun _ : ι ↦ p)
    fun _ ↦ (Fact.out : 0 < p).ne') z), intTimePeriodHom φ h), ?_⟩
  rw [torsionPeriodHom_apply, map_neg, fiberCokernelHom_mk, LinearEquiv.symm_apply_apply, hz]
  abel

variable (φ) in
/-- **The first homology of the mapping torus of a linear torus automorphism.** For a
diffeomorphism `φ` of the torus `ι → AddCircle p` acting by `x ↦ A • x`,
`H₁(Y_φ; ℤ) ≃ ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ` through `(c, n) ↦ n [γ₀] - ι c`
(`TauCeti.SmoothMappingTorus.torsionPeriodHom`). The second coordinate of a class is its time
period (`TauCeti.SmoothMappingTorus.intTimePeriodHom_torsionPeriodHom`). -/
def torsionPeriodEquiv (hφ : ⇑φ = fun y ↦ A • y) :
    ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ ≃+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  AddEquiv.ofBijective (torsionPeriodHom φ hφ)
    ⟨torsionPeriodHom_injective hφ, torsionPeriodHom_surjective hφ⟩

@[simp]
theorem coe_torsionPeriodEquiv (hφ : ⇑φ = fun y ↦ A • y) :
    ⇑(torsionPeriodEquiv φ hφ) = torsionPeriodHom φ hφ :=
  (rfl)

/-- The period coordinate of a class of `H₁(Y_φ; ℤ)` in
`TauCeti.SmoothMappingTorus.torsionPeriodEquiv` is its time period. -/
@[simp]
theorem snd_torsionPeriodEquiv_symm_apply (hφ : ⇑φ = fun y ↦ A • y)
    (h : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1) :
    ((torsionPeriodEquiv φ hφ).symm h).2 = intTimePeriodHom φ h := by
  conv_rhs => rw [← (torsionPeriodEquiv φ hφ).apply_symm_apply h]
  rw [coe_torsionPeriodEquiv, ← Prod.mk.eta (p := (torsionPeriodEquiv φ hφ).symm h),
    intTimePeriodHom_torsionPeriodHom]

/-- The time period rescales the period coordinate of
`TauCeti.SmoothMappingTorus.torsionPeriodHom` by `1`: it is an exponent map along which Novikov
series on `ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ`, graded by the period, push forward to `H₁(Y_φ; ℤ)`. -/
theorem exists_period_rescale_torsionPeriodHom (hφ : ⇑φ = fun y ↦ A • y) :
    ∃ c > 0, ∀ h, timePeriodHom φ (torsionPeriodHom φ hφ h) =
      c * ((Int.castAddHom ℝ).comp (AddMonoidHom.snd
        ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) ℤ)) h :=
  ⟨1, one_pos, fun ⟨c, n⟩ ↦ by
    rw [← intCast_intTimePeriodHom, intTimePeriodHom_torsionPeriodHom]
    simp⟩

variable (hφ : ⇑φ = fun y ↦ A • y) (hA : ∀ n, 0 < n → (1 - (A : Matrix ι ι ℤ) ^ n).det ≠ 0)
  {κ : Type*} {x : κ → ι → AddCircle p} {d : κ → ℕ}
  (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  (K : Type*) [CommRing K] [Algebra ℚ K]

include hφ hA hxd hd hrep in
/-- **The orbit zeta function of the mapping torus of a linear torus automorphism is the
pushforward of its torsion-labelled zeta function.** Let `A ∈ GL(ι, ℤ)` act on the torus
`ι → AddCircle p` by the diffeomorphism `φ(x) = A • x`, with `det (1 - Aⁿ) ≠ 0` for every
`n ≥ 1`, and let `x i` be points of least periods `d i`, one on each periodic orbit of `φ`. Over a
commutative `ℚ`-algebra `K`, the orbit zeta function of the mapping torus of `φ`, indexed by
`H₁(Y_φ; ℤ)`, is the pushforward along `TauCeti.SmoothMappingTorus.torsionPeriodHom` of the orbit
zeta function of `x ↦ A • x` with each orbit labelled by its torsion label and its period, as in
`AddCircle.orbitZeta_torsionLabel_eq`. -/
theorem orbitZeta_eq_mapRingHom_torsionPeriodHom :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      mapRingHom (RingHom.id K) (torsionPeriodHom φ hφ)
        (exists_period_rescale_torsionPeriodHom hφ)
        (orbitZeta K ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
          (fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i))
            (Fact.out : 0 < p).ne'
            ⟨x i, (AddCircle.isPeriodicPt_generalLinearGroup_smul_iff p A _).1 (hφ ▸ hxd i)⟩,
            (d i : ℤ)))
          (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det)) := by
  have hx : Injective x :=
    injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep
  have hfin := tendsto_timePeriodHom_closedOrbitHomologyClass
    (fun n hn ↦ hφ ▸ (AddCircle.finite_ptsOfPeriod_generalLinearGroup_smul_iff p A n).2 (hA n hn))
    hx hxd hd
  simp only [timePeriodHom_closedOrbitHomologyClass] at hfin
  rw [mapRingHom_orbitZeta _ _ _ (fun i ↦ by simp [hd i]) (by simpa using hfin)]
  congr 1
  · -- The class of each closed orbit is the image of its torsion label and period.
    exact funext fun i ↦ closedOrbitHomologyClass_eq_torsionPeriodHom hφ (hA _ (hd i)) (hxd i)
  · -- Its Lefschetz signs are those of the iterates of `A`.
    refine funext fun i ↦ funext fun n ↦ ?_
    rw [det_id_sub_fixedPointDerivative_iterate_of_coe_eq_smul hφ ((hxd i).mul_const n),
      sign_intCast]

include hφ hA hxd hd hmin hrep in
/-- **The orbit zeta function of the mapping torus of a linear torus automorphism, indexed by
`H₁(Y_φ; ℤ)`.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_torsionPeriodHom`, let `T = ℤⁱ ⧸ (1 - A) ℤⁱ`,
let `ι : T → H₁(Y_φ; ℤ)` be induced by the inclusion of the fibre and let `[γ₀]` be the class of
the closed orbit of period `1` through `0`. The orbit zeta function of the mapping torus of `φ` is

`1 + (∑_{c ∈ T} |det (1 - A)|⁻¹ e^(-ι c)) (ζ_A (e^[γ₀]) - 1)`,

where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)` is the univariate zeta function of `A`. -/
theorem orbitZeta_eq_one_add_finsum_single_mul_of_coe_eq_smul :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      1 + (∑ᶠ c, single (-fiberCokernelHom φ hφ c)
          (algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹)) *
        (ofPowerSeries (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))
          (by simp) ((PowerSeries.exp K).subst
            (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) - 1) := by
  -- The group of torsion labels is finite; the quotient by the submodule `(1 - A) ℤⁱ` is by
  -- definition the quotient by its underlying additive subgroup.
  have : Finite ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero
      (Matrix.det_one_sub_ne_zero_of_pow (hA 1 one_pos))
  have hxd' i : IsPeriodicPt (fun y ↦ A • y) (d i) (x i) := hφ ▸ hxd i
  have hmin' i : minimalPeriod (fun y ↦ A • y) (x i) = d i := hφ ▸ hmin i
  have hrep' : ∀ y ∈ periodicPts (fun y : ι → AddCircle p ↦ A • y),
      ∃! i, ∃ j, (fun y ↦ A • y)^[j] (x i) = y := hφ ▸ hrep
  rw [orbitZeta_eq_mapRingHom_torsionPeriodHom hφ hA hxd hd hrep K,
    AddCircle.orbitZeta_torsionLabel_eq (Fact.out : 0 < p).ne' hA K hxd' hd hmin' hrep',
    _root_.map_add, _root_.map_one, _root_.map_mul, _root_.map_sub, _root_.map_one,
    map_finsum _ (Set.toFinite _), mapRingHom_ofPowerSeries (hφγ := by simp)]
  simp [map_single, PowerSeries.map_id]

include hφ hA hxd hd hmin hrep in
/-- **Each class of a given period receives an equal share.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_torsionPeriodHom`, for `n ≥ 1` and every
`c ∈ ℤⁱ ⧸ (1 - A) ℤⁱ`, the coefficient of the orbit zeta function of the mapping torus of `φ` at
the class `n [γ₀] - ι c` (`TauCeti.SmoothMappingTorus.torsionPeriodHom`) is
`[tⁿ] ζ_A / |det (1 - A)|`, where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`. -/
theorem coeff_orbitZeta_torsionPeriodHom
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) {n : ℕ}
    (hn : 0 < n) :
    (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff (torsionPeriodHom φ hφ (c, n)) =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹ *
        PowerSeries.coeff n ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  rw [orbitZeta_eq_mapRingHom_torsionPeriodHom hφ hA hxd hd hrep K, mapRingHom_apply,
    coeff_map_of_injective _ _ _ (torsionPeriodHom_injective hφ)]
  exact AddCircle.coeff_orbitZeta_torsionLabel (Fact.out : 0 < p).ne' hA K (fun i ↦ hφ ▸ hxd i) hd
    (fun i ↦ hφ ▸ hmin i) (hφ ▸ hrep) c hn

include hφ hA hxd hd hmin hrep in
/-- **Every class of a given period receives an equal share.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_torsionPeriodHom`, for `n ≥ 1`, the coefficient
of the orbit zeta function of the mapping torus of `φ` at every class `h ∈ H₁(Y_φ; ℤ)` of time
period `n` is `[tⁿ] ζ_A / |det (1 - A)|`, where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`. -/
theorem coeff_orbitZeta_of_intTimePeriodHom_eq
    {h : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1} {n : ℕ}
    (hn : 0 < n) (hh : intTimePeriodHom φ h = n) :
    (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff h =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹ *
        PowerSeries.coeff n ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  obtain ⟨⟨c, m⟩, rfl⟩ := torsionPeriodHom_surjective hφ h
  obtain rfl : m = n := by rwa [intTimePeriodHom_torsionPeriodHom] at hh
  exact coeff_orbitZeta_torsionPeriodHom hφ hA hxd hd hmin hrep K c hn

end TauCeti.SmoothMappingTorus
