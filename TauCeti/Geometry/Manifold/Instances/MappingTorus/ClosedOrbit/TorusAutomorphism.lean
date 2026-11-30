/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Lefschetz
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Dynamics.TorusAutomorphism.Torsion.Zeta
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

**The classes of the closed orbits.** Without the specialization, the orbit zeta function keeps
the class of each closed orbit in `H₁(Y_φ; ℤ)`, torsion included. Let `T = ℤⁱ ⧸ (1 - A) ℤⁱ`, a
finite group with `|det (1 - A)|` elements, let `ι : T → H₁(Y_φ; ℤ)` be the injective map induced
by the inclusion of the fibre (`TauCeti.SmoothMappingTorus.fiberCokernelHom`), and let `[γ₀]` be
the class of the closed orbit of period `1` through the fixed point `0`. A point `y` of period `d`
has closed orbit of class `d [γ₀] - ι (τ_d y)`, where `τ_d y ∈ T` is its torsion label
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_nsmul_sub_fiberCokernelHom`). The map
`(c, n) ↦ n [γ₀] - ι c` from `T × ℤ` is injective and sends the period `n` to the time period
(`TauCeti.SmoothMappingTorus.timePeriodHom_fiberCokernelHom`), so the orbit zeta function of the
mapping torus is the pushforward of the torsion-labelled orbit zeta function of `x ↦ A • x`
(`AddCircle.orbitZeta_torsionLabel_eq`). With the Lefschetz signs
`sgn det (1 - dφⁿ) = sgn det (1 - Aⁿ)` of the iterates, it is

`ζ_orb = 1 + (∑_{c ∈ T} |det (1 - A)|⁻¹ e^(ι c)) (ζ_A (e^[γ₀]) - 1)`,
`ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`

(`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`). For `n ≥ 1`
each of the `|det (1 - A)|` classes `n [γ₀] + ι c` receives the same coefficient
`[tⁿ] ζ_A / |det (1 - A)|`
(`TauCeti.SmoothMappingTorus.coeff_orbitZeta_closedOrbitHomologyClass_nsmul_add`); so the
refined series is not the univariate one placed on the multiples of `[γ₀]`, except when
`det (1 - A) = ±1`, where it is `ζ_A (e^[γ₀])`
(`TauCeti.SmoothMappingTorus.`
`orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one`). For the cat map,
`det (1 - P) = -1`, and the refined series is `1 - e^[γ₀] - 2 e^(2 [γ₀]) - 3 e^(3 [γ₀]) - ⋯`,
with vacuum coefficient `1` (`TauCeti.SmoothMappingTorus.`
`orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul`).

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
* `TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`: the orbit
  zeta function of the mapping torus of `x ↦ A • x`, indexed by `H₁(Y_φ; ℤ)`, is
  `1 + (∑_{c ∈ T} |det (1 - A)|⁻¹ e^(ι c)) (ζ_A (e^[γ₀]) - 1)`.
* `TauCeti.SmoothMappingTorus.coeff_orbitZeta_closedOrbitHomologyClass_nsmul_add`: its coefficient
  at `n [γ₀] + ι c`, `n ≥ 1`, is `[tⁿ] ζ_A / |det (1 - A)|`.
* `TauCeti.SmoothMappingTorus.`
  `orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one`: when
  `det (1 - A) = ±1` it is `ζ_A (e^[γ₀])`.
* `TauCeti.SmoothMappingTorus.`
  `orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_coe_eq_catMapUnit_smul`: for the cat map
  it is the image at `e^[γ₀]` of `1 - t - 2 t² - 3 t³ - ⋯`.

## References

* S. Smale, *Differentiable dynamical systems*, Bull. Amer. Math. Soc. 73 (1967), 747–817.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, Lemma 3.1.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, Section 1.8.
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
-/

public section

noncomputable section

open Filter Function Module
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

/-! ### The orbit zeta function refined by the classes of `H₁(Y_φ; ℤ)` -/

section HomologyZeta

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- **Fibre classes have time period zero.** The classes of `H₁(Y_φ; ℤ)` coming from torsion labels
through the inclusion of the fibre have time period `∫ dt = 0`. -/
@[simp]
theorem timePeriodHom_fiberCokernelHom
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :
    timePeriodHom φ (fiberCokernelHom φ hφ c) = 0 := by
  induction c using QuotientAddGroup.induction_on with | H v => ?_
  have hincl : fiberInclusion φ = ⟨mk φ 0, (contMDiff_mk φ 0).continuous⟩ :=
    ContinuousMap.ext fun _ ↦ fiberInclusion_apply _
  rw [fiberCokernelHom_mk, hincl, timePeriodHom_singularHomologyMap_mk]

/-- The homomorphism `(c, n) ↦ n [γ₀] - ι c` from torsion labels and periods to `H₁(Y_φ; ℤ)`, where
`[γ₀]` is the class of the closed orbit of period `1` through `0` and `ι` is the inclusion of the
fibre (`TauCeti.SmoothMappingTorus.fiberCokernelHom`). -/
private def torsionPeriodHom (h0 : IsPeriodicPt φ 1 0) :
    ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ →+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  (zmultiplesHom _ (closedOrbitHomologyClass h0)).comp (AddMonoidHom.snd _ ℤ) -
    (fiberCokernelHom φ hφ).comp (AddMonoidHom.fst _ ℤ)

private theorem torsionPeriodHom_apply (h0 : IsPeriodicPt φ 1 0)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) (n : ℤ) :
    torsionPeriodHom hφ h0 (c, n) = n • closedOrbitHomologyClass h0 - fiberCokernelHom φ hφ c :=
  (rfl)

/-- `(c, n) ↦ n [γ₀] - ι c` sends the period `n` to the time period. -/
private theorem timePeriodHom_torsionPeriodHom (h0 : IsPeriodicPt φ 1 0)
    (h : ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ) :
    timePeriodHom φ (torsionPeriodHom hφ h0 h) =
      1 * (Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ) h := by
  obtain ⟨c, n⟩ := h
  simp [torsionPeriodHom_apply]

/-- `(c, n) ↦ n [γ₀] - ι c` is injective: the time period recovers `n`, and `ι` is injective. -/
private theorem torsionPeriodHom_injective (h0 : IsPeriodicPt φ 1 0) :
    Injective (torsionPeriodHom hφ h0) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, n⟩ h
  obtain rfl : n = 0 := by
    have := congrArg (timePeriodHom φ) h
    rw [timePeriodHom_torsionPeriodHom, map_zero] at this
    simpa using this
  rw [torsionPeriodHom_apply, zero_smul, zero_sub, neg_eq_zero,
    ← map_zero (fiberCokernelHom φ hφ)] at h
  rw [fiberCokernelHom_injective hφ h, Prod.mk_zero_zero]

include hφ in
/-- The Lefschetz sign of a fixed point of `φᵐ` is `sgn det (1 - Aᵐ)`. -/
private theorem sign_det_id_sub_fixedPointDerivative_iterate {m : ℕ} {y : ι → AddCircle p}
    (hy : (⇑φ)^[m] y = y) :
    (SignType.sign (LinearMap.det (LinearMap.id -
        fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[m] ⟨y, hy⟩)) : ℤ) =
      SignType.sign (1 - (A : Matrix ι ι ℤ) ^ m).det := by
  -- The sign only sees the map `(⇑φ)^[m] = fun z ↦ Aᵐ • z`, which the fixed point depends on.
  suffices key : ∀ (g : (ι → AddCircle p) → ι → AddCircle p) (hg : g y = y),
      g = (fun z ↦ (A ^ m) • z) →
      (SignType.sign (LinearMap.det (LinearMap.id -
        fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) g ⟨y, hg⟩)) : ℤ) =
        SignType.sign (1 - (A : Matrix ι ι ℤ) ^ m).det from
    key _ hy (by rw [hφ, smul_iterate])
  rintro g hg rfl
  rw [AddCircle.det_id_sub_fixedPointDerivative_generalLinearGroup_smul p (A ^ m) ⟨y, hg⟩,
    sign_intCast, Units.val_pow_eq_pow_val]

include hA hd hrep in
/-- The orbit zeta function of the mapping torus is the pushforward of the torsion-labelled orbit
zeta function of `x ↦ A • x` along `(c, n) ↦ n [γ₀] - ι c`. -/
private theorem orbitZeta_closedOrbitHomologyClass_eq_mapRingHom (h0 : IsPeriodicPt φ 1 0) :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      mapRingHom (RingHom.id K) (torsionPeriodHom hφ h0)
        ⟨1, one_pos, timePeriodHom_torsionPeriodHom hφ h0⟩
        (orbitZeta K ((Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ))
          (fun i ↦ (Matrix.torsionLabel p (A : Matrix ι ι ℤ) (d i) (hA _ (hd i))
            (Fact.out : 0 < p).ne' ⟨x i, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt
              (hφ ▸ hxd i)⟩, (d i : ℤ)))
          (fun i n ↦ SignType.sign (1 - (A : Matrix ι ι ℤ) ^ (d i * n)).det)) := by
  have hx : Injective x :=
    injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep
  have hfin : Tendsto (fun i ↦ (d i : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_cofinite_atTop_of_finite_ptsOfPeriod
      (fun n hn ↦ hφ ▸ (AddCircle.finite_ptsOfPeriod_generalLinearGroup_smul_iff p A n).2 (hA n hn))
      hx hxd hd)
  rw [mapRingHom_orbitZeta _ _ _ (fun i ↦ by simpa using hd i) (by simpa using hfin)]
  congr 1
  · funext i
    rw [Function.comp_apply, torsionPeriodHom_apply, natCast_zsmul,
      closedOrbitHomologyClass_eq_nsmul_sub_fiberCokernelHom hφ (hA _ (hd i)) (hxd i) h0]
  · funext i n
    exact sign_det_id_sub_fixedPointDerivative_iterate hφ _

include hA hd hmin hrep in
/-- **The orbit zeta function of the mapping torus of a linear torus automorphism, indexed by
`H₁(Y_φ; ℤ)`.** Let `A ∈ GL(ι, ℤ)` act on the torus `ι → AddCircle p` by the diffeomorphism
`φ(x) = A • x`, with `det (1 - Aⁿ) ≠ 0` for every `n ≥ 1`, and let `x i` be points of least
periods `d i`, one on each periodic orbit of `φ`. Let `[γ₀]` be the class of the closed orbit of
period `1` through `0`, and `ι : ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` the inclusion of the fibre. Over a
commutative `ℚ`-algebra `K`, the orbit zeta function of the mapping torus of `φ`, with each closed
orbit at its class in `H₁(Y_φ; ℤ)` and with the Lefschetz signs of the iterates, is

`1 + (∑_{c} |det (1 - A)|⁻¹ e^(ι c)) (ζ_A (e^[γ₀]) - 1)`,

where `ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)` is the univariate zeta function of `A`. -/
theorem orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul (h0 : IsPeriodicPt φ 1 0) :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      1 + (∑ᶠ c, single (fiberCokernelHom φ hφ c)
          (algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹)) *
        (ofPowerSeries (closedOrbitHomologyClass h0)
          (timePeriodHom_closedOrbitHomologyClass_pos h0 one_pos) ((PowerSeries.exp K).subst
            (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) - 1) := by
  have : Finite ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    Matrix.finite_quotient_range_mulVecLin_of_det_ne_zero
      (Matrix.det_one_sub_ne_zero_of_pow (hA 1 one_pos))
  rw [orbitZeta_closedOrbitHomologyClass_eq_mapRingHom hφ hA hxd hd hrep K h0,
    AddCircle.orbitZeta_torsionLabel_eq (Fact.out : 0 < p).ne' hA K (hφ ▸ hxd) hd (hφ ▸ hmin)
      (hφ ▸ hrep)]
  -- The exponent `e^(0, 1)` goes to `e^[γ₀]`, and `e^(c, 0)` to `e^(-ι c)`.
  have hγ₀ : ∀ γ (hγ : 0 < timePeriodHom φ γ), γ = closedOrbitHomologyClass h0 →
      ∀ f : K⟦X⟧, ofPowerSeries γ hγ f = ofPowerSeries (closedOrbitHomologyClass h0)
        (timePeriodHom_closedOrbitHomologyClass_pos h0 one_pos) f := by
    rintro γ hγ rfl f
    rfl
  rw [_root_.map_add, _root_.map_one, _root_.map_mul, _root_.map_sub, _root_.map_one,
    mapRingHom_ofPowerSeries (hφγ := by simp [torsionPeriodHom_apply]), PowerSeries.map_id, id_eq,
    hγ₀ _ _ (by simp [torsionPeriodHom_apply]), map_finsum _ (Set.toFinite _)]
  congr 2
  rw [← finsum_comp_equiv (Equiv.neg _)]
  refine finsum_congr fun c ↦ ?_
  simp [mapRingHom_apply, map_single, torsionPeriodHom_apply]

include hA hd hmin hrep in
/-- **Each torsion class receives an equal share.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`, for `n ≥ 1` and
every torsion label `c`, the coefficient of the orbit zeta function of the mapping torus at the
class `n [γ₀] + ι c` is `[tⁿ] ζ_A / |det (1 - A)|`, where
`ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`. -/
theorem coeff_orbitZeta_closedOrbitHomologyClass_nsmul_add (h0 : IsPeriodicPt φ 1 0)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) {n : ℕ}
    (hn : 0 < n) :
    (orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩)))).coeff
        (n • closedOrbitHomologyClass h0 + fiberCokernelHom φ hφ c) =
      algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹ *
        PowerSeries.coeff n ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  have hclass : n • closedOrbitHomologyClass h0 + fiberCokernelHom φ hφ c =
      torsionPeriodHom hφ h0 (-c, n) := by
    rw [torsionPeriodHom_apply, map_neg, sub_neg_eq_add, natCast_zsmul]
  rw [orbitZeta_closedOrbitHomologyClass_eq_mapRingHom hφ hA hxd hd hrep K h0, hclass,
    mapRingHom_apply, coeff_map_of_injective _ _ _ (torsionPeriodHom_injective hφ h0)]
  exact AddCircle.coeff_orbitZeta_torsionLabel (Fact.out : 0 < p).ne' hA K (hφ ▸ hxd) hd
    (hφ ▸ hmin) (hφ ▸ hrep) (-c) hn

include hφ hA hd hmin hrep in
/-- **The unimodular case.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul`, if moreover
`det (1 - A) = ±1`, so that `H₁(Y_φ; ℤ)` has no torsion coming from the fibre, the orbit zeta
function of the mapping torus of `φ` is `ζ_A (e^[γ₀])`, where
`ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`. -/
theorem orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one
    (h0 : IsPeriodicPt φ 1 0) (hA₁ : (1 - (A : Matrix ι ι ℤ)).det.natAbs = 1) :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      ofPowerSeries (closedOrbitHomologyClass h0)
        (timePeriodHom_closedOrbitHomologyClass_pos h0 one_pos) ((PowerSeries.exp K).subst
          (PowerSeries.mk fun n ↦ (n : ℚ)⁻¹ • ((1 - (A : Matrix ι ι ℤ) ^ n).det : K))) := by
  -- The group of torsion labels has `|det (1 - A)| = 1` element.
  have : Subsingleton
      ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) :=
    (Nat.card_eq_one_iff_unique.1
      ((Matrix.natCard_quotient_range_mulVecLin_eq_natAbs_det _).trans hA₁)).1
  rw [orbitZeta_closedOrbitHomologyClass_eq_of_coe_eq_smul hφ hA hxd hd hmin hrep K h0,
    finsum_eq_single _ 0 fun c hc ↦ (hc (Subsingleton.elim c 0)).elim, map_zero, hA₁]
  simp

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
    (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y) (h0 : IsPeriodicPt φ 1 0) :
    orbitZeta ℚ (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      ofPowerSeries (closedOrbitHomologyClass h0)
        (timePeriodHom_closedOrbitHomologyClass_pos h0 one_pos)
        (PowerSeries.mk fun n ↦ if n = 0 then 1 else -(n : ℚ)) := by
  have hA (n : ℕ) (hn : 0 < n) : (1 - (catMapUnit : Matrix (Fin 2) (Fin 2) ℤ) ^ n).det ≠ 0 := by
    rw [coe_catMapUnit]
    exact (det_one_sub_catMap_pow_neg hn.ne').ne
  rw [orbitZeta_closedOrbitHomologyClass_eq_ofPowerSeries_of_natAbs_det_eq_one hφ hA hxd hd hmin
    hrep ℚ h0 (by rw [coe_catMapUnit, det_one_sub_catMap]; rfl), coe_catMapUnit,
    ← subst_exp_two_sub_trace_catMap_pow]
  congr 3
  ext n
  rw [det_one_sub_catMap_pow, Int.cast_sub, Int.cast_ofNat]

end HomologyZeta

end TauCeti.SmoothMappingTorus
