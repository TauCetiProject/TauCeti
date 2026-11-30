/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.TorusAutomorphism.Torsion.Zeta
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Lefschetz
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.TorsionLabel
import TauCeti.Geometry.Manifold.DeRham.MappingTorus.TimeClass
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

**The zeta function indexed by `H₁(Y_φ; ℤ)`.** Before specialization the orbit zeta function
keeps the integral class of each closed orbit. Let `T = ℤⁱ ⧸ (1 - A) ℤⁱ`, let `[γ₀]` be the class
of the closed orbit through the fixed point `0`, of time period `1`, and let
`ι : T → H₁(Y_φ; ℤ)` be induced by the inclusion of the fibre
(`TauCeti.SmoothMappingTorus.fiberCokernelHom`). The map `(c, n) ↦ n [γ₀] - ι c` is an isomorphism
`T × ℤ ≅ H₁(Y_φ; ℤ)` (`TauCeti.SmoothMappingTorus.torsionPeriodClassHom_injective`,
`TauCeti.SmoothMappingTorus.torsionPeriodClassHom_surjective`): its surjectivity is the Wang
sequence, through which the classes of time period zero are those of the fibre
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`). It sends the torsion label
`τ_d x` (`Matrix.torsionLabel`) and the period `d` of a periodic point `x` to the class of its
closed orbit (`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodClassHom`), so
the orbit zeta function of `Y_φ` is the pushforward of the orbit zeta function labelled by
torsion labels and periods
(`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul`), which
`AddCircle.orbitZeta_torsionLabel_eq` computes. Hence

`ζ_orb = 1 + (∑_{c ∈ T} |det (1 - A)|⁻¹ e^(-ι c)) (ζ_A (e^[γ₀]) - 1)`,

`ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)`
(`TauCeti.SmoothMappingTorus.orbitZeta_eq_one_add_finsum_single_mul_of_coe_eq_smul`): the
coefficient at a class of time period `n ≥ 1` is `[tⁿ] ζ_A / |det (1 - A)|`, whatever its torsion
part (`TauCeti.SmoothMappingTorus.coeff_orbitZeta_of_coe_eq_smul`).

The statements are about any choice of points `x i`, one on each periodic orbit of `φ`, of least
periods `d i`; such a choice exists
(`Function.exists_forall_mem_periodicPts_existsUnique_iterate_eq`).

## Main definitions

* `TauCeti.SmoothMappingTorus.torsionPeriodClassHom`: the isomorphism
  `ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ → H₁(Y_φ; ℤ)`, `(c, n) ↦ n [γ₀] - ι c`.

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
* `TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodClassHom`: the class of a
  closed orbit is `d [γ₀] - ι (τ_d x)`.
* `TauCeti.SmoothMappingTorus.orbitZeta_eq_one_add_finsum_single_mul_of_coe_eq_smul`: the orbit
  zeta function indexed by `H₁(Y_φ; ℤ)`.
* `TauCeti.SmoothMappingTorus.coeff_orbitZeta_of_coe_eq_smul`: its coefficient at a class of time
  period `n ≥ 1` is `[tⁿ] ζ_A / |det (1 - A)|`.

## References

* S. Smale, *Differentiable dynamical systems*, Bull. Amer. Math. Soc. 73 (1967), 747–817.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, Lemma 3.1.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Cambridge University Press, 1995, Section 1.8.
* A. Hatcher, *Algebraic Topology*, Example 2.48 (the Wang sequence of a mapping torus).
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

/-! ### The orbit zeta function indexed by `H₁(Y_φ; ℤ)` -/

section Homology

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- The fixed point `0` of `x ↦ A • x` is a periodic point of every period. -/
theorem isPeriodicPt_zero_of_coe_eq_smul (hφ : ⇑φ = fun y ↦ A • y) (n : ℕ) :
    IsPeriodicPt φ n 0 :=
  hφ ▸ AddCircle.isPeriodicPt_generalLinearGroup_smul_zero p A n

/-- The closed orbit of period `n` through the fixed point `0` of `x ↦ A • x` is the closed orbit of
period `1` through `0`, traversed `n` times. -/
theorem closedOrbitHomologyClass_zero_of_coe_eq_smul (hφ : ⇑φ = fun y ↦ A • y) (n : ℕ) :
    closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ n) =
      n • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) := by
  -- `closedOrbitHomologyClass_const_mul` has the period `n * 1`, not syntactically `n`.
  have key (m : ℕ) (hm : m = n * 1) (h : IsPeriodicPt φ m 0) :
      closedOrbitHomologyClass h =
        n • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) := by
    subst hm
    exact closedOrbitHomologyClass_const_mul _ n
  exact key n (mul_one n).symm _

variable (φ) in
/-- **The class of a torsion label and a period.** For the mapping torus of `φ(x) = A • x`, the map
`ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ → H₁(Y_φ; ℤ)` sending `(c, n)` to `n [γ₀] - ι c`, where `[γ₀]` is the class
of the closed orbit through the fixed point `0`, of time period `1`, and
`ι : ℤⁱ ⧸ (1 - A) ℤⁱ → H₁(Y_φ; ℤ)` is induced by the inclusion of the fibre
(`TauCeti.SmoothMappingTorus.fiberCokernelHom`). It sends the torsion label and the period of a
periodic point of `φ` to the class of its closed orbit
(`TauCeti.SmoothMappingTorus.closedOrbitHomologyClass_eq_torsionPeriodClassHom`), and it is an
isomorphism (`TauCeti.SmoothMappingTorus.torsionPeriodClassHom_injective`,
`TauCeti.SmoothMappingTorus.torsionPeriodClassHom_surjective`). -/
def torsionPeriodClassHom (hφ : ⇑φ = fun y ↦ A • y) :
    ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ →+
      ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1 :=
  (zmultiplesHom _ (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))).comp
      (AddMonoidHom.snd _ ℤ) -
    (fiberCokernelHom φ hφ).comp (AddMonoidHom.fst _ ℤ)

@[simp]
theorem torsionPeriodClassHom_apply (hφ : ⇑φ = fun y ↦ A • y)
    (c : (ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) (n : ℤ) :
    torsionPeriodClassHom φ hφ (c, n) =
      n • closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1) -
        fiberCokernelHom φ hφ c :=
  (rfl)

/-- The class of a torsion label `c` and a period `n` has time period `n`. -/
@[simp]
theorem timePeriodHom_torsionPeriodClassHom (hφ : ⇑φ = fun y ↦ A • y)
    (a : ((ι → ℤ) ⧸ (LinearMap.range (1 - (A : Matrix ι ι ℤ)).mulVecLin).toAddSubgroup) × ℤ) :
    timePeriodHom φ (torsionPeriodClassHom φ hφ a) = a.2 := by
  obtain ⟨c, n⟩ := a
  induction c using QuotientAddGroup.induction_on with
  | H v => simp

/-- The map `(c, n) ↦ n [γ₀] - ι c` rescales time periods by `1`: it is an exponent map along which
Novikov series indexed by torsion labels and periods push forward to series indexed by
`H₁(Y_φ; ℤ)`. -/
theorem exists_period_rescale_torsionPeriodClassHom (hφ : ⇑φ = fun y ↦ A • y) :
    ∃ c > 0, ∀ a, timePeriodHom φ (torsionPeriodClassHom φ hφ a) =
      c * (Int.castAddHom ℝ).comp (AddMonoidHom.snd _ ℤ) a :=
  ⟨1, one_pos, fun a ↦ by simp⟩

/-- The map `(c, n) ↦ n [γ₀] - ι c` is injective: the period is read off from the time period,
and the inclusion of the fibre is injective on `ℤⁱ ⧸ (1 - A) ℤⁱ`
(`TauCeti.SmoothMappingTorus.fiberCokernelHom_injective`). -/
theorem torsionPeriodClassHom_injective (hφ : ⇑φ = fun y ↦ A • y) :
    Function.Injective (torsionPeriodClassHom φ hφ) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, n⟩ h
  obtain rfl : n = 0 := by
    have := timePeriodHom_torsionPeriodClassHom hφ (c, n)
    rw [h, map_zero] at this
    exact_mod_cast this.symm
  rw [torsionPeriodClassHom_apply, zero_smul, zero_sub, neg_eq_zero,
    ← map_zero (fiberCokernelHom φ hφ)] at h
  rw [fiberCokernelHom_injective hφ h, Prod.mk_zero_zero]

/-- The map `(c, n) ↦ n [γ₀] - ι c` is surjective: a class `h` differs from `N(h) [γ₀]` by a class
of time period zero, which comes from the fibre
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_eq_zero_iff_mem_range`). So `H₁(Y_φ; ℤ)` is
`ℤⁱ ⧸ (1 - A) ℤⁱ × ℤ`, and the torsion labels are its torsion classes. -/
theorem torsionPeriodClassHom_surjective (hφ : ⇑φ = fun y ↦ A • y) :
    Function.Surjective (torsionPeriodClassHom φ hφ) := by
  intro h
  set g₀ := closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1)
  set e := torusFirstHomologyEquiv (fun _ : ι ↦ p) fun _ ↦ (Fact.out : 0 < p).ne'
  obtain ⟨z, hz⟩ := (intTimePeriodHom_eq_zero_iff_mem_range φ
    (h - intTimePeriodHom φ h • g₀)).1 (by simp [g₀])
  refine ⟨(QuotientAddGroup.mk (-e z), intTimePeriodHom φ h), ?_⟩
  rw [torsionPeriodClassHom_apply, fiberCokernelHom_mk, map_neg, LinearEquiv.symm_apply_apply,
    map_neg, sub_neg_eq_add, hz]
  abel

/-- **The class of a closed orbit from its torsion label and its period.** For a point `x` of period
`d` of `φ(x) = A • x`, with `det (1 - Aᵈ) ≠ 0`, the class of its closed orbit in `H₁(Y_φ; ℤ)` is
`d [γ₀] - ι (τ_d x)`, where `τ_d x` is its torsion label. -/
theorem closedOrbitHomologyClass_eq_torsionPeriodClassHom (hφ : ⇑φ = fun y ↦ A • y) {d : ℕ}
    (hd : (1 - (A : Matrix ι ι ℤ) ^ d).det ≠ 0) {x : ι → AddCircle p} (hx : IsPeriodicPt φ d x) :
    closedOrbitHomologyClass hx = torsionPeriodClassHom φ hφ
      (Matrix.torsionLabel p (A : Matrix ι ι ℤ) d hd (Fact.out : 0 < p).ne'
        ⟨x, AddCircle.mem_ker_smulVecHom_of_isPeriodicPt (hφ ▸ hx)⟩, d) := by
  rw [torsionPeriodClassHom_apply, natCast_zsmul,
    ← closedOrbitHomologyClass_zero_of_coe_eq_smul hφ d, sub_eq_add_neg,
    ← closedOrbitHomologyClass_sub_closedOrbitHomologyClass_zero hφ hd hx
      (isPeriodicPt_zero_of_coe_eq_smul hφ d)]
  abel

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
/-- **The orbit zeta function of the mapping torus of a linear torus automorphism, indexed by
`H₁(Y_φ; ℤ)`.** Let `A ∈ GL(ι, ℤ)` act on the torus `ι → AddCircle p` by the diffeomorphism
`φ(x) = A • x`, with `det (1 - Aⁿ) ≠ 0` for every `n ≥ 1`, and let `x i` be distinct points of
periods `d i > 0`, such as one point on each periodic orbit of `φ`. Over a commutative
`ℚ`-algebra `K`, the orbit zeta function of the mapping torus of `φ`, with the closed orbits
labelled by their classes in `H₁(Y_φ; ℤ)` and their iterates by their Lefschetz signs, is the
pushforward along `(c, n) ↦ n [γ₀] - ι c` of the orbit zeta function with the orbits labelled by
their torsion labels and periods (`AddCircle.orbitZeta_torsionLabel_eq`). -/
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
/-- **The orbit zeta function of the mapping torus of a linear torus automorphism.** Under the
hypotheses of
`TauCeti.SmoothMappingTorus.orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul`, if
moreover `d i` is the least period of `x i` and every periodic point of `φ` lies on the orbit of
exactly one `x i`, the orbit zeta function of the mapping torus of
`φ(x) = A • x` in `Nov(K, H₁(Y_φ; ℤ), N)` is

`1 + (∑_{c ∈ T} |det (1 - A)|⁻¹ e^(-ι c)) (ζ_A (e^[γ₀]) - 1)`,

where `T = ℤⁱ ⧸ (1 - A) ℤⁱ`, `ι : T → H₁(Y_φ; ℤ)` is induced by the inclusion of the fibre, `[γ₀]`
is the class of the closed orbit through the fixed point `0`, and
`ζ_A = exp (∑_{n ≥ 1} det (1 - Aⁿ) tⁿ / n)` is the univariate zeta function of `A`. -/
theorem orbitZeta_eq_one_add_finsum_single_mul_of_coe_eq_smul :
    orbitZeta K (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
        (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
          fixedPointDerivative (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)) (⇑φ)^[d i * n]
            ⟨x i, ((hxd i).mul_const n).eq⟩))) =
      1 + (∑ᶠ c, single (-fiberCokernelHom φ hφ c)
          (algebraMap ℚ K ((1 - (A : Matrix ι ι ℤ)).det.natAbs : ℚ)⁻¹)) *
        (ofPowerSeries (closedOrbitHomologyClass (isPeriodicPt_zero_of_coe_eq_smul hφ 1))
          (timePeriodHom_closedOrbitHomologyClass_pos _ one_pos) ((PowerSeries.exp K).subst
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
/-- **The coefficients of the orbit zeta function of the mapping torus of a linear torus
automorphism.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.orbitZeta_eq_one_add_finsum_single_mul_of_coe_eq_smul`, the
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
  obtain ⟨⟨c, m⟩, rfl⟩ := torsionPeriodClassHom_surjective hφ h
  -- The period of `m [γ₀] - ι c` is `m`.
  obtain rfl : m = n := Int.cast_injective (α := ℝ) <| by
    rw [← timePeriodHom_torsionPeriodClassHom hφ (c, m), ← intCast_intTimePeriodHom, hh,
      Int.cast_natCast]
  rw [orbitZeta_eq_mapRingHom_orbitZeta_torsionLabel_of_coe_eq_smul hφ hA hxd hd K
      (injective_of_existsUnique_iterate (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep),
    mapRingHom_apply, coeff_map_of_injective _ _ _ (torsionPeriodClassHom_injective hφ)]
  exact AddCircle.coeff_orbitZeta_torsionLabel (Fact.out : 0 < p).ne' hA K (hφ ▸ hxd) hd
    (hφ ▸ hmin) (hφ ▸ hrep) c hn

end Homology

end TauCeti.SmoothMappingTorus
