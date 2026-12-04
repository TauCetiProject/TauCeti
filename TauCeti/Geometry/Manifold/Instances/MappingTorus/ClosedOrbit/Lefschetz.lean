/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Surface
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.Zeta
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import TauCeti.RingTheory.NovikovSeries.OrbitZeta.Univariate
import TauCeti.RingTheory.PowerSeries.Log

/-!
# The univariate orbit zeta function of a mapping torus and the Lefschetz zeta function

Let `φ` be a diffeomorphism of a locally compact manifold `M` each of whose positive iterates has
finitely many fixed points, with mapping torus `Y_φ`, and let `k` be a field of characteristic
zero. Specialized along the integral time period `N : H₁(Y_φ; ℤ) → ℤ`, the orbit zeta function of
the periodic orbits of `φ` is the image at `t = e^1` of the power series

`exp (∑_{n ≥ 1} a_n tⁿ / n)`,    `a_n = ∑_{φ^[n] y = y} sgn det (1 - d(φ^[n])_y)`

(`TauCeti.SmoothMappingTorus.mapRingHom_intTimePeriodHom_orbitZeta`). The homological, or
Lefschetz, zeta function of `φ` is `ζ_φ = exp (∑_{n ≥ 1} L(φⁿ) tⁿ / n)`
(`ContinuousMap.lefschetzZeta`), built from the Lefschetz numbers of the iterates; it is defined
for every continuous map, with no condition on its fixed points.

Since a power series without constant term is determined by its formal exponential
(`PowerSeries.subst_exp_inj`), and in characteristic zero the coefficient `a_n / n` determines
`a_n`, the univariate orbit zeta function is the Lefschetz zeta function exactly when the
Lefschetz fixed-point formula `a_n = L(φⁿ)` holds for every iterate
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff`).
When `M` is a closed connected oriented surface and `φ` has degree one, as an
orientation-preserving diffeomorphism does, the Lefschetz zeta function is the homology determinant
formula `det (1 - t P) / (1 - t)²` with `P = φ_*` on `H₁(M; k)`
(`TauCeti.HomologicalOrientation.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one`), so
the same condition characterizes the equality of the univariate orbit zeta function with that
rational function
(`TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff`).
For a compact `M` and `φ` nondegenerate up to every period the Lefschetz fixed-point theorem gives
the condition; that theorem is not proved here.

**Below a period cutoff.** A perturbation that makes the iterates of a map nondegenerate up to a
prescribed period `C` controls nothing beyond `C`, where the iterates may have infinitely many fixed
points. The same comparison holds below `C` with no condition on those iterates: the periodic
orbits of period at most `C` are then finitely many, their orbit zeta function agrees with the
Lefschetz zeta function in every period at most `C` exactly when `a_n = L(φⁿ)` for `0 < n ≤ C`
(`TauCeti.SmoothMappingTorus.`
`mapRingHom_orbitZeta_sub_ofPowerSeries_lefschetzZeta_mem_periodFiltration_iff`), and on a surface
the same holds with `det (1 - t P) / (1 - t)²`. The coefficients of `exp L` below `C` only see
those of `L` below `C`, and conversely
(`TauCeti.NovikovSeries.exp_sub_exp_mem_periodFiltration_iff`); at `0 < n ≤ C` the coefficient
`(1 / n) ∑_{d i ∣ n} d i ε i (n / d i)` of the orbit logarithm is `a_n / n`, since the fixed points
of `φ^[n]` are the `d i` points of the orbits whose period divides `n`
(`Function.finsum_fixedPoints_iterate_eq_finsum_ite`).

## Main results

* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff`:
  the univariate orbit zeta function is the Lefschetz zeta function if and only if the signed
  fixed-point count of every iterate `φⁿ`, `n ≥ 1`, is its Lefschetz number.
* `TauCeti.SmoothMappingTorus.mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff`:
  for a degree-one diffeomorphism of a closed oriented surface, the univariate orbit zeta function
  is `det (1 - t P) / (1 - t)²` under the same condition.
* `TauCeti.SmoothMappingTorus.`
  `mapRingHom_orbitZeta_sub_ofPowerSeries_lefschetzZeta_mem_periodFiltration_iff` and its surface
  form `TauCeti.SmoothMappingTorus.`
  `mapRingHom_orbitZeta_sub_ofPowerSeries_reverse_charpoly_mul_inv_mem_periodFiltration_iff`: the
  same comparisons below a period cutoff `C`, for the orbits of period at most `C`, assuming
  finitely many fixed points only for the iterates up to `C`.

## References

* S. Smale, *Differentiable dynamical systems*, Bull. Amer. Math. Soc. 73 (1967), 747–817 (the
  Lefschetz zeta function and its determinant formula).
* E.-N. Ionel and T. H. Parker, *The Gromov invariants of Ruan–Tian and Taubes*, Math. Res. Lett.
  4 (1997), 521–532, Lemma 3.1.
* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
-/

public section

noncomputable section

open Filter Function Module
open scoped Manifold ContDiff PowerSeries

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

section Lefschetz

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  (hfin : ∀ n, 0 < n → (ptsOfPeriod φ n).Finite) {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  (k : Type) [Field k] [Algebra ℚ k]

include hfin hxd hd hmin hrep in
/-- **The univariate orbit zeta function and the Lefschetz zeta function.** Under the hypotheses
of `TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`, over a field `k` of
characteristic zero, the pushforward of the orbit zeta function of the periodic orbits of `φ` along
the integral time period is the image at `t = e^1` of the Lefschetz zeta function
`exp (∑_{n ≥ 1} L(φⁿ) tⁿ / n)` of `φ` if and only if, for every `n ≥ 1`, the fixed points of `φ^[n]`
counted with their signs `sgn det (1 - d(φ^[n])_y)` add up to the Lefschetz number `L(φⁿ)`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp) ((⟨φ, φ.continuous⟩ : C(M, M)).lefschetzZeta k) ↔
    ∀ n, 0 < n → ((∑ᶠ y : {y : M // (⇑φ)^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[n] y)) : ℤ) : ℤ) : k) =
      (⟨(⇑φ)^[n], φ.continuous.iterate n⟩ : C(M, M)).lefschetzNumber k := by
  rw [mapRingHom_intTimePeriodHom_orbitZeta hfin hxd hd hmin hrep,
    (ofPowerSeries_injective _).eq_iff, ContinuousMap.lefschetzZeta_def,
    PowerSeries.subst_exp_inj (by simp) (by simp), PowerSeries.ext_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · -- The coefficient `a / n` determines `a`, since `n ≠ 0` in characteristic zero.
    simp only [hn, forall_const]
    exact (smul_right_injective k (inv_ne_zero (Nat.cast_ne_zero.2 hn.ne'))).eq_iff

end Lefschetz

section Cutoff

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M} {C : ℕ}
  (hfin : ∀ n, 0 < n → n ≤ C → (ptsOfPeriod φ n).Finite) {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  (k : Type) [Field k] [Algebra ℚ k]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] in
include hfin hxd hd hrep in
/-- Only finitely many periodic orbits have period at most `C`. -/
private theorem finite_setOf_le : {i | d i ≤ C}.Finite := by
  have hx : Function.Injective x := injective_of_existsUnique_iterate
    (fun i ↦ mk_mem_periodicPts (hd i) (hxd i)) hrep
  refine ((Set.finite_Icc 1 C).biUnion fun n hn ↦ hfin n hn.1 hn.2).preimage hx.injOn
    |>.subset fun i hi ↦ Set.mem_biUnion (x := d i) ⟨hd i, hi⟩ (hxd i)

omit [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] in
include hfin hxd hd hmin hrep in
/-- For `0 < n ≤ C`, the orbits of period at most `C` whose period divides `n` count the fixed
points of `φ^[n]` with their signs: `∑_{d i ∣ n} d i sgn det (1 - d(φ^[n])_(x i))` is the signed
count `∑_{φ^[n] y = y} sgn det (1 - d(φ^[n])_y)`. -/
private theorem finsum_le_ite_mul_eq {n : ℕ} (hn : 0 < n) (hnC : n ≤ C) :
    (∑ᶠ i : {i // d i ≤ C}, if d i ∣ n then (d i : ℤ) * SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[d i * (n / d i)]
          ⟨x i, ((hxd i).mul_const (n / d i)).eq⟩)) else 0 : ℤ) =
      ∑ᶠ y : {y : M // (⇑φ)^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[n] y)) : ℤ) := by
  refine Eq.trans ?_ (finsum_fixedPoints_iterate_eq_finsum_ite hmin hd hrep hn (hfin n hn hnC)
    (fun q ↦ (SignType.sign (LinearMap.det (LinearMap.id -
      fixedPointDerivative I (⇑φ)^[q.val.1] ⟨q.val.2, q.property.2.eq⟩)) : ℤ))
    (fun i n ↦ (SignType.sign (LinearMap.det (LinearMap.id -
      fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)) : ℤ))
    fun i k j h ↦ by
      rw [det_id_sub_fixedPointDerivative_apply_iterate ((hxd i).mul_const (k + 1))
        (fun _ ↦ φ.contMDiff.mdifferentiable (by simp) _) j]).symm
  simp only [nsmul_eq_mul]
  -- An orbit whose period divides `n` has period at most `n ≤ C`.
  conv_rhs => rw [← TauCeti.finsum_comp_eq_of_injective
    (Subtype.val_injective (p := fun i ↦ d i ≤ C)) _ fun i hi ↦ ite_eq_right
      fun hdvd ↦ hi ⟨⟨i, (Nat.le_of_dvd hn hdvd).trans hnC⟩, rfl⟩]

include hfin hxd hd hmin hrep in
/-- **The univariate orbit zeta function and the Lefschetz zeta function below a cutoff.** Let `φ`
be a diffeomorphism of a locally compact manifold whose iterates `φ^[n]`, `0 < n ≤ C`, have
finitely many fixed points, and let `x i` be points of least periods `d i > 0` such that every
periodic point of `φ` lies on the orbit of exactly one `x i`. Over a field `k` of characteristic
zero, the pushforward along the integral time period of the orbit zeta function of the periodic
orbits of period at most `C` agrees with the image at `t = e^1` of the Lefschetz zeta function
`exp (∑_{n ≥ 1} L(φⁿ) tⁿ / n)` in every period at most `C` if and only if, for every
`0 < n ≤ C`, the fixed points of `φ^[n]` counted with their signs `sgn det (1 - d(φ^[n])_y)` add
up to the Lefschetz number `L(φⁿ)`. No condition is imposed on the iterates beyond `C`. -/
theorem mapRingHom_orbitZeta_sub_ofPowerSeries_lefschetzZeta_mem_periodFiltration_iff :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ)
          (fun i : {i // d i ≤ C} ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) -
        ofPowerSeries (1 : ℤ) (by simp) ((⟨φ, φ.continuous⟩ : C(M, M)).lefschetzZeta k) ∈
      periodFiltration k (Int.castAddHom ℝ) (C + 1) ↔
    ∀ n, 0 < n → n ≤ C → ((∑ᶠ y : {y : M // (⇑φ)^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[n] y)) : ℤ) : ℤ) : k) =
      (⟨(⇑φ)^[n], φ.continuous.iterate n⟩ : C(M, M)).lefschetzNumber k := by
  have := (finite_setOf_le hfin hxd hd hrep).to_subtype
  have := algebraRat.charZero k
  set ε : {i // d i ≤ C} → ℕ → ℤ := fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
    fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩))
  have hdC (i : {i // d i ≤ C}) : 0 < Int.castAddHom ℝ (d i : ℤ) := by simpa using hd i
  -- Push the orbit zeta function forward to the integral periods `d i`.
  have hmap := mapRingHom_orbitZeta (RingHom.id k) (intTimePeriodHom φ)
    (exists_period_rescale_intTimePeriodHom φ)
    (fun i : {i // d i ≤ C} ↦ timePeriodHom_closedOrbitHomologyClass_pos (hxd i) (hd i))
    (by simp [cofinite_eq_bot]) ε
  simp only [Function.comp_def, intTimePeriodHom_closedOrbitHomologyClass] at hmap
  rw [hmap, orbitZeta_def, ContinuousMap.lefschetzZeta_def, ofPowerSeries_subst_exp _ (by simp)]
  -- Compare the logarithms, the orbit logarithm `L` and `ℓ = ∑_{n ≥ 1} L(φⁿ) tⁿ / n`.
  have h1 : 0 < Int.castAddHom ℝ 1 := by simp
  set ℓ : NovikovSeries k ℤ (Int.castAddHom ℝ) := ofPowerSeries 1 h1 (PowerSeries.mk fun n ↦
    (n : ℚ)⁻¹ • (⟨(⇑φ)^[n], φ.continuous.iterate n⟩ : C(M, M)).lefschetzNumber k) with hℓdef
  have hℓ : (⟨ℓ, ofPowerSeries_mem_nonnegSubring _ _⟩ : nonnegSubring k (Int.castAddHom ℝ)) ∈
      posIdeal k (Int.castAddHom ℝ) := ofPowerSeries_mem_posIdeal h1 (by simp)
  have hL := orbitLog_mem_posIdeal (K := k) hdC ε
  refine (exp_sub_exp_mem_periodFiltration_iff hL hℓ).trans ?_
  rw [← Int.cast_natCast (R := ℝ) C, mem_periodFiltration_intCast_add_one_iff]
  -- At `0 < n ≤ C`, `n` times the coefficient of `L - ℓ` is the signed count minus `L(φⁿ)`.
  have hcoeff {n : ℕ} (hn : 0 < n) (hnC : n ≤ C) :
      (n : k) * (orbitLog k (Int.castAddHom ℝ) (fun i : {i // d i ≤ C} ↦ (d i : ℤ)) ε -
        ℓ).coeff (n : ℤ) =
        ((∑ᶠ y : {y : M // (⇑φ)^[n] y = y}, (SignType.sign (LinearMap.det
          (LinearMap.id - fixedPointDerivative I (⇑φ)^[n] y)) : ℤ) : ℤ) : k) -
        (⟨(⇑φ)^[n], φ.continuous.iterate n⟩ : C(M, M)).lefschetzNumber k := by
    rw [coeff_sub, mul_sub, natCast_mul_coeff_orbitLog_natCast
      (d := fun i : {i // d i ≤ C} ↦ d i) (fun i ↦ hd i) (by simp [cofinite_eq_bot]) ε hn.ne',
      finsum_le_ite_mul_eq hfin hxd hd hmin hrep hn hnC, show (n : ℤ) = n • (1 : ℤ) by simp,
      hℓdef, coeff_ofPowerSeries_nsmul, PowerSeries.coeff_mk, Algebra.smul_def, ← mul_assoc,
      map_inv₀, map_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_mul]
  refine ⟨fun H n hn hnC ↦ ?_, fun H h hh ↦ ?_⟩
  · rw [← sub_eq_zero, ← hcoeff hn hnC, H n (by exact_mod_cast hnC), mul_zero]
  rcases le_or_gt h 0 with hneg | hpos
  · -- Both logarithms vanish in nonpositive periods.
    have hh0 : Int.castAddHom ℝ h ≤ 0 := Int.cast_nonpos.2 hneg
    rw [coeff_sub, mem_posIdeal.1 hL h hh0, mem_posIdeal.1 hℓ h hh0, sub_zero]
  lift h to ℕ using hpos.le with n
  have hn : 0 < n := by exact_mod_cast hpos
  have := hcoeff hn (by exact_mod_cast hh)
  rw [H n hn (by exact_mod_cast hh), sub_self, mul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 hn.ne')

end Cutoff

section Surface

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [FiniteCWType M] {φ : M ≃ₘ⟮I, I⟯ M}
  (hfin : ∀ n, 0 < n → (ptsOfPeriod φ n).Finite) {ι : Type*} {x : ι → M} {d : ι → ℕ}
  (hxd : ∀ i, IsPeriodicPt φ (d i) (x i)) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod φ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts φ, ∃! i, ∃ j, (⇑φ)^[j] (x i) = y)
  (o : HomologicalOrientation M E 2) (hE : finrank ℝ E = 2) (k : Type) [Field k] [Algebra ℚ k]

include hfin hxd hd hmin hrep in
/-- **The univariate orbit zeta function and the homology determinant formula.** Let `φ` be a
diffeomorphism of degree one of a closed connected surface `M` with a homological orientation, of
finite CW type, under the hypotheses of
`TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`, and let `k` be a field of
characteristic zero. The pushforward of the orbit zeta function of the periodic orbits of `φ`
along the integral time period is the image at `t = e^1` of `det (1 - t P) / (1 - t)²`, with
`P = φ_*` on `H₁(M; k)`, if and only if, for every `n ≥ 1`, the fixed points of `φ^[n]` counted
with their signs `sgn det (1 - d(φ^[n])_y)` add up to the Lefschetz number `L(φⁿ)`. -/
theorem mapRingHom_orbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv_iff
    (hφ : o.degree o hE ⟨φ, φ.continuous⟩ = 1) :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ) (fun i ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) =
      ofPowerSeries (1 : ℤ) (by simp)
        (((ContinuousMap.singularHomologyMap k 1 ⟨φ, φ.continuous⟩).charpoly.reverse : k⟦X⟧) *
          ((1 - PowerSeries.X) ^ 2)⁻¹) ↔
    ∀ n, 0 < n → ((∑ᶠ y : {y : M // (⇑φ)^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[n] y)) : ℤ) : ℤ) : k) =
      (⟨(⇑φ)^[n], φ.continuous.iterate n⟩ : C(M, M)).lefschetzNumber k := by
  rw [← o.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one hE k hφ]
  exact mapRingHom_orbitZeta_eq_ofPowerSeries_lefschetzZeta_iff
    hfin hxd hd hmin hrep k

include hxd hd hmin hrep in
/-- **The univariate orbit zeta function and the homology determinant formula below a cutoff.**
Let `φ` be a diffeomorphism of degree one of a closed connected surface `M` with a homological
orientation, of finite CW type, whose iterates `φ^[n]`, `0 < n ≤ C`, have finitely many fixed
points, and let `x i` be points of least periods `d i > 0` such that every periodic point of `φ`
lies on the orbit of exactly one `x i`. Over a field `k` of characteristic zero, the pushforward
along the integral time period of the orbit zeta function of the periodic orbits of period at most
`C` agrees with the image at `t = e^1` of `det (1 - t P) / (1 - t)²`, with `P = φ_*` on
`H₁(M; k)`, in every period at most `C` if and only if, for every `0 < n ≤ C`, the fixed points of
`φ^[n]` counted with their signs `sgn det (1 - d(φ^[n])_y)` add up to the Lefschetz number
`L(φⁿ)`. -/
theorem mapRingHom_orbitZeta_sub_ofPowerSeries_reverse_charpoly_mul_inv_mem_periodFiltration_iff
    {C : ℕ} (hfinC : ∀ n, 0 < n → n ≤ C → (ptsOfPeriod φ n).Finite)
    (hφ : o.degree o hE ⟨φ, φ.continuous⟩ = 1) :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (orbitZeta k (timePeriodHom φ)
          (fun i : {i // d i ≤ C} ↦ closedOrbitHomologyClass (hxd i))
          (fun i n ↦ SignType.sign (LinearMap.det (LinearMap.id -
            fixedPointDerivative I (⇑φ)^[d i * n] ⟨x i, ((hxd i).mul_const n).eq⟩)))) -
        ofPowerSeries (1 : ℤ) (by simp)
          (((ContinuousMap.singularHomologyMap k 1 ⟨φ, φ.continuous⟩).charpoly.reverse : k⟦X⟧) *
            ((1 - PowerSeries.X) ^ 2)⁻¹) ∈
      periodFiltration k (Int.castAddHom ℝ) (C + 1) ↔
    ∀ n, 0 < n → n ≤ C → ((∑ᶠ y : {y : M // (⇑φ)^[n] y = y}, (SignType.sign (LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑φ)^[n] y)) : ℤ) : ℤ) : k) =
      (⟨(⇑φ)^[n], φ.continuous.iterate n⟩ : C(M, M)).lefschetzNumber k := by
  rw [← o.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one hE k hφ]
  exact mapRingHom_orbitZeta_sub_ofPowerSeries_lefschetzZeta_mem_periodFiltration_iff
    hfinC hxd hd hmin hrep k

end Surface

end TauCeti.SmoothMappingTorus
