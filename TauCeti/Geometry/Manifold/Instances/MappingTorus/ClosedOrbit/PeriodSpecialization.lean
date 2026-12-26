/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Surface
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.FixedPointIndex
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.PerturbedZeta
import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract

/-!
# The period specialization of the orbit zeta function of a degenerate map

Let `φ` be a diffeomorphism of a compact boundaryless manifold `M`, possibly with degenerate or
non-isolated periodic points, which for every period cutoff `C` has a perturbation in its isotopy
class nondegenerate up to `C`, as an area-preserving map of a closed surface does
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_mul_final_eq_isNondegenerateUpToPeriod`). Its orbit
zeta function through its perturbations (`TauCeti.SmoothMappingTorus.perturbedOrbitZeta`) is a
series indexed by `H₁(Y_φ; ℤ)`, defined as a limit of transported orbit zeta functions of the
perturbations, with no product over the periodic orbits of `φ`.

This file computes its **period specialization**, the pushforward along the integral time period
`N : H₁(Y_φ; ℤ) → ℤ`, `N(c) = ∫_c dt`, with `t = e^1`. It is the fixed-point index zeta function
`exp (∑_{n ≥ 1} i(φⁿ) tⁿ / n)` of `φ`
(`TauCeti.SmoothMappingTorus.mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_fixedPointIndexZeta`),
and by the Lefschetz–Hopf theorem the Lefschetz zeta function `ζ_f = exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)`
of every continuous map `f` homotopic to `φ`
(`TauCeti.SmoothMappingTorus.mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_lefschetzZeta`).
Coefficientwise, the sum of the coefficients of the orbit zeta function of `φ` through its
perturbations over the classes of time period `a` is the coefficient of `tᵃ` in `ζ_f`
(`TauCeti.SmoothMappingTorus.finsum_coeff_perturbedOrbitZeta_eq_coeff_lefschetzZeta`). Indeed, below
every cutoff `C` the series agrees with the transported orbit zeta function of a perturbation
nondegenerate up to `C`, whose specialization agrees there with the fixed-point index zeta
function of `φ`; a series that agrees with another below every cutoff is equal to it.

When the time period is injective, as for a surface diffeomorphism with `det (1 - φ_*) = ±1` on
`H₁(M; ℤ)` (`TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_isUnit_det`), the
specialization loses nothing: the orbit zeta function of `φ` through its perturbations is the
fixed-point index zeta function of `φ` at `t = e^g`, for the class `g` of time period one
(`TauCeti.SmoothMappingTorus.perturbedOrbitZeta_eq_ofPowerSeries_fixedPointIndexZeta`).

**The homology determinant formula.** On a compact connected homologically oriented surface of
finite CW type, for `f` of degree one, as an orientation-preserving map is, the Lefschetz zeta
function is `det (1 - t P) / (1 - t)²` with `P = f_*` on `H₁(M; k)`
(`TauCeti.HomologicalOrientation.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one`).
So the specialization of the orbit zeta function of `φ` through its perturbations is
`det (1 - t P) / (1 - t)²`
(`TauCeti.SmoothMappingTorus.`
`mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv`),
and its coefficient in period `a` is `det (1 - P) (a + 1 - g)` for `a ≥ 2 g - 1`,
`2 g = dim H₁(M; k)`
(`TauCeti.SmoothMappingTorus.finsum_coeff_perturbedOrbitZeta_eq_det_mul`). For the identity of the
two-torus, which is degenerate in every period, this is `(1 - t)² / (1 - t)² = 1`
(`TauCeti.Examples.Suspension.mapRingHom_perturbedOrbitZeta_one_pi_addCircle`).

## Main results

* `TauCeti.SmoothMappingTorus.mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_fixedPointIndexZeta`:
  the period specialization is the fixed-point index zeta function of `φ`.
* `TauCeti.SmoothMappingTorus.mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_lefschetzZeta`,
  `TauCeti.SmoothMappingTorus.finsum_coeff_perturbedOrbitZeta_eq_coeff_lefschetzZeta`: it is the
  Lefschetz zeta function of every map homotopic to `φ`.
* `TauCeti.SmoothMappingTorus.perturbedOrbitZeta_eq_ofPowerSeries_fixedPointIndexZeta`: when the
  time period is injective, the series itself is the fixed-point index zeta function at `e^g`.
* `TauCeti.SmoothMappingTorus.`
  `mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv`,
  `TauCeti.SmoothMappingTorus.finsum_coeff_perturbedOrbitZeta_eq_det_mul`: on an oriented surface,
  for a map of degree one, it is `det (1 - t P) / (1 - t)²`, with coefficients
  `det (1 - P) (a + 1 - g)` from `a = 2 g - 1` on.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158, §3 (the zeta function of a degenerate symplectic map through its perturbations, and
  Lemma 3.1, its Lefschetz zeta function).
* A. Dold, *Fixed point indices of iterated maps*, Invent. Math. 74 (1983), 419–435.
-/

public section

noncomputable section

open Function
open scoped Manifold ContDiff PowerSeries

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {φ : M ≃ₘ⟮I, I⟯ M}
  (k : Type) [Field k] [Algebra ℚ k]
  (hex : ∀ C : ℕ, ∃ (ψ : M ≃ₘ⟮I, I⟯ M) (Φ : Diffeotopy I ∞ M), ψ * Φ.final = φ ∧
    IsNondegenerateUpToPeriod I ψ C)

include hex in
/-- **The period specialization of the orbit zeta function of a degenerate map.** Let `φ` be a
diffeomorphism of a compact boundaryless manifold, possibly with degenerate periodic points, such
that for every period cutoff `C` it has a perturbation in its isotopy class nondegenerate up to
`C`. Over a field `k` of characteristic zero, the pushforward along the integral time period of the
orbit zeta function of `φ` through its perturbations is the image at `t = e^1` of the fixed-point
index zeta function `exp (∑_{n ≥ 1} i(φⁿ) tⁿ / n)` of `φ`. -/
theorem mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_fixedPointIndexZeta :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (perturbedOrbitZeta k φ) =
      ofPowerSeries (1 : ℤ) (by simp) ((⟨φ, φ.continuous⟩ : C(M, M)).fixedPointIndexZeta k) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_mem_periodFiltration fun B ↦ ?_
  -- Compare both sides with a perturbation nondegenerate up to `⌈B⌉₊`, with one point on each of
  -- its periodic orbits.
  obtain ⟨ψ, Φ, hΦ, hnd⟩ := hex ⌈B⌉₊
  obtain ⟨x, hx, hrep⟩ := exists_forall_mem_periodicPts_existsUnique_iterate_eq ψ
  have hxd (o : _) := isPeriodicPt_minimalPeriod ψ (x o)
  have hd (o : _) := minimalPeriod_pos_of_mem_periodicPts (hx o)
  -- The series agrees with the transported orbit zeta function of `ψ` below `⌈B⌉₊`, and so do
  -- their specializations, since the time period of `Y_φ` is integral.
  have h₁ := map_mem_periodFiltration (RingHom.id k : k →+ k) (intTimePeriodHom φ)
    (exists_period_rescale_intTimePeriodHom φ) zero_le_one
    (fun c ↦ by simp [intCast_intTimePeriodHom])
    (perturbedOrbitZeta_sub_orbitZeta_mem_periodFiltration k hex Φ hΦ hxd hd (fun _ ↦ rfl) hrep
      hnd)
  rw [one_mul, map_sub, ← mapRingHom_apply, ← mapRingHom_apply] at h₁
  -- The specialization of the transported orbit zeta function of `ψ` agrees with the fixed-point
  -- index zeta function of `φ` below `⌈B⌉₊`.
  have h₂ := mapRingHom_orbitZeta_symm_congrDiffeotopy_sub_fixedPointIndexZeta_mem_periodFiltration
    hxd hd (fun _ ↦ rfl) hrep k Φ hΦ hnd
  have h := add_mem h₁ h₂
  rw [sub_add_sub_cancel] at h
  exact antitone_periodFiltration (by linarith [Nat.le_ceil B]) h

include hex in
/-- **The period specialization of the orbit zeta function of a degenerate map is the Lefschetz
zeta function.** Let `φ` be a diffeomorphism of a compact boundaryless manifold, possibly with
degenerate periodic points, such that for every period cutoff `C` it has a perturbation in its
isotopy class nondegenerate up to `C`, and let `f` be a continuous map homotopic to `φ`. Over a
field `k` of characteristic zero, the pushforward along the integral time period of the orbit zeta
function of `φ` through its perturbations is the image at `t = e^1` of the Lefschetz zeta function
`exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)` of `f`, the homological zeta function. -/
theorem mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_lefschetzZeta {f : C(M, M)}
    (hf : (⟨φ, φ.continuous⟩ : C(M, M)).Homotopic f) :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (perturbedOrbitZeta k φ) =
      ofPowerSeries (1 : ℤ) (by simp) (f.lefschetzZeta k) := by
  have := IsEuclideanNeighborhoodRetract.of_isManifold (M := M) I
  rw [mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_fixedPointIndexZeta k hex,
    ContinuousMap.fixedPointIndexZeta_eq_of_homotopic hf, f.fixedPointIndexZeta_eq_lefschetzZeta]

include hex in
/-- **The coefficients of the orbit zeta function of a degenerate map, summed over a period.** Let
`φ` be a diffeomorphism of a compact boundaryless manifold, possibly with degenerate periodic
points, such that for every period cutoff `C` it has a perturbation in its isotopy class
nondegenerate up to `C`, and let `f` be a continuous map homotopic to `φ`. Over a field `k` of
characteristic zero, for every `a ∈ ℕ` the sum of the coefficients of the orbit zeta function of
`φ` through its perturbations over the classes of `H₁(Y_φ; ℤ)` of time period `a` is the
coefficient of `tᵃ` in the Lefschetz zeta function of `f`. -/
theorem finsum_coeff_perturbedOrbitZeta_eq_coeff_lefschetzZeta {f : C(M, M)}
    (hf : (⟨φ, φ.continuous⟩ : C(M, M)).Homotopic f) (a : ℕ) :
    ∑ᶠ c ∈ intTimePeriodHom φ ⁻¹' {(a : ℤ)}, (perturbedOrbitZeta k φ).coeff c =
      PowerSeries.coeff a (f.lefschetzZeta k) := by
  have h := congrArg (fun z : NovikovSeries k ℤ (Int.castAddHom ℝ) ↦ z.coeff (a : ℤ))
    (mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_lefschetzZeta k hex hf)
  simp only [mapRingHom_apply, coeff_map, AddMonoidHom.coe_ofClass, RingHom.id_apply] at h
  rw [h, ← coeff_ofPowerSeries_nsmul (N := Int.castAddHom ℝ) (γ := 1) (by simp)
    (f.lefschetzZeta k) a, nsmul_one]

include hex in
/-- **The orbit zeta function of a degenerate map when `H₁(Y_φ; ℤ) ≅ ℤ`.** Let `φ` be a
diffeomorphism of a compact boundaryless manifold, possibly with degenerate periodic points, such
that for every period cutoff `C` it has a perturbation in its isotopy class nondegenerate up to
`C`. Suppose that the integral time period of `φ` is injective, as for a surface diffeomorphism
with `det (1 - φ_*) = ±1` on `H₁`
(`TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_isUnit_det`), and let
`g ∈ H₁(Y_φ; ℤ)` have time period one. Then over a field `k` of characteristic zero the orbit zeta
function of `φ` through its perturbations is the image at `t = e^g` of the fixed-point index zeta
function of `φ`. -/
theorem perturbedOrbitZeta_eq_ofPowerSeries_fixedPointIndexZeta
    (hinj : Injective (intTimePeriodHom φ))
    {g : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus φ))).homology 1}
    (hg : intTimePeriodHom φ g = 1) :
    perturbedOrbitZeta k φ =
      ofPowerSeries g (by rw [← intCast_intTimePeriodHom, hg]; norm_num)
        ((⟨φ, φ.continuous⟩ : C(M, M)).fixedPointIndexZeta k) := by
  have hpos : 0 < Int.castAddHom ℝ (intTimePeriodHom φ g) := by rw [hg]; norm_num
  refine mapRingHom_injective (RingHom.id k) (intTimePeriodHom φ)
    (exists_period_rescale_intTimePeriodHom φ) injective_id hinj ?_
  rw [mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_fixedPointIndexZeta k hex,
    mapRingHom_ofPowerSeries (hφγ := hpos), PowerSeries.map_id]
  congr 2
  exact hg.symm

end General

/-! ### Surfaces: the homology determinant formula -/

section Surface

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [FiniteCWType M]
  {φ : M ≃ₘ⟮I, I⟯ M} (k : Type) [Field k] [Algebra ℚ k]
  (hex : ∀ C : ℕ, ∃ (ψ : M ≃ₘ⟮I, I⟯ M) (Φ : Diffeotopy I ∞ M), ψ * Φ.final = φ ∧
    IsNondegenerateUpToPeriod I ψ C)
  (o : HomologicalOrientation M E 2) (hE : Module.finrank ℝ E = 2) {f : C(M, M)}
  (hf : (⟨φ, φ.continuous⟩ : C(M, M)).Homotopic f) (hdeg : o.degree o hE f = 1)

include hex hf hdeg in
/-- **The orbit zeta function of a degenerate surface map specializes to the homology determinant
formula.** Let `φ` be a diffeomorphism of a compact connected homologically oriented surface of
finite CW type, possibly with degenerate periodic points, such that for every period cutoff `C` it
has a perturbation in its isotopy class nondegenerate up to `C`, and let `f` be a continuous map
homotopic to `φ` of degree one, as an orientation-preserving map is. Over a field `k` of
characteristic zero, the pushforward along the integral time period of the orbit zeta function of
`φ` through its perturbations is the image at `t = e^1` of `det (1 - t P) / (1 - t)²`, with
`P = f_*` on `H₁(M; k)`. -/
theorem mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv :
    mapRingHom (RingHom.id k) (intTimePeriodHom φ) (exists_period_rescale_intTimePeriodHom φ)
        (perturbedOrbitZeta k φ) =
      ofPowerSeries (1 : ℤ) (by simp)
        (((ContinuousMap.singularHomologyMap k 1 f).charpoly.reverse : k⟦X⟧) *
          ((1 - PowerSeries.X) ^ 2)⁻¹) := by
  rw [mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_lefschetzZeta k hex hf,
    o.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one hE k hdeg]

include hex hf hdeg in
/-- **The coarse coefficients of the orbit zeta function of a degenerate surface map.** Under the
hypotheses of
`TauCeti.SmoothMappingTorus.`
`mapRingHom_perturbedOrbitZeta_eq_ofPowerSeries_reverse_charpoly_mul_inv`,
write `2 g = dim H₁(M; k)` and `P = f_*` on `H₁(M; k)`. Then for every `a ≥ 2 g - 1` the sum of the
coefficients of the orbit zeta function of `φ` through its perturbations over the classes of
`H₁(Y_φ; ℤ)` of time period `a` is `det (1 - P) (a + 1 - g)`. -/
theorem finsum_coeff_perturbedOrbitZeta_eq_det_mul {a : ℕ}
    (ha : Module.finrank k (((singularChains k).obj (TopCat.of M)).homology 1) ≤ a + 1) :
    ∑ᶠ c ∈ intTimePeriodHom φ ⁻¹' {(a : ℤ)}, (perturbedOrbitZeta k φ).coeff c =
      LinearMap.det (LinearMap.id - ContinuousMap.singularHomologyMap k 1 f) *
        ((a : k) + 1 -
          ((Module.finrank k (((singularChains k).obj (TopCat.of M)).homology 1) / 2 : ℕ) :
            k)) := by
  rw [finsum_coeff_perturbedOrbitZeta_eq_coeff_lefschetzZeta k hex hf,
    o.coeff_lefschetzZeta_of_degree_eq_one hE k hdeg ha]

end Surface

end TauCeti.SmoothMappingTorus
