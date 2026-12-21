/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LefschetzNumber.Surface
public import TauCeti.Geometry.Manifold.Instances.MappingTorus.ClosedOrbit.FixedPointIndex
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.PeriodCutoff
import TauCeti.Dynamics.PeriodicPts.Finite
import TauCeti.Dynamics.PeriodicPts.PeriodicPair
import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract

/-!
# Taubes's count on a symplectic suspension and the Lefschetz zeta function

Let `ψ` be a diffeomorphism of a compact surface `M` preserving a closed nondegenerate two-form,
nondegenerate up to every period, and let `X_ψ = (ℝ / ℤ) × Y_ψ` be its symplectic suspension with
an almost complex structure `J` of block form whose vertical restriction is tamed by the vertical
form. Taubes's weighted count `Gr(χ c)` of embedded `J`-holomorphic curves in the class
`χ c = -[ℝ / ℤ] × c`, for `c ∈ H₁(Y_ψ; ℤ)`, is the coefficient at `c` of the orbit zeta function
of `ψ`, when each orbit torus carries the four-twist weights of the label read off from its
linearized return map
(`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta`).
This file expresses these counts through the homology of `M` alone, by the Lefschetz fixed-point
theorem.

**The period specialization.** Group the classes of `H₁(Y_ψ; ℤ)` by their integral time period
`N(c) = ∫_c dt` (`TauCeti.SmoothMappingTorus.intTimePeriodHom`). For every map `f : M → M`
homotopic to `ψ`, such as a degenerate area-preserving map of which `ψ` is a perturbation, the sum
of the counts `Gr(χ c)` over the classes of period `a ≥ 0` is the coefficient of `tᵃ` in the
Lefschetz zeta function `ζ_f = exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)` of `f`
(`TauCeti.SmoothMappingTorus.`
`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`).
Classes of equal period, such as the torsion classes, are summed over, not separated. When `M`
is connected and oriented and `f` has degree one, as an orientation-preserving map does, `ζ_f` is
the homology determinant formula
`det (1 - t P) / (1 - t)²` with `P = f_*` on `H₁(M; k)`
(`TauCeti.HomologicalOrientation.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one`),
whose coefficient of `tᵃ` is `det (1 - P) (a + 1 - g)` for `a ≥ 2 g - 1`, `2 g = dim H₁(M; k)`
(`TauCeti.HomologicalOrientation.coeff_lefschetzZeta_of_degree_eq_one`).

**When `H₁(Y_ψ; ℤ) ≅ ℤ`.** If the time period is injective, as when `det (1 - ψ_*) = ±1` on
`H₁(M; ℤ)` (`TauCeti.SmoothMappingTorus.intTimePeriodHom_injective_iff_isUnit_det`), each fibre of
`N` has at most one class. Then the count in the class `χ c` of period `a ≥ 0` is the coefficient
of `tᵃ` in `ζ_f`, with no hypothesis on `M` beyond those above:
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`.
On a connected oriented surface, for `f` of degree one, it is the coefficient of `tᵃ` in
`det (1 - t P) / (1 - t)²`
(`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv`),
and it is `det (1 - P) (a + 1 - g)` for `a ≥ 2 g - 1`
(`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul`). This is
the case `det (1 - P) = ±1` of the identity of Ionel and Parker between the Gromov series of a
mapping torus and its Lefschetz zeta function, here for Taubes's count of embedded curves.

**Below a period cutoff.** A Hamiltonian perturbation `ψ` of a degenerate area-preserving map `f`
makes the periodic points nondegenerate only up to a prescribed period `T`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_forall_mem_Icc_isNondegenerateFixedPt_iterate_comp`);
beyond `T` they may stay degenerate and infinite in number. The comparison holds in every period up
to `T` under that hypothesis alone: if `ψ` is nondegenerate up to period `T` and the orbit tori of
period at most `T` carry the labels of their return maps, then for every `a ≤ T` the counts summed
over the classes of period `a` are the coefficient of `tᵃ` in `ζ_f`
(`TauCeti.SmoothMappingTorus.`
`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le`).
Indeed a class of period `a ≤ T` only sees the finitely many orbit tori of period at most `T`, whose
count is the coefficient of their orbit zeta function
(`TauCeti.Geometry.Symplectic.Manifold.Suspension.Cross.PeriodCutoff`), and below `T` the
specialization of that orbit zeta function is the fixed-point index zeta function of `f`
(`TauCeti.SmoothMappingTorus.`
`mapRingHom_orbitZeta_sub_ofPowerSeries_fixedPointIndexZeta_mem_periodFiltration`), which is `ζ_f`
by the Lefschetz–Hopf theorem (`ContinuousMap.fixedPointIndexZeta_eq_lefschetzZeta`). Each statement
in every period is the case `T = a` of its version below the cutoff.

These are the counts at a block almost complex structure, with the labels of the orbit tori
prescribed by their return maps.

## Main results

* The counts summed over a period are the coefficients of the Lefschetz zeta function of any map
  homotopic to the monodromy:
  `TauCeti.SmoothMappingTorus.`
  `finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`
* The same below a period cutoff `T`, for a monodromy nondegenerate only up to period `T`:
  `TauCeti.SmoothMappingTorus.`
  `finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le`,
  with the versions `_of_le` of the statements below.
* The same for the count in a single class when the time period is injective:
  `TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`
* `TauCeti.SmoothMappingTorus.`
  `finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv`,
  `TauCeti.SmoothMappingTorus.`
  `finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul`:
  on an oriented surface, for a map of degree one, they are the coefficients of
  `det (1 - t P) / (1 - t)²`, and `det (1 - P) (a + 1 - g)` from `a = 2 g - 1` on.
* `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv`,
  `TauCeti.SmoothMappingTorus.`
  `intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul`:
  the same for the count in a single class when the time period is injective.

The vanishing of the count in nonzero classes of nonpositive period, which needs no Lefschetz
theory, is
`TauCeti.SmoothMappingTorus.`
`configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_zero_of_nonpos`.

## References

* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127–158 (Theorem 0.1: the Gromov series of a mapping torus is its Lefschetz zeta function;
  Lemma 3.1: the Lefschetz zeta function of a surface map).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818–893.
-/

public section

open Function Module Set
open scoped Manifold ContDiff PowerSeries

namespace TauCeti.SmoothMappingTorus

open NovikovSeries

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {I : ModelWithCorners ℝ E E} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {ψ : M ≃ₘ⟮I, I⟯ M} {σ : SmoothTwoForm I M} {hσ : SmoothForm.mpullback ψ ψ.contMDiff σ = σ}
  {J : SmoothAlmostComplexStructure (𝓘(ℝ).prod (𝓘(ℝ).prod I))
    (UnitAddCircle × SmoothMappingTorus ψ)}
  (hJs : ∀ q, J q ((Manifold.tangentSpaceProdEquiv q).symm ((1 : ℝ), 0)) =
    (Manifold.tangentSpaceProdEquiv q).symm ((0 : ℝ), timeVectorField ψ q.2))
  (hJV : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ q, J q v ∈ suspensionVerticalSubspace ψ q)
  (hJtame : ∀ q, ∀ v ∈ suspensionVerticalSubspace ψ q, v ≠ 0 →
    0 < SmoothBundleForm.eval₂ (SmoothForm.mpullback Prod.snd contMDiff_snd
      (fiberForm ψ σ hσ)) q v (J q v))
  {ι : Type*} {x : ι → M} {d : ι → ℕ} (hxd : ∀ i, IsPeriodicPt ψ (d i) (x i))
  (hψ : ∀ N, IsNondegenerateUpToPeriod I ψ N) (hd : ∀ i, 0 < d i)
  (hmin : ∀ i, minimalPeriod ψ (x i) = d i)
  (hrep : ∀ y ∈ periodicPts ψ, ∃! i, ∃ j, (⇑ψ)^[j] (x i) = y)
  {w : Set (UnitAddCircle × SmoothMappingTorus ψ) → ℕ → ℤ}
  (hw : ∀ i, w (range (orbitTorus ψ (hxd i))) =
    torusWeight
      (decide (0 < LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑ψ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det
          (LinearMap.id + fixedPointDerivative I (⇑ψ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0))
  (hE : finrank ℝ E = 2) (hσc : σ.IsClosed) (hσn : σ.IsNondegenerate)
  (k : Type) [Field k] [Algebra ℚ k] {f : C(M, M)} (hf : (⟨ψ, ψ.continuous⟩ : C(M, M)).Homotopic f)
  {T : ℕ} (hψT : IsNondegenerateUpToPeriod I ψ T)
  (hwT : ∀ i, d i ≤ T → w (range (orbitTorus ψ (hxd i))) =
    torusWeight
      (decide (0 < LinearMap.det
        (LinearMap.id - fixedPointDerivative I (⇑ψ)^[d i] ⟨x i, (hxd i).eq⟩)))
      (if LinearMap.det
          (LinearMap.id + fixedPointDerivative I (⇑ψ)^[d i] ⟨x i, (hxd i).eq⟩) < 0
        then 1 else 0))

include hJs hJV hJtame hd hmin hrep hE hσc hσn hf hψT hwT in
/-- The counts summed over the classes of time period `n ≤ T` are the coefficient at `n` of the
Lefschetz zeta function of `f`, placed on the multiples of `1 ∈ ℤ`, when `ψ` is nondegenerate up
to period `T`. -/
private theorem finsum_configurationCount_eq_coeff_ofPowerSeries_lefschetzZeta_of_le {n : ℤ}
    (hn : n ≤ T) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {n},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      (ofPowerSeries (N := Int.castAddHom ℝ) 1 (by simp) (f.lefschetzZeta k)).coeff n := by
  have := IsEuclideanNeighborhoodRetract.of_isManifold (M := M) I
  have hper (i : ι) : x i ∈ periodicPts ψ := mk_mem_periodicPts (hd i) (hxd i)
  -- The orbits of period at most `T` are finitely many.
  have : Finite {i // d i ≤ T} := (finite_setOf_le_of_finite_ptsOfPeriod
    (fun _ hm hmT ↦ hψT.finite_ptsOfPeriod ψ.continuous hm hmT)
    (injective_of_existsUnique_iterate hper hrep) hxd hd).to_subtype
  -- Below the cutoff, the pushforward of their orbit zeta function is the Lefschetz zeta function.
  have hZ := mapRingHom_orbitZeta_sub_ofPowerSeries_fixedPointIndexZeta_mem_periodFiltration hxd hd
    hmin hrep k hψT hf
  rw [f.fixedPointIndexZeta_eq_lefschetzZeta, ← Int.cast_natCast (R := ℝ) T,
    mem_periodFiltration_intCast_add_one_iff] at hZ
  -- Every periodic point of least period at most `T` lies on the orbit of some `x i`, whose least
  -- period is that of the point.
  have hcov (y : M) (hy : y ∈ periodicPts ψ) (hyT : minimalPeriod ψ y ≤ T) :
      ∃ i : {i // d i ≤ T}, ∃ j, (⇑ψ)^[j] (x i) = y := by
    obtain ⟨i, ⟨j, hj⟩, -⟩ := hrep y hy
    refine ⟨⟨i, ?_⟩, j, hj⟩
    rwa [← hmin i, ← minimalPeriod_apply_iterate (hper i) j, hj]
  rw [← sub_eq_zero.1 ((coeff_sub _ _ _).symm.trans (hZ n hn)), mapRingHom_apply, coeff_map]
  refine finsum_mem_congr rfl fun c hc ↦ ?_
  have hcT : timePeriodHom ψ c ≤ T := by
    rw [← intCast_intTimePeriodHom, Set.mem_singleton_iff.1 hc]
    exact_mod_cast hn
  -- In a class of period at most `T`, the count only sees the orbit tori of these orbits.
  rw [AddMonoidHom.coe_ofClass, RingHom.id_apply,
intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_orbitZeta_of_le
      hJs hJV hJtame (fun i : {i // d i ≤ T} ↦ hxd i) (fun i ↦ hd i) (fun i ↦ hmin i) hcov
      (fun i k j h ↦ Subtype.ext (eq_of_iterate_eq_of_existsUnique_iterate hper hrep h))
      (fun i ↦ hwT i i.property) hψT hE hσc hσn k hcT]

include hJs hJV hJtame hd hmin hrep hE hσc hσn hf hψT hwT in
/-- **Below a period cutoff, Taubes's count on a suspension, summed over a period, is the
Lefschetz zeta function.** Let `ψ` be a diffeomorphism of a compact surface preserving a closed
nondegenerate two-form, nondegenerate up to period `T`, homotopic to a continuous map `f`, and let
`J` be an almost complex structure on `X_ψ = (ℝ / ℤ) × Y_ψ` of block form everywhere with vertical
restriction tamed by `ω_v`. Let `x i` be points of least periods `d i > 0`, one on each periodic
orbit of `ψ`, and let the orbit torus of each `x i` with `d i ≤ T` carry the four-twist weights of
the label read off from its linearized return map. Then over a field `k` of characteristic zero,
for every `a ≤ T`, the sum of the weighted counts of the configurations of embedded
`J`-holomorphic curves in the classes `χ c = -[ℝ / ℤ] × c`, over the classes `c ∈ H₁(Y_ψ; ℤ)` of
time period `a`, is the coefficient of `tᵃ` in the Lefschetz zeta function
`exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)` of `f`. The periodic points of `ψ` of period above `T` may be
degenerate. -/
theorem finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le
    {a : ℕ} (ha : a ≤ T) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {(a : ℤ)},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (f.lefschetzZeta k) := by
  rw [finsum_configurationCount_eq_coeff_ofPowerSeries_lefschetzZeta_of_le hJs hJV hJtame hxd hd
    hmin hrep hE hσc hσn k hf hψT hwT (by exact_mod_cast ha), ← nsmul_one,
    coeff_ofPowerSeries_nsmul]

include hJs hJV hJtame hψ hd hmin hrep hw hE hσc hσn hf in
/-- **Taubes's count on a suspension, summed over a period, is the Lefschetz zeta function.** Let
`ψ` be a diffeomorphism of a compact surface preserving a closed nondegenerate two-form,
nondegenerate up to every period, homotopic to a continuous map `f`, and let `J` be an almost
complex structure on `X_ψ = (ℝ / ℤ) × Y_ψ` of block form everywhere with vertical restriction
tamed by `ω_v`. Let `x i` be points of least periods `d i > 0`, one on each periodic orbit of `ψ`,
and let the orbit torus of each `x i` carry the four-twist weights of the label read off from its
linearized return map. Then over a field `k` of characteristic zero, for every `a ∈ ℕ`, the sum of
the weighted counts of the configurations of embedded `J`-holomorphic curves in the classes
`χ c = -[ℝ / ℤ] × c`, over the classes `c ∈ H₁(Y_ψ; ℤ)` of time period `a`, is the coefficient of
`tᵃ` in the Lefschetz zeta function `exp (∑_{n ≥ 1} L(fⁿ) tⁿ / n)` of `f`. -/
theorem
    finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta
    (a : ℕ) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {(a : ℤ)},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (f.lefschetzZeta k) :=
  finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le hJs hJV
    hJtame hxd hd hmin hrep hE hσc hσn k hf (hψ a) (fun i _ ↦ hw i) le_rfl

/-! ### When the time period is injective -/

section Injective

variable (hinj : Injective (intTimePeriodHom ψ))

include hJs hJV hJtame hd hmin hrep hE hσc hσn hf hψT hwT hinj in
/-- **Below a period cutoff, Taubes's count on a suspension with `H₁(Y_ψ; ℤ) ≅ ℤ` is the Lefschetz
zeta function.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le`,
let the integral time period `N : H₁(Y_ψ; ℤ) → ℤ` be injective. Then the weighted count of the
configurations of embedded `J`-holomorphic curves in the class `χ c` of a class `c` of time period
`a ≤ T` is the coefficient of `tᵃ` in the Lefschetz zeta function of `f`. -/
theorem intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus ψ))).homology 1} {a : ℕ}
    (hc : intTimePeriodHom ψ c = a) (ha : a ≤ T) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (f.lefschetzZeta k) := by
  have h := finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le
    hJs hJV hJtame hxd hd hmin hrep hE hσc hσn k hf hψT hwT ha
  rwa [← hc, ← Set.image_singleton, hinj.preimage_image, finsum_mem_singleton] at h

include hJs hJV hJtame hψ hd hmin hrep hw hE hσc hσn hf hinj in
/-- **Taubes's count on a suspension with `H₁(Y_ψ; ℤ) ≅ ℤ` is the Lefschetz zeta function.** Under
the hypotheses of
`TauCeti.SmoothMappingTorus.`
`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`,
let the integral time period `N : H₁(Y_ψ; ℤ) → ℤ` be injective, as when `det (1 - ψ_*) = ±1` on
`H₁(M; ℤ)`. Then the weighted count of the configurations of embedded `J`-holomorphic curves in the
class `χ c` of a class `c` of time period `a ∈ ℕ` is the coefficient of `tᵃ` in the Lefschetz zeta
function of `f`. -/
theorem
intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus ψ))).homology 1} {a : ℕ}
    (hc : intTimePeriodHom ψ c = a) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (f.lefschetzZeta k) :=
  intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le hJs hJV
    hJtame hxd hd hmin hrep hE hσc hσn k hf (hψ a) (fun i _ ↦ hw i) hinj hc le_rfl

end Injective

section Surface

variable [ConnectedSpace M] [FiniteCWType M] (o : HomologicalOrientation M E 2)
  (hdeg : o.degree o hE f = 1)

include hJs hJV hJtame hd hmin hrep hσc hσn hf hψT hwT hdeg in
/-- **Below a period cutoff, Taubes's count on a suspension, summed over a period, is the homology
determinant formula.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le`,
let the surface be connected with a homological orientation, and let `f` have degree one, as an
orientation-preserving map does. Then for every `a ≤ T` the sum of the counts in the classes `χ c`
of time period `a` is the coefficient of `tᵃ` in `det (1 - t P) / (1 - t)²`, with `P = f_*` on
`H₁(M; k)`. -/
theorem
finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv_of_le
    {a : ℕ} (ha : a ≤ T) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {(a : ℤ)},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (((ContinuousMap.singularHomologyMap k 1 f).charpoly.reverse : k⟦X⟧) *
        ((1 - PowerSeries.X) ^ 2)⁻¹) :=
  (finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le
    hJs hJV hJtame hxd hd hmin hrep hE hσc hσn k hf hψT hwT ha).trans <| by
    rw [o.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one hE k hdeg]

include hJs hJV hJtame hψ hd hmin hrep hw hσc hσn hf hdeg in
/-- **Taubes's count on a suspension, summed over a period, is the homology determinant
formula.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`,
let the surface be connected with a homological orientation, and let `f` have degree one, as an
orientation-preserving map does. Then for every `a ∈ ℕ` the sum of the counts in the classes `χ c`
of time period `a` is the coefficient of `tᵃ` in `det (1 - t P) / (1 - t)²`, with `P = f_*` on
`H₁(M; k)`. -/
theorem
    finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv
    (a : ℕ) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {(a : ℤ)},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (((ContinuousMap.singularHomologyMap k 1 f).charpoly.reverse : k⟦X⟧) *
        ((1 - PowerSeries.X) ^ 2)⁻¹) :=
  finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv_of_le
    hJs hJV hJtame hxd hd hmin hrep hE hσc hσn k hf (hψ a) (fun i _ ↦ hw i) o hdeg le_rfl

include hJs hJV hJtame hd hmin hrep hσc hσn hf hψT hwT hdeg in
/-- **The coarse coefficients of Taubes's count on a suspension below a period cutoff, summed over
a period.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv_of_le`
write `2 g = dim H₁(M; k)` and `P = f_*` on `H₁(M; k)`. Then for every `a` with
`2 g - 1 ≤ a ≤ T` the sum of the counts in the classes `χ c` of time period `a` is
`det (1 - P) (a + 1 - g)`. -/
theorem finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul_of_le
    {a : ℕ} (ha : finrank k (((singularChains k).obj (TopCat.of M)).homology 1) ≤ a + 1)
    (haT : a ≤ T) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {(a : ℤ)},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      LinearMap.det (LinearMap.id - ContinuousMap.singularHomologyMap k 1 f) *
        ((a : k) + 1 - ((finrank k (((singularChains k).obj (TopCat.of M)).homology 1) / 2 : ℕ) :
          k)) :=
  (finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le
    hJs hJV hJtame hxd hd hmin hrep hE hσc hσn k hf hψT hwT haT).trans
    (o.coeff_lefschetzZeta_of_degree_eq_one hE k hdeg ha)

include hJs hJV hJtame hψ hd hmin hrep hw hσc hσn hf hdeg in
/-- **The coarse coefficients of Taubes's count on a suspension, summed over a period.** Under the
hypotheses of
`TauCeti.SmoothMappingTorus.`
`finsum_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv`,
write `2 g = dim H₁(M; k)` and `P = f_*` on `H₁(M; k)`. Then for every `a ≥ 2 g - 1` the sum of the
counts in the classes `χ c` of time period `a` is `det (1 - P) (a + 1 - g)`. -/
theorem finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul
    {a : ℕ} (ha : finrank k (((singularChains k).obj (TopCat.of M)).homology 1) ≤ a + 1) :
    ∑ᶠ c ∈ intTimePeriodHom ψ ⁻¹' {(a : ℤ)},
        ((configurationCount Disjoint (embeddedCurveClass J) w
          {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      LinearMap.det (LinearMap.id - ContinuousMap.singularHomologyMap k 1 f) *
        ((a : k) + 1 - ((finrank k (((singularChains k).obj (TopCat.of M)).homology 1) / 2 : ℕ) :
          k)) :=
  finsum_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul_of_le
    hJs hJV hJtame hxd hd hmin hrep hE hσc hσn k hf (hψ a) (fun i _ ↦ hw i) o hdeg ha le_rfl

section Injective

variable (hinj : Injective (intTimePeriodHom ψ))

include hJs hJV hJtame hd hmin hrep hσc hσn hf hψT hwT hdeg hinj in
/-- **Below a period cutoff, Taubes's count on a suspension with `H₁(Y_ψ; ℤ) ≅ ℤ` is the homology
determinant formula.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le`,
let the surface be connected with a homological orientation, and let `f` have degree one. Then the
weighted count of the configurations of embedded `J`-holomorphic curves in the class `χ c` of a
class `c` of time period `a ≤ T` is the coefficient of `tᵃ` in `det (1 - t P) / (1 - t)²`, with
`P = f_*` on `H₁(M; k)`. -/
theorem
intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv_of_le
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus ψ))).homology 1} {a : ℕ}
    (hc : intTimePeriodHom ψ c = a) (ha : a ≤ T) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (((ContinuousMap.singularHomologyMap k 1 f).charpoly.reverse : k⟦X⟧) *
        ((1 - PowerSeries.X) ^ 2)⁻¹) :=
  (intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le
    hJs hJV hJtame hxd hd hmin hrep hE hσc hσn k hf hψT hwT hinj hc ha).trans <| by
    rw [o.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one hE k hdeg]

include hJs hJV hJtame hψ hd hmin hrep hw hσc hσn hf hdeg hinj in
/-- **Taubes's count on a suspension with `H₁(Y_ψ; ℤ) ≅ ℤ` is the homology determinant formula.**
Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta`,
let the surface be connected with a homological orientation, and let `f` have degree one. Then the
weighted count of the configurations of embedded `J`-holomorphic curves in the class `χ c` of a
class `c` of time period `a ∈ ℕ` is the coefficient of `tᵃ` in `det (1 - t P) / (1 - t)²`, with
`P = f_*` on `H₁(M; k)`. -/
theorem
    intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus ψ))).homology 1} {a : ℕ}
    (hc : intTimePeriodHom ψ c = a) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      PowerSeries.coeff a (((ContinuousMap.singularHomologyMap k 1 f).charpoly.reverse : k⟦X⟧) *
        ((1 - PowerSeries.X) ^ 2)⁻¹) :=
  (intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_coeff_lefschetzZeta
    hJs hJV hJtame hxd hψ hd hmin hrep hw hE hσc hσn k hf hinj hc).trans <| by
    rw [o.lefschetzZeta_eq_reverse_charpoly_mul_inv_of_degree_eq_one hE k hdeg]

include hJs hJV hJtame hd hmin hrep hσc hσn hf hψT hwT hdeg hinj in
/-- **The coarse coefficients of Taubes's count on a suspension with `H₁(Y_ψ; ℤ) ≅ ℤ` below a
period cutoff.** Under the hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le`,
let the surface be connected with a homological orientation, let `f` have degree one, and write
`2 g = dim H₁(M; k)` and `P = f_*` on `H₁(M; k)`. Then the count in the class `χ c` of a class `c`
of time period `a` with `2 g - 1 ≤ a ≤ T` is `det (1 - P) (a + 1 - g)`. -/
theorem intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul_of_le
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus ψ))).homology 1} {a : ℕ}
    (hc : intTimePeriodHom ψ c = a)
    (ha : finrank k (((singularChains k).obj (TopCat.of M)).homology 1) ≤ a + 1) (haT : a ≤ T) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      LinearMap.det (LinearMap.id - ContinuousMap.singularHomologyMap k 1 f) *
        ((a : k) + 1 - ((finrank k (((singularChains k).obj (TopCat.of M)).homology 1) / 2 : ℕ) :
          k)) :=
  (intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_lefschetzZeta_of_le
    hJs hJV hJtame hxd hd hmin hrep hE hσc hσn k hf hψT hwT hinj hc haT).trans
    (o.coeff_lefschetzZeta_of_degree_eq_one hE k hdeg ha)

include hJs hJV hJtame hψ hd hmin hrep hw hσc hσn hf hdeg hinj in
/-- **The coarse coefficients of Taubes's count on a suspension with `H₁(Y_ψ; ℤ) ≅ ℤ`.** Under the
hypotheses of
`TauCeti.SmoothMappingTorus.`
`intCast_configurationCount_isEmbeddedPseudoholomorphicImage_eq_coeff_reverse_charpoly_mul_inv`,
write `2 g = dim H₁(M; k)` and `P = f_*` on `H₁(M; k)`. Then the count in the class `χ c` of a class
`c` of time period `a ≥ 2 g - 1` is `det (1 - P) (a + 1 - g)`. -/
theorem intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul
    {c : ((singularChains ℤ).obj (TopCat.of (SmoothMappingTorus ψ))).homology 1} {a : ℕ}
    (hc : intTimePeriodHom ψ c = a)
    (ha : finrank k (((singularChains k).obj (TopCat.of M)).homology 1) ≤ a + 1) :
    ((configurationCount Disjoint (embeddedCurveClass J) w
        {S | IsEmbeddedPseudoholomorphicImage J S} (circleCrossHom ψ c) : ℤ) : k) =
      LinearMap.det (LinearMap.id - ContinuousMap.singularHomologyMap k 1 f) *
        ((a : k) + 1 - ((finrank k (((singularChains k).obj (TopCat.of M)).homology 1) / 2 : ℕ) :
          k)) :=
  intCast_configurationCount_isEmbeddedPseudoholomorphicImage_circleCrossHom_eq_det_mul_of_le
    hJs hJV hJtame hxd hd hmin hrep hE hσc hσn k hf (hψ a) (fun i _ ↦ hw i) o hdeg hinj hc ha le_rfl

end Injective

end Surface

end TauCeti.SmoothMappingTorus
