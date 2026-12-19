/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Basic
public import TauCeti.Topology.Algebra.Module.Determinant

import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Data.SignType.Basic
import TauCeti.Dynamics.PeriodicPts.FixedPointIndex.Orbit
import TauCeti.Logic.Function.Iterate
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.Determinant.LinearMap
import TauCeti.Topology.ContinuousMap.Basic

/-!
# The signs of two periodic orbits crossing a fixed point

Let `E` be a finite-dimensional real normed space. A *crossing of a pair of orbits* of period
`m ≥ 2` on an open set `U ⊆ E` (`ContinuousMap.Homotopy.IsOrbitPairCrossing`) is a homotopy from
`φ₀^[m]` to `φ₁^[m]`, for instance the iterates of a homotopy `φ_τ` of maps, whose fixed points
stay in a compact subset of `[0, 1] × U`, such that at both ends the points of `U` fixed by the
`m`-th iterate are a fixed point and two distinct orbits of least period `m`: `p₀` and the orbits
of `q₀` and `q₀'` under `φ₀`, and `p₁` and the orbits of `q₁` and `q₁'` under `φ₁`.

For an area-preserving map of the plane this models one of the two generic bifurcations at a
fixed point whose rotation passes through a quarter turn, the resonance `1 : 4` (Meyer): two orbits
of period `4` shrink onto the fixed point from one side, cross it and re-emerge on the other side.
The other generic case at a quarter turn, and every resonance of order at least five, is the
one-sided birth of an island chain (`ContinuousMap.Homotopy.IsResonantBifurcation`); at a third of
a turn a single orbit of period `3` crosses the fixed point
(`ContinuousMap.Homotopy.IsTranscritical`).

The fixed-point index of the homotopy does not depend on `τ`
(`ContinuousMap.fixedPointIndex_eq_of_homotopy`), and at either end it is the signed count of the
fixed point and the `2 m` points of the two orbits
(`ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul_add`). With `P₀` and `P₁` the
derivatives of `φ₀` and `φ₁` at their fixed points and `Q₀`, `Q₀'`, `Q₁` and `Q₁'` those of the
`m`-th iterates at `q₀`, `q₀'`, `q₁` and `q₁'`, this gives

`sign det (1 - P₀ᵐ) + m (sign det (1 - Q₀) + sign det (1 - Q₀'))`
`  = sign det (1 - P₁ᵐ) + m (sign det (1 - Q₁) + sign det (1 - Q₁'))`

(`ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_pow_add_mul_eq`). The difference of
the first terms is at most `2`, while that of the bracketed sums of two signs is even, so it is
`m ≥ 2` times `0` or at least `4` in absolute value. Hence both split
(`SignType.add_eq_add_and_eq_of_coe_add_mul_add_eq`):

* `sign det (1 - P₁ᵐ) = sign det (1 - P₀ᵐ)`: the fixed point traversed `m` times keeps its sign
  (`ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_pow_eq`);
* the two orbits have the same total sign of `det (1 - Q)` before and after the crossing
  (`ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_add_sign_det_one_sub_eq`).

Unlike the single orbit of a transcritical resonance, an individual orbit need not keep its sign:
the index only sees the sum.

The index of the `2 m`-th iterates, which counts the double covers, sees the signs of
`det (1 + Q)`. Suppose that the fixed points of the square `z ↦ H (τ, H (τ, z))` of the homotopy
form a compact set and that, at both ends, every point of `U` fixed by `φ^[2 m]` is fixed by
`φ^[m]`. The derivative of `φ^[2 m]` at `q` is `Q Q`, so the same splitting gives
`sign det (1 - Q₁ Q₁) + sign det (1 - Q₁' Q₁') = sign det (1 - Q₀ Q₀) + sign det (1 - Q₀' Q₀')`
(`ContinuousMap.Homotopy.IsOrbitPairCrossing.`
`sign_det_one_sub_comp_self_add_sign_det_one_sub_comp_self_eq`), where
`det (1 - Q Q) = det (1 - Q) det (1 + Q)`.

These two sums determine the signs of the orbits up to their order, provided `det (1 - Q)` and
`det (1 + Q)` are never both negative. For a linear map `Q` of the plane this holds as soon as
`det Q > -1`, since `det (1 - Q) + det (1 + Q) = 2 (1 + det Q)`, in particular for the return maps
of an area-preserving map. Each orbit then has one of the three sign pairs `(+, +)`, `(+, -)`,
`(-, +)` for `(sign det (1 - Q), sign det (1 + Q))`, whose values of `sign det (1 - Q)` and
`sign det (1 - Q Q)` are `(1, 1)`, `(1, -1)` and `(-1, -1)`, and a multiset of two of these
vectors is determined by its sum. So the orbits after the crossing carry the sign pairs of the
orbits before it, possibly exchanged
(`ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_and_one_add_eq_or_eq_swap`). For a
periodic orbit of an area-preserving surface map these are the labels of its orbit torus, which
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.OrbitPairCrossing` reads off.

## Main definitions

* `ContinuousMap.Homotopy.IsOrbitPairCrossing`: a homotopy of `m`-th iterates, with compact fixed
  set, whose fixed points at both ends are one fixed point and two orbits of least period `m`.

## Main results

* `ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_pow_add_mul_eq`: the index
  identity.
* `ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_pow_eq`: the fixed point keeps the
  sign of its `m`-th iterate.
* `ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_add_sign_det_one_sub_eq`: the two
  orbits keep their total sign.
* `ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_pow_comp_pow_add_mul_eq` and
  `ContinuousMap.Homotopy.IsOrbitPairCrossing.`
  `sign_det_one_sub_comp_self_add_sign_det_one_sub_comp_self_eq`: the same for the `2 m`-th
  iterates.
* `ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_and_one_add_eq_or_eq_swap`: the
  orbits after the crossing carry the signs of `det (1 ∓ Q)` of those before it, up to order.

## References

* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95--107.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
-/

public section

open Function Set TopologicalSpace

namespace ContinuousMap.Homotopy

section Basic

variable {E : Type*} [TopologicalSpace E] {φ₀ φ₁ : C(E, E)} {m : ℕ}

/-- A homotopy `H` from `φ₀^[m]` to `φ₁^[m]` is a **crossing of a pair of orbits** of period `m`
on the open set `U`, with fixed points `p₀` of `φ₀` and `p₁` of `φ₁`, orbits of `q₀` and `q₀'`
under `φ₀` and orbits of `q₁` and `q₁'` under `φ₁`, when

* the points `(τ, z)` of `[0, 1] × U` with `H (τ, z) = z` form a compact set, so that no fixed
  point of the homotopy escapes through the boundary of `U`;
* the period `m` is at least two;
* `φ₀ p₀ = p₀`, the points `q₀` and `q₀'` have least period `m` under `φ₀` and lie on distinct
  orbits, and the points of `U` fixed by `φ₀^[m]` are exactly `p₀` and the points `φ₀^[i] q₀` and
  `φ₀^[i] q₀'`, `i < m`;
* likewise at the other end, for `φ₁`, `p₁`, `q₁` and `q₁'`.

The homotopy is typically `τ ↦ φ_τ^[m]` for a homotopy `φ_τ` of maps. -/
structure IsOrbitPairCrossing
    (H : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(E, E)).Homotopy
      ⟨φ₁^[m], φ₁.continuous.iterate m⟩)
    (U : Opens E) (p₀ p₁ q₀ q₀' q₁ q₁' : E) : Prop where
  isCompact : IsCompact {p : unitInterval × U | H (p.1, p.2) = p.2}
  one_lt : 1 < m
  apply_left : φ₀ p₀ = p₀
  apply_right : φ₁ p₁ = p₁
  minimalPeriod_left : minimalPeriod φ₀ q₀ = m
  minimalPeriod_left' : minimalPeriod φ₀ q₀' = m
  minimalPeriod_right : minimalPeriod φ₁ q₁ = m
  minimalPeriod_right' : minimalPeriod φ₁ q₁' = m
  iterate_ne_left : ∀ i, φ₀^[i] q₀ ≠ q₀'
  iterate_ne_right : ∀ i, φ₁^[i] q₁ ≠ q₁'
  setOf_left : {z | z ∈ U ∧ φ₀^[m] z = z} =
    insert p₀ ((φ₀^[·] q₀) '' Iio m ∪ (φ₀^[·] q₀') '' Iio m)
  setOf_right : {z | z ∈ U ∧ φ₁^[m] z = z} =
    insert p₁ ((φ₁^[·] q₁) '' Iio m ∪ (φ₁^[·] q₁') '' Iio m)

end Basic

namespace IsOrbitPairCrossing

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ₀ φ₁ : C(E, E)} {m : ℕ}
  {H : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(E, E)).Homotopy ⟨φ₁^[m], φ₁.continuous.iterate m⟩}
  {U : Opens E} {p₀ p₁ q₀ q₀' q₁ q₁' : E} {P₀ P₁ Q₀ Q₀' Q₁ Q₁' : E →L[ℝ] E}

/-- **The index identity at a crossing of a pair of orbits.** Let `P₀` and `P₁` be the derivatives
of `φ₀` and `φ₁` at their fixed points, and `Q₀`, `Q₀'`, `Q₁` and `Q₁'` those of `φ₀^[m]` at `q₀`
and `q₀'` and of `φ₁^[m]` at `q₁` and `q₁'`, all nondegenerate, with `φ₀` and `φ₁` differentiable
along the orbits. Then
`sign det (1 - P₀ᵐ) + m (sign det (1 - Q₀) + sign det (1 - Q₀'))` equals
`sign det (1 - P₁ᵐ) + m (sign det (1 - Q₁) + sign det (1 - Q₁'))`. -/
theorem sign_det_one_sub_pow_add_mul_eq (hH : H.IsOrbitPairCrossing U p₀ p₁ q₀ q₀' q₁ q₁')
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₀' : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀'))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hφ₁' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁'))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₀' : HasFDerivAt φ₀^[m] Q₀' q₀')
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hQ₁' : HasFDerivAt φ₁^[m] Q₁' q₁')
    (hP₀d : (1 - P₀ ^ m).det ≠ 0) (hP₁d : (1 - P₁ ^ m).det ≠ 0) (hQ₀d : (1 - Q₀).det ≠ 0)
    (hQ₀d' : (1 - Q₀').det ≠ 0) (hQ₁d : (1 - Q₁).det ≠ 0) (hQ₁d' : (1 - Q₁').det ≠ 0) :
    (SignType.sign (1 - P₀ ^ m).det : ℤ) +
        m * (SignType.sign (1 - Q₀).det + SignType.sign (1 - Q₀').det) =
      SignType.sign (1 - P₁ ^ m).det +
        m * (SignType.sign (1 - Q₁).det + SignType.sign (1 - Q₁').det) := by
  rw [← φ₀.fixedPointIndex_iterate_eq_sign_det_add_mul_add hH.one_lt dvd_rfl hH.apply_left
      hH.minimalPeriod_left hH.minimalPeriod_left' hH.iterate_ne_left hH.setOf_left hP₀ hφ₀ hφ₀'
      hQ₀ hQ₀' hP₀d hQ₀d hQ₀d',
    ← φ₁.fixedPointIndex_iterate_eq_sign_det_add_mul_add hH.one_lt dvd_rfl hH.apply_right
      hH.minimalPeriod_right hH.minimalPeriod_right' hH.iterate_ne_right hH.setOf_right hP₁ hφ₁
      hφ₁' hQ₁ hQ₁' hP₁d hQ₁d hQ₁d']
  exact fixedPointIndex_eq_of_homotopy (H.compContinuousMap U.subtypeVal) hH.isCompact

/-- **The fixed point keeps the sign of its `m`-th iterate at a crossing of a pair of orbits**:
with the derivatives of
`ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_pow_add_mul_eq`,
`sign det (1 - P₁ᵐ) = sign det (1 - P₀ᵐ)`. -/
theorem sign_det_one_sub_pow_eq (hH : H.IsOrbitPairCrossing U p₀ p₁ q₀ q₀' q₁ q₁')
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₀' : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀'))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hφ₁' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁'))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₀' : HasFDerivAt φ₀^[m] Q₀' q₀')
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hQ₁' : HasFDerivAt φ₁^[m] Q₁' q₁')
    (hP₀d : (1 - P₀ ^ m).det ≠ 0) (hP₁d : (1 - P₁ ^ m).det ≠ 0) (hQ₀d : (1 - Q₀).det ≠ 0)
    (hQ₀d' : (1 - Q₀').det ≠ 0) (hQ₁d : (1 - Q₁).det ≠ 0) (hQ₁d' : (1 - Q₁').det ≠ 0) :
    SignType.sign (1 - P₁ ^ m).det = SignType.sign (1 - P₀ ^ m).det :=
  (SignType.add_eq_add_and_eq_of_coe_add_mul_add_eq hH.one_lt (sign_ne_zero.2 hQ₀d)
    (sign_ne_zero.2 hQ₀d') (sign_ne_zero.2 hQ₁d) (sign_ne_zero.2 hQ₁d')
    (hH.sign_det_one_sub_pow_add_mul_eq hP₀ hP₁ hφ₀ hφ₀' hφ₁ hφ₁' hQ₀ hQ₀' hQ₁ hQ₁' hP₀d hP₁d hQ₀d
      hQ₀d' hQ₁d hQ₁d')).2.symm

/-- **The two orbits keep their total sign at a crossing of a pair of orbits**: with the
derivatives of `ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_pow_add_mul_eq`,
`sign det (1 - Q₁) + sign det (1 - Q₁') = sign det (1 - Q₀) + sign det (1 - Q₀')`. -/
theorem sign_det_one_sub_add_sign_det_one_sub_eq
    (hH : H.IsOrbitPairCrossing U p₀ p₁ q₀ q₀' q₁ q₁')
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₀' : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀'))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hφ₁' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁'))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₀' : HasFDerivAt φ₀^[m] Q₀' q₀')
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hQ₁' : HasFDerivAt φ₁^[m] Q₁' q₁')
    (hP₀d : (1 - P₀ ^ m).det ≠ 0) (hP₁d : (1 - P₁ ^ m).det ≠ 0) (hQ₀d : (1 - Q₀).det ≠ 0)
    (hQ₀d' : (1 - Q₀').det ≠ 0) (hQ₁d : (1 - Q₁).det ≠ 0) (hQ₁d' : (1 - Q₁').det ≠ 0) :
    (SignType.sign (1 - Q₁).det : ℤ) + SignType.sign (1 - Q₁').det =
      SignType.sign (1 - Q₀).det + SignType.sign (1 - Q₀').det :=
  (SignType.add_eq_add_and_eq_of_coe_add_mul_add_eq hH.one_lt (sign_ne_zero.2 hQ₀d)
    (sign_ne_zero.2 hQ₀d') (sign_ne_zero.2 hQ₁d) (sign_ne_zero.2 hQ₁d')
    (hH.sign_det_one_sub_pow_add_mul_eq hP₀ hP₁ hφ₀ hφ₀' hφ₁ hφ₁' hQ₀ hQ₀' hQ₁ hQ₁' hP₀d hP₁d hQ₀d
      hQ₀d' hQ₁d hQ₁d')).1.symm

/-- The fixed-point index of `φ^[m] ∘ φ^[m]` on `U` at either end of a crossing of a pair of
orbits, when every point of `U` fixed by `φ^[2 m]` is fixed by `φ^[m]`: the fixed point counts
with the sign of `det (1 - Pᵐ Pᵐ)` and each point of the orbits of `q` and `q'` with that of
`det (1 - Q Q)` and `det (1 - Q' Q')`. -/
private theorem fixedPointIndex_iterate_comp_iterate (φ : C(E, E)) (hm : 1 < m) {p q q' : E}
    (hp : φ p = p) (hq : minimalPeriod φ q = m) (hq' : minimalPeriod φ q' = m)
    (hqq' : ∀ i, φ^[i] q ≠ q')
    (hU : {z | z ∈ U ∧ φ^[m] z = z} = insert p ((φ^[·] q) '' Iio m ∪ (φ^[·] q') '' Iio m))
    (h : ∀ z ∈ U, φ^[2 * m] z = z → φ^[m] z = z) {P Q Q' : E →L[ℝ] E} (hP : HasFDerivAt φ P p)
    (hφ : ∀ i, DifferentiableAt ℝ φ (φ^[i] q)) (hφ' : ∀ i, DifferentiableAt ℝ φ (φ^[i] q'))
    (hQ : HasFDerivAt φ^[m] Q q) (hQ' : HasFDerivAt φ^[m] Q' q')
    (hPd : (1 - (P ^ m) ∘L (P ^ m)).det ≠ 0) (hQd : (1 - Q ∘L Q).det ≠ 0)
    (hQd' : (1 - Q' ∘L Q').det ≠ 0) :
    (((⟨φ^[m], φ.continuous.iterate m⟩ : C(E, E)).comp
        ⟨φ^[m], φ.continuous.iterate m⟩).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - (P ^ m) ∘L (P ^ m)).det +
        m * (SignType.sign (1 - Q ∘L Q).det + SignType.sign (1 - Q' ∘L Q').det) := by
  -- `φ^[m] ∘ φ^[m]` is `φ^[2 m]`, with derivatives `Pᵐ Pᵐ = P²ᵐ` at `p` and `Q Q` at `q`.
  rw [← P.pow_two_mul_eq_comp] at hPd ⊢
  rw [φ.mk_iterate_comp_mk_iterate, ← two_mul]
  exact φ.fixedPointIndex_iterate_eq_sign_det_add_mul_add hm (dvd_mul_left m 2) hp hq hq' hqq'
    ((setOf_mem_and_iterate_mul_eq h).trans hU) hP hφ hφ'
    (hQ.iterate_two_mul_of_iterate (hq ▸ iterate_minimalPeriod))
    (hQ'.iterate_two_mul_of_iterate (hq' ▸ iterate_minimalPeriod)) hPd hQd hQd'

/-- **The index identity at a crossing of a pair of orbits, for the iterates `φ_τ^[2 m]`.**
Suppose moreover that the points `(τ, z)` of `[0, 1] × U` fixed by the square
`z ↦ H (τ, H (τ, z))` of the homotopy form a compact set and that, at `τ = 0` and `τ = 1`, every
point of `U` fixed by `φ^[2 m]` is fixed by `φ^[m]` (no point of `U` has a least period dividing
`2 m` but not `m`). Then, with the derivatives `P₀` and `P₁` of `φ₀` and `φ₁` at the fixed points
and `Q₀`, `Q₀'`, `Q₁` and `Q₁'` of the `m`-th iterates along the orbits, nondegenerate as fixed
points of the `2 m`-th iterates,
`sign det (1 - P₀ᵐ P₀ᵐ) + m (sign det (1 - Q₀ Q₀) + sign det (1 - Q₀' Q₀'))` equals
`sign det (1 - P₁ᵐ P₁ᵐ) + m (sign det (1 - Q₁ Q₁) + sign det (1 - Q₁' Q₁'))`. -/
theorem sign_det_one_sub_pow_comp_pow_add_mul_eq
    (hH : H.IsOrbitPairCrossing U p₀ p₁ q₀ q₀' q₁ q₁')
    (hK : IsCompact {x : unitInterval × U | H (x.1, H (x.1, (x.2 : E))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₀' : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀'))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hφ₁' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁'))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₀' : HasFDerivAt φ₀^[m] Q₀' q₀')
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hQ₁' : HasFDerivAt φ₁^[m] Q₁' q₁')
    (hP₀d : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0) (hP₁d : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0)
    (hQ₀d : (1 - Q₀ ∘L Q₀).det ≠ 0) (hQ₀d' : (1 - Q₀' ∘L Q₀').det ≠ 0)
    (hQ₁d : (1 - Q₁ ∘L Q₁).det ≠ 0) (hQ₁d' : (1 - Q₁' ∘L Q₁').det ≠ 0) :
    (SignType.sign (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det : ℤ) +
        m * (SignType.sign (1 - Q₀ ∘L Q₀).det + SignType.sign (1 - Q₀' ∘L Q₀').det) =
      SignType.sign (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det +
        m * (SignType.sign (1 - Q₁ ∘L Q₁).det + SignType.sign (1 - Q₁' ∘L Q₁').det) := by
  rw [← fixedPointIndex_iterate_comp_iterate φ₀ hH.one_lt hH.apply_left hH.minimalPeriod_left
      hH.minimalPeriod_left' hH.iterate_ne_left hH.setOf_left h₀ hP₀ hφ₀ hφ₀' hQ₀ hQ₀' hP₀d hQ₀d
      hQ₀d',
    ← fixedPointIndex_iterate_comp_iterate φ₁ hH.one_lt hH.apply_right hH.minimalPeriod_right
      hH.minimalPeriod_right' hH.iterate_ne_right hH.setOf_right h₁ hP₁ hφ₁ hφ₁' hQ₁ hQ₁' hP₁d
      hQ₁d hQ₁d']
  exact fixedPointIndex_eq_of_homotopy ((H.comp H).compContinuousMap U.subtypeVal) (by
    simpa only [compContinuousMap_apply, comp_apply, Opens.subtypeVal_apply] using hK)

/-- **The double covers of the two orbits keep their total sign at a crossing of a pair of
orbits**, under the hypotheses of
`ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_pow_comp_pow_add_mul_eq`:
`sign det (1 - Q₁ Q₁) + sign det (1 - Q₁' Q₁') = sign det (1 - Q₀ Q₀) + sign det (1 - Q₀' Q₀')`. -/
theorem sign_det_one_sub_comp_self_add_sign_det_one_sub_comp_self_eq
    (hH : H.IsOrbitPairCrossing U p₀ p₁ q₀ q₀' q₁ q₁')
    (hK : IsCompact {x : unitInterval × U | H (x.1, H (x.1, (x.2 : E))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₀' : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀'))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hφ₁' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁'))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₀' : HasFDerivAt φ₀^[m] Q₀' q₀')
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hQ₁' : HasFDerivAt φ₁^[m] Q₁' q₁')
    (hP₀d : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0) (hP₁d : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0)
    (hQ₀d : (1 - Q₀ ∘L Q₀).det ≠ 0) (hQ₀d' : (1 - Q₀' ∘L Q₀').det ≠ 0)
    (hQ₁d : (1 - Q₁ ∘L Q₁).det ≠ 0) (hQ₁d' : (1 - Q₁' ∘L Q₁').det ≠ 0) :
    (SignType.sign (1 - Q₁ ∘L Q₁).det : ℤ) + SignType.sign (1 - Q₁' ∘L Q₁').det =
      SignType.sign (1 - Q₀ ∘L Q₀).det + SignType.sign (1 - Q₀' ∘L Q₀').det :=
  (SignType.add_eq_add_and_eq_of_coe_add_mul_add_eq hH.one_lt (sign_ne_zero.2 hQ₀d)
    (sign_ne_zero.2 hQ₀d') (sign_ne_zero.2 hQ₁d) (sign_ne_zero.2 hQ₁d')
    (hH.sign_det_one_sub_pow_comp_pow_add_mul_eq hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₀' hφ₁ hφ₁' hQ₀ hQ₀' hQ₁
      hQ₁' hP₀d hP₁d hQ₀d hQ₀d' hQ₁d hQ₁d')).1.symm

/-- **The orbits after a crossing carry the signs of the orbits before it, up to order.** Under the
hypotheses of
`ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_pow_comp_pow_add_mul_eq`, suppose
that for each of the return maps `Q₀`, `Q₀'`, `Q₁` and `Q₁'` the determinants `det (1 - Q)` and
`det (1 + Q)` are not both negative, as for the return maps of an area-preserving map of the
plane. Then either `Q₁` has the signs of `det (1 - Q)` and `det (1 + Q)` of `Q₀` and `Q₁'` those
of `Q₀'`, or `Q₁` has those of `Q₀'` and `Q₁'` those of `Q₀`. -/
theorem sign_det_one_sub_and_one_add_eq_or_eq_swap
    (hH : H.IsOrbitPairCrossing U p₀ p₁ q₀ q₀' q₁ q₁')
    (hK : IsCompact {x : unitInterval × U | H (x.1, H (x.1, (x.2 : E))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₀' : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀'))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hφ₁' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁'))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₀' : HasFDerivAt φ₀^[m] Q₀' q₀')
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hQ₁' : HasFDerivAt φ₁^[m] Q₁' q₁')
    (hP₀d : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0) (hP₁d : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0)
    (hQ₀d : (1 - Q₀ ∘L Q₀).det ≠ 0) (hQ₀d' : (1 - Q₀' ∘L Q₀').det ≠ 0)
    (hQ₁d : (1 - Q₁ ∘L Q₁).det ≠ 0) (hQ₁d' : (1 - Q₁' ∘L Q₁').det ≠ 0)
    (hQ₀p : 0 < (1 - Q₀).det ∨ 0 < (1 + Q₀).det) (hQ₀p' : 0 < (1 - Q₀').det ∨ 0 < (1 + Q₀').det)
    (hQ₁p : 0 < (1 - Q₁).det ∨ 0 < (1 + Q₁).det) (hQ₁p' : 0 < (1 - Q₁').det ∨ 0 < (1 + Q₁').det) :
    (SignType.sign (1 - Q₁).det = SignType.sign (1 - Q₀).det ∧
        SignType.sign (1 + Q₁).det = SignType.sign (1 + Q₀).det ∧
        SignType.sign (1 - Q₁').det = SignType.sign (1 - Q₀').det ∧
        SignType.sign (1 + Q₁').det = SignType.sign (1 + Q₀').det) ∨
      (SignType.sign (1 - Q₁).det = SignType.sign (1 - Q₀').det ∧
        SignType.sign (1 + Q₁).det = SignType.sign (1 + Q₀').det ∧
        SignType.sign (1 - Q₁').det = SignType.sign (1 - Q₀).det ∧
        SignType.sign (1 + Q₁').det = SignType.sign (1 + Q₀).det) := by
  -- The total signs of `det (1 - Q)` and of `det (1 - Q Q) = det (1 - Q) det (1 + Q)`.
  have hs₁ := hH.sign_det_one_sub_add_sign_det_one_sub_eq hP₀ hP₁ hφ₀ hφ₀' hφ₁ hφ₁' hQ₀ hQ₀' hQ₁
    hQ₁' (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀d)
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁d)
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₀d)
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₀d')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₁d)
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₁d')
  have hs₂ := hH.sign_det_one_sub_comp_self_add_sign_det_one_sub_comp_self_eq hK h₀ h₁ hP₀ hP₁
    hφ₀ hφ₀' hφ₁ hφ₁' hQ₀ hQ₀' hQ₁ hQ₁' hP₀d hP₁d hQ₀d hQ₀d' hQ₁d hQ₁d'
  rw [ContinuousLinearMap.det_one_sub_comp_self Q₀, ContinuousLinearMap.det_one_sub_comp_self Q₀',
    ContinuousLinearMap.det_one_sub_comp_self Q₁, ContinuousLinearMap.det_one_sub_comp_self Q₁',
    sign_mul, sign_mul, sign_mul, sign_mul] at hs₂
  -- A pair `(sign det (1 - Q), sign det (1 + Q))` of nonzero signs, not both negative.
  have hpair {Q : E →L[ℝ] E} (hQd : (1 - Q ∘L Q).det ≠ 0)
      (hQp : 0 < (1 - Q).det ∨ 0 < (1 + Q).det) :
      SignType.sign (1 - Q).det ≠ 0 ∧ SignType.sign (1 + Q).det ≠ 0 ∧
        (SignType.sign (1 - Q).det = 1 ∨ SignType.sign (1 + Q).det = 1) :=
    ⟨sign_ne_zero.2 (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQd),
      sign_ne_zero.2 (ContinuousLinearMap.det_one_add_ne_zero_of_comp_self hQd),
      hQp.imp sign_pos sign_pos⟩
  exact SignType.eq_and_eq_and_eq_and_eq_or_of_coe_add_eq_of_coe_mul_add_eq (hpair hQ₀d hQ₀p)
    (hpair hQ₀d' hQ₀p') (hpair hQ₁d hQ₁p) (hpair hQ₁d' hQ₁p') hs₁ hs₂

end IsOrbitPairCrossing

end ContinuousMap.Homotopy
