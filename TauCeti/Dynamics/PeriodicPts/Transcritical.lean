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
# The signs of a periodic orbit crossing a fixed point

Let `E` be a finite-dimensional real normed space and `φ : E → E` a continuous map with a fixed
point `p` and a periodic orbit `q, φ q, …, φ^[m - 1] q` of least period `m ≥ 2`. If these are the
only points of an open set `U` fixed by `φ^[m]`, `φ` is differentiable at `p` and along the orbit,
and `1 - Pᵐ` and `1 - Q` are invertible, then the fixed-point index of `φ^[m]` on `U` is the signed
count

`i(φ^[m], U) = sign det (1 - Pᵐ) + m sign det (1 - Q)`

(`ContinuousMap.fixedPointIndex_iterate_eq_sign_det_add_mul`), where `P` is the derivative of `φ`
at `p`, so that `Pᵐ` is the derivative of `φ^[m]` there, and `Q` is the derivative of `φ^[m]` at
`q`. Every point of the orbit contributes the same sign, since `det (1 - d(φ^[m]))` is constant
along a periodic orbit (`TauCeti.det_id_sub_fixedPointDerivative_apply_iterate`). The same holds
for `φ^[N]` for every multiple `N` of `m` whose fixed points in `U` are these.

A *transcritical resonance* of period `m` on `U` (`ContinuousMap.Homotopy.IsTranscritical`) is a
homotopy from `φ₀^[m]` to `φ₁^[m]`, for instance the iterates of a homotopy `φ_τ` of maps,
whose fixed points stay in a compact subset of `[0, 1] × U`, such that at both ends the points of
`U` fixed by the `m`-th iterate are a fixed point and one orbit of least period `m`.
This is the generic bifurcation of an area-preserving map of the plane at a fixed point whose
return map passes through a primitive cube root of unity: an orbit of period `3` shrinks onto the
fixed point, crosses it and re-emerges on the other side (Meyer). The fixed-point index of the
`m`-th iterate does not change along the homotopy (`ContinuousMap.fixedPointIndex_eq_of_homotopy`),
so

`sign det (1 - P₀ᵐ) + m sign det (1 - Q₀) = sign det (1 - P₁ᵐ) + m sign det (1 - Q₁)`

(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_add_mul_eq`). Every sign here is
`±1` and `m ≥ 2`, so both sides split:

* `sign det (1 - Q₁) = sign det (1 - Q₀)`: the orbit keeps its sign as it passes through the
  fixed point (`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq`);
* `sign det (1 - P₁ᵐ) = sign det (1 - P₀ᵐ)`: so does the fixed point, as a fixed point of the
  `m`-th iterate (`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_eq`).

The index of the `m`-th iterates does not see the sign of `det (1 + Q)`, but that of the `2 m`-th
iterates, which counts the double covers, does. Suppose that the fixed points of the square
`z ↦ H (τ, H (τ, z))` of the homotopy in `[0, 1] × U` form a compact set and that, at both ends,
every point of `U` fixed by `φ^[2 m]` is fixed by `φ^[m]`. The derivative of `φ^[2 m]` at `q` is
`Q Q`, so

`sign det (1 - P₀ᵐ P₀ᵐ) + m sign det (1 - Q₀ Q₀) = sign det (1 - P₁ᵐ P₁ᵐ) + m sign det (1 - Q₁ Q₁)`

(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_comp_pow_add_mul_eq`), which splits
in the same way. With `det (1 - Q Q) = det (1 - Q) det (1 + Q)` and the first identity this gives
`sign det (1 + Q₁) = sign det (1 + Q₀)`
(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq`), for every `m ≥ 2`.

For a periodic orbit of an area-preserving surface map these signs are labels of its orbit torus
in a transcritical resonance, which
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Transcritical` reads off.

## Main definitions

* `ContinuousMap.Homotopy.IsTranscritical`: a homotopy of `m`-th iterates, with compact fixed set,
  whose fixed points at both ends are one fixed point and one orbit of least period `m`. The
  motivating example is a periodic orbit of period `m` crossing a fixed point, but the structure
  does not require a crossing.

## Main results

* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_add_mul_eq`: the index identity.
* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq`: the orbit keeps its sign.
* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_eq`: the fixed point keeps the sign
  of its `m`-th iterate.
* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_comp_pow_add_mul_eq`: the index
  identity for the `2 m`-th iterates.
* `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq`: the orbit keeps the sign of
  `det (1 + Q)`.

## References

* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95--107.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
-/

public section

open Function Set TopologicalSpace

namespace ContinuousMap.Homotopy

section Basic

variable {E : Type*} [TopologicalSpace E] {φ₀ φ₁ : C(E, E)} {m : ℕ}

/-- A homotopy `H` from `φ₀^[m]` to `φ₁^[m]` is a **transcritical resonance** of period `m` on the
open set `U`, with fixed points `p₀` of `φ₀` and `p₁` of `φ₁` and orbits of `q₀` under `φ₀` and of
`q₁` under `φ₁`, when

* the points `(τ, z)` of `[0, 1] × U` with `H (τ, z) = z` form a compact set, so that no fixed
  point of the homotopy escapes through the boundary of `U`;
* the period `m` is at least two;
* `φ₀ p₀ = p₀`, and `q₀` has least period `m` under `φ₀`, and the points of `U` fixed by `φ₀^[m]`
  are exactly `p₀` and the orbit `φ₀^[i] q₀`, `i < m`;
* likewise at the other end, for `φ₁`, `p₁` and `q₁`.

The homotopy is typically `τ ↦ φ_τ^[m]` for a homotopy `φ_τ` of maps. -/
structure IsTranscritical
    (H : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(E, E)).Homotopy
      ⟨φ₁^[m], φ₁.continuous.iterate m⟩)
    (U : Opens E) (p₀ p₁ q₀ q₁ : E) : Prop where
  isCompact : IsCompact {p : unitInterval × U | H (p.1, p.2) = p.2}
  one_lt : 1 < m
  apply_left : φ₀ p₀ = p₀
  apply_right : φ₁ p₁ = p₁
  minimalPeriod_left : minimalPeriod φ₀ q₀ = m
  minimalPeriod_right : minimalPeriod φ₁ q₁ = m
  setOf_left : {z | z ∈ U ∧ φ₀^[m] z = z} = insert p₀ (range fun i : Fin m ↦ φ₀^[i] q₀)
  setOf_right : {z | z ∈ U ∧ φ₁^[m] z = z} = insert p₁ (range fun i : Fin m ↦ φ₁^[i] q₁)

end Basic

namespace IsTranscritical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {φ₀ φ₁ : C(E, E)} {m : ℕ}
  {H : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(E, E)).Homotopy ⟨φ₁^[m], φ₁.continuous.iterate m⟩}
  {U : Opens E} {p₀ p₁ q₀ q₁ : E} {P₀ P₁ Q₀ Q₁ : E →L[ℝ] E}

/-- **The index identity at a transcritical resonance.** Let `P₀` and `P₁` be the derivatives of
`φ₀` and `φ₁` at their fixed points, and `Q₀` and `Q₁` those of `φ₀^[m]` at `q₀` and of
`φ₁^[m]` at `q₁`, all nondegenerate, with `φ₀` and `φ₁` differentiable along the orbits. Then
`sign det (1 - P₀ᵐ) + m sign det (1 - Q₀) = sign det (1 - P₁ᵐ) + m sign det (1 - Q₁)`. -/
theorem sign_det_one_sub_pow_add_mul_eq (hH : H.IsTranscritical U p₀ p₁ q₀ q₁)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - P₀ ^ m).det ≠ 0) (hP₁' : (1 - P₁ ^ m).det ≠ 0) (hQ₀' : (1 - Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁).det ≠ 0) :
    (SignType.sign (1 - P₀ ^ m).det : ℤ) + m * SignType.sign (1 - Q₀).det =
      SignType.sign (1 - P₁ ^ m).det + m * SignType.sign (1 - Q₁).det := by
  rw [← fixedPointIndex_iterate_eq_sign_det_add_mul φ₀ hH.one_lt dvd_rfl hH.apply_left
      hH.minimalPeriod_left hH.setOf_left hP₀ hφ₀ hQ₀ hP₀' hQ₀',
    ← fixedPointIndex_iterate_eq_sign_det_add_mul φ₁ hH.one_lt dvd_rfl hH.apply_right
      hH.minimalPeriod_right hH.setOf_right hP₁ hφ₁ hQ₁ hP₁' hQ₁']
  exact fixedPointIndex_eq_of_homotopy (H.compContinuousMap U.subtypeVal) hH.isCompact

/-- **The orbit keeps its sign at a transcritical resonance**: with the derivatives of
`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_add_mul_eq`,
`sign det (1 - Q₁) = sign det (1 - Q₀)`. -/
theorem sign_det_one_sub_eq (hH : H.IsTranscritical U p₀ p₁ q₀ q₁)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - P₀ ^ m).det ≠ 0) (hP₁' : (1 - P₁ ^ m).det ≠ 0) (hQ₀' : (1 - Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁).det ≠ 0) :
    SignType.sign (1 - Q₁).det = SignType.sign (1 - Q₀).det :=
  (SignType.eq_and_eq_of_coe_add_mul_eq hH.one_lt (sign_ne_zero.2 hQ₀') (sign_ne_zero.2 hQ₁')
    (hH.sign_det_one_sub_pow_add_mul_eq hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁')).1.symm

/-- **The fixed point keeps the sign of its `m`-th iterate at a transcritical resonance**: with
the derivatives of `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_add_mul_eq`,
`sign det (1 - P₁ᵐ) = sign det (1 - P₀ᵐ)`. -/
theorem sign_det_one_sub_pow_eq (hH : H.IsTranscritical U p₀ p₁ q₀ q₁)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - P₀ ^ m).det ≠ 0) (hP₁' : (1 - P₁ ^ m).det ≠ 0) (hQ₀' : (1 - Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁).det ≠ 0) :
    SignType.sign (1 - P₁ ^ m).det = SignType.sign (1 - P₀ ^ m).det :=
  (SignType.eq_and_eq_of_coe_add_mul_eq hH.one_lt (sign_ne_zero.2 hQ₀') (sign_ne_zero.2 hQ₁')
    (hH.sign_det_one_sub_pow_add_mul_eq hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁')).2.symm

/-- The fixed-point index of `φ^[m] ∘ φ^[m]` on `U` at either end of a transcritical resonance,
when every point of `U` fixed by `φ^[2 m]` is fixed by `φ^[m]`: the fixed point counts with the
sign of `det (1 - Pᵐ Pᵐ)` and each point of the orbit with that of `det (1 - Q Q)`. -/
private theorem fixedPointIndex_iterate_comp_iterate (φ : C(E, E)) (hm : 1 < m) {p q : E}
    (hp : φ p = p) (hq : minimalPeriod φ q = m)
    (hU : {z | z ∈ U ∧ φ^[m] z = z} = insert p (range fun i : Fin m ↦ φ^[i] q))
    (h : ∀ z ∈ U, φ^[2 * m] z = z → φ^[m] z = z) {P Q : E →L[ℝ] E} (hP : HasFDerivAt φ P p)
    (hφ : ∀ i, DifferentiableAt ℝ φ (φ^[i] q)) (hQ : HasFDerivAt φ^[m] Q q)
    (hP' : (1 - (P ^ m) ∘L (P ^ m)).det ≠ 0) (hQ' : (1 - Q ∘L Q).det ≠ 0) :
    (((⟨φ^[m], φ.continuous.iterate m⟩ : C(E, E)).comp
        ⟨φ^[m], φ.continuous.iterate m⟩).comp U.subtypeVal).fixedPointIndex =
      SignType.sign (1 - (P ^ m) ∘L (P ^ m)).det + m * SignType.sign (1 - Q ∘L Q).det := by
  -- `φ^[m] ∘ φ^[m]` is `φ^[2 m]`, with derivatives `Pᵐ Pᵐ = P²ᵐ` at `p` and `Q Q` at `q`.
  rw [← P.pow_two_mul_eq_comp] at hP' ⊢
  rw [φ.mk_iterate_comp_mk_iterate, ← two_mul]
  exact fixedPointIndex_iterate_eq_sign_det_add_mul φ hm (dvd_mul_left m 2) hp hq
    ((setOf_mem_and_iterate_mul_eq h).trans hU) hP hφ
    (hQ.iterate_two_mul_of_iterate (hq ▸ iterate_minimalPeriod)) hP' hQ'

/-- **The index identity at a transcritical resonance, for the iterates `φ_τ^[2 m]`.** Suppose
moreover that the points `(τ, z)` of `[0, 1] × U` fixed by the square `z ↦ H (τ, H (τ, z))` of the
homotopy form a compact set and that, at `τ = 0` and `τ = 1`, every point of `U` fixed by
`φ^[2 m]` is fixed by `φ^[m]` (no point of `U` has a least period dividing `2 m` but not `m`). Then,
with the derivatives `P₀` and `P₁` of `φ₀` and `φ₁` at the fixed points and `Q₀` and `Q₁` of
`φ₀^[m]` at `q₀` and of `φ₁^[m]` at `q₁`, nondegenerate as fixed points of the `2 m`-th iterates,
`sign det (1 - P₀ᵐ P₀ᵐ) + m sign det (1 - Q₀ Q₀) = sign det (1 - P₁ᵐ P₁ᵐ) + m sign det (1 - Q₁ Q₁)`.
-/
theorem sign_det_one_sub_pow_comp_pow_add_mul_eq (hH : H.IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U | H (x.1, H (x.1, (x.2 : E))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0) (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0)
    (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0) (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) :
    (SignType.sign (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det : ℤ) + m * SignType.sign (1 - Q₀ ∘L Q₀).det =
      SignType.sign (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det + m * SignType.sign (1 - Q₁ ∘L Q₁).det := by
  rw [← fixedPointIndex_iterate_comp_iterate φ₀ hH.one_lt hH.apply_left hH.minimalPeriod_left
      hH.setOf_left h₀ hP₀ hφ₀ hQ₀ hP₀' hQ₀',
    ← fixedPointIndex_iterate_comp_iterate φ₁ hH.one_lt hH.apply_right hH.minimalPeriod_right
      hH.setOf_right h₁ hP₁ hφ₁ hQ₁ hP₁' hQ₁']
  exact fixedPointIndex_eq_of_homotopy ((H.comp H).compContinuousMap U.subtypeVal) (by
    simpa only [compContinuousMap_apply, comp_apply, Opens.subtypeVal_apply] using hK)

/-- **The orbit keeps the sign of `det (1 + Q)` at a transcritical resonance**, under the
hypotheses of `ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_comp_pow_add_mul_eq`:
`sign det (1 + Q₁) = sign det (1 + Q₀)`. The index identity for the `2 m`-th iterates splits, as
that for the `m`-th iterates does, into `sign det (1 - Q₁ Q₁) = sign det (1 - Q₀ Q₀)`, and
`det (1 - Q Q) = det (1 - Q) det (1 + Q)`, where the orbit keeps the sign of `det (1 - Q)`. -/
theorem sign_det_one_add_eq (hH : H.IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U | H (x.1, H (x.1, (x.2 : E))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    (hP₀ : HasFDerivAt φ₀ P₀ p₀) (hP₁ : HasFDerivAt φ₁ P₁ p₁)
    (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀)) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀) (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0) (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0)
    (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0) (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) :
    SignType.sign (1 + Q₁).det = SignType.sign (1 + Q₀).det := by
  have h₂ := (SignType.eq_and_eq_of_coe_add_mul_eq hH.one_lt (sign_ne_zero.2 hQ₀')
    (sign_ne_zero.2 hQ₁') (hH.sign_det_one_sub_pow_comp_pow_add_mul_eq hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁
      hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁')).1
  -- The orbit keeps the sign of `det (1 - Q)`, by the index of the `m`-th iterates.
  have h₁' := hH.sign_det_one_sub_eq hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₁')
  exact ContinuousLinearMap.sign_det_one_add_eq_of_comp_self hQ₁' h₂.symm h₁'

end IsTranscritical

end ContinuousMap.Homotopy
