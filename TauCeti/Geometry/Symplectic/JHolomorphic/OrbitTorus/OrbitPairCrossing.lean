/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.PeriodicPts.OrbitPairCrossing
public import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight

import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.Topology.Algebra.Module.Determinant.LinearMap
import Mathlib.Tactic.Linarith

/-!
# Orbit tori at a crossing of a pair of orbits

Let `φ` be an area-preserving map of a surface. A periodic orbit `γ` of `φ` with linearized return
map `Q` gives an orbit torus `S¹ × γ` in `S¹ × Y_φ`, with the four-twist signs
`TauCeti.orbitTorusTwistSign Q`: `+` on the two sign characters nontrivial on the circle `S¹`,
`sgn det (1 - Q)` on the trivial character and `sgn det (1 + Q)` on the character nontrivial on
`γ` only. Taubes's count of embedded tori is invariant under the bifurcations of a generic path.
This file treats the *crossing of a pair of orbits* of period `m ≥ 2`
(`ContinuousMap.Homotopy.IsOrbitPairCrossing`): two orbits of period `m` pass through a fixed point.
This is not a generic bifurcation: in the generic crossing at a third or a quarter turn of an
elliptic fixed point a single orbit passes through it, which
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Transcritical` treats. As in
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Transcritical`, it assumes the
finite-dimensional reduction that identifies the tori near the bifurcation with the fixed points of
the plane return maps (not formalized here): the weights of the tori are hypotheses, required to be
the labels that the return maps prescribe.

The fixed-point indices of the `m`-th and `2 m`-th iterates give the sums over the two orbits of
`sgn det (1 - Q)` and of `sgn det (1 - Q Q) = sgn det (1 - Q) sgn det (1 + Q)`, before and after
the crossing. When `det Q > -1`, as for the return map of an area-preserving map, for which
`det Q = 1`, the two determinants `det (1 - Q)` and `det (1 + Q)` are not both negative, since
their sum is `2 (1 + det Q)` (`Matrix.det_one_sub_add_det_one_add_fin_two`). Then
these two sums determine the signs of the two orbits up to their order
(`ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_and_one_add_eq_or_eq_swap`): the two
tori after the crossing carry the four-twist signs of the two tori before it, possibly exchanged,
so the weighted count is unchanged when the two tori are replaced
(`TauCeti.configurationCount_insert_insert_eq_insert_insert_of_isOrbitPairCrossing`). An
individual orbit need not keep its own signs; only the pair does.

The torus of the fixed point is not treated here: the index only shows that the fixed point keeps
the sign of `det (1 - Pᵐ)` (`ContinuousMap.Homotopy.IsOrbitPairCrossing.sign_det_one_sub_pow_eq`).

As in `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the labels here are those that
the signs of `det (1 ∓ Q)` prescribe; that these are the determinant signs of the twisted normal
operators of the orbit tori is a separate comparison.

## Main results

* `TauCeti.configurationCount_insert_insert_eq_insert_insert_of_isOrbitPairCrossing`: invariance of
  the count when the tori of two orbits crossing a fixed point are replaced by those after the
  crossing.

## References

* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95--107.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158.
-/

public section

open TopologicalSpace

namespace TauCeti

variable {ι G : Type*} [AddCommGroup G] {r : ι → ι → Prop} {cls : ι → G} {w : ι → ℕ → ℤ}
  {s : Set ι} {A : G}

/-- **A crossing of a pair of orbits leaves the count unchanged.** Let `φ₀` and `φ₁` be maps of
the plane and let a homotopy `Φ` from `φ₀^[m]` to `φ₁^[m]` (for instance the `m`-th iterates of a
path `φ_τ`) be a crossing of a pair of orbits on `U` (`ContinuousMap.Homotopy.IsOrbitPairCrossing`),
from the fixed point `p₀` and the orbits of `q₀` and `q₀'` of `φ₀` to the fixed point `p₁` and the
orbits of `q₁` and `q₁'` of `φ₁`. Suppose moreover that the points `(τ, z)` of `[0, 1] × U` fixed by
`z ↦ Φ (τ, Φ (τ, z))` form a compact set and that, at both ends, every point of `U` fixed by the
`2 m`-th iterate is fixed by the `m`-th. Let `P₀` and `P₁` be the derivatives of `φ₀` and `φ₁` at
the fixed points and `Q₀`, `Q₀'`, `Q₁` and `Q₁'` those of the `m`-th iterates at `q₀`, `q₀'`, `q₁`
and `q₁'`, all nondegenerate as fixed points of the `2 m`-th iterates, the double covers of the
tori, and the return maps of determinant greater than `-1` (for an area-preserving map they have
determinant `1`). Let `d₀`, `d₀'`, `d₁` and `d₁'` be tori outside `s`, weighted by the labels that
`Q₀`, `Q₀'`, `Q₁` and `Q₁'` prescribe, all of the same class and with the same compatibility with
the candidates of `s`, with `d₀ ≠ d₀'`, `d₁ ≠ d₁'` and `d₁` different from `d₀` and `d₀'`, and with
`d₁` and `d₁'` compatible exactly when `d₀` and `d₀'` are. Then replacing `d₀` and `d₀'` by `d₁`
and `d₁'` does not change the count in any class. -/
theorem configurationCount_insert_insert_eq_insert_insert_of_isOrbitPairCrossing
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {m : ℕ}
    {Φ : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(Fin 2 → ℝ, Fin 2 → ℝ)).Homotopy
      ⟨φ₁^[m], φ₁.continuous.iterate m⟩}
    {U : Opens (Fin 2 → ℝ)} {p₀ p₁ q₀ q₀' q₁ q₁' : Fin 2 → ℝ}
    (hΦ : Φ.IsOrbitPairCrossing U p₀ p₁ q₀ q₀' q₁ q₁')
    (hK : IsCompact {x : unitInterval × U | Φ (x.1, Φ (x.1, (x.2 : Fin 2 → ℝ))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    {P₀ P₁ Q₀ Q₀' Q₁ Q₁' : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀))
    (hφ₀' : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀')) (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁))
    (hφ₁' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁')) (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀)
    (hQ₀' : HasFDerivAt φ₀^[m] Q₀' q₀') (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁)
    (hQ₁' : HasFDerivAt φ₁^[m] Q₁' q₁')
    (hP₀d : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0) (hP₁d : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0)
    (hQ₀d : (1 - Q₀ ∘L Q₀).det ≠ 0) (hQ₀d' : (1 - Q₀' ∘L Q₀').det ≠ 0)
    (hQ₁d : (1 - Q₁ ∘L Q₁).det ≠ 0) (hQ₁d' : (1 - Q₁' ∘L Q₁').det ≠ 0)
    (hdet₀ : -1 < Q₀.det) (hdet₀' : -1 < Q₀'.det) (hdet₁ : -1 < Q₁.det)
    (hdet₁' : -1 < Q₁'.det) {d₀ d₀' d₁ d₁' : ι} (hd₀ : d₀ ∉ s) (hd₀' : d₀' ∉ s) (hd₁ : d₁ ∉ s)
    (hd₁' : d₁' ∉ s) (hne₀ : d₀ ≠ d₀') (hne₁ : d₁ ≠ d₁') (hne : d₁ ≠ d₀) (hne' : d₁ ≠ d₀')
    (hcls₀' : cls d₀' = cls d₀) (hcls₁ : cls d₁ = cls d₀) (hcls₁' : cls d₁' = cls d₀)
    (hcomp₀' : ∀ e ∈ s, r d₀' e ∧ r e d₀' ↔ r d₀ e ∧ r e d₀)
    (hcomp₁ : ∀ e ∈ s, r d₁ e ∧ r e d₁ ↔ r d₀ e ∧ r e d₀)
    (hcomp₁' : ∀ e ∈ s, r d₁' e ∧ r e d₁' ↔ r d₀ e ∧ r e d₀)
    (hr : r d₁ d₁' ∧ r d₁' d₁ ↔ r d₀ d₀' ∧ r d₀' d₀)
    (hw₀ : w d₀ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hw₀' : w d₀' = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀' : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀' : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hw₁ : w d₁ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hw₁' : w d₁' = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁' : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁' : (Fin 2 → ℝ) →ₗ[ℝ] _))))) :
    configurationCount r cls w (insert d₀ (insert d₀' s)) A =
      configurationCount r cls w (insert d₁ (insert d₁' s)) A := by
  -- With `det Q > -1`, `det (1 - Q)` and `det (1 + Q)`, of sum `2 (1 + det Q)`, are not both
  -- negative.
  have hpos {Q : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hQ : -1 < Q.det) :
      0 < (1 - Q).det ∨ 0 < (1 + Q).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix'] at hQ
    rw [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix',
      ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix']
    by_contra! h
    linarith [Matrix.det_one_sub_add_det_one_add_fin_two (LinearMap.toMatrix' (Q : _ →ₗ[ℝ] _))]
  -- The orbits after the crossing carry the signs of `det (1 ∓ Q)` of those before, up to order.
  have hs := hΦ.sign_det_one_sub_and_one_add_eq_or_eq_swap hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₀' hφ₁ hφ₁' hQ₀
    hQ₀' hQ₁ hQ₁' hP₀d hP₁d hQ₀d hQ₀d' hQ₁d hQ₁d' (hpos hdet₀) (hpos hdet₀') (hpos hdet₁)
    (hpos hdet₁')
  -- Read the determinants through the matrices of the maps.
  simp only [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix',
    ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix'] at hs
  rcases hs with ⟨h₁₀, h₂₀, h₁₀', h₂₀'⟩ | ⟨h₁₀, h₂₀, h₁₀', h₂₀'⟩
  · -- The tori keep their order: `d₁` has the weight of `d₀` and `d₁'` that of `d₀'`.
    have hw : w d₁ = w d₀ := by rw [hw₀, hw₁, orbitTorusTwistSign_eq_of_sign_det_eq h₁₀ h₂₀]
    have hw' : w d₁' = w d₀' := by
      rw [hw₀', hw₁', orbitTorusTwistSign_eq_of_sign_det_eq h₁₀' h₂₀']
    exact (configurationCount_insert_insert_eq_insert_insert hd₀ hd₁ hd₀' hd₁' hne₀ hne' hne₁ hcls₁
      (hcls₁'.trans hcls₀'.symm) hw hw' hcomp₁
      (fun e he ↦ (hcomp₁' e he).trans (hcomp₀' e he).symm) hr).symm
  · -- The tori are exchanged: `d₁` has the weight of `d₀'` and `d₁'` that of `d₀`.
    have hw : w d₁ = w d₀' := by rw [hw₀', hw₁, orbitTorusTwistSign_eq_of_sign_det_eq h₁₀ h₂₀]
    have hw' : w d₁' = w d₀ := by
      rw [hw₀, hw₁', orbitTorusTwistSign_eq_of_sign_det_eq h₁₀' h₂₀']
    rw [Set.insert_comm]
    exact (configurationCount_insert_insert_eq_insert_insert hd₀' hd₁ hd₀ hd₁' hne₀.symm hne hne₁
      (hcls₁.trans hcls₀'.symm) hcls₁' hw hw'
      (fun e he ↦ (hcomp₁ e he).trans (hcomp₀' e he).symm) hcomp₁'
      (hr.trans and_comm)).symm

end TauCeti
