/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.PeriodicPts.Transcritical
public import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight

/-!
# Orbit tori at a transcritical resonance

Let `φ` be an area-preserving map of a surface. A periodic orbit `γ` of `φ` with linearized return
map `Q` gives an orbit torus `S¹ × γ` in `S¹ × Y_φ`, with the four-twist signs
`TauCeti.orbitTorusTwistSign Q`: `+` on the two sign characters nontrivial on the circle `S¹`,
`sgn det (1 - Q)` on the trivial character and `sgn det (1 + Q)` on the character nontrivial on
`γ` only. Taubes's count of embedded tori is invariant under the bifurcations of a generic path.
This file treats the *transcritical resonance* of period `m ≥ 2`
(`ContinuousMap.Homotopy.IsTranscritical`): an orbit of period `m` crosses a fixed point whose
return map passes through a primitive `m`-th root of unity (an elliptic fixed point when `m ≥ 3`),
as happens generically for `m = 3`. As in
`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.PeriodDoubling`, it assumes the
finite-dimensional reduction that identifies the tori near the bifurcation with the fixed points of
the plane return maps (not formalized here): the weights of the tori are hypotheses, required to be
the labels that the return maps prescribe.

The fixed-point index of the `m`-th iterate gives `sgn det (1 - Q₁) = sgn det (1 - Q₀)` for the
return maps `Q₀` and `Q₁` of the orbit before and after the crossing
(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq`). The index does not see the signs of
`det (1 + Q)`; they enter as hypotheses. For `m ≥ 3` they are positive on both sides close to
the bifurcation: there `Q` is close to `Pᵐ` for a return map `P` of the fixed point whose
eigenvalues are two distinct conjugate primitive `m`-th roots of unity, so `P` is diagonalizable
over `ℂ` and `Pᵐ = 1`, and `det (1 + Q) > 0` for every `Q` close to the identity
(`Matrix.eventually_det_one_add_pos`). This heuristic does not cover `m = 2`, where the
eigenvalue `-1` of `P` may sit in a Jordan block. With these hypotheses the torus of the orbit
keeps all four of its labels, and the weighted count is unchanged when it is replaced by the torus
of the orbit after the crossing (`TauCeti.configurationCount_insert_eq_insert_of_isTranscritical`).
The torus of the fixed point is not treated here: the index only shows that the fixed point keeps
the sign of `det (1 - Pᵐ)` (`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_eq`).
For `m ≥ 3` it generically stays elliptic, of label `(+, 0)` and local series `1 / (1 - t)`, but
this is not formalized here.
For instance, at `m = 3` a positive hyperbolic orbit, of label `(-, 0)` and local series `1 - t`,
passes through an elliptic fixed point and remains positive hyperbolic.

As in `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the labels here are those that
the signs of `det (1 ∓ Q)` prescribe; that these are the determinant signs of the twisted normal
operators of the orbit tori is a separate comparison.

## Main results

* `TauCeti.configurationCount_insert_eq_insert_of_isTranscritical`: invariance of the count under
  a transcritical resonance of an orbit torus.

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

/-- **A transcritical resonance of an orbit torus leaves the count unchanged.** Let `φ₀` and `φ₁` be
maps of the plane and let a homotopy `Φ` from `φ₀^[m]` to `φ₁^[m]` (for instance the `m`-th
iterates of a path `φ_τ`) be a transcritical resonance on `U`
(`ContinuousMap.Homotopy.IsTranscritical`), from the fixed point `p₀` and the orbit of `q₀` of
`φ₀` to the fixed point `p₁` and the orbit of `q₁` of `φ₁`. Let `P₀` and `P₁` be the derivatives
of `φ₀` and `φ₁` at the fixed points and `Q₀` and `Q₁` those of `φ₀^[m]` at `q₀` and `φ₁^[m]` at
`q₁`, all nondegenerate as fixed points of the `m`-th iterates, and suppose
`0 < det (1 + Q₀)` and `0 < det (1 + Q₁)`, as holds close to the bifurcation. Let `d₀` and `d₁` be
tori outside `s`, of the same class and with the same compatibility with the candidates of `s`,
weighted by the labels that `Q₀` and `Q₁` prescribe. Then replacing `d₀` by `d₁` does not change
the count in any class. -/
theorem configurationCount_insert_eq_insert_of_isTranscritical
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {m : ℕ}
    {Φ : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(Fin 2 → ℝ, Fin 2 → ℝ)).Homotopy
      ⟨φ₁^[m], φ₁.continuous.iterate m⟩}
    {U : Opens (Fin 2 → ℝ)} {p₀ p₁ q₀ q₁ : Fin 2 → ℝ} (hΦ : Φ.IsTranscritical U p₀ p₁ q₀ q₁)
    {P₀ P₁ Q₀ Q₁ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀)
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hP₀' : (1 - P₀ ^ m).det ≠ 0)
    (hP₁' : (1 - P₁ ^ m).det ≠ 0) (hQ₀' : (1 - Q₀).det ≠ 0) (hQ₁' : (1 - Q₁).det ≠ 0)
    (hQ₀'' : 0 < (1 + Q₀).det) (hQ₁'' : 0 < (1 + Q₁).det) {d₀ d₁ : ι} (hd₀ : d₀ ∉ s)
    (hd₁ : d₁ ∉ s) (hcls : cls d₁ = cls d₀) (hcomp : ∀ e ∈ s, r d₁ e ∧ r e d₁ ↔ r d₀ e ∧ r e d₀)
    (hw₀ : w d₀ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hw₁ : w d₁ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _))))) :
    configurationCount r cls w (insert d₀ s) A = configurationCount r cls w (insert d₁ s) A := by
  -- The orbit keeps the sign of `det (1 - Q)`, by the fixed-point index.
  have h₁ := hΦ.sign_det_one_sub_eq hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁'
  -- Read the determinants through the matrices of the maps.
  simp only [← LinearMap.det_toMatrix', ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_one, map_sub, map_add,
    LinearMap.toMatrix'_one] at h₁ hQ₀'' hQ₁''
  -- So the two tori carry the same four signs, hence the same weights.
  have hs : orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) =
      orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) := by
    funext χ
    rw [orbitTorusTwistSign_def, orbitTorusTwistSign_def, h₁, sign_pos hQ₀'', sign_pos hQ₁'']
  have hw : w d₁ = w d₀ := by
    rw [hw₀, hw₁]
    simp only [hs]
  exact (configurationCount_insert_eq_insert hd₀ hd₁ hcls hw hcomp).symm

end TauCeti
