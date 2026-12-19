/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.PeriodicPts.Transcritical
public import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight

import TauCeti.Topology.Algebra.Module.Determinant.LinearMap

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
(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq`). That index does not see the signs
of `det (1 + Q)`, but the index of the `2 m`-th iterate, which counts the double covers of the tori,
does: when the points `(τ, z)` fixed by the square `z ↦ Φ (τ, Φ (τ, z))` of the homotopy `Φ` of
`m`-th iterates form a compact set and, at both ends, every point fixed by the `2 m`-th iterate is
fixed by the `m`-th, it gives
`sgn det (1 + Q₁) = sgn det (1 + Q₀)`
(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq`). This covers `m = 2` as well. So
the torus of the orbit keeps all four of its labels
(`TauCeti.orbitTorusTwistSign_eq_of_isTranscritical`), and the weighted count is unchanged when it
is replaced by the torus of the orbit after the crossing
(`TauCeti.configurationCount_insert_eq_insert_of_isTranscritical`). For `m ≥ 3` the signs of
`det (1 + Q)` are moreover expected to be positive on both sides close to the bifurcation, for
another reason (not formalized here and not used): there `Q` is close to `Pᵐ` for a return map `P`
of the fixed point whose eigenvalues are two distinct conjugate primitive `m`-th roots of unity, so
`P` is diagonalizable over `ℂ` and `Pᵐ = 1`, and `det (1 + Q) > 0` for every `Q` close to the
identity (`Matrix.eventually_det_one_add_pos`).
The indices of the `m`-th and `2 m`-th iterates only show that the fixed point keeps the sign of
`det (1 - Pᵐ)` (`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_eq`), which is not a
label of its torus. When the homotopy of `m`-th iterates is `τ ↦ φ_τ^[m]` for a homotopy `Ψ` of
maps, the indices of `φ_τ` and `φ_τ^[2]` see the fixed point alone and give the signs of
`det (1 - P)` and `det (1 + P)`, so the torus of the fixed point keeps its four labels as well
(`TauCeti.orbitTorusTwistSign_eq_of_isTranscritical_iterate`). Then the weighted count is unchanged
when both tori, of the fixed point and of the orbit, are replaced by those after the crossing
(`TauCeti.configurationCount_insert_insert_eq_insert_insert_of_isTranscritical`). This needs no
comparison of the torus of either one before the crossing with that of the other after it
(`TauCeti.configurationCount_insert_insert_eq_insert_insert`). For `m ≥ 3` the fixed point is
generically elliptic on both sides, of label `(+, 0)` and local series `1 / (1 - t)`, but only the
equality of the labels is used.
For instance, at `m = 3` a positive hyperbolic orbit, of label `(-, 0)` and local series `1 - t`,
passes through an elliptic fixed point and remains positive hyperbolic.

As in `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the labels here are those that
the signs of `det (1 ∓ Q)` prescribe; that these are the determinant signs of the twisted normal
operators of the orbit tori is a separate comparison.

## Main results

* `TauCeti.orbitTorusTwistSign_eq_of_isTranscritical`,
  `TauCeti.orbitTorusTwistSign_eq_of_isTranscritical_iterate`: the orbit and the fixed point keep
  their four-twist signs.
* `TauCeti.configurationCount_insert_eq_insert_of_isTranscritical`: invariance of the count under
  a transcritical resonance of an orbit torus.
* `TauCeti.configurationCount_insert_insert_eq_insert_insert_of_isTranscritical`: invariance of the
  count when the tori of both the fixed point and the orbit are replaced.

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

/-- **The orbit keeps its four-twist signs at a transcritical resonance.** Let `φ₀` and `φ₁` be
maps of the plane and let a homotopy `Φ` from `φ₀^[m]` to `φ₁^[m]` be a transcritical resonance on
`U` (`ContinuousMap.Homotopy.IsTranscritical`), from the fixed point `p₀` and the orbit of `q₀` of
`φ₀` to the fixed point `p₁` and the orbit of `q₁` of `φ₁`. Suppose moreover that the points
`(τ, z)` of `[0, 1] × U` fixed by `z ↦ Φ (τ, Φ (τ, z))` form a compact set and that, at both ends,
every point of `U` fixed by the `2 m`-th iterate is fixed by the `m`-th. Let `P₀` and `P₁` be the
derivatives of `φ₀` and `φ₁` at the fixed points and `Q₀` and `Q₁` those of `φ₀^[m]` at `q₀` and
`φ₁^[m]` at `q₁`, all nondegenerate as fixed points of the `2 m`-th iterates. Then `Q₀` and `Q₁`
prescribe the same signs: the fixed-point indices of the `m`-th and `2 m`-th iterates give the
signs of `det (1 - Q)` and `det (1 + Q)`. -/
theorem orbitTorusTwistSign_eq_of_isTranscritical {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {m : ℕ}
    {Φ : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(Fin 2 → ℝ, Fin 2 → ℝ)).Homotopy
      ⟨φ₁^[m], φ₁.continuous.iterate m⟩}
    {U : Opens (Fin 2 → ℝ)} {p₀ p₁ q₀ q₁ : Fin 2 → ℝ} (hΦ : Φ.IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U | Φ (x.1, Φ (x.1, (x.2 : Fin 2 → ℝ))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    {P₀ P₁ Q₀ Q₁ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀)
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0)
    (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0) (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) :
    orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) =
      orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) := by
  -- The orbit keeps the signs of `det (1 - Q)` and `det (1 + Q)`, by the fixed-point index of the
  -- `m`-th and `2 m`-th iterates.
  have hs₁ := hΦ.sign_det_one_sub_eq hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₁')
  have hs₂ := hΦ.sign_det_one_add_eq hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁'
  -- Read the determinants through the matrices of the maps.
  simp only [← LinearMap.det_toMatrix', ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_one, map_sub, map_add,
    LinearMap.toMatrix'_one] at hs₁ hs₂
  exact orbitTorusTwistSign_eq_of_sign_det_eq hs₁ hs₂

/-- **The fixed point keeps its four-twist signs at a transcritical resonance** of the iterates
`τ ↦ φ_τ^[m]` of a homotopy `Ψ` of maps of the plane, under the hypotheses of
`TauCeti.orbitTorusTwistSign_eq_of_isTranscritical`: the derivatives `P₀` and `P₁` of `φ₀` and `φ₁`
at the fixed points prescribe the same signs. The fixed-point indices of `φ_τ` and `φ_τ^[2]` give
the signs of `det (1 - P)` and `det (1 + P)`
(`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq_of_iterate`,
`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq_of_iterate`). -/
theorem orbitTorusTwistSign_eq_of_isTranscritical_iterate {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)}
    {Ψ : φ₀.Homotopy φ₁} {m : ℕ} {U : Opens (Fin 2 → ℝ)} {p₀ p₁ q₀ q₁ : Fin 2 → ℝ}
    (hΨ : (Ψ.iterate m).IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U |
      Ψ.iterate m (x.1, Ψ.iterate m (x.1, (x.2 : Fin 2 → ℝ))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    {P₀ P₁ Q₀ Q₁ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀)
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0)
    (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0) (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) :
    orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) =
      orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) := by
  -- The fixed points are nondegenerate for the second iterates.
  have hP₀₂ := ne_zero_of_dvd_ne_zero hP₀' (P₀.det_one_sub_comp_self_dvd_det_one_sub_pow_comp_pow m)
  have hP₁₂ := ne_zero_of_dvd_ne_zero hP₁' (P₁.det_one_sub_comp_self_dvd_det_one_sub_pow_comp_pow m)
  -- The fixed point keeps the signs of `det (1 - P)` and `det (1 + P)`, by the fixed-point index of
  -- `φ_τ` and `φ_τ^[2]`.
  have hs₁ := hΨ.sign_det_one_sub_eq_of_iterate hP₀ hP₁
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀₂)
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁₂)
  have hs₂ := hΨ.sign_det_one_add_eq_of_iterate hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀₂ hP₁₂
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₁')
  -- Read the determinants through the matrices of the maps.
  simp only [← LinearMap.det_toMatrix', ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_one, map_sub, map_add,
    LinearMap.toMatrix'_one] at hs₁ hs₂
  exact orbitTorusTwistSign_eq_of_sign_det_eq hs₁ hs₂

/-- **A transcritical resonance of an orbit torus leaves the count unchanged.** Under the
hypotheses of `TauCeti.orbitTorusTwistSign_eq_of_isTranscritical`, let `d₀` and `d₁` be tori
outside `s`, of the same class and with the same compatibility with the candidates of `s`, weighted
by the labels that `Q₀` and `Q₁` prescribe. Then replacing `d₀` by `d₁` does not change the count
in any class. -/
theorem configurationCount_insert_eq_insert_of_isTranscritical
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {m : ℕ}
    {Φ : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(Fin 2 → ℝ, Fin 2 → ℝ)).Homotopy
      ⟨φ₁^[m], φ₁.continuous.iterate m⟩}
    {U : Opens (Fin 2 → ℝ)} {p₀ p₁ q₀ q₁ : Fin 2 → ℝ} (hΦ : Φ.IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U | Φ (x.1, Φ (x.1, (x.2 : Fin 2 → ℝ))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    {P₀ P₁ Q₀ Q₁ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀)
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0)
    (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0) (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) {d₀ d₁ : ι} (hd₀ : d₀ ∉ s)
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
  -- The two tori carry the same four signs, hence the same weights.
  have hw : w d₁ = w d₀ := by
    rw [hw₀, hw₁, orbitTorusTwistSign_eq_of_isTranscritical hΦ hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀'
      hP₁' hQ₀' hQ₁']
  exact (configurationCount_insert_eq_insert hd₀ hd₁ hcls hw hcomp).symm

/-- **A transcritical resonance leaves the count unchanged, with the torus of the fixed point.**
Let `Ψ` be a homotopy of maps `φ_τ` of the plane whose iterates `τ ↦ φ_τ^[m]` form a transcritical
resonance on `U`, under the hypotheses of `TauCeti.orbitTorusTwistSign_eq_of_isTranscritical`. Let
`c₀`, `c₁` be the tori of the fixed points `p₀` and `p₁`, weighted by the labels that `P₀` and `P₁`
prescribe, and `d₀`, `d₁` those of the orbits of `q₀` and `q₁`, weighted by the labels that `Q₀`
and `Q₁` prescribe, all outside `s`. Suppose that `c₁` has the class of `c₀` and `d₁` that of
`d₀`, that the tori of the fixed points and of the orbits lie in different classes, that `c₁` and
`d₁` have the compatibility with the candidates of `s` of `c₀` and `d₀`, and that `c₁` and `d₁`
are compatible exactly when `c₀` and `d₀` are. Then replacing `c₀` and `d₀` by `c₁` and `d₁` does
not change the count in any class. -/
theorem configurationCount_insert_insert_eq_insert_insert_of_isTranscritical
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {Ψ : φ₀.Homotopy φ₁} {m : ℕ} {U : Opens (Fin 2 → ℝ)}
    {p₀ p₁ q₀ q₁ : Fin 2 → ℝ} (hΨ : (Ψ.iterate m).IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U |
      Ψ.iterate m (x.1, Ψ.iterate m (x.1, (x.2 : Fin 2 → ℝ))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    {P₀ P₁ Q₀ Q₁ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀)
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0)
    (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0) (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) {c₀ c₁ d₀ d₁ : ι} (hc₀ : c₀ ∉ s) (hc₁ : c₁ ∉ s)
    (hd₀ : d₀ ∉ s) (hd₁ : d₁ ∉ s) (hclsc : cls c₁ = cls c₀) (hclsd : cls d₁ = cls d₀)
    (hcls : cls d₀ ≠ cls c₀) (hcompc : ∀ e ∈ s, r c₁ e ∧ r e c₁ ↔ r c₀ e ∧ r e c₀)
    (hcompd : ∀ e ∈ s, r d₁ e ∧ r e d₁ ↔ r d₀ e ∧ r e d₀)
    (hr : r c₁ d₁ ∧ r d₁ c₁ ↔ r c₀ d₀ ∧ r d₀ c₀)
    (hwc₀ : w c₀ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwc₁ : w c₁ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd₀ : w d₀ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd₁ : w d₁ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _))))) :
    configurationCount r cls w (insert c₀ (insert d₀ s)) A =
      configurationCount r cls w (insert c₁ (insert d₁ s)) A := by
  -- Both pairs of tori carry the same four signs, hence the same weights.
  have hwc : w c₁ = w c₀ := by
    rw [hwc₀, hwc₁, orbitTorusTwistSign_eq_of_isTranscritical_iterate hΨ hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁
      hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁']
  have hwd : w d₁ = w d₀ := by
    rw [hwd₀, hwd₁, orbitTorusTwistSign_eq_of_isTranscritical hΨ hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁
      hP₀' hP₁' hQ₀' hQ₁']
  -- The tori of the fixed points and of the orbits lie in different classes, so are distinct.
  have hne {c d : ι} (hc : cls c = cls c₀) (hd : cls d = cls d₀) : c ≠ d := by
    rintro rfl
    exact hcls (hd.symm.trans hc)
  exact (configurationCount_insert_insert_eq_insert_insert hc₀ hc₁ hd₀ hd₁ (hne rfl rfl)
    (hne rfl hclsd) (hne hclsc rfl) (hne hclsc hclsd) hclsc hclsd hwc hwd hcompc hcompd hr).symm

end TauCeti
