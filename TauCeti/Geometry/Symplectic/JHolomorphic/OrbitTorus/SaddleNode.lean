/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Dynamics.PeriodicPts.SaddleNode
public import TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.TwistSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight

import TauCeti.Topology.Algebra.Module.Determinant.LinearMap

/-!
# Saddle-node bifurcations of orbit tori

Let `φ` be an area-preserving map of a surface. A periodic orbit `γ` of `φ` with linearized return
map `P` gives an orbit torus `S¹ × γ` in `S¹ × Y_φ`, with the four-twist signs
`TauCeti.orbitTorusTwistSign P`: `+` on the two sign characters nontrivial on the circle `S¹`,
`sgn det (1 - P)` on the trivial character and `sgn det (1 + P)` on the character nontrivial on
`γ` only. Taubes's count of embedded tori is invariant under the bifurcations of a generic path.
In a *saddle-node bifurcation* two fixed points are born (or die) together, and with them two
orbit tori in the same class. The count is unchanged when the two tori have the same twisted signs
and opposite untwisted signs
(`TauCeti.configurationCount_insert_insert_of_eq_torusWeight_update_zero`, which takes these
signs as hypotheses). This file derives them for orbit tori from the fixed-point index of the plane
return maps, assuming the finite-dimensional reduction that identifies the tori near the
bifurcation with those fixed points (not formalized here): the weights of the tori are hypotheses,
required to be the labels that the return maps prescribe.

Along a homotopy `φ_τ` of plane maps undergoing a saddle-node bifurcation
(`ContinuousMap.Homotopy.IsSaddleNode`), `φ₀` has no fixed point near the bifurcation and `φ₁`
has two, `p` and `q`, with return maps `P` and `Q`. The fixed-point index gives
`sgn det (1 - Q) = -sgn det (1 - P)` (`TauCeti.Dynamics.PeriodicPts.SaddleNode`). Therefore

* if also `sgn det (1 + Q) = sgn det (1 + P)`, the signs of the torus of `q` are those of the torus
  of `p` with the untwisted sign reversed (`TauCeti.orbitTorusTwistSign_eq_update_zero_neg`). The
  condition on `det (1 + P)` and `det (1 + Q)` is not implied by the index; it holds close to the
  bifurcation, since `P` and `Q` are then close to a return map `P₀` with eigenvalue `1`, and
  `det (1 + P₀) = 4` (`TauCeti.eventually_det_one_add_pos_of_det_one_sub_eq_zero`).

Together, the weighted count is unchanged when the tori of `p` and `q` are added, both with the
labels that their return maps prescribe
(`TauCeti.configurationCount_insert_insert_of_isSaddleNode`,
`TauCeti.pointConfigurationCount_insert_insert_of_isSaddleNode`). For instance an elliptic fixed
point, of local series `1 / (1 - t)`, is born together with a positive hyperbolic one, of series
`1 - t`, and the product of the two series is `1`. Read backwards, the same statement covers the
death of the pair.

As in `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the labels here are those that
the signs of `det (1 ∓ P)` prescribe; that these are the determinant signs of the twisted normal
operators of the orbit tori is a separate comparison.

## Main results

* `TauCeti.orbitTorusTwistSign_eq_update_zero_neg`: the signs of two orbit tori whose return maps
  have opposite signs of `det (1 - P)` and the same sign of `det (1 + P)`.
* `TauCeti.eventually_det_one_add_pos_of_det_one_sub_eq_zero`: `det (1 + Q) > 0` for `Q` close to
  `P`, when `det P = 1` and `P` has eigenvalue `1`.
* `TauCeti.configurationCount_insert_insert_of_isSaddleNode`: invariance of the count under the
  birth or death of two orbit tori at a saddle-node bifurcation.
* `TauCeti.pointConfigurationCount_insert_insert_of_isSaddleNode`: the same through points.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158.
-/

public section

open Matrix Topology TopologicalSpace

namespace TauCeti

section Signs

variable {R : Type*} [CommRing R] [LinearOrder R] {P Q : Matrix (Fin 2) (Fin 2) R}

/-- **The signs of two orbit tori born together.** If `sgn det (1 - Q) = -sgn det (1 - P)` and
`sgn det (1 + Q) = sgn det (1 + P)`, then the signs that `Q` prescribes are those of `P` with the
untwisted sign reversed. -/
theorem orbitTorusTwistSign_eq_update_zero_neg [DecidableEq (ℤ × ℤ →+ ZMod 2)]
    (h₁ : SignType.sign (1 - Q).det = -SignType.sign (1 - P).det)
    (h₂ : SignType.sign (1 + Q).det = SignType.sign (1 + P).det) :
    orbitTorusTwistSign Q =
      Function.update (orbitTorusTwistSign P) 0 (-orbitTorusTwistSign P 0) := by
  funext χ
  obtain ⟨⟨a, b⟩, rfl⟩ := (prodIntAddMonoidHomEquiv (ZMod 2)).surjective χ
  rw [Function.update_apply]
  simp only [map_eq_zero_iff _ (prodIntAddMonoidHomEquiv (ZMod 2)).injective, Prod.mk_eq_zero,
    orbitTorusTwistSign_def, prodIntAddMonoidHomEquiv_apply, one_smul, zero_smul, add_zero,
    zero_add, h₁, h₂]
  -- A case check over the values of the character and the two signs.
  generalize SignType.sign (1 - P).det = x
  generalize SignType.sign (1 + P).det = y
  revert a b x y
  decide

end Signs

/-- **The return maps near a saddle-node bifurcation** have `det (1 + Q) > 0`: if `P` has
determinant one and eigenvalue `1`, so that `det (1 - P) = 0`, then `det (1 + P) = 2 + trace P = 4`,
and `det (1 + Q) > 0` for every `Q` close to `P`. -/
theorem eventually_det_one_add_pos_of_det_one_sub_eq_zero
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hdet : P.det = 1) (hP : (1 - P).det = 0) :
    ∀ᶠ Q in 𝓝 P, 0 < (1 + Q).det := by
  have htr : P.trace = 2 := by
    rw [det_one_sub_eq_two_sub_trace_of_det_eq_one hdet] at hP
    linarith
  have hpos : 0 < (1 + P).det := by
    rw [det_one_add_eq_two_add_trace_of_det_eq_one hdet, htr]
    norm_num
  exact (continuous_const.add continuous_id).matrix_det.continuousAt.eventually (lt_mem_nhds hpos)

variable {ι H Pt : Type*} [AddCommGroup H] {r : ι → ι → Prop} {cls : ι → H}
  {pts : ι → Finset Pt} {w : ι → ℕ → ℤ} {s : Set ι} {A : H} {ω : H →+ ℝ}
  {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {Φ : φ₀.Homotopy φ₁} {U : Opens (Fin 2 → ℝ)}
  {p q : Fin 2 → ℝ} {P Q : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ}

/-- The signs that the return maps at the two fixed points born at a saddle-node bifurcation
prescribe: those of `Q` are those of `P` with the untwisted sign reversed, and the untwisted sign
of `P` is nonzero. -/
private theorem orbitTorusTwistSign_toMatrix'_of_isSaddleNode [DecidableEq (ℤ × ℤ →+ ZMod 2)]
    (hΦ : Φ.IsSaddleNode U p q) (hP : HasFDerivAt φ₁ P p) (hQ : HasFDerivAt φ₁ Q q)
    (hP' : (1 - P).det ≠ 0) (hQ' : (1 - Q).det ≠ 0)
    (hPQ : SignType.sign (1 + Q).det = SignType.sign (1 + P).det) :
    orbitTorusTwistSign (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 ≠ 0 ∧
      orbitTorusTwistSign (LinearMap.toMatrix' (Q : (Fin 2 → ℝ) →ₗ[ℝ] _)) =
        Function.update (orbitTorusTwistSign (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] _))) 0
          (-orbitTorusTwistSign (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0) := by
  have h₁ := hΦ.sign_det_one_sub_eq_neg hP hQ hP' hQ'
  -- Read the determinants through the matrices of the maps.
  simp only [← LinearMap.det_toMatrix', ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_one, map_sub, map_add,
    LinearMap.toMatrix'_one] at h₁ hPQ hP'
  exact ⟨by simpa using hP', orbitTorusTwistSign_eq_update_zero_neg h₁ hPQ⟩

/-- **A saddle-node bifurcation of orbit tori leaves the count unchanged.** Let `φ_τ` be a homotopy
of maps of the plane undergoing a saddle-node bifurcation on `U`
(`ContinuousMap.Homotopy.IsSaddleNode`), giving birth to the fixed points `p` and `q` of `φ₁`, with
derivatives `P` and `Q`, both nondegenerate, and suppose `det (1 + P)` and `det (1 + Q)` have the
same sign, as holds close to the bifurcation. Let `c` and `d` be compatible tori outside `s`
weighted by the labels that the return maps `P` and `Q` prescribe, of the same class and with the
same compatibility with the candidates of `s`. If the candidates have positive area `ω`, with
finitely many of area at most `ω A`, then adding `c` and `d` to `s` does not change the count in
class `A`. -/
theorem configurationCount_insert_insert_of_isSaddleNode (hΦ : Φ.IsSaddleNode U p q)
    (hP : HasFDerivAt φ₁ P p) (hQ : HasFDerivAt φ₁ Q q) (hP' : (1 - P).det ≠ 0)
    (hQ' : (1 - Q).det ≠ 0) (hPQ : SignType.sign (1 + Q).det = SignType.sign (1 + P).det)
    {c d : ι} (hc : c ∉ s) (hd : d ∉ s) (hr : r c d ∧ r d c) (hcls : cls d = cls c)
    (hcomp : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c)
    (hwc : w c = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd : w d = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hpos : ∀ e ∈ insert c (insert d s), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert d s) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c (insert d s)) A = configurationCount r cls w s A := by
  classical
  obtain ⟨ht, htQ⟩ := orbitTorusTwistSign_toMatrix'_of_isSaddleNode hΦ hP hQ hP' hQ' hPQ
  exact configurationCount_insert_insert_of_eq_torusWeight_update_zero (by simp) hc hd hr hcls
    hcomp ht hwc (htQ ▸ hwd) hpos hfin

/-- **A saddle-node bifurcation of orbit tori leaves the count through the points unchanged.**
With the hypotheses of `TauCeti.configurationCount_insert_insert_of_isSaddleNode`, for tori `c`
and `d` through the same points, adding `c` and `d` to `s` does not change the count through the
points in class `A`. -/
theorem pointConfigurationCount_insert_insert_of_isSaddleNode (hΦ : Φ.IsSaddleNode U p q)
    (hP : HasFDerivAt φ₁ P p) (hQ : HasFDerivAt φ₁ Q q) (hP' : (1 - P).det ≠ 0)
    (hQ' : (1 - Q).det ≠ 0) (hPQ : SignType.sign (1 + Q).det = SignType.sign (1 + P).det)
    {c d : ι} (hc : c ∉ s) (hd : d ∉ s) (hr : r c d ∧ r d c) (hcls : cls d = cls c)
    (hpts : pts d = pts c) (hcomp : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c)
    (hwc : w c = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd : w d = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hpos : ∀ e ∈ insert c (insert d s), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert d s) | ω (cls e) ≤ ω A}.Finite) :
    pointConfigurationCount r cls pts w (insert c (insert d s)) A =
      pointConfigurationCount r cls pts w s A := by
  classical
  obtain ⟨ht, htQ⟩ := orbitTorusTwistSign_toMatrix'_of_isSaddleNode hΦ hP hQ hP' hQ' hPQ
  exact pointConfigurationCount_insert_insert_of_eq_torusWeight_update_zero (by simp) hc hd hr
    hcls hpts hcomp ht hwc (htQ ▸ hwd) hpos hfin

end TauCeti
