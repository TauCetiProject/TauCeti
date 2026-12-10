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
In a *birth* two tori of the same class appear, whose signs differ only on the trivial character,
and the count is unchanged
(`TauCeti.configurationCount_insert_insert_of_eq_torusWeight_update_zero`, which takes these signs
as hypotheses). This file derives them for orbit tori from the fixed-point index of the plane return
maps, assuming the finite-dimensional reduction that identifies the tori near the bifurcation with
those fixed points (not formalized here): the weights of the tori are hypotheses, required to be
the labels that the return maps prescribe.

Along a homotopy `φ_τ` of plane maps undergoing a saddle-node bifurcation
(`ContinuousMap.Homotopy.IsSaddleNode`), `φ₀` has no fixed point near the bifurcation, while `φ₁`
has two, `p` and `q`, with return maps `P` and `Q`. The fixed-point index gives
`sgn det (1 - Q) = -sgn det (1 - P)` (`TauCeti.Dynamics.PeriodicPts.SaddleNode`). Therefore

* if `det (1 + P)` and `det (1 + Q)` have the same sign, the signs of the torus of `q` are those
  of the torus of `p` with the untwisted sign reversed
  (`TauCeti.orbitTorusTwistSign_eq_update_zero_neg`).

The index of `φ_τ` does not give this condition, but the index of the second iterates `φ_τ²`
does, which counts the double covers of the tori. If the second iterates undergo a saddle-node
bifurcation creating the same two points, as happens for instance when no point of `U` has least
period two along the homotopy (`ContinuousMap.Homotopy.IsSaddleNode.comp_self`), and `p` and `q`
are nondegenerate fixed points of `φ₁²`, then `det (1 + P)` and `det (1 + Q)` have the same sign
(`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_add_eq`). For area-preserving maps the
condition is also expected close to the bifurcation for another reason, since `P` and `Q` should
be close to a return map `P*` of determinant one with eigenvalue `1` (not formalized here):
`det (1 + P*) = 4`, and `det (1 + Q) > 0` for every `Q` close to `P*`
(`TauCeti.eventually_det_one_add_pos_of_det_one_sub_eq_zero`). When both signs are positive,
both tori have twist index `0`.

Together, the weighted count is unchanged when the tori of `p` and `q` are added, both with the
labels that their return maps prescribe, as soon as the second iterates undergo a saddle-node
bifurcation creating the same points, of which `p` and `q` are nondegenerate fixed points (for
instance when no orbit of period two passes through `U`)
(`TauCeti.configurationCount_insert_insert_of_isSaddleNode`, and through points
`TauCeti.pointConfigurationCount_insert_insert_of_isSaddleNode`). For instance an elliptic fixed
point, of local series `1 / (1 - t)`, is born together with a positive hyperbolic one, of series
`1 - t`, and their product is `1`. Read backwards, the same statement covers a pair of fixed
points dying together.

As in `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the labels here are those that
the signs of `det (1 ∓ P)` prescribe; that these are the determinant signs of the twisted normal
operators of the orbit tori is a separate comparison.

## Main results

* `TauCeti.orbitTorusTwistSign_eq_update_zero_neg`: the signs of an orbit torus whose untwisted
  sign is opposite to that of another, with the same twisted signs.
* `TauCeti.eventually_det_one_add_pos_of_det_one_sub_eq_zero`: `det (1 + Q) > 0` for `Q` close to
  `P`, when `det P = 1` and `P` has eigenvalue `1`.
* `TauCeti.configurationCount_insert_insert_of_isSaddleNode`: invariance of the count under the
  birth of a pair of orbit tori at a saddle-node bifurcation.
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

/-- **The signs of an orbit torus of the opposite untwisted sign.** If
`sgn det (1 - Q) = -sgn det (1 - P)` and `sgn det (1 + Q) = sgn det (1 + P)`, then the signs that
`Q` prescribes are those of `P` with the untwisted sign reversed. -/
theorem orbitTorusTwistSign_eq_update_zero_neg [DecidableEq (ℤ × ℤ →+ ZMod 2)]
    (h₁ : SignType.sign (1 - Q).det = -SignType.sign (1 - P).det)
    (h₂ : SignType.sign (1 + Q).det = SignType.sign (1 + P).det) :
    orbitTorusTwistSign Q = Function.update (orbitTorusTwistSign P) 0
      (-orbitTorusTwistSign P 0) := by
  have h₀ : (0 : ℤ × ℤ →+ ZMod 2) ≠ prodIntAddMonoidHomEquiv (ZMod 2) (0, 1) := fun h ↦ by
    simpa using DFunLike.congr_fun h (0, 1)
  rw [orbitTorusTwistSign_eq_update_update P, h₁, h₂,
    ← orbitTorusTwistSign_prodIntAddMonoidHomEquiv_zero_one, Function.update_comm h₀,
    Function.update_eq_self, orbitTorusTwistSign_zero]

end Signs

/-- **`det (1 + Q) > 0` near a determinant-one matrix with eigenvalue `1`.** If `P` has determinant
one and eigenvalue `1`, so that `det (1 - P) = 0`, then `trace P = 2` and `det (1 + P) = 4`, and
`det (1 + Q) > 0` for every `Q` close to `P`. This motivates the same sign of `det (1 + ·)` at the
two new fixed points of a saddle-node bifurcation of area-preserving maps, where the return maps
are expected to be close to such a `P` (not formalized here);
`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_add_eq` derives that sign condition instead from
the index of the second iterates, when they also undergo a saddle-node bifurcation. -/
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

variable {ι G Pt : Type*} [AddCommGroup G] {r : ι → ι → Prop} {cls : ι → G}
  {pts : ι → Finset Pt} {w : ι → ℕ → ℤ} {s : Set ι} {A : G} {ω : G →+ ℝ}

/-- **The birth of a pair of orbit tori leaves the count unchanged.** Let `φ_τ` be a homotopy of
maps of the plane undergoing a saddle-node bifurcation on `U`
(`ContinuousMap.Homotopy.IsSaddleNode`), creating the fixed points `p` and `q` of `φ₁`, with
derivatives `P` and `Q`, and suppose that the second iterates `φ_τ²` undergo a saddle-node
bifurcation on `U` creating the same points (as happens for instance when no orbit of period two
passes through `U`, by `ContinuousMap.Homotopy.IsSaddleNode.comp_self`), and that `p` and `q` are
nondegenerate fixed points of `φ₁²`. Let `c` and `d` be tori outside `s`, weighted by the labels
that the return maps `P` and `Q` prescribe, of the same class, compatible with each other and with
the same compatibility with the candidates of `s`. If the candidates have positive area `ω`, with
finitely many of area at most `ω A`, then adding `c` and `d` to `s` does not change the count in
class `A`. -/
theorem configurationCount_insert_insert_of_isSaddleNode
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {Φ : φ₀.Homotopy φ₁} {U : Opens (Fin 2 → ℝ)}
    {p q : Fin 2 → ℝ} (hΦ : Φ.IsSaddleNode U p q) (hΦ₂ : (Φ.comp Φ).IsSaddleNode U p q)
    {P Q : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP : HasFDerivAt φ₁ P p) (hQ : HasFDerivAt φ₁ Q q)
    (hP' : (1 - P ∘L P).det ≠ 0) (hQ' : (1 - Q ∘L Q).det ≠ 0)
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
  -- The twisted signs agree, by the fixed-point index of the second iterates, and the untwisted
  -- signs are opposite, by the fixed-point index.
  have hPQ := hΦ.sign_det_one_add_eq hΦ₂ hP hQ hP' hQ'
  replace hP' := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP'
  have h := hΦ.sign_det_one_sub_eq_neg hP hQ hP'
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ')
  -- Read the determinants through the matrices of the maps.
  simp only [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix',
    ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix'] at h hP' hPQ
  refine configurationCount_insert_insert_of_eq_torusWeight_update_zero (by simp) hc hd hr hcls
    hcomp (by simpa using hP') hwc ?_ hpos hfin
  rw [hwd, orbitTorusTwistSign_eq_update_zero_neg h hPQ]

/-- **The birth of a pair of orbit tori leaves the count through the points unchanged.** With the
hypotheses of `TauCeti.configurationCount_insert_insert_of_isSaddleNode`, for tori `c` and `d`
through the same points, adding `c` and `d` to `s` does not change the count through the points
in class `A`. -/
theorem pointConfigurationCount_insert_insert_of_isSaddleNode
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {Φ : φ₀.Homotopy φ₁} {U : Opens (Fin 2 → ℝ)}
    {p q : Fin 2 → ℝ} (hΦ : Φ.IsSaddleNode U p q) (hΦ₂ : (Φ.comp Φ).IsSaddleNode U p q)
    {P Q : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP : HasFDerivAt φ₁ P p) (hQ : HasFDerivAt φ₁ Q q)
    (hP' : (1 - P ∘L P).det ≠ 0) (hQ' : (1 - Q ∘L Q).det ≠ 0)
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
  -- The twisted signs agree, by the fixed-point index of the second iterates, and the untwisted
  -- signs are opposite, by the fixed-point index.
  have hPQ := hΦ.sign_det_one_add_eq hΦ₂ hP hQ hP' hQ'
  replace hP' := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP'
  have h := hΦ.sign_det_one_sub_eq_neg hP hQ hP'
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ')
  -- Read the determinants through the matrices of the maps.
  simp only [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix',
    ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix'] at h hP' hPQ
  refine pointConfigurationCount_insert_insert_of_eq_torusWeight_update_zero (by simp) hc hd hr
    hcls hpts hcomp (by simpa using hP') hwc ?_ hpos hfin
  rw [hwd, orbitTorusTwistSign_eq_update_zero_neg h hPQ]

end TauCeti
