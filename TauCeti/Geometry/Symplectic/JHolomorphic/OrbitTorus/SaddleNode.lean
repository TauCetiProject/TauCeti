/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Dynamics.FixedPoints.Fold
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
  (`TauCeti.orbitTorusTwistSign_eq_update_zero_neg`), and adding both tori leaves the count
  unchanged, for any two return maps with `det (1 - P) · det (1 - Q) < 0`
  (`TauCeti.configurationCount_insert_insert_of_det_one_sub_mul_neg`, and through points
  `TauCeti.pointConfigurationCount_insert_insert_of_det_one_sub_mul_neg`).

The index of `φ_τ` does not give this condition, but the index of the second iterates `φ_τ²`
does, which counts the double covers of the tori. If the second iterates undergo a saddle-node
bifurcation creating the same two points, as happens for instance when no point of `U` has least
period two along the homotopy (`ContinuousMap.Homotopy.IsSaddleNode.comp_self`), and `p` and `q`
are nondegenerate fixed points of `φ₁²`, then `det (1 + P)` and `det (1 + Q)` have the same sign
(`ContinuousMap.Homotopy.IsSaddleNode.sign_det_one_add_eq`). When both signs are positive, both
tori have twist index `0`.

Together, the weighted count is unchanged when the tori of `p` and `q` are added, both with the
labels that their return maps prescribe, as soon as the second iterates undergo a saddle-node
bifurcation creating the same points, of which `p` and `q` are nondegenerate fixed points (for
instance when no orbit of period two passes through `U`)
(`TauCeti.configurationCount_insert_insert_of_isSaddleNode`, and through points
`TauCeti.pointConfigurationCount_insert_insert_of_isSaddleNode`). For instance an elliptic fixed
point, of local series `1 / (1 - t)`, is born together with a positive hyperbolic one, of series
`1 - t`, and their product is `1`. Read backwards, the same statement covers a pair of fixed
points dying together.

**Folds.** The same conclusion holds without the index of the second iterates for a generic
`C²` family `φ τ`, at a *fold* `(τ₀, x)` of its fixed points: `x` is a fixed point of `φ τ₀`
whose derivative `P*` has the eigenvalue `1` with a one-dimensional eigenspace, spanned by `v`,
and with `ψ` vanishing on the range of `P* - 1`, the coefficient
`b = ψ (D²(φ τ₀)_x (v, v)) · ψ (∂_τ φ (τ₀, x))` is nonzero. Then for `τ` near `τ₀` with
`b (τ - τ₀) < 0`, `φ τ` has exactly two fixed points `p` and `q` near `x`, with
`det (1 - P) · det (1 - Q) < 0` (`TauCeti.exists_mem_nhds_fixedPoints_inter_eq_pair`), and
their return maps `P` and `Q` are close to `P*`. If `-1` is not an eigenvalue of `P*`, then
`det (1 + P)` and `det (1 + Q)` have the sign of `det (1 + P*)`
(`TauCeti.exists_mem_nhds_fixedPoints_inter_eq_pair_of_det_one_add_ne_zero`). This holds for
area-preserving maps, for which `det (1 + P*) = 4`
(`TauCeti.eventually_det_one_add_pos_of_det_one_sub_eq_zero`). So the count is unchanged when the
tori of `p` and `q` are added
(`TauCeti.exists_mem_nhds_eventually_configurationCount_insert_insert_of_fold`, and through points
`TauCeti.exists_mem_nhds_eventually_pointConfigurationCount_insert_insert_of_fold`).

As in `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the labels here are those that
the signs of `det (1 ∓ P)` prescribe; that these are the determinant signs of the twisted normal
operators of the orbit tori is a separate comparison.

## Main results

* `TauCeti.orbitTorusTwistSign_eq_update_zero_neg`: the signs of an orbit torus whose untwisted
  sign is opposite to that of another, with the same twisted signs.
* `TauCeti.eventually_det_one_add_pos_of_det_one_sub_eq_zero`: `det (1 + Q) > 0` for `Q` close to
  `P`, when `det P = 1` and `P` has eigenvalue `1`.
* `TauCeti.configurationCount_insert_insert_of_det_one_sub_mul_neg`: invariance of the count
  under the addition of two orbit tori whose return maps have opposite signs of `det (1 - ·)` and
  the same sign of `det (1 + ·)`.
* `TauCeti.pointConfigurationCount_insert_insert_of_det_one_sub_mul_neg`: the same through points.
* `TauCeti.configurationCount_insert_insert_of_isSaddleNode`: invariance of the count under the
  birth of a pair of orbit tori at a saddle-node bifurcation.
* `TauCeti.pointConfigurationCount_insert_insert_of_isSaddleNode`: the same through points.
* `TauCeti.exists_mem_nhds_eventually_configurationCount_insert_insert_of_fold`: invariance of the
  count under the birth of a pair of orbit tori at a fold of the return maps.
* `TauCeti.exists_mem_nhds_eventually_pointConfigurationCount_insert_insert_of_fold`: the same
  through points.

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
`det (1 + Q) > 0` for every `Q` close to `P`. This gives the same sign of `det (1 + ·)` at the two
fixed points born at a fold of area-preserving maps, whose return maps are close to such a `P`
(`TauCeti.exists_mem_nhds_fixedPoints_inter_eq_pair_of_det_one_add_ne_zero`);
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

/-- The signs of the orbit tori of two return maps `P` and `Q` with
`det (1 - P) · det (1 - Q) < 0` and `det (1 + P)`, `det (1 + Q)` of the same sign: the untwisted
sign of `P` is nonzero, and the signs of `Q` are those of `P` with the untwisted sign reversed. -/
private theorem orbitTorusTwistSign_toMatrix'_eq_update_zero_neg
    [DecidableEq (ℤ × ℤ →+ ZMod 2)] {P Q : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (h₁ : (1 - P).det * (1 - Q).det < 0)
    (h₂ : SignType.sign (1 + Q).det = SignType.sign (1 + P).det) :
    orbitTorusTwistSign (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 ≠ 0 ∧
      orbitTorusTwistSign (LinearMap.toMatrix' (Q : (Fin 2 → ℝ) →ₗ[ℝ] _)) =
        Function.update (orbitTorusTwistSign (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] _))) 0
          (-orbitTorusTwistSign (LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0) := by
  have h : SignType.sign (1 - Q).det = -SignType.sign (1 - P).det := by
    rcases mul_neg_iff.1 h₁ with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
    · simp [sign_pos hP, sign_neg hQ]
    · simp [sign_neg hP, sign_pos hQ]
  -- Read the determinants through the matrices of the maps.
  simp only [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix',
    ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix'] at h₁ h h₂
  exact ⟨by simpa using left_ne_zero_of_mul h₁.ne, orbitTorusTwistSign_eq_update_zero_neg h h₂⟩

/-- **Two orbit tori of opposite untwisted signs leave the count unchanged.** Let `P` and `Q` be
return maps of the plane with `det (1 - P) · det (1 - Q) < 0` and with `det (1 + P)` and
`det (1 + Q)` of the same sign. Let `c` and `d` be tori outside `s`, weighted by the labels that
`P` and `Q` prescribe, of the same class, compatible with each other and with the same
compatibility with the candidates of `s`. If the candidates have positive area `ω`, with finitely
many of area at most `ω A`, then adding `c` and `d` to `s` does not change the count in class
`A`. -/
theorem configurationCount_insert_insert_of_det_one_sub_mul_neg
    {P Q : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (h₁ : (1 - P).det * (1 - Q).det < 0)
    (h₂ : SignType.sign (1 + Q).det = SignType.sign (1 + P).det)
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
  obtain ⟨h₀, hupd⟩ := orbitTorusTwistSign_toMatrix'_eq_update_zero_neg h₁ h₂
  exact configurationCount_insert_insert_of_eq_torusWeight_update_zero (by simp) hc hd hr hcls
    hcomp h₀ hwc (by rw [hwd, hupd]) hpos hfin

/-- **Two orbit tori of opposite untwisted signs leave the count through the points unchanged.**
With the hypotheses of `TauCeti.configurationCount_insert_insert_of_det_one_sub_mul_neg`, for tori
`c` and `d` through the same points, adding `c` and `d` to `s` does not change the count through
the points in class `A`. -/
theorem pointConfigurationCount_insert_insert_of_det_one_sub_mul_neg
    {P Q : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (h₁ : (1 - P).det * (1 - Q).det < 0)
    (h₂ : SignType.sign (1 + Q).det = SignType.sign (1 + P).det)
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
  obtain ⟨h₀, hupd⟩ := orbitTorusTwistSign_toMatrix'_eq_update_zero_neg h₁ h₂
  exact pointConfigurationCount_insert_insert_of_eq_torusWeight_update_zero (by simp) hc hd hr
    hcls hpts hcomp h₀ hwc (by rw [hwd, hupd]) hpos hfin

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
  -- The twisted signs agree, by the fixed-point index of the second iterates, and the untwisted
  -- signs are opposite, by the fixed-point index.
  have hPQ := hΦ.sign_det_one_add_eq hΦ₂ hP hQ hP' hQ'
  replace hP' := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP'
  have h := hΦ.sign_det_one_sub_eq_neg hP hQ hP'
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ')
  refine configurationCount_insert_insert_of_det_one_sub_mul_neg
    (sign_eq_neg_one_iff.1 ?_) hPQ hc hd hr hcls hcomp hwc hwd hpos hfin
  -- Opposite nonzero signs give a negative product.
  rw [sign_mul, h, mul_neg, ← sign_mul, sign_pos (mul_self_pos.2 hP')]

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
  -- The twisted signs agree, by the fixed-point index of the second iterates, and the untwisted
  -- signs are opposite, by the fixed-point index.
  have hPQ := hΦ.sign_det_one_add_eq hΦ₂ hP hQ hP' hQ'
  replace hP' := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP'
  have h := hΦ.sign_det_one_sub_eq_neg hP hQ hP'
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ')
  refine pointConfigurationCount_insert_insert_of_det_one_sub_mul_neg
    (sign_eq_neg_one_iff.1 ?_) hPQ hc hd hr hcls hpts hcomp hwc hwd hpos hfin
  -- Opposite nonzero signs give a negative product.
  rw [sign_mul, h, mul_neg, ← sign_mul, sign_pos (mul_self_pos.2 hP')]

section Fold

variable {φ : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ} {τ₀ : ℝ} {x : Fin 2 → ℝ}

/-- **A fold of the return maps leaves the count unchanged.** Let `φ τ` be a family of maps of the
plane, jointly `C²` at `(τ₀, x)`, whose fixed points fold at `(τ₀, x)`: `x` is a fixed point of
`φ τ₀`, the kernel of `D(φ τ₀)_x - 1` is the line through `v`, `ψ` vanishes on the range of
`D(φ τ₀)_x - 1`, and `b = ψ (D²(φ τ₀)_x (v, v)) · ψ (∂_τ φ (τ₀, x)) ≠ 0`. Suppose that `-1` is not
an eigenvalue of `D(φ τ₀)_x`, as holds for area-preserving maps, where `det (1 + D(φ τ₀)_x) = 4`
(`TauCeti.eventually_det_one_add_pos_of_det_one_sub_eq_zero`). Then `x` has a neighbourhood `U`,
inside any prescribed neighbourhood `V` of `x`, such that for `τ` near `τ₀` with
`b (τ - τ₀) < 0`, `φ τ` has exactly two fixed points `p` and `q` in `U`, and the following holds.
Let `c` and `d` be tori outside `s`, weighted by the labels that the return maps `D(φ τ)_p` and
`D(φ τ)_q` prescribe, of the same class, compatible with each other and with the same
compatibility with the candidates of `s`. If the candidates have positive area `ω`, with finitely
many of area at most `ω A`, then adding `c` and `d` to `s` does not change the count in class
`A`. -/
theorem exists_mem_nhds_eventually_configurationCount_insert_insert_of_fold
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (τ₀, x)) (hx : Function.IsFixedPt (φ τ₀) x)
    {v : Fin 2 → ℝ}
    (hker : LinearMap.ker ((fderiv ℝ (φ τ₀) x - 1 : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) :
      (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) = ℝ ∙ v)
    {ψ : StrongDual ℝ (Fin 2 → ℝ)} (hψ : ∀ y, ψ (fderiv ℝ (φ τ₀) x y) = ψ y)
    (hb : ψ (fderiv ℝ (fderiv ℝ (φ τ₀)) x v v) * ψ (deriv (fun r ↦ φ r x) τ₀) ≠ 0)
    (hdet : (1 + fderiv ℝ (φ τ₀) x).det ≠ 0) {V : Set (Fin 2 → ℝ)} (hV : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, U ⊆ V ∧ ∀ᶠ τ in 𝓝 τ₀,
      ψ (fderiv ℝ (fderiv ℝ (φ τ₀)) x v v) * ψ (deriv (fun r ↦ φ r x) τ₀) * (τ - τ₀) < 0 →
        ∃ p q, Function.fixedPoints (φ τ) ∩ U = {p, q} ∧ ∀ c d : ι, c ∉ s → d ∉ s → r c d ∧ r d c →
          cls d = cls c → (∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) →
          w c = torusWeight (decide (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ τ) p : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
            (twistLabel (by simp) (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ τ) p : (Fin 2 → ℝ) →ₗ[ℝ] _)))) →
          w d = torusWeight (decide (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ τ) q : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
            (twistLabel (by simp) (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ τ) q : (Fin 2 → ℝ) →ₗ[ℝ] _)))) →
          (∀ e ∈ insert c (insert d s), 0 < ω (cls e)) →
          {e ∈ insert c (insert d s) | ω (cls e) ≤ ω A}.Finite →
          configurationCount r cls w (insert c (insert d s)) A =
            configurationCount r cls w s A := by
  obtain ⟨U, hU, hUV, -, h⟩ :=
    exists_mem_nhds_fixedPoints_inter_eq_pair_of_det_one_add_ne_zero hφ hx hker hψ hb hdet hV
  refine ⟨U, hU, hUV, h.mono fun τ hτ hneg ↦ ?_⟩
  -- The two new fixed points have opposite untwisted signs and the same twisted signs.
  obtain ⟨p, q, hset, hdet', hp, hq⟩ := hτ.2 hneg
  exact ⟨p, q, hset, fun c d hc hd hr hcls hcomp hwc hwd hpos hfin ↦
    configurationCount_insert_insert_of_det_one_sub_mul_neg hdet' (hq.trans hp.symm) hc hd hr hcls
      hcomp hwc hwd hpos hfin⟩

/-- **A fold of the return maps leaves the count through the points unchanged.** With the
hypotheses of `TauCeti.exists_mem_nhds_eventually_configurationCount_insert_insert_of_fold`, for
tori `c` and `d` through the same points, adding `c` and `d` to `s` does not change the count
through the points in class `A`. -/
theorem exists_mem_nhds_eventually_pointConfigurationCount_insert_insert_of_fold
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (τ₀, x)) (hx : Function.IsFixedPt (φ τ₀) x)
    {v : Fin 2 → ℝ}
    (hker : LinearMap.ker ((fderiv ℝ (φ τ₀) x - 1 : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) :
      (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) = ℝ ∙ v)
    {ψ : StrongDual ℝ (Fin 2 → ℝ)} (hψ : ∀ y, ψ (fderiv ℝ (φ τ₀) x y) = ψ y)
    (hb : ψ (fderiv ℝ (fderiv ℝ (φ τ₀)) x v v) * ψ (deriv (fun r ↦ φ r x) τ₀) ≠ 0)
    (hdet : (1 + fderiv ℝ (φ τ₀) x).det ≠ 0) {V : Set (Fin 2 → ℝ)} (hV : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, U ⊆ V ∧ ∀ᶠ τ in 𝓝 τ₀,
      ψ (fderiv ℝ (fderiv ℝ (φ τ₀)) x v v) * ψ (deriv (fun r ↦ φ r x) τ₀) * (τ - τ₀) < 0 →
        ∃ p q, Function.fixedPoints (φ τ) ∩ U = {p, q} ∧ ∀ c d : ι, c ∉ s → d ∉ s → r c d ∧ r d c →
          cls d = cls c → pts d = pts c → (∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) →
          w c = torusWeight (decide (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ τ) p : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
            (twistLabel (by simp) (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ τ) p : (Fin 2 → ℝ) →ₗ[ℝ] _)))) →
          w d = torusWeight (decide (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ τ) q : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
            (twistLabel (by simp) (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ τ) q : (Fin 2 → ℝ) →ₗ[ℝ] _)))) →
          (∀ e ∈ insert c (insert d s), 0 < ω (cls e)) →
          {e ∈ insert c (insert d s) | ω (cls e) ≤ ω A}.Finite →
          pointConfigurationCount r cls pts w (insert c (insert d s)) A =
            pointConfigurationCount r cls pts w s A := by
  obtain ⟨U, hU, hUV, -, h⟩ :=
    exists_mem_nhds_fixedPoints_inter_eq_pair_of_det_one_add_ne_zero hφ hx hker hψ hb hdet hV
  refine ⟨U, hU, hUV, h.mono fun τ hτ hneg ↦ ?_⟩
  -- The two new fixed points have opposite untwisted signs and the same twisted signs.
  obtain ⟨p, q, hset, hdet', hp, hq⟩ := hτ.2 hneg
  exact ⟨p, q, hset, fun c d hc hd hr hcls hpts hcomp hwc hwd hpos hfin ↦
    pointConfigurationCount_insert_insert_of_det_one_sub_mul_neg hdet' (hq.trans hp.symm) hc hd hr
      hcls hpts hcomp hwc hwd hpos hfin⟩

end Fold

end TauCeti
