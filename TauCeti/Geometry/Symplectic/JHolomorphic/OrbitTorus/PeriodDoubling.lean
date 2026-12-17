/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Dynamics.PeriodicPts.PeriodDoubling.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.TwistSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Dynamics.PeriodicPts.PeriodDoubling.Bifurcation
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.Topology.Algebra.Module.Determinant.LinearMap

/-!
# Period doubling of orbit tori

Let `φ` be an area-preserving map of a surface. A periodic orbit `γ` of `φ` with linearized return
map `P` gives an orbit torus `S¹ × γ` in `S¹ × Y_φ`, with the four-twist signs
`TauCeti.orbitTorusTwistSign P`: `+` on the two sign characters nontrivial on the circle `S¹`,
`sgn det (1 - P)` on the trivial character and `sgn det (1 + P)` on the character `ι` nontrivial on
`γ` only (`ι = prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)` on `H₁(S¹ × γ; ℤ) = ℤ × ℤ`). Taubes's
count of embedded tori is invariant under the bifurcations of a generic path. In a *period
doubling* the sign of the character `ι` reverses and a torus in twice the class appears, and the
count is unchanged when the new torus carries the signs of the double cover defined by `ι`
(`TauCeti.configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign`, which
takes these signs as hypotheses). This file derives them for orbit tori from the fixed-point index
of the plane return maps, assuming the finite-dimensional reduction that identifies the tori near
the bifurcation with those fixed points (not formalized here): the weights of the tori are
hypotheses, required to be the labels that the return maps prescribe.

Along a homotopy `φ_τ` of plane maps undergoing a period doubling
(`ContinuousMap.Homotopy.IsPeriodDoubling`), a fixed point `p₀` of `φ₀` with return map `P₀`
becomes a fixed point `p₁` of `φ₁` with return map `P₁`, and an orbit `{q, φ₁ q}` of period two
appears, with return map `Q = D₂ D₁` the derivative of `φ₁²` at `q`. The fixed-point index gives
`sgn det (1 - P₁) = sgn det (1 - P₀)`, `sgn det (1 + P₁) = -sgn det (1 + P₀)` and
`sgn det (1 - Q) = sgn det (1 - P₀²)`
(`TauCeti.Dynamics.PeriodicPts.PeriodDoubling.Basic`). Therefore

* the signs of the torus of `p₁` are those of the torus of `p₀` with the sign of `ι` reversed
  (`TauCeti.orbitTorusTwistSign_eq_update_neg`);
* the new torus of `{q, φ₁ q}` has the weight of the double cover of the torus of `p₀` defined by
  `ι`, as soon as `0 ≤ det (1 + Q)` (`TauCeti.torusWeight_coverTwistSign_ker_orbitTorusTwistSign`).
  The untwisted sign of that double cover is `sgn det (1 - P₀²)`, and its twist index is `0`,
  because the sign characters of the double cover that are restrictions are nontrivial on `S¹`.
  The condition on `det (1 + Q)` is not implied by the index of the second iterates. It is
  implied by the index of the fourth iterates, which counts the four-fold covers of the torus of
  `p₀`, when the fixed points of `φ_τ⁴` in `U` form a compact set and, at `τ = 0` and `τ = 1`, no
  orbit of period four passes through `U`; for instance when no orbit of period four passes
  through `U` along the homotopy (`ContinuousMap.Homotopy.IsPeriodDoubling.det_one_add_comp_pos`).
  For a smooth family it also holds close to the bifurcation for another reason (see below):
  there `Q` is close to `P²` for a return map `P` with eigenvalue `-1`, and `det (1 + Q) > 0` for
  every plane map `Q` close to `P²` (`TauCeti.eventually_det_one_add_pos_of_det_one_add_eq_zero`).

Together, the weighted count is unchanged when the torus of `p₀` is replaced by the tori of `p₁` and
of `{q, φ₁ q}`, all with the labels that their return maps prescribe, under these conditions on
the fourth iterates (`TauCeti.configurationCount_insert_eq_insert_insert_of_isPeriodDoubling`).
The sign bookkeeping is the statement about return maps
`TauCeti.configurationCount_insert_eq_insert_insert_of_sign_det`.

For instance an elliptic fixed point, of local series `1 / (1 - t)`, becomes negative hyperbolic,
of series `1 + t`, and sheds an elliptic orbit of period two, of series `1 / (1 - t²)`. Read
backwards, the same statement covers an orbit of period two dying into a fixed point.

**Flips of a smooth family.** For a family `φ s` of plane maps, jointly `C³`, with a branch of
fixed points `p s` undergoing a flip at `t` in the sense of
`TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`, all of these conditions follow
from the derivatives of the family, with no hypothesis on the fourth iterates
(`TauCeti.exists_mem_nhds_eventually_configurationCount_insert_eq_insert_insert_of_flip`): for
parameters `s₀` and `s₁` near `t` on the two sides of the flip, the signs of
`det (1 ∓ D(φ s)_{p s})` and of `det (1 - Q)` come from the Jacobian signs of the flip
(`TauCeti.exists_mem_nhds_eventually_sign_det_periodDoubling`), and `det (1 + Q) > 0` because the
born orbit stays close to `p t` (`TauCeti.eventually_det_one_add_fderiv_comp_fderiv_pos`). So the
count is the same with the torus of `p s₀` as with the tori of `p s₁` and of the born orbit.

As in `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the labels here are those that
the signs of `det (1 ∓ P)` prescribe; that these are the determinant signs of the twisted normal
operators of the orbit tori is a separate comparison.

## Main results

* `TauCeti.orbitTorusTwistSign_eq_update_neg`: the signs of a torus whose return map passes
  through the eigenvalue `-1`.
* `TauCeti.torusWeight_coverTwistSign_ker_orbitTorusTwistSign`: the weight of the double cover of
  an orbit torus defined by the character nontrivial on the orbit only.
* `TauCeti.eventually_det_one_add_pos_of_det_one_add_eq_zero`: `det (1 + Q) > 0` for `Q` close
  to `P²`, when `P` has eigenvalue `-1`.
* `TauCeti.eventually_det_one_add_fderiv_comp_fderiv_pos`: the same for the derivatives of the
  second iterates of a family of plane maps near a fixed point with eigenvalue `-1`.
* `TauCeti.configurationCount_insert_eq_insert_insert_of_sign_det`: invariance of the count when
  the return maps have the signs of a period doubling.
* `TauCeti.configurationCount_insert_eq_insert_insert_of_isPeriodDoubling`: invariance of the
  count under the period doubling of an orbit torus.
* `TauCeti.exists_mem_nhds_eventually_configurationCount_insert_eq_insert_insert_of_flip`:
  invariance of the count across a flip of a smooth family of return maps.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences 42, Springer, 1983, Section 3.5 (the flip
  bifurcation).
-/

public section

open Matrix Topology TopologicalSpace

namespace TauCeti

section Signs

variable {R : Type*} [CommRing R] [LinearOrder R] {P P₀ P₁ Q : Matrix (Fin 2) (Fin 2) R}

/-- **The signs of an orbit torus whose return map passes through the eigenvalue `-1`.** If
`sgn det (1 - P₁) = sgn det (1 - P₀)` and `sgn det (1 + P₁) = -sgn det (1 + P₀)`, then the signs
that `P₁` prescribes are those of `P₀` with the sign of the character `ι` nontrivial on the orbit
only reversed. -/
theorem orbitTorusTwistSign_eq_update_neg [DecidableEq (ℤ × ℤ →+ ZMod 2)]
    (h₁ : SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det)
    (h₂ : SignType.sign (1 + P₁).det = -SignType.sign (1 + P₀).det) :
    orbitTorusTwistSign P₁ = Function.update (orbitTorusTwistSign P₀)
      (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1))
      (-orbitTorusTwistSign P₀ (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1))) := by
  rw [orbitTorusTwistSign_eq_update_update P₀, h₁, h₂,
    orbitTorusTwistSign_prodIntAddMonoidHomEquiv_zero_one, ← orbitTorusTwistSign_zero,
    Function.update_eq_self]

/-- **The weight of the double cover of an orbit torus along the orbit.** Let `ι` be the sign
character of `S¹ × γ` nontrivial on the orbit `γ` only. If `sgn det (1 - Q) = sgn det (1 - P²)`
and `0 ≤ det (1 + Q)`, then the torus with the signs that `Q` prescribes has the weight of the
double cover defined by `ι` of the torus with the signs that `P` prescribes: both have untwisted
sign `sgn det (1 - P²)` and twist index `0`. -/
theorem torusWeight_coverTwistSign_ker_orbitTorusTwistSign [IsStrictOrderedRing R]
    (hQ : SignType.sign (1 - Q).det = SignType.sign (1 - P ^ 2).det) (hQ' : 0 ≤ (1 + Q).det) :
    torusWeight (decide (coverTwistSign (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).ker
        (orbitTorusTwistSign P) 0 = 1))
      (twistLabel ((AddSubgroup.finrank_eq_of_finiteIndex _).trans (by simp))
        (coverTwistSign (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).ker
          (orbitTorusTwistSign P))) =
      torusWeight (decide (orbitTorusTwistSign Q 0 = 1))
        (twistLabel (by simp) (orbitTorusTwistSign Q)) := by
  set ι := prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)
  set χ := prodIntAddMonoidHomEquiv (ZMod 2) (1, 0)
  have hι : ι ≠ 0 := fun h ↦ by simpa [ι] using DFunLike.congr_fun h (0, 1)
  have hχ₀ : χ ≠ 0 := fun h ↦ by simpa [χ] using DFunLike.congr_fun h (1, 0)
  have hχι : χ ≠ ι := fun h ↦ by simpa [χ, ι] using DFunLike.congr_fun h (1, 0)
  congr 1
  · -- The untwisted sign of the double cover is `sgn det (1 - P) * sgn det (1 + P)`.
    rw [coverTwistSign_ker_zero hι, orbitTorusTwistSign_prodIntAddMonoidHomEquiv_zero_one,
      ← orbitTorusTwistSign_sq_zero, orbitTorusTwistSign_zero (P ^ 2), orbitTorusTwistSign_zero Q,
      hQ]
  · -- The twist indices vanish: `χ` and `χ + ι` are nontrivial on the circle.
    refine Fin.ext ?_
    rw [val_twistLabel, val_twistLabel, twistIndex_coverTwistSign_ker (by simp) hι hχ₀ hχι,
      twistIndex_orbitTorusTwistSign, orbitTorusTwistSign_eq_one_of_apply_ne_zero _ (by simp [χ]),
      orbitTorusTwistSign_eq_one_of_apply_ne_zero _ (by simp [χ, ι])]
    simp [not_lt.2 hQ']

end Signs

/-- **The return map of an orbit of period two near a period doubling** has `det (1 + Q) > 0`:
if `P` has eigenvalue `-1`, so that `det (1 + P) = 1 + trace P + det P = 0`, then
`det (1 + P²) = (det P - 1)² + (trace P)² = 2 + 2 (det P)² > 0` (which is `4` when `P` has
determinant one), and `det (1 + Q) > 0` for every `Q` close to `P²`. -/
theorem eventually_det_one_add_pos_of_det_one_add_eq_zero
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : (1 + P).det = 0) :
    ∀ᶠ Q in 𝓝 (P ^ 2), 0 < (1 + Q).det := by
  have hpos : 0 < (1 + P ^ 2).det := by
    rw [Matrix.det_one_add_fin_two] at hP
    have h := Matrix.det_sq_sub_smul_one_fin_two P (-1)
    rw [neg_smul, one_smul, sub_neg_eq_add, add_comm] at h
    rw [h, show P.trace = -1 - P.det by linarith]
    nlinarith [sq_nonneg P.det]
  exact (continuous_const.add continuous_id).matrix_det.continuousAt.eventually (lt_mem_nhds hpos)

/-- **The return maps of the orbits of period two near a period doubling of a family** have
`det (1 + Q) > 0`. Let `φ s` be a family of maps of the plane, jointly `C¹` near `(t, x₀)`, such
that `φ t` fixes `x₀` and `D(φ t)_{x₀}` has eigenvalue `-1`. Then
`det (1 + D(φ s)_{φ s x} ∘ D(φ s)_x) > 0` for `(s, x)` near `(t, x₀)`: the map
`D(φ s)_{φ s x} ∘ D(φ s)_x` is close to `D(φ t)_{x₀}²`
(`TauCeti.eventually_det_one_add_pos_of_det_one_add_eq_zero`). -/
theorem eventually_det_one_add_fderiv_comp_fderiv_pos {φ : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ}
    {t : ℝ} {x₀ : Fin 2 → ℝ} (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x₀))
    (hx₀ : φ t x₀ = x₀) (hP : (1 + fderiv ℝ (φ t) x₀).det = 0) :
    ∀ᶠ y in 𝓝 (t, x₀), 0 < (1 + fderiv ℝ (φ y.1) (φ y.1 y.2) ∘L fderiv ℝ (φ y.1) y.2).det := by
  have hD : ContinuousAt (fun y : ℝ × (Fin 2 → ℝ) ↦ fderiv ℝ (φ y.1) y.2) (t, x₀) :=
    (hφ.fderiv_slice (m := 0) (by norm_num)).continuousAt
  have hc : ContinuousAt (fun y : ℝ × (Fin 2 → ℝ) ↦
      (1 + fderiv ℝ (φ y.1) (φ y.1 y.2) ∘L fderiv ℝ (φ y.1) y.2).det) (t, x₀) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (continuousAt_const.add
      ((hD.comp_of_eq (continuousAt_fst.prodMk hφ.continuousAt) (by simp [hx₀])).clm_comp hD))
  rw [ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix'] at hP
  have hpos : 0 < (1 + fderiv ℝ (φ t) (φ t x₀) ∘L fderiv ℝ (φ t) x₀).det := by
    rw [hx₀, ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix',
      ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix'_comp, ← sq]
    exact (eventually_det_one_add_pos_of_det_one_add_eq_zero hP).self_of_nhds
  exact hc.eventually (lt_mem_nhds hpos)

variable {ι G : Type*} [AddCommGroup G] {r : ι → ι → Prop} {cls : ι → G} {w : ι → ℕ → ℤ}
  {s : Set ι} {A : G} {ω : G →+ ℝ}

/-- **Period doubling of an orbit torus, in terms of the return maps.** Let `P₀`, `P₁` and `Q` be
`2 × 2` return maps with `det (1 - P₀) ≠ 0` and `det (1 + P₀) ≠ 0`, such that
`sgn det (1 - P₁) = sgn det (1 - P₀)` and `sgn det (1 + P₁) = -sgn det (1 + P₀)`, while
`sgn det (1 - Q) = sgn det (1 - P₀²)` and `det (1 + Q) ≥ 0`. Let `c`, `c'` and `d` be tori outside
`s` weighted by the labels that `P₀`, `P₁` and `Q` prescribe: `c'` of the class of `c` and `d` of
twice that class, compatible with each other and with the same compatibility with the candidates of
`s` as `c`. If the candidates have positive area `ω`, with finitely many of area at most `ω A`,
then replacing `c` by `c'` and `d` does not change the count in class `A`. -/
theorem configurationCount_insert_eq_insert_insert_of_sign_det {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {P₀ P₁ Q : Matrix (Fin 2) (Fin 2) R}
    (hsub : (1 - P₀).det ≠ 0) (hadd : (1 + P₀).det ≠ 0)
    (h₁ : SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det)
    (h₂ : SignType.sign (1 + P₁).det = -SignType.sign (1 + P₀).det)
    (hQ : SignType.sign (1 - Q).det = SignType.sign (1 - P₀ ^ 2).det) (hQ' : 0 ≤ (1 + Q).det)
    {c c' d : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s)
    (hr : r c' d ∧ r d c') (hcls' : cls c' = cls c) (hclsd : cls d = 2 • cls c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c)
    (hwc : w c = torusWeight (decide (orbitTorusTwistSign P₀ 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign P₀)))
    (hwc' : w c' = torusWeight (decide (orbitTorusTwistSign P₁ 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign P₁)))
    (hwd : w d = torusWeight (decide (orbitTorusTwistSign Q 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign Q)))
    (hpos : ∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c s) A =
      configurationCount r cls w (insert c' (insert d s)) A := by
  classical
  set ι₀ := prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)
  have hι₀ : ι₀ ≠ 0 := fun h ↦ by simpa [ι₀] using DFunLike.congr_fun h (0, 1)
  have ht := (forall_orbitTorusTwistSign_ne_zero_iff _).2 ⟨hsub, hadd⟩
  refine configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign (by simp)
    hc hc' hd hr hcls' hclsd hcomp' hcompd ht hι₀ hwc ?_ ?_ hpos hfin
  · rw [hwc', orbitTorusTwistSign_eq_update_neg h₁ h₂]
  · rw [hwd]
    exact (torusWeight_coverTwistSign_ker_orbitTorusTwistSign hQ hQ').symm

/-- **Period doubling of an orbit torus leaves the count unchanged.** Let `φ_τ` be a homotopy of
maps of the plane undergoing a period doubling on `U` (`ContinuousMap.Homotopy.IsPeriodDoubling`),
from the fixed point `p₀` of `φ₀`, with derivative `P₀`, to the fixed point `p₁` of `φ₁`, with
derivative `P₁`, and the orbit `{q, φ₁ q}` of period two of `φ₁`, with derivatives `D₁` at `q`
and `D₂` at `φ₁ q`, all nondegenerate as fixed points of the fourth iterates, and suppose that the
points `(τ, z)` of `[0, 1] × U` with `φ_τ⁴ z = z` form a compact set, every point of `U` fixed by
`φ₀⁴` is fixed by `φ₀²`, and every point of `U` fixed by `φ₁⁴` is fixed by `φ₁²`, as holds for
instance when no orbit of period four passes through `U` along the homotopy. Let `c`, `c'` and
`d` be tori outside `s` weighted by the labels that the return maps `P₀`, `P₁` and `D₂ D₁`
prescribe: `c'` of the class of `c` and `d` of twice that class, compatible with each other and with
the same compatibility with the candidates of `s` as `c`. If the candidates have positive area `ω`,
with finitely many of area at most `ω A`, then replacing `c` by `c'` and `d` does not change the
count in class `A`. -/
theorem configurationCount_insert_eq_insert_insert_of_isPeriodDoubling
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {Φ : φ₀.Homotopy φ₁} {U : Opens (Fin 2 → ℝ)}
    {p₀ p₁ q : Fin 2 → ℝ} (hΦ : Φ.IsPeriodDoubling U p₀ p₁ q)
    (hK : IsCompact {x : unitInterval × U |
      Φ (x.1, Φ (x.1, Φ (x.1, Φ (x.1, (x.2 : Fin 2 → ℝ))))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀ (φ₀ (φ₀ (φ₀ z))) = z → φ₀ (φ₀ z) = z)
    (h₁ : ∀ z ∈ U, φ₁ (φ₁ (φ₁ (φ₁ z))) = z → φ₁ (φ₁ z) = z)
    {P₀ P₁ D₁ D₂ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hD₁ : HasFDerivAt φ₁ D₁ q) (hD₂ : HasFDerivAt φ₁ D₂ (φ₁ q))
    (hP₀' : (1 - (P₀ ∘L P₀) ∘L (P₀ ∘L P₀)).det ≠ 0)
    (hP₁' : (1 - (P₁ ∘L P₁) ∘L (P₁ ∘L P₁)).det ≠ 0)
    (hD : (1 - (D₂ ∘L D₁) ∘L (D₂ ∘L D₁)).det ≠ 0)
    {c c' d : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s)
    (hr : r c' d ∧ r d c') (hcls' : cls c' = cls c) (hclsd : cls d = 2 • cls c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c)
    (hwc : w c = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwc' : w c' = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd : w d = torusWeight
      (decide (orbitTorusTwistSign
        (LinearMap.toMatrix' ((D₂ ∘L D₁ : (Fin 2 → ℝ) →L[ℝ] _) : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign
        (LinearMap.toMatrix' ((D₂ ∘L D₁ : (Fin 2 → ℝ) →L[ℝ] _) : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hpos : ∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c s) A =
      configurationCount r cls w (insert c' (insert d s)) A := by
  -- `det (1 + D₂ D₁) ≥ 0`, from the fixed-point index of the fourth iterates.
  have hD' := (hΦ.det_one_add_comp_pos hK h₀ h₁ hP₀ hP₁ hD₁ hD₂ hP₀' hP₁' hD).le
  -- The points are nondegenerate fixed points of the second iterates.
  replace hP₀' := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀'
  replace hP₁' := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁'
  replace hD := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hD
  -- The signs of the return maps, from the fixed-point index.
  have h₂ := hΦ.sign_det_one_add_eq_neg hP₀ hP₁ hD₁ hD₂ hP₀' hP₁' hD
  have h₃ := hΦ.sign_det_one_sub_comp_eq hP₀ hP₁ hD₁ hD₂ hP₀' hP₁' hD
  -- The torus of `p₀` is nondegenerate, since `det (1 - P₀) ≠ 0` and `det (1 + P₀) ≠ 0`.
  have hsub := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀'
  have hadd := ContinuousLinearMap.det_one_add_ne_zero_of_comp_self hP₀'
  have h₁ := hΦ.sign_det_one_sub_eq hP₀ hP₁ hsub
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
  -- Read the determinants and the weights through the matrices of the maps.
  simp only [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix',
    ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix', ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix'_comp] at h₁ h₂ h₃ hD' hsub hadd hwd
  rw [← sq] at h₃
  exact configurationCount_insert_eq_insert_insert_of_sign_det hsub hadd h₁ h₂ h₃ hD' hc hc' hd hr
    hcls' hclsd hcomp' hcompd hwc hwc' hwd hpos hfin


/-- **A flip of the return maps leaves the count unchanged.** Let `φ s` be a family of maps of the
plane, jointly `C³` near `(t, p t)`, with a `C³` branch of fixed points `φ s (p s) = p s`,
undergoing a flip at `t` (`TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`):
`P = D(φ t)_{p t}` has `P - 1` bijective, the kernel of `P + 1` is the line through `v` and its
range the kernel of `ψ`, `P a - a = D²(φ t)_{p t} (v, v)`, and

`κ = (ψ (D³(φ t)_{p t} (v, v, v)) - 3 ψ (D²(φ t)_{p t} (a, v))) · ψ (∂ₛ D(φ s)_{p s} v) ≠ 0`.

There is a neighbourhood `U` of `p t` such that, for `s₀` and `s₁` near `t` on the two sides of
the flip, `κ (s₀ - t) > 0 > κ (s₁ - t)`, the only point of `U` fixed by `φ s₀ ∘ φ s₀` is `p s₀`,
the points of `U` fixed by `φ s₁ ∘ φ s₁` are `p s₁` and an orbit `{q, φ s₁ q}` of period two, and
the following holds. Let `c`, `c'` and `d` be tori outside `s` weighted by the labels that the
return maps `D(φ s₀)_{p s₀}`, `D(φ s₁)_{p s₁}` and `D(φ s₁)_{φ s₁ q} ∘ D(φ s₁)_q` prescribe: `c'`
of the class of `c` and `d` of twice that class, compatible with each other and with the same
compatibility with the candidates of `s` as `c`. If the candidates have positive area `ω`, with
finitely many of area at most `ω A`, then replacing `c` by `c'` and `d` does not change the count
in class `A`.

Unlike `TauCeti.configurationCount_insert_eq_insert_insert_of_isPeriodDoubling`, the hypotheses
concern only the derivatives of the family at the flip point: no condition on the fourth iterates
and no sign or nondegeneracy of the return maps is assumed. -/
theorem exists_mem_nhds_eventually_configurationCount_insert_eq_insert_insert_of_flip
    {φ : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ} {p : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 3 (Function.uncurry φ) (t, p t)) (hp : ContDiffAt ℝ 3 p t)
    (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (h1 : Function.Bijective ((fderiv ℝ (φ t) (p t) - 1 : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) :
      (Fin 2 → ℝ) → Fin 2 → ℝ)) {v : Fin 2 → ℝ}
    (hker : LinearMap.ker ((fderiv ℝ (φ t) (p t) + 1 : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) :
      (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) = ℝ ∙ v)
    {ψ : StrongDual ℝ (Fin 2 → ℝ)}
    (hrange : LinearMap.range ((fderiv ℝ (φ t) (p t) + 1 : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) :
      (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) = LinearMap.ker (ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    {a : Fin 2 → ℝ} (ha : fderiv ℝ (φ t) (p t) a - a = fderiv ℝ (fderiv ℝ (φ t)) (p t) v v)
    (hκ : (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
      3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
        ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) ≠ 0) :
    ∃ U ∈ 𝓝 (p t), ∀ᶠ s₀ in 𝓝 t, ∀ᶠ s₁ in 𝓝 t,
      0 < (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s₀ - t) →
      (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s₁ - t) < 0 →
      {x ∈ U | φ s₀ (φ s₀ x) = x} = {p s₀} ∧
      ∃ q, φ s₁ q ≠ q ∧ {x ∈ U | φ s₁ (φ s₁ x) = x} = {p s₁, q, φ s₁ q} ∧
        ∀ c c' d : ι, c ∉ s → c' ∉ s → d ∉ s → r c' d ∧ r d c' → cls c' = cls c →
          cls d = 2 • cls c → (∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c) →
          (∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) →
          w c = torusWeight (decide (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ s₀) (p s₀) : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
            (twistLabel (by simp) (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ s₀) (p s₀) : (Fin 2 → ℝ) →ₗ[ℝ] _)))) →
          w c' = torusWeight (decide (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ s₁) (p s₁) : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
            (twistLabel (by simp) (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ s₁) (p s₁) : (Fin 2 → ℝ) →ₗ[ℝ] _)))) →
          w d = torusWeight (decide (orbitTorusTwistSign (LinearMap.toMatrix'
              ((fderiv ℝ (φ s₁) (φ s₁ q) ∘L fderiv ℝ (φ s₁) q : (Fin 2 → ℝ) →L[ℝ] _) :
                (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
            (twistLabel (by simp) (orbitTorusTwistSign (LinearMap.toMatrix'
              ((fderiv ℝ (φ s₁) (φ s₁ q) ∘L fderiv ℝ (φ s₁) q : (Fin 2 → ℝ) →L[ℝ] _) :
                (Fin 2 → ℝ) →ₗ[ℝ] _)))) →
          (∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e)) →
          {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite →
          configurationCount r cls w (insert c s) A =
            configurationCount r cls w (insert c' (insert d s)) A := by
  obtain ⟨U, hU, hconv, h⟩ :=
    exists_mem_nhds_eventually_sign_det_periodDoubling hφ hp hfix h1 hker hrange ha hκ
  -- `D(φ t)_{p t}` has eigenvalue `-1`, so the born orbit has `det (1 + Q) > 0` near `(t, p t)`.
  have hv : v ≠ 0 := by
    rintro rfl
    simp at hκ
  have hP : (1 + fderiv ℝ (φ t) (p t)).det = 0 := by
    rw [add_comm, ContinuousLinearMap.det]
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 (by rw [hker]; simpa using hv)
  obtain ⟨δ, hδ, hQδ⟩ := Metric.eventually_nhds_iff.1
    (eventually_det_one_add_fderiv_comp_fderiv_pos (hφ.of_le (by norm_num)) hfix.self_of_nhds hP)
  refine ⟨U, hU, ?_⟩
  filter_upwards [h] with s₀ hs₀
  filter_upwards [hs₀, hconv _ (Metric.ball_mem_nhds (p t) hδ), Metric.ball_mem_nhds t hδ]
    with s₁ hs₁ hball hst h₀ hlt
  obtain ⟨hset₀, q, hq, hset, hsub, hadd, h₁, h₂, h₃⟩ := hs₁ h₀ hlt
  refine ⟨hset₀, q, hq, hset,
    fun c c' d hc hc' hd hr hcls' hclsd hcomp' hcompd hwc hwc' hwd hpos hfin ↦ ?_⟩
  have hqU : q ∈ {x ∈ U | φ s₁ (φ s₁ x) = x} := by
    rw [hset]
    exact Or.inr (Or.inl rfl)
  have hQ := hQδ (show dist (s₁, q) (t, p t) < δ by
    rw [Prod.dist_eq]
    exact max_lt hst (hball hqU))
  -- Read the determinants and the weights through the matrices of the maps.
  simp only [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix',
    ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix', ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix'_comp] at h₁ h₂ h₃ hQ hsub hadd hwd
  rw [← sq] at h₃
  exact configurationCount_insert_eq_insert_insert_of_sign_det hsub hadd h₁ h₂ h₃ hQ.le hc hc' hd
    hr hcls' hclsd hcomp' hcompd hwc hwc' hwd hpos hfin

end TauCeti
