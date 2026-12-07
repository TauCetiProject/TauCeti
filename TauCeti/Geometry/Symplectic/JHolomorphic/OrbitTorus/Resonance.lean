/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.PeriodicPts.Resonance
public import TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight

import TauCeti.Topology.Algebra.Module.Determinant.LinearMap

/-!
# Resonant bifurcations of orbit tori

Let `φ` be an area-preserving map of a surface. A periodic orbit `γ` of `φ` with linearized return
map `P` gives an orbit torus `S¹ × γ` in `S¹ × Y_φ`, with the four-twist signs
`TauCeti.orbitTorusTwistSign P`: `+` on the two sign characters nontrivial on the circle `S¹`,
`sgn det (1 - P)` on the trivial character and `sgn det (1 + P)` on the character nontrivial on
`γ` only. These signs are all nonzero unless `P` has the eigenvalue `1` or `-1`
(`TauCeti.forall_orbitTorusTwistSign_ne_zero_iff`), so the torus of a fixed point stays
nondegenerate when its return map passes through another root of unity `e^(2π i k / n)`, `n ≥ 3`.
It is the `n`-fold cover of the torus that degenerates there. In the one-sided case, generic for
`n ≥ 5` and for one of the two generic cases with `n = 4`, an elliptic fixed point sheds a pair of
orbits of period `n`, the island chain of the resonance, whose tori lie in `n` times the class of
the torus of the fixed point. Taubes's count of embedded tori is invariant under this bifurcation
of covered tori. This file derives it from the fixed-point index of the plane return maps,
assuming, as for period doubling (`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.`
`PeriodDoubling`), the finite-dimensional reduction that identifies the tori near the bifurcation
with these fixed points (not formalized here): the weights of the tori are hypotheses, required to
be the labels that the return maps prescribe.

Along a homotopy `φ_τ` of plane maps undergoing a resonant bifurcation of order `n ≥ 2`
(`ContinuousMap.Homotopy.IsResonantBifurcation`), a fixed point `p₀` of `φ₀` with return map `P₀`
becomes a fixed point `p₁` of `φ₁` with return map `P₁`, and two orbits of period `n` appear,
through `q` and `q'`, with return maps `Q` and `Q'`, the derivatives of `φ₁^[n]` at `q` and `q'`.
The fixed-point index gives `sgn det (1 - P₁) = sgn det (1 - P₀)` and
`sgn det (1 - Q') = -sgn det (1 - Q)` (`TauCeti.Dynamics.PeriodicPts.Resonance`). Therefore, if
moreover the fixed point does not pass through the eigenvalue `-1` and `det (1 + Q)` and
`det (1 + Q')` have the same sign,

* the torus of `p₁` has the label of the torus of `p₀`;
* the tori of the two orbits have the same twist index and opposite untwisted signs, so their local
  series are mutually inverse (`TauCeti.torusWeightSeries_mul_not`).

The second condition holds close to the bifurcation, where `Q` and `Q'` are close to `P ^ n` for a
return map `P` of determinant one at which `P ^ n` has the eigenvalue `1`, and then
`det (1 + P ^ n) = 2 + trace (P ^ n) = 4`, so that both tori have twist index `0`. Together, the
weighted count is unchanged when the torus of `p₀` is replaced by the tori of `p₁`, `q` and `q'`,
all with the labels that their return maps prescribe
(`TauCeti.configurationCount_insert_eq_insert_insert_insert_of_isResonantBifurcation`). For
instance an elliptic fixed point, of local series `1 / (1 - t)`, stays elliptic and sheds an
elliptic orbit of period `n`, of series `1 / (1 - tⁿ)` in the class of the torus of the fixed
point, and a positive hyperbolic one, of series `1 - tⁿ` in that class: their product is `1`.
Read backwards, the same statement covers a pair of orbits of period `n` dying into a fixed point.
The generic resonance with `n = 3` and the transcritical case with `n = 4`, in which orbits of
period `n` pass through the fixed point from one side to the other, are not of this form
(`ContinuousMap.Homotopy.IsResonantBifurcation` requires `p₀` to be the only fixed point of
`φ₀^[n]` in `U`) and are not treated here.

As in `TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the labels here are those that
the signs of `det (1 ∓ P)` prescribe; that these are the determinant signs of the twisted normal
operators of the orbit tori is a separate comparison.

## Main results

* `TauCeti.orbitTorusTwistSign_eq_of_sign_det_eq`: tori whose return maps have the same signs of
  `det (1 ∓ P)` have the same signs.
* `TauCeti.torusWeight_orbitTorusTwistSign_eq_not`: tori whose return maps have opposite signs of
  `det (1 - Q)` and the same sign of `det (1 + Q)` have opposite untwisted signs and the same twist
  index.
* `TauCeti.configurationCount_insert_eq_insert_insert_insert_of_isResonantBifurcation`: invariance
  of the count under the resonant bifurcation of an orbit torus.

## References

* K. R. Meyer, *Generic bifurcation of periodic points*, Trans. Amer. Math. Soc. 149 (1970),
  95–107.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158.
-/

public section

open Function Matrix Topology TopologicalSpace

namespace TauCeti

section Signs

variable {R : Type*} [CommRing R] [LinearOrder R] {P P' Q Q' : Matrix (Fin 2) (Fin 2) R}

/-- **Orbit tori with the same signs of `det (1 ∓ P)`** have the same four-twist signs. -/
theorem orbitTorusTwistSign_eq_of_sign_det_eq
    (h₁ : SignType.sign (1 - P').det = SignType.sign (1 - P).det)
    (h₂ : SignType.sign (1 + P').det = SignType.sign (1 + P).det) :
    orbitTorusTwistSign P' = orbitTorusTwistSign P := by
  funext χ
  simp only [orbitTorusTwistSign_def, h₁, h₂]

/-- **The weights of a pair of orbit tori born together.** If `sgn det (1 - Q') = -sgn det (1 - Q)`
with `det (1 - Q) ≠ 0`, and `det (1 + Q)` and `det (1 + Q')` have the same sign, then the tori
with the signs that `Q` and `Q'` prescribe have opposite untwisted signs and the same twist index:
the weight of the second is `w_(!σ, j)` when that of the first is `w_(σ, j)`. -/
theorem torusWeight_orbitTorusTwistSign_eq_not
    (hQ : (1 - Q).det ≠ 0) (h₁ : SignType.sign (1 - Q').det = -SignType.sign (1 - Q).det)
    (h₂ : SignType.sign (1 + Q').det = SignType.sign (1 + Q).det) :
    torusWeight (decide (orbitTorusTwistSign Q' 0 = 1))
        (twistLabel (by simp) (orbitTorusTwistSign Q')) =
      torusWeight (!decide (orbitTorusTwistSign Q 0 = 1))
        (twistLabel (by simp) (orbitTorusTwistSign Q)) := by
  have hlt : (1 + Q').det < 0 ↔ (1 + Q).det < 0 := by
    rw [← sign_eq_neg_one_iff, ← sign_eq_neg_one_iff, h₂]
  rw [twistLabel_orbitTorusTwistSign, twistLabel_orbitTorusTwistSign, orbitTorusTwistSign_zero,
    orbitTorusTwistSign_zero, h₁, if_congr hlt rfl rfl]
  congr 1
  -- The untwisted sign of `Q` is `±1`.
  rcases (sign_ne_zero.2 hQ).lt_or_gt with h | h <;>
    generalize SignType.sign (1 - Q).det = x at h ⊢ <;> revert x <;> decide

end Signs

variable {ι G : Type*} [AddCommGroup G] {r : ι → ι → Prop} {cls : ι → G} {w : ι → ℕ → ℤ}
  {s : Set ι} {A : G} {ω : G →+ ℝ}

/-- **A resonant bifurcation of an orbit torus leaves the count unchanged.** Let `φ_τ` be a
homotopy of maps of the plane undergoing a resonant bifurcation of order `n` on `U`
(`ContinuousMap.Homotopy.IsResonantBifurcation`), from the fixed point `p₀` of `φ₀`, with derivative
`P₀`, to the fixed point `p₁` of `φ₁`, with derivative `P₁`, and the orbits through `q` and `q'` of
period `n` of `φ₁`, along which `φ₁` is differentiable, with return maps `Q` and `Q'` the
derivatives of `φ₁^[n]` at `q` and `q'`, all nondegenerate as fixed points of the `n`-th iterates.
Suppose that `det (1 + P₁)` has the sign of `det (1 + P₀)`, and `det (1 + Q')` that of
`det (1 + Q)`, as holds close to the bifurcation. Let `c`, `c'`, `d` and `d'` be tori outside `s`
weighted by the labels that the return maps `P₀`, `P₁`, `Q` and `Q'` prescribe: `c'` of the class
of `c`, and `d` and `d'` of `n` times that class, compatible with each other and with `c'`, and
with the same compatibility with the candidates of `s` as `c`. If the candidates have positive
area `ω`, with finitely many of area at most `ω A`, then replacing `c` by `c'`, `d` and `d'` does
not change the count in class `A`. -/
theorem configurationCount_insert_eq_insert_insert_insert_of_isResonantBifurcation
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {Φ : φ₀.Homotopy φ₁} {U : Opens (Fin 2 → ℝ)} {n : ℕ}
    {p₀ p₁ q q' : Fin 2 → ℝ} (hΦ : Φ.IsResonantBifurcation U n p₀ p₁ q q')
    {P₀ P₁ Q Q' : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hdq : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hdq' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ^ n).det ≠ 0) (hP₁' : (1 - P₁ ^ n).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) (hP : SignType.sign (1 + P₁).det = SignType.sign (1 + P₀).det)
    (hQQ : SignType.sign (1 + Q').det = SignType.sign (1 + Q).det)
    {c c' d d' : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s) (hd' : d' ∉ s)
    (hr : r c' d ∧ r d c') (hr' : r c' d' ∧ r d' c') (hrd : r d d' ∧ r d' d)
    (hcls' : cls c' = cls c) (hclsd : cls d = n • cls c) (hclsd' : cls d' = n • cls c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c)
    (hcompd' : ∀ e ∈ s, r d' e ∧ r e d' ↔ r c e ∧ r e c)
    (hwc : w c = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwc' : w c' = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd : w d = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd' : w d' = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q' : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q' : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hpos : ∀ e ∈ insert c (insert c' (insert d (insert d' s))), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d (insert d' s))) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c s) A =
      configurationCount r cls w (insert c' (insert d (insert d' s))) A := by
  -- The signs of the return maps, from the fixed-point index.
  have hQs := hΦ.sign_det_one_sub_eq_neg hP₀ hP₁ hQ hQ' hdq hdq' hP₀' hP₁' hQd hQd'
  have hPs := hΦ.sign_det_one_sub_eq hP₀ hP₁
    (ne_zero_of_dvd_ne_zero hP₀' (P₀.det_one_sub_dvd_det_one_sub_pow n))
    (ne_zero_of_dvd_ne_zero hP₁' (P₁.det_one_sub_dvd_det_one_sub_pow n))
  -- Read the determinants through the matrices of the maps.
  simp only [← LinearMap.det_toMatrix', ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_one, map_sub, map_add,
    LinearMap.toMatrix'_one] at hQs hPs hP hQQ hQd
  -- The tori of the two orbits have opposite untwisted signs and the same twist index.
  rw [torusWeight_orbitTorusTwistSign_eq_not hQd hQs hQQ] at hwd'
  -- The torus of the fixed point keeps its label.
  rw [orbitTorusTwistSign_eq_of_sign_det_eq hPs hP] at hwc'
  -- The class of `n` copies of `c` has `n ≥ 2` times its positive area, so `d` and `d'` differ from
  -- `c'`.
  have hne {e : ι} (he : e ∈ insert c (insert c' (insert d (insert d' s))))
      (hcls : cls e = n • cls c) : e ≠ c' := by
    rintro rfl
    have h₀ := hpos c (Set.mem_insert c _)
    have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast hΦ.two_le
    have h := congrArg ω (hcls'.symm.trans hcls)
    rw [map_nsmul, nsmul_eq_mul] at h
    nlinarith
  have hdc' := hne (by simp) hclsd
  have hd'c' := hne (by simp) hclsd'
  have hsub : insert c (insert c' s) ⊆ insert c (insert c' (insert d (insert d' s))) := by
    intro e
    simp only [Set.mem_insert_iff]
    tauto
  rw [show insert c' (insert d (insert d' s)) = insert d (insert d' (insert c' s)) by
      ext e; simp only [Set.mem_insert_iff]; tauto,
    configurationCount_insert_insert_of_eq_torusWeight_not (ω := ω) (by simp [hd, hdc'])
      (by simp [hd', hd'c']) hrd (hclsd'.trans hclsd.symm) ?_ hwd hwd' ?_ ?_]
  · exact configurationCount_insert_eq_insert_of_eq_torusWeight hc hc' hcls' hcomp' hwc hwc'
      (fun e he ↦ hpos e (hsub he)) (hfin.subset fun e he ↦ ⟨hsub he.1, he.2⟩)
  · intro e he
    rcases he with rfl | he
    · exact ⟨fun _ ↦ ⟨hr.2, hr.1⟩, fun _ ↦ ⟨hr'.2, hr'.1⟩⟩
    · rw [hcompd e he, hcompd' e he]
  · intro e he
    refine hpos e ?_
    simp only [Set.mem_insert_iff] at he ⊢
    tauto
  · refine hfin.subset fun e he ↦ ⟨?_, he.2⟩
    have := he.1
    simp only [Set.mem_insert_iff] at this ⊢
    tauto

end TauCeti
