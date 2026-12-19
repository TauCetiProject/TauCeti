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
The fixed-point index of `φ_τ^[n]` gives `sgn det (1 - P₁) = sgn det (1 - P₀)` and
`sgn det (1 - Q') = -sgn det (1 - Q)` (`TauCeti.Dynamics.PeriodicPts.Resonance`). The signs of
`det (1 + P)` and `det (1 + Q)` come from the iterates that count the double covers of the tori:
if the fixed points of `φ_τ^[2 n]` form a compact set along the homotopy and, at both ends, every
point of `U` fixed by `φ_τ^[2 n]` is fixed by `φ_τ^[n]`, the index of `φ_τ^[2 n]` gives
`sgn det (1 + Q') = sgn det (1 + Q)`, and `sgn det (1 + P₁) = sgn det (1 + P₀)`: for `n ≥ 3` from
the index of `φ_τ^[2]`, and for `n = 2` from the index of `φ_τ^[n]`, since
`det (1 - P ^ 2) = det (1 - P) det (1 + P)`. Therefore

* the torus of `p₁` has the label of the torus of `p₀`;
* the tori of the two orbits have the same twist index and opposite untwisted signs, so their local
  series are mutually inverse (`TauCeti.torusWeightSeries_mul_not`).

Together, the weighted count is unchanged when the torus of `p₀` is replaced by the tori of `p₁`,
`q` and `q'`, all with the labels that their return maps prescribe
(`TauCeti.configurationCount_insert_eq_insert_insert_insert_of_isResonantBifurcation`). The
counting step only uses these four sign relations
(`TauCeti.configurationCount_insert_eq_insert_insert_insert_of_sign_det`).

**Near the resonance.** The twisted signs need no information on the `2 n`-th iterates close to
the bifurcation. There `P₀` and `P₁` are close to a return map `P` of determinant one whose power
`P ^ n` has the eigenvalue `1`, and `Q` and `Q'` are close to `P ^ n`. Such a `P` has
`|trace P| ≤ 2`, since a hyperbolic map has no power with eigenvalue `1`
(`Matrix.abs_trace_le_two_of_det_one_sub_pow_eq_zero`), so `det (1 + P) = 2 + trace P ≥ 0`, and
`det (1 + P) > 0` unless `P` has the eigenvalue `-1`; then `det (1 + ·) > 0` near `P`
(`TauCeti.eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero`). Moreover
`det (1 + P ^ n) = 2 + trace (P ^ n) = 4`, so `det (1 + ·) > 0` near `P ^ n`
(`TauCeti.eventually_nhds_pow_det_one_add_pos`), and both orbit tori have twist index `0`. When
the four return maps have `det (1 + ·) > 0`, the count is unchanged with no hypothesis on the
`2 n`-th iterates (`TauCeti.configurationCount_insert_eq_insert_insert_insert_of_det_one_add_pos`).
For instance an elliptic fixed point, of local series `1 / (1 - t)`, stays elliptic and sheds an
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

* `TauCeti.configurationCount_insert_eq_insert_insert_insert_of_sign_det`: invariance of the count
  when the return maps have the sign relations of a resonant bifurcation.
* `TauCeti.configurationCount_insert_eq_insert_insert_insert_of_isResonantBifurcation`: invariance
  of the count under the resonant bifurcation of an orbit torus.
* `TauCeti.eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero`,
  `TauCeti.eventually_nhds_pow_det_one_add_pos`: near a resonant return map `P` and near its power
  `P ^ n`, `det (1 + ·) > 0`.
* `TauCeti.configurationCount_insert_eq_insert_insert_insert_of_det_one_add_pos`: invariance of
  the count under a resonant bifurcation whose return maps have `det (1 + ·) > 0`, with no
  hypothesis on the `2 n`-th iterates.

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

variable {ι G : Type*} [AddCommGroup G] {r : ι → ι → Prop} {cls : ι → G} {w : ι → ℕ → ℤ}
  {s : Set ι} {A : G} {ω : G →+ ℝ}

/-- **A resonant bifurcation of an orbit torus, in terms of the return maps.** Let `P₀`, `P₁`, `Q`
and `Q'` be `2 × 2` return maps with `det (1 - Q) ≠ 0`, such that the fixed point keeps both signs,
`sgn det (1 ∓ P₁) = sgn det (1 ∓ P₀)`, while the two orbits have opposite untwisted signs,
`sgn det (1 - Q') = -sgn det (1 - Q)`, and the same twisted sign,
`sgn det (1 + Q') = sgn det (1 + Q)`. Let `c`, `c'`, `d` and `d'` be tori outside `s` weighted by
the labels that `P₀`, `P₁`, `Q` and `Q'` prescribe: `c'` of the class of `c`, and `d` and `d'` of
`n ≠ 1` times that class, compatible with each other and with `c'`, and with the same
compatibility with the candidates of `s` as `c`. If the candidates have positive area `ω`, with
finitely many of area at most `ω A`, then replacing `c` by `c'`, `d` and `d'` does not change the
count in class `A`: the torus of the fixed point keeps its label, and the local series of the two
orbit tori are mutually inverse (`TauCeti.torusWeightSeries_mul_not`). -/
theorem configurationCount_insert_eq_insert_insert_insert_of_sign_det {R : Type*} [CommRing R]
    [LinearOrder R] {P₀ P₁ Q Q' : Matrix (Fin 2) (Fin 2) R} {n : ℕ}
    (hn : n ≠ 1) (hQ : (1 - Q).det ≠ 0)
    (hP₁ : SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det)
    (hP₂ : SignType.sign (1 + P₁).det = SignType.sign (1 + P₀).det)
    (hQ₁ : SignType.sign (1 - Q').det = -SignType.sign (1 - Q).det)
    (hQ₂ : SignType.sign (1 + Q').det = SignType.sign (1 + Q).det)
    {c c' d d' : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s) (hd' : d' ∉ s)
    (hr : r c' d ∧ r d c') (hr' : r c' d' ∧ r d' c') (hrd : r d d' ∧ r d' d)
    (hcls' : cls c' = cls c) (hclsd : cls d = n • cls c) (hclsd' : cls d' = n • cls c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c)
    (hcompd' : ∀ e ∈ s, r d' e ∧ r e d' ↔ r c e ∧ r e c)
    (hwc : w c = torusWeight (decide (orbitTorusTwistSign P₀ 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign P₀)))
    (hwc' : w c' = torusWeight (decide (orbitTorusTwistSign P₁ 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign P₁)))
    (hwd : w d = torusWeight (decide (orbitTorusTwistSign Q 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign Q)))
    (hwd' : w d' = torusWeight (decide (orbitTorusTwistSign Q' 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign Q')))
    (hpos : ∀ e ∈ insert c (insert c' (insert d (insert d' s))), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d (insert d' s))) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c s) A =
      configurationCount r cls w (insert c' (insert d (insert d' s))) A := by
  -- The tori of the two orbits have opposite untwisted signs and the same twist index.
  rw [torusWeight_orbitTorusTwistSign_eq_not hQ hQ₁ hQ₂] at hwd'
  -- The torus of the fixed point keeps its label.
  rw [orbitTorusTwistSign_eq_of_sign_det_eq hP₁ hP₂] at hwc'
  -- The class of `n ≠ 1` copies of `c` has `n` times its positive area, so `d` and `d'` differ from
  -- `c'`.
  have hne {e : ι} (he : e ∈ insert c (insert c' (insert d (insert d' s))))
      (hcls : cls e = n • cls c) : e ≠ c' := by
    rintro rfl
    have h₀ := hpos c (Set.mem_insert c _)
    have h := congrArg ω (hcls'.symm.trans hcls)
    rw [map_nsmul, nsmul_eq_mul] at h
    have h₁ : (n : ℝ) = 1 := mul_right_cancel₀ h₀.ne' (by rw [one_mul]; exact h.symm)
    exact hn (by exact_mod_cast h₁)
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

/-- `TauCeti.configurationCount_insert_eq_insert_insert_insert_of_sign_det` for return maps of the
plane given as continuous linear maps, with weights read through their matrices. -/
private theorem configurationCount_insert_eq_insert_insert_insert_of_sign_det_clm
    {P₀ P₁ Q Q' : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} {n : ℕ} (hn : n ≠ 1) (hQ : (1 - Q).det ≠ 0)
    (hP₁ : SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det)
    (hP₂ : SignType.sign (1 + P₁).det = SignType.sign (1 + P₀).det)
    (hQ₁ : SignType.sign (1 - Q').det = -SignType.sign (1 - Q).det)
    (hQ₂ : SignType.sign (1 + Q').det = SignType.sign (1 + Q).det)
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
  -- Read the determinants through the matrices of the maps.
  simp only [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix',
    ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix'] at hQ hP₁ hP₂ hQ₁ hQ₂
  exact configurationCount_insert_eq_insert_insert_insert_of_sign_det hn hQ hP₁ hP₂ hQ₁ hQ₂
    hc hc' hd hd' hr hr' hrd hcls' hclsd hclsd' hcomp' hcompd hcompd' hwc hwc' hwd hwd' hpos hfin

open ContinuousLinearMap in
/-- **A resonant bifurcation of an orbit torus leaves the count unchanged.** Let `φ_τ` be a
homotopy of maps of the plane undergoing a resonant bifurcation of order `n` on `U`
(`ContinuousMap.Homotopy.IsResonantBifurcation`), from the fixed point `p₀` of `φ₀`, with derivative
`P₀`, to the fixed point `p₁` of `φ₁`, with derivative `P₁`, and the orbits through `q` and `q'` of
period `n` of `φ₁`, along which `φ₁` is differentiable, with return maps `Q` and `Q'` the
derivatives of `φ₁^[n]` at `q` and `q'`.
Suppose that the points `(τ, z)` of `[0, 1] × U` with `φ_τ^[2 n] z = z` form a
compact set, and that at both ends every point of `U` fixed by `φ_τ^[2 n]` is fixed by `φ_τ^[n]`
(no point of `U` has a least period dividing `2 n` but not `n`), with all these points
nondegenerate as fixed points of the `2 n`-th iterates, the double covers of the tori. Let `c`,
`c'`, `d` and `d'` be tori outside `s` weighted by the labels that the return
maps `P₀`, `P₁`, `Q` and `Q'` prescribe: `c'` of the class of `c`, and `d` and `d'` of `n` times
that class, compatible with each other and with `c'`, and with the same compatibility with the
candidates of `s` as `c`. If the candidates have positive
area `ω`, with finitely many of area at most `ω A`, then replacing `c` by `c'`, `d` and `d'` does
not change the count in class `A`. -/
theorem configurationCount_insert_eq_insert_insert_insert_of_isResonantBifurcation
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {Φ : φ₀.Homotopy φ₁} {U : Opens (Fin 2 → ℝ)} {n : ℕ}
    {p₀ p₁ q q' : Fin 2 → ℝ} (hΦ : Φ.IsResonantBifurcation U n p₀ p₁ q q')
    {P₀ P₁ Q Q' : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hdq : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hdq' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hK : IsCompact {p : unitInterval × U | (fun z ↦ Φ (p.1, z))^[2 * n] p.2 = p.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * n] z = z → φ₀^[n] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * n] z = z → φ₁^[n] z = z)
    (hP₀' : (1 - (P₀ ^ n) ∘L (P₀ ^ n)).det ≠ 0) (hP₁' : (1 - (P₁ ^ n) ∘L (P₁ ^ n)).det ≠ 0)
    (hQd : (1 - Q ∘L Q).det ≠ 0) (hQd' : (1 - Q' ∘L Q').det ≠ 0)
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
  -- The fixed points are nondegenerate for the second iterates.
  have hP₀₂ := ne_zero_of_dvd_ne_zero hP₀' (P₀.det_one_sub_comp_self_dvd_det_one_sub_pow_comp_pow n)
  have hP₁₂ := ne_zero_of_dvd_ne_zero hP₁' (P₁.det_one_sub_comp_self_dvd_det_one_sub_pow_comp_pow n)
  -- The signs of the return maps, from the fixed-point index of the iterates.
  have hQs := hΦ.sign_det_one_sub_eq_neg hP₀ hP₁ hQ hQ' hdq hdq'
    (det_one_sub_ne_zero_of_comp_self hP₀') (det_one_sub_ne_zero_of_comp_self hP₁')
    (det_one_sub_ne_zero_of_comp_self hQd) (det_one_sub_ne_zero_of_comp_self hQd')
  have hPs := hΦ.sign_det_one_sub_eq hP₀ hP₁ (det_one_sub_ne_zero_of_comp_self hP₀₂)
    (det_one_sub_ne_zero_of_comp_self hP₁₂)
  have hQd₁ := det_one_sub_ne_zero_of_comp_self hQd
  have hP := hΦ.sign_det_one_add_eq hK h₀ h₁ hP₀ hP₁ hQ hQ' hdq hdq' hP₀₂ hP₁₂ hQd₁
    (det_one_sub_ne_zero_of_comp_self hQd')
  have hQQ := hΦ.sign_det_one_add_eq_sign_det_one_add hK h₀ h₁ hP₀ hP₁ hQ hQ' hdq hdq' hP₀' hP₁'
    hQd hQd'
  exact configurationCount_insert_eq_insert_insert_insert_of_sign_det_clm
    (by have := hΦ.two_le; omega) hQd₁ hPs hP hQs hQQ hc hc' hd hd' hr hr' hrd hcls' hclsd hclsd'
    hcomp' hcompd hcompd' hwc hwc' hwd hwd' hpos hfin

/-! ### Near the resonance

The return maps at a resonant bifurcation of an area-preserving map are close to the return map
`P` of determinant one at the bifurcation, whose `n`-th power has the eigenvalue `1`. Unless `P`
has the eigenvalue `-1`, the maps close to `P` and to `Pⁿ` have `det (1 + ·) > 0`, so that the
twisted signs of the tori involved are all positive and the index of the `2 n`-th iterates is not
needed. -/

/-- **`det (1 + M) > 0` near a resonance.** Let `P` be a linear map of the plane of determinant
one with `det (1 - Pⁿ) = 0` for some `n ≠ 0`, such as the return map of a fixed point of an
area-preserving map whose rotation is a multiple of `2π / n`. Then `|trace P| ≤ 2`
(`Matrix.abs_trace_le_two_of_det_one_sub_pow_eq_zero`), so `det (1 + P) = 2 + trace P ≥ 0`, and
if `-1` is not an eigenvalue of `P`, then `det (1 + M) > 0` for every `M` close to `P`. -/
theorem eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero
    {P : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hdet : P.det = 1) {n : ℕ} (hn : n ≠ 0)
    (hPn : (1 - P ^ n).det = 0) (hP : (1 + P).det ≠ 0) : ∀ᶠ M in 𝓝 P, 0 < (1 + M).det := by
  set B := LinearMap.toMatrix' (P : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)
  have hB : B.det = 1 := by rwa [LinearMap.det_toMatrix']
  have hBn : (1 - B ^ n).det = 0 := by
    have hpow : LinearMap.toMatrix' ((P : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) ^ n) = B ^ n :=
      map_pow LinearMap.toMatrixAlgEquiv' _ n
    rwa [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix',
      ContinuousLinearMap.toLinearMap_pow, hpow] at hPn
  have hpos : 0 < (1 + P).det := by
    refine lt_of_le_of_ne ?_ hP.symm
    rw [ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix']
    exact det_one_add_nonneg_of_det_one_sub_pow_eq_zero hB hn hBn
  exact (ContinuousLinearMap.continuous_det.comp (continuous_const.add continuous_id)).continuousAt
    |>.eventually (lt_mem_nhds hpos)

/-- **`det (1 + M) > 0` near the `n`-th power at a resonance.** Let `P` be a linear map of the
plane of determinant one with `det (1 - Pⁿ) = 0`. Then `Pⁿ` has determinant one and the eigenvalue
`1`, so `trace Pⁿ = 2` and `det (1 + Pⁿ) = 4`, and `det (1 + M) > 0` for every `M` close to `Pⁿ`,
such as the return maps of the orbits of period `n` born at a resonant bifurcation. -/
theorem eventually_nhds_pow_det_one_add_pos {P : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hdet : P.det = 1)
    {n : ℕ} (hPn : (1 - P ^ n).det = 0) : ∀ᶠ M in 𝓝 (P ^ n), 0 < (1 + M).det := by
  set B := LinearMap.toMatrix' ((P ^ n : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ)
  have hB : B.det = 1 := by
    rw [LinearMap.det_toMatrix', ContinuousLinearMap.toLinearMap_pow, map_pow]
    simpa using congrArg (· ^ n) hdet
  have hpos : 0 < (1 + P ^ n).det := by
    rw [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix'] at hPn
    rw [ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix',
      det_one_add_eq_four_of_det_one_sub_eq_zero hB hPn]
    norm_num
  exact (ContinuousLinearMap.continuous_det.comp (continuous_const.add continuous_id)).continuousAt
    |>.eventually (lt_mem_nhds hpos)

/-- **A resonant bifurcation of an orbit torus near the resonance leaves the count unchanged.** Let
`φ_τ` be a homotopy of maps of the plane undergoing a resonant bifurcation of order `n` on `U`
(`ContinuousMap.Homotopy.IsResonantBifurcation`), from the fixed point `p₀` of `φ₀`, with derivative
`P₀`, to the fixed point `p₁` of `φ₁`, with derivative `P₁`, and the orbits through `q` and `q'` of
period `n` of `φ₁`, along which `φ₁` is differentiable, with return maps `Q` and `Q'` the
derivatives of `φ₁^[n]` at `q` and `q'`, nondegenerate as fixed points of the `n`-th iterates.
Suppose that `det (1 + ·)` is positive at `P₀`, `P₁`, `Q` and `Q'`, as holds when `P₀` and `P₁`
are close to a map `P` of determinant one with `det (1 - Pⁿ) = 0` and without the eigenvalue `-1`
(`TauCeti.eventually_det_one_add_pos_of_det_one_sub_pow_eq_zero`), and `Q` and `Q'` are close to
`Pⁿ` (`TauCeti.eventually_nhds_pow_det_one_add_pos`). Let `c`, `c'`, `d` and `d'` be tori outside
`s` weighted by the labels that the return maps `P₀`, `P₁`, `Q` and `Q'` prescribe: `c'` of the
class of `c`, and `d` and `d'` of `n` times that class, compatible with each other and with `c'`,
and with the same compatibility with the candidates of `s` as `c`. If the candidates have positive
area `ω`, with finitely many of area at most `ω A`, then replacing `c` by `c'`, `d` and `d'` does
not change the count in class `A`. Unlike
`TauCeti.configurationCount_insert_eq_insert_insert_insert_of_isResonantBifurcation`, this needs no
hypothesis on the fixed points of the `2 n`-th iterates: the twisted signs are all positive, so the
tori of the two orbits both have twist index `0`. -/
theorem configurationCount_insert_eq_insert_insert_insert_of_det_one_add_pos
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {Φ : φ₀.Homotopy φ₁} {U : Opens (Fin 2 → ℝ)} {n : ℕ}
    {p₀ p₁ q q' : Fin 2 → ℝ} (hΦ : Φ.IsResonantBifurcation U n p₀ p₁ q q')
    {P₀ P₁ Q Q' : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hQ : HasFDerivAt φ₁^[n] Q q) (hQ' : HasFDerivAt φ₁^[n] Q' q')
    (hdq : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q)) (hdq' : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q'))
    (hP₀' : (1 - P₀ ^ n).det ≠ 0) (hP₁' : (1 - P₁ ^ n).det ≠ 0) (hQd : (1 - Q).det ≠ 0)
    (hQd' : (1 - Q').det ≠ 0) (hP₀pos : 0 < (1 + P₀).det) (hP₁pos : 0 < (1 + P₁).det)
    (hQpos : 0 < (1 + Q).det) (hQ'pos : 0 < (1 + Q').det)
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
  -- The signs of `det (1 - ·)`, from the fixed-point index of the `n`-th iterates and of the maps.
  have hQs := hΦ.sign_det_one_sub_eq_neg hP₀ hP₁ hQ hQ' hdq hdq' hP₀' hP₁' hQd hQd'
  have hPs := hΦ.sign_det_one_sub_eq hP₀ hP₁
    (ne_zero_of_dvd_ne_zero hP₀' (P₀.det_one_sub_dvd_det_one_sub_pow n))
    (ne_zero_of_dvd_ne_zero hP₁' (P₁.det_one_sub_dvd_det_one_sub_pow n))
  exact configurationCount_insert_eq_insert_insert_insert_of_sign_det_clm
    (by have := hΦ.two_le; omega) hQd hPs (by rw [sign_pos hP₀pos, sign_pos hP₁pos]) hQs
    (by rw [sign_pos hQpos, sign_pos hQ'pos]) hc hc' hd hd' hr hr' hrd hcls' hclsd hclsd' hcomp'
    hcompd hcompd' hwc hwc' hwd hwd' hpos hfin

end TauCeti
