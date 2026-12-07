/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Instances.Sign

/-!
# Signs prescribed by deformations and complex-linear return maps

The signs `TauCeti.orbitTorusTwistSign P χ` prescribed by a return map `P` on the sign characters
of an orbit torus are `+` or the signs of `det (1 - P)` and `det (1 + P)`. This file records two
facts about them used to compare them with the determinant signs of the twisted normal operators.

* **Deformations.** Along a continuous family of return maps on a preconnected set, along which
  a prescribed sign never vanishes, that sign is constant, since `det (1 ∓ P)` keeps its sign.
* **Complex-linear return maps.** A real-linear map of `ℂ` commuting with multiplication by `i`
  is multiplication by a complex number `λ`, so `det (1 ∓ P ^ n) = |1 ∓ λ ^ n|² ≥ 0` and its
  prescribed signs are never `-1`.

## Main results

* `TauCeti.orbitTorusTwistSign_eq_of_forall_ne_zero`: the prescribed signs are constant along
  continuous nondegenerate families of return maps.
* `TauCeti.orbitTorusTwistSign_ne_neg_one_of_commute`: a complex-linear return map prescribes no
  negative sign.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, *Gromov invariants and symplectic maps*, Math. Ann. 314 (1999),
  127--158, Lemma 3.2 (the signs of `det (1 ∓ P)`).
-/

public section

open Complex

namespace TauCeti

/-- **The signs prescribed by a return map are constant along nondegenerate families.** If `M` is
a family of `2 × 2` matrices, continuous on a preconnected set `s`, along which the sign
`TauCeti.orbitTorusTwistSign (M t) χ` never vanishes, then it takes the same value at any two
points of `s`: `det (1 ∓ M t)` keeps its sign
(`IsPreconnected.sign_eq_of_continuousOn`). -/
theorem orbitTorusTwistSign_eq_of_forall_ne_zero {R X : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [TopologicalSpace R] [OrderTopology R] [IsTopologicalRing R]
    [TopologicalSpace X] {M : X → Matrix (Fin 2) (Fin 2) R} {s : Set X} (hs : IsPreconnected s)
    (hM : ContinuousOn M s) {χ : ℤ × ℤ →+ ZMod 2}
    (h : ∀ t ∈ s, orbitTorusTwistSign (M t) χ ≠ 0) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    orbitTorusTwistSign (M x) χ = orbitTorusTwistSign (M y) χ := by
  simp only [orbitTorusTwistSign_def] at h ⊢
  split_ifs at h ⊢
  · exact hs.sign_eq_of_continuousOn
      (continuous_id.matrix_det.comp_continuousOn (continuousOn_const.sub hM))
      (fun t ht ↦ sign_ne_zero.1 (h t ht)) hx hy
  · exact hs.sign_eq_of_continuousOn
      (continuous_id.matrix_det.comp_continuousOn (continuousOn_const.add hM))
      (fun t ht ↦ sign_ne_zero.1 (h t ht)) hx hy
  · rfl

/-- **Complex-linear return maps prescribe no negative sign.** A real-linear map `f` of `ℂ` which
commutes with multiplication by `i` is multiplication by `f 1`. So, for the matrix `P` of `f` in
the basis `(1, i)`, `det (1 ∓ P ^ n)` is the norm `|1 ∓ (f 1) ^ n|²`, which is nonnegative, and
the signs `TauCeti.orbitTorusTwistSign (P ^ n) χ` are never `-1`. -/
theorem orbitTorusTwistSign_ne_neg_one_of_commute {f : ℂ →L[ℝ] ℂ}
    (hf : Commute (I • ContinuousLinearMap.id ℝ ℂ) f) (n : ℕ) (χ : ℤ × ℤ →+ ZMod 2) :
    orbitTorusTwistSign (LinearMap.toMatrix basisOneI basisOneI (f : ℂ →ₗ[ℝ] ℂ) ^ n) χ ≠ -1 := by
  -- `f` is multiplication by `f 1`.
  have hI : f I = I * f 1 := by
    simpa using (congrArg (fun g : ℂ →L[ℝ] ℂ ↦ g 1) hf.eq).symm
  have hlin : (f : ℂ →ₗ[ℝ] ℂ) = LinearMap.mulLeft ℝ (f 1) := by
    refine LinearMap.ext fun w ↦ ?_
    have hw : w = w.re • (1 : ℂ) + w.im • I := by simp
    rw [ContinuousLinearMap.coe_coe, hw, map_add, map_smul, map_smul, hI]
    simp only [LinearMap.mulLeft_apply, Complex.real_smul]
    ring
  -- The determinant of the matrix of a multiplication is its norm, which is nonnegative.
  have hnorm (z : ℂ) : 0 ≤ (Algebra.leftMulMatrix basisOneI z).det := by
    rw [← Algebra.norm_eq_matrix_det, Algebra.norm_complex_apply]
    exact Complex.normSq_nonneg z
  have hsub (z : ℂ) : (1 : Matrix (Fin 2) (Fin 2) ℝ) - Algebra.leftMulMatrix basisOneI z =
      Algebra.leftMulMatrix basisOneI (1 - z) := by
    rw [map_sub, map_one]
  have hadd (z : ℂ) : (1 : Matrix (Fin 2) (Fin 2) ℝ) + Algebra.leftMulMatrix basisOneI z =
      Algebra.leftMulMatrix basisOneI (1 + z) := by
    rw [map_add, map_one]
  rw [hlin, Algebra.toMatrix_lmul_eq, ← map_pow, orbitTorusTwistSign_def]
  split_ifs
  · rw [hsub, Ne, sign_eq_neg_one_iff, not_lt]
    exact hnorm _
  · rw [hadd, Ne, sign_eq_neg_one_iff, not_lt]
    exact hnorm _
  · decide

end TauCeti
