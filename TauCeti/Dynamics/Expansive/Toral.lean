/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.Dynamics.Expansive
public import TauCeti.Dynamics.Ergodic.ToralEndomorphism
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Hyperbolic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.Analysis.Normed.Group.AddCircle.Basic
import TauCeti.Analysis.Normed.Operator.BoundedOrbit
import TauCeti.Analysis.Normed.Operator.SpectralPower
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# Expansive toral endomorphisms and automorphisms

Let `A` be an integer matrix all of whose complex eigenvalues have modulus `> 1` (so `det A ≠ 0`).
Then the toral endomorphism `TauCeti.toralEndomorphism A` of `UnitAddTorus ι = (ℝ / ℤ)^ι`, with
its sup metric, is positively expansive (`TauCeti.exists_isPositivelyExpansive_toralEndomorphism`).

By `LinearMap.exists_mul_norm_le_norm_pow_apply_of_one_lt_aroots`, some power `B = A^N` of the
real matrix at least doubles every sup norm. Choose `δ > 0` with `‖B‖ δ < 1/2`. If two points
stayed `δ`-close at all times, their difference `d` would lift to a vector `v` with `‖v‖ = ‖d‖`
and coordinates in `[-1/2, 1/2]`. Inductively `‖Bᵏ v‖ ≤ δ`: since `‖Bᵏ⁺¹ v‖ < 1/2`, the sup norm
of `Bᵏ⁺¹ v` is the torus norm of its image `Tᴺ⁽ᵏ⁺¹⁾ d`, which is at most `δ`. But
`‖Bᵏ v‖ ≥ 2ᵏ ‖v‖`, so `v = 0` and the points agree.

If instead `det A = ±1` and no complex eigenvalue of `A` has modulus `1`, the toral automorphism
`TauCeti.toralAutomorphism A hA` is expansive (`TauCeti.exists_isExpansive_toralAutomorphism`).
The same induction, with `N = 1`, applied to `A` and to `A⁻¹` bounds the two-sided orbit of the
lift `v`, which then vanishes by
`LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_hyperbolic`.

## Main results

* `TauCeti.exists_isPositivelyExpansive_toralEndomorphism`: expanding toral endomorphisms are
  positively expansive.
* `TauCeti.exists_isExpansive_toralAutomorphism`: hyperbolic toral automorphisms are expansive.
-/

public section

open Matrix Polynomial

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `‖B‖ δ < 1/2` for a power `B = A^N` of the real matrix, and the forward orbit of a point `d`
of the torus stays in the `δ`-ball around `0`, then so does the `B`-orbit of any lift `v` of `d`
with `‖v‖ ≤ δ`: while the next lift is below `1/2`, its norm is the torus norm. -/
private theorem norm_pow_apply_le_of_forall_norm_toralEndomorphism_iterate_le (A : Matrix ι ι ℤ)
    {N : ℕ} {δ : ℝ}
    (hKδ : ‖LinearMap.toContinuousLinearMap ((A.map ((↑) : ℤ → ℝ)).toLin' ^ N)‖ * δ < 1 / 2)
    {v : ι → ℝ} (hv : ‖v‖ ≤ δ)
    (hd : ∀ n, ‖(toralEndomorphism A)^[n] (fun i ↦ (v i : UnitAddCircle))‖ ≤ δ) (k : ℕ) :
    ‖(((A.map ((↑) : ℤ → ℝ)).toLin' ^ N) ^ k) v‖ ≤ δ := by
  set B := (A.map ((↑) : ℤ → ℝ)).toLin' ^ N
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    have hlt : ‖(B ^ (k + 1)) v‖ < 1 / 2 := by
      rw [pow_succ' B, mul_apply_eq_comp]
      calc ‖B ((B ^ k) v)‖ ≤ ‖LinearMap.toContinuousLinearMap B‖ * ‖(B ^ k) v‖ :=
            (LinearMap.toContinuousLinearMap B).le_opNorm _
        _ ≤ ‖LinearMap.toContinuousLinearMap B‖ * δ := by gcongr
        _ < 1 / 2 := hKδ
    have habs (i : ι) : |(B ^ (k + 1)) v i| ≤ 1 / 2 := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ i).trans hlt.le
    rw [← UnitAddTorus.norm_coe_pi_of_abs_le habs]
    have := hd (N * (k + 1))
    rwa [toralEndomorphism_iterate_coe_pi, pow_mul] at this

/-- If a power `B = A^N` of the real matrix at least doubles every sup norm and `‖B‖ δ < 1/2`,
then the only point of the torus whose forward orbit stays in the `δ`-ball around `0` is `0`. -/
private theorem eq_zero_of_forall_norm_toralEndomorphism_iterate_le (A : Matrix ι ι ℤ) {N : ℕ}
    (hdouble : ∀ v, 2 * ‖v‖ ≤ ‖((A.map ((↑) : ℤ → ℝ)).toLin' ^ N) v‖) {δ : ℝ}
    (hKδ : ‖LinearMap.toContinuousLinearMap ((A.map ((↑) : ℤ → ℝ)).toLin' ^ N)‖ * δ < 1 / 2)
    {d : UnitAddTorus ι} (hd : ∀ n, ‖(toralEndomorphism A)^[n] d‖ ≤ δ) : d = 0 := by
  set B := (A.map ((↑) : ℤ → ℝ)).toLin' ^ N
  obtain ⟨v, hv, -, hvd⟩ := UnitAddTorus.exists_coe_pi_eq d
  -- The lift stays `δ`-small.
  have hBk := norm_pow_apply_le_of_forall_norm_toralEndomorphism_iterate_le A hKδ (v := v)
    (by rw [hvd]; simpa using hd 0) (by rwa [hv])
  -- But the powers of `B` double the norm.
  have hv0 := LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_two_mul_le B hdouble hBk
  rw [← hv, hv0]
  funext _
  simp

/-- **Expanding toral endomorphisms are positively expansive.** If every complex eigenvalue of the
integer matrix `A` has modulus `> 1`, then the toral endomorphism of `A` is positively expansive
for the sup metric of `(ℝ / ℤ)^ι`. -/
theorem exists_isPositivelyExpansive_toralEndomorphism (A : Matrix ι ι ℤ)
    (hA : ∀ z ∈ (A.map ((↑) : ℤ → ℝ)).charpoly.aroots ℂ, 1 < ‖z‖) :
    ∃ δ > 0, IsPositivelyExpansive (toralEndomorphism A) δ := by
  obtain ⟨N, -, hdouble⟩ :=
    (A.map ((↑) : ℤ → ℝ)).toLin'.exists_mul_norm_le_norm_pow_apply_of_one_lt_aroots
      (by rwa [toLin'_apply', charpoly_mulVecLin]) 2
  set K := ‖LinearMap.toContinuousLinearMap ((A.map ((↑) : ℤ → ℝ)).toLin' ^ N)‖
  have hK0 : 0 ≤ K := norm_nonneg _
  refine ⟨1 / (4 * (K + 1)), by positivity, isPositivelyExpansive_iff.2 fun x y hxy ↦ ?_⟩
  by_contra! hclose
  refine hxy (sub_eq_zero.1 (eq_zero_of_forall_norm_toralEndomorphism_iterate_le A hdouble
    (δ := 1 / (4 * (K + 1))) ?_ fun n ↦ ?_))
  · rw [show K * (1 / (4 * (K + 1))) = K / (4 * (K + 1)) by ring, div_lt_iff₀ (by positivity)]
    linarith
  · rw [iterate_map_sub, ← dist_eq_norm]
    exact hclose n

/-- Two nonnegative constants `a`, `b` admit a common `δ > 0` with `a δ < 1/2` and `b δ < 1/2`. -/
private theorem exists_pos_mul_lt_half {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ δ > 0, a * δ < 1 / 2 ∧ b * δ < 1 / 2 := by
  refine ⟨1 / (4 * (a + b + 1)), by positivity, ?_, ?_⟩ <;>
  · rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith

/-- **Hyperbolic toral automorphisms are expansive.** If `det A = ±1` and no complex eigenvalue of
the integer matrix `A` has modulus `1`, then the toral automorphism of `A` is an expansive
homeomorphism for the sup metric of `(ℝ / ℤ)^ι`. -/
theorem exists_isExpansive_toralAutomorphism (A : Matrix ι ι ℤ) (hA : IsUnit A.det)
    (hhyp : A.IsSpectrallyHyperbolic) :
    ∃ δ > 0, IsExpansive (toralAutomorphism A hA).toEquiv δ := by
  set f := (A.map ((↑) : ℤ → ℝ)).toLin'
  set g := (A⁻¹.map ((↑) : ℤ → ℝ)).toLin'
  -- For `det A = ±1`, the real matrices of `A` and `A⁻¹` give mutually inverse linear maps.
  have hfg : f * g = 1 := by
    simpa only [f, g, Matrix.toLin'_apply'] using
      Matrix.mulVecLin_map_intCast_mul_mulVecLin_map_intCast_nonsing_inv hA
  obtain ⟨δ, hδ, hδA, hδB⟩ := exists_pos_mul_lt_half
    (norm_nonneg (LinearMap.toContinuousLinearMap (f ^ 1)))
    (norm_nonneg (LinearMap.toContinuousLinearMap (g ^ 1)))
  refine ⟨δ, hδ, isExpansive_iff.2 fun x y hxy ↦ ?_⟩
  by_contra! hclose
  have hfwd (n : ℕ) : ‖(toralEndomorphism A)^[n] (x - y)‖ ≤ δ := by
    have hT : ⇑(toralAutomorphism A hA).toEquiv = toralEndomorphism A :=
      coe_toralAutomorphism A hA
    simpa only [zpow_natCast, Equiv.Perm.coe_pow, hT, dist_eq_norm, iterate_map_sub] using
      hclose n
  have hbwd (n : ℕ) : ‖(toralEndomorphism A⁻¹)^[n] (x - y)‖ ≤ δ := by
    have hT : ⇑((toralAutomorphism A hA).toEquiv⁻¹) = toralEndomorphism A⁻¹ :=
      coe_toralAutomorphism_symm A hA
    simpa only [_root_.zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow, hT, dist_eq_norm,
      iterate_map_sub] using hclose (-n)
  obtain ⟨v, hv, -, hvd⟩ := UnitAddTorus.exists_coe_pi_eq (x - y)
  have hv0 : ‖v‖ ≤ δ := by
    rw [hvd]
    simpa using hfwd 0
  have hfv := norm_pow_apply_le_of_forall_norm_toralEndomorphism_iterate_le A hδA hv0
    (by rwa [hv])
  have hgv := norm_pow_apply_le_of_forall_norm_toralEndomorphism_iterate_le A⁻¹ hδB hv0
    (by rwa [hv])
  simp only [pow_one] at hfv hgv
  have hzero : v = 0 := LinearMap.eq_zero_of_forall_norm_pow_apply_le_of_hyperbolic hfg
    (by rw [show f.charpoly = _ from Matrix.charpoly_mulVecLin _]
        exact isSpectrallyHyperbolic_iff.1 (isSpectrallyHyperbolic_map_intCast.2 hhyp)) hfv hgv
  refine hxy (sub_eq_zero.1 ?_)
  rw [← hv, hzero]
  funext _
  simp

end TauCeti
