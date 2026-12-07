/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Normalized resolvents of positive self-adjoint operators on sectors

Let `P` be a self-adjoint operator on a complex Hilbert space `V`, bounded below by `w ≥ 0`:
`w ‖v‖² ≤ re ⟪P v, v⟫` for every `v`. Its spectrum lies in `[w, ∞)`, so for a reciprocal
spectral parameter `r = 1 / λ` in a sector `Re r ≤ c ‖r‖` with `c < 1`, which avoids the positive
real axis, the operator `1 - r P = -r (P - λ)` is invertible. This file proves this with the
quantitative bound

`(1 - max c (-1)) / 2 * (1 + ‖r‖ w) * ‖(1 - r P)⁻¹‖ ≤ 1`,

uniform in `r` on the sector and in `P` with the given lower bound `w`. It is the operator form of
the scalar inequality `(1 - max c (-1)) / 2 * (1 + ‖r‖ t) ≤ ‖1 - r t‖` for real `t ≥ 0`
(`Complex.mul_one_add_le_norm_one_sub_mul`): for a unit vector `v`, the number
`⟪v, (1 - r P) v⟫ = 1 - r ⟪v, P v⟫` is of that form with `t = ⟪v, P v⟫ ≥ w`. This is the estimate
that makes Hermitian positive matrix-valued symbols parameter-elliptic
(`TauCeti.Symbol.isParameterElliptic_of_isSelfAdjoint`).

The same holds for operators self-adjoint and positive for an equivalent inner product
`⟪G v, u⟫`, where `G` is self-adjoint with `γ ‖v‖² ≤ re ⟪G v, v⟫`, `γ > 0`: if `G P` is
self-adjoint with `w ‖v‖² ≤ re ⟪G P v, v⟫`, then

`(1 - max c (-1)) / 2 * (γ + ‖r‖ w) * ‖(1 - r P)⁻¹‖ ≤ ‖G‖`.

Here `⟪v, G (1 - r P) v⟫ = g (1 - r t)` with `g = ⟪v, G v⟫ ≥ γ ‖v‖²` and `t = ⟪v, G P v⟫ / g ≥ 0`,
and the scalar bound applies as before. The unweighted statements are the case `G = 1`. Such
weights arise for matrices read in a frame that is not orthonormal, as the principal symbols of
positive operators on Hermitian bundles are.

## Main results

* `IsSelfAdjoint.mul_norm_le_norm_mul_norm_one_sub_smul_apply`: the weighted lower bound
  `(1 - max c (-1)) / 2 * (γ + ‖r‖ w) ‖v‖ ≤ ‖G‖ ‖(1 - r P) v‖`.
* `IsSelfAdjoint.isInvertible_one_sub_smul_of_mul`: `1 - r P` is invertible for `c < 1` when
  `G P` is self-adjoint and positive.
* `IsSelfAdjoint.mul_norm_inverse_one_sub_smul_le_norm`: the weighted bound on the norm of its
  inverse.
* `IsSelfAdjoint.mul_norm_le_norm_one_sub_smul_apply`: the lower bound
  `(1 - max c (-1)) / 2 * (1 + ‖r‖ w) ‖v‖ ≤ ‖(1 - r P) v‖`.
* `IsSelfAdjoint.isInvertible_one_sub_smul`: `1 - r P` is invertible for `c < 1`.
* `IsSelfAdjoint.mul_norm_inverse_one_sub_smul_le`: the bound on the norm of its inverse.
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace IsSelfAdjoint

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {G P : V →L[ℂ] V} {γ w c : ℝ} {r : ℂ}

/-! ### Operators self-adjoint for a weighted inner product -/

/-- **The normalized resolvent of an operator positive for a weighted inner product is bounded
below on sectors.** Let `G` be self-adjoint with `γ ‖v‖² ≤ re ⟪G v, v⟫` for some `γ > 0`, so that
`⟪G v, u⟫` is an inner product equivalent to `⟪v, u⟫`, and let `P` be self-adjoint for it, that is
`G P` self-adjoint, with `w ‖v‖² ≤ re ⟪G P v, v⟫` for some `w ≥ 0`. If `r` lies in the sector
`Re r ≤ c ‖r‖`, then `(1 - max c (-1)) / 2 * (γ + ‖r‖ w) ‖v‖ ≤ ‖G‖ ‖(1 - r P) v‖` for every
`v`. -/
theorem mul_norm_le_norm_mul_norm_one_sub_smul_apply (hGP : IsSelfAdjoint (G * P))
    (hG : IsSelfAdjoint G) (hγ : 0 < γ) (hGγ : ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G v, v⟫_ℂ)
    (hw : 0 ≤ w) (hPw : ∀ v, w * ‖v‖ ^ 2 ≤ RCLike.re ⟪G (P v), v⟫_ℂ) (hr : r.re ≤ c * ‖r‖)
    (v : V) :
    (1 - max c (-1)) / 2 * (γ + ‖r‖ * w) * ‖v‖ ≤ ‖G‖ * ‖(1 - r • P) v‖ := by
  set κ := (1 - max c (-1)) / 2
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases le_or_gt κ 0 with hκ | hκ
  · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hκ (by positivity))
      (norm_nonneg v)).trans (by positivity)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- The quadratic forms `g = ⟪v, G v⟫` and `b = ⟪v, G P v⟫` are real, with `g ≥ γ ‖v‖² > 0` and
  -- `b ≥ w ‖v‖²`.
  set g : ℝ := RCLike.re ⟪G v, v⟫_ℂ
  set b : ℝ := RCLike.re ⟪G (P v), v⟫_ℂ
  have hreal {T : V →L[ℂ] V} (hT : IsSelfAdjoint T) : ⟪v, T v⟫_ℂ = (RCLike.re ⟪T v, v⟫_ℂ : ℂ) := by
    have hsymm : ⟪T v, v⟫_ℂ = ⟪v, T v⟫_ℂ := by simpa using hT.isSymmetric v v
    have hre := hT.isSymmetric.coe_re_inner_apply_self v
    simp only [ContinuousLinearMap.coe_coe] at hre
    rw [← hsymm, ← RCLike.ofReal_eq_complex_ofReal]
    exact hre.symm
  have hg : ⟪v, G v⟫_ℂ = (g : ℂ) := hreal hG
  have hb : ⟪v, G (P v)⟫_ℂ = (b : ℂ) := hreal hGP
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) (hGγ v)
  have hb0 : 0 ≤ b / g := div_nonneg (le_trans (by positivity) (hPw v)) hg0.le
  have hinner : ⟪v, G ((1 - r • P) v)⟫_ℂ = (g : ℂ) * (1 - r * ((b / g : ℝ) : ℂ)) := by
    have : (g : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
    simp only [sub_apply, one_apply_eq_self, smul_apply, map_sub, map_smul, inner_sub_right,
      inner_smul_right, hg, hb]
    push_cast
    field_simp
  -- Apply the scalar sector bound to `t = b / g`.
  have hsector := Complex.mul_one_add_le_norm_one_sub_mul hr hb0
  have hmain : κ * (γ + ‖r‖ * w) * ‖v‖ * ‖v‖ ≤ ‖v‖ * (‖G‖ * ‖(1 - r • P) v‖) :=
    calc κ * (γ + ‖r‖ * w) * ‖v‖ * ‖v‖ = κ * (γ * ‖v‖ ^ 2 + ‖r‖ * (w * ‖v‖ ^ 2)) := by ring
      _ ≤ κ * (g + ‖r‖ * b) := by gcongr <;> [exact hGγ v; exact hPw v]
      _ = g * (κ * (1 + ‖r‖ * (b / g))) := by field_simp
      _ ≤ g * ‖1 - r * ((b / g : ℝ) : ℂ)‖ := by gcongr
      _ = ‖⟪v, G ((1 - r • P) v)⟫_ℂ‖ := by
        rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg hg0.le]
      _ ≤ ‖v‖ * ‖G ((1 - r • P) v)‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖G‖ * ‖(1 - r • P) v‖) := by gcongr; exact G.le_opNorm _
  exact le_of_mul_le_mul_right (by linarith) hv'

/-- **Operators positive for a weighted inner product have invertible normalized resolvents on
sectors.** Let `G` be self-adjoint with `γ ‖v‖² ≤ re ⟪G v, v⟫` for some `γ > 0`, and let `G P` be
self-adjoint with `w ‖v‖² ≤ re ⟪G P v, v⟫` for some `w ≥ 0`. Then `1 - r P` is invertible for
every `r` in a sector `Re r ≤ c ‖r‖` with `c < 1`. -/
theorem isInvertible_one_sub_smul_of_mul (hGP : IsSelfAdjoint (G * P)) (hG : IsSelfAdjoint G)
    (hγ : 0 < γ) (hGγ : ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G v, v⟫_ℂ) (hw : 0 ≤ w)
    (hPw : ∀ v, w * ‖v‖ ^ 2 ≤ RCLike.re ⟪G (P v), v⟫_ℂ) (hc : c < 1) (hr : r.re ≤ c * ‖r‖) :
    (1 - r • P).IsInvertible := by
  have hκ : 0 < (1 - max c (-1)) / 2 * (γ + ‖r‖ * w) :=
    mul_pos (by linarith [max_lt hc (show (-1 : ℝ) < 1 by norm_num)]) (by positivity)
  -- Both `1 - r P` and `1 - conj r P` are bounded below, since the sector is invariant under
  -- conjugation.
  have hbelow : ∀ s : ℂ, s.re ≤ c * ‖s‖ → ‖s‖ = ‖r‖ → ∀ v,
      ‖v‖ ≤ ((1 - max c (-1)) / 2 * (γ + ‖r‖ * w))⁻¹ * ‖G‖ * ‖(1 - s • P) v‖ :=
    fun s hs hsr v ↦ by
      rw [mul_assoc, le_inv_mul_iff₀ hκ, ← hsr]
      exact hGP.mul_norm_le_norm_mul_norm_one_sub_smul_apply hG hγ hGγ hw hPw hs v
  have hGunit : IsUnit G := G.isUnit_of_coercive hγ hGγ
  have hPG : star P * G = G * P :=
    calc star P * G = star P * star G := by rw [hG.star_eq]
      _ = star (G * P) := (star_mul G P).symm
      _ = G * P := hGP.star_eq
  have hadj : ContinuousLinearMap.adjoint (1 - r • P) * G = G * (1 - conj r • P) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one, star_smul, sub_mul, one_mul,
      smul_mul_assoc, hPG, mul_sub, mul_one, mul_smul_comm, starRingEnd_apply]
  have hinj : Function.Injective (ContinuousLinearMap.adjoint (1 - r • P)) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
    obtain ⟨v, rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hGunit).2 u
    have hv : G ((1 - conj r • P) v) = 0 := by
      rw [← mul_apply_eq_comp, ← hadj, mul_apply_eq_comp, hu]
    have hv0 : (1 - conj r • P) v = 0 :=
      (ContinuousLinearMap.isUnit_iff_bijective.1 hGunit).1 (hv.trans (map_zero G).symm)
    have : v = 0 := norm_le_zero_iff.1 <| by
      simpa [hv0] using hbelow (conj r) (by simpa using hr) (by simp) v
    simp [this]
  exact ContinuousLinearMap.isInvertible_iff_isUnit.2
    (ContinuousLinearMap.isUnit_and_norm_ringInverse_le_of_forall_norm_le
      (mul_nonneg (inv_nonneg.2 hκ.le) (norm_nonneg G)) (hbelow r hr rfl) hinj).1

/-- **The normalized resolvent bound of an operator positive for a weighted inner product.** Let
`G` be self-adjoint with `γ ‖v‖² ≤ re ⟪G v, v⟫` for some `γ > 0`, and let `G P` be self-adjoint
with `w ‖v‖² ≤ re ⟪G P v, v⟫` for some `w ≥ 0`. If `r` lies in the sector `Re r ≤ c ‖r‖`, then
`(1 - max c (-1)) / 2 * (γ + ‖r‖ w) * ‖(1 - r P)⁻¹‖ ≤ ‖G‖`. -/
theorem mul_norm_inverse_one_sub_smul_le_norm (hGP : IsSelfAdjoint (G * P))
    (hG : IsSelfAdjoint G) (hγ : 0 < γ) (hGγ : ∀ v, γ * ‖v‖ ^ 2 ≤ RCLike.re ⟪G v, v⟫_ℂ)
    (hw : 0 ≤ w) (hPw : ∀ v, w * ‖v‖ ^ 2 ≤ RCLike.re ⟪G (P v), v⟫_ℂ) (hr : r.re ≤ c * ‖r‖) :
    (1 - max c (-1)) / 2 * (γ + ‖r‖ * w) * ‖(1 - r • P).inverse‖ ≤ ‖G‖ := by
  set κ := (1 - max c (-1)) / 2 * (γ + ‖r‖ * w)
  rcases le_or_gt κ 0 with hκ | hκ
  · exact (mul_nonpos_of_nonpos_of_nonneg hκ (norm_nonneg _)).trans (norm_nonneg _)
  have h := ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le
    (mul_nonneg (inv_nonneg.2 hκ.le) (norm_nonneg G)) fun v ↦ by
      rw [mul_assoc, le_inv_mul_iff₀ hκ]
      exact hGP.mul_norm_le_norm_mul_norm_one_sub_smul_apply hG hγ hGγ hw hPw hr v
  rw [ContinuousLinearMap.ringInverse_eq_inverse] at h
  calc κ * ‖(1 - r • P).inverse‖ ≤ κ * (κ⁻¹ * ‖G‖) := by gcongr
    _ = ‖G‖ := by field_simp

/-! ### Self-adjoint operators -/

omit [CompleteSpace V] in
/-- The weight `1` is the inner product itself: `1 ‖v‖² ≤ re ⟪1 v, v⟫`. -/
private theorem one_mul_norm_sq_le_re_inner_one_apply (v : V) :
    1 * ‖v‖ ^ 2 ≤ RCLike.re ⟪(1 : V →L[ℂ] V) v, v⟫_ℂ := by
  simp [← inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- **The normalized resolvent of a positive self-adjoint operator is bounded below on sectors.**
If `P` is self-adjoint with `w ‖v‖² ≤ re ⟪P v, v⟫` for some `w ≥ 0`, and `r` lies in the sector
`Re r ≤ c ‖r‖`, then `(1 - max c (-1)) / 2 * (1 + ‖r‖ w) ‖v‖ ≤ ‖(1 - r P) v‖` for every `v`. This
is the case `G = 1` of `IsSelfAdjoint.mul_norm_le_norm_mul_norm_one_sub_smul_apply`. -/
theorem mul_norm_le_norm_one_sub_smul_apply (hP : IsSelfAdjoint P) (hw : 0 ≤ w)
    (hPw : ∀ v, w * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ) (hr : r.re ≤ c * ‖r‖) (v : V) :
    (1 - max c (-1)) / 2 * (1 + ‖r‖ * w) * ‖v‖ ≤ ‖(1 - r • P) v‖ :=
  ((one_mul P).symm ▸ hP).mul_norm_le_norm_mul_norm_one_sub_smul_apply (IsSelfAdjoint.one _)
    one_pos one_mul_norm_sq_le_re_inner_one_apply hw (by simpa using hPw) hr v |>.trans <|
    mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le

/-- **Positive self-adjoint operators have invertible normalized resolvents on sectors.** If `P` is
self-adjoint with `w ‖v‖² ≤ re ⟪P v, v⟫` for some `w ≥ 0`, then `1 - r P` is invertible for every
`r` in a sector `Re r ≤ c ‖r‖` with `c < 1`. -/
theorem isInvertible_one_sub_smul (hP : IsSelfAdjoint P) (hw : 0 ≤ w)
    (hPw : ∀ v, w * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ) (hc : c < 1) (hr : r.re ≤ c * ‖r‖) :
    (1 - r • P).IsInvertible :=
  ((one_mul P).symm ▸ hP).isInvertible_one_sub_smul_of_mul (IsSelfAdjoint.one _) one_pos
    one_mul_norm_sq_le_re_inner_one_apply hw (by simpa using hPw) hc hr

/-- **The normalized resolvent bound of a positive self-adjoint operator on sectors.** If `P` is
self-adjoint with `w ‖v‖² ≤ re ⟪P v, v⟫` for some `w ≥ 0`, and `r` lies in the sector
`Re r ≤ c ‖r‖`, then `(1 - max c (-1)) / 2 * (1 + ‖r‖ w) * ‖(1 - r P)⁻¹‖ ≤ 1`. -/
theorem mul_norm_inverse_one_sub_smul_le (hP : IsSelfAdjoint P) (hw : 0 ≤ w)
    (hPw : ∀ v, w * ‖v‖ ^ 2 ≤ RCLike.re ⟪P v, v⟫_ℂ) (hr : r.re ≤ c * ‖r‖) :
    (1 - max c (-1)) / 2 * (1 + ‖r‖ * w) * ‖(1 - r • P).inverse‖ ≤ 1 :=
  (((one_mul P).symm ▸ hP).mul_norm_inverse_one_sub_smul_le_norm (IsSelfAdjoint.one _) one_pos
    one_mul_norm_sq_le_re_inner_one_apply hw (by simpa using hPw) hr).trans
    ContinuousLinearMap.norm_id_le

end IsSelfAdjoint
