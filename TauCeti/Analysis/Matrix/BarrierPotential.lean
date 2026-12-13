/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound
import TauCeti.LinearAlgebra.Matrix.PosDef.RankOne
import TauCeti.LinearAlgebra.Matrix.PosDef.Trace
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# Barrier potentials

For a real square matrix `A` and real numbers `l < u`, the *upper* and *lower barrier potentials*
are `Φ^u(A) = tr (u I - A)⁻¹` and `Φ_l(A) = tr (A - l I)⁻¹`. When `u I - A` and `A - l I` are
positive definite they equal `∑ᵢ 1 / (u - λᵢ)` and `∑ᵢ 1 / (λᵢ - l)` over the eigenvalues `λᵢ` of
`A`, so they measure how close the spectrum of `A` comes to the barriers `u` and `l`. Mathlib's
inverse of a singular matrix is `0`, so the potentials are only meaningful where the shifted
matrix is positive definite, and every statement below assumes this.

Batson, Spielman and Srivastava build linear-size spectral sparsifiers by adding rank-one matrices
`t v vᵀ` to `A` while moving both barriers outwards without raising either potential. This file
defines the potentials and the two quantities that govern one such step: the upper cost
`U_A(v)` (`Matrix.upperBarrierCost`) and the lower cost `L_A(v)` (`Matrix.lowerBarrierCost`). It
proves the two barrier shifts:

* `Matrix.upperPotential_add_le`: if `u I - A` is positive definite, `δ > 0` and
  `t U_A(v) ≤ 1`, then `(u + δ) I - (A + t v vᵀ)` is positive definite and
  `Φ^{u+δ}(A + t v vᵀ) ≤ Φ^u(A)`;
* `Matrix.lowerPotential_add_le`: if `A - l I` is positive definite, `Φ_l(A) ≤ 1 / δ`, `t ≥ 0`
  and `1 ≤ t L_A(v)`, then `A + t v vᵀ - (l + δ) I` is positive definite and
  `Φ_{l+δ}(A + t v vᵀ) ≤ Φ_l(A)`.

Both rest on the trace form of the Sherman–Morrison formula for the rank-one update,
`Matrix.trace_inv_sub_smul_vecMulVec`, on the criterion `Matrix.PosDef.sub_smul_vecMulVec_iff` for
a rank-one downdate to stay positive definite, and on the strict monotonicity of the potentials in
the barrier (`Matrix.upperPotential_lt_upperPotential`, `Matrix.lowerPotential_lt_lowerPotential`).
A bound `Φ_l(A) ≤ 1 / δ` keeps every eigenvalue of `A` at least `l + δ`
(`Matrix.posSemidef_sub_add_smul_one_of_lowerPotential_le`).

The source states the upper shift for `t > 0` only; the statement here allows every real `t`. In
the lower shift the source asserts that `A - (l + δ) I` is positive definite; for a `1 × 1` matrix
this fails in the equality case `Φ_l(A) = 1 / δ`, where `A - (l + δ) I = 0`. There `L_A(v) = 0`, so
the hypothesis `1 ≤ t L_A(v)` excludes it.

## References

* J. Batson, D. A. Spielman, N. Srivastava, *Twice-Ramanujan sparsifiers*, SIAM J. Comput. 41
  (2012), 1704–1721, Definition 3.2 and Lemmas 3.3 and 3.4.
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, 2019, §33.5 and Lemmas 33.6.1 and
  33.6.2.
-/

public section

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The upper barrier potential `Φ^u(A) = tr (u I - A)⁻¹`. It is meaningful when `u I - A` is
positive definite, where it is the sum of `1 / (u - λ)` over the eigenvalues `λ` of `A`. -/
def upperPotential (A : Matrix n n ℝ) (u : ℝ) : ℝ := ((u • 1 - A)⁻¹).trace

/-- The lower barrier potential `Φ_l(A) = tr (A - l I)⁻¹`. It is meaningful when `A - l I` is
positive definite, where it is the sum of `1 / (λ - l)` over the eigenvalues `λ` of `A`. -/
def lowerPotential (A : Matrix n n ℝ) (l : ℝ) : ℝ := ((A - l • 1)⁻¹).trace

/-- The upper barrier cost `U_A(v) = vᵀ M² v / (Φ^u(A) - Φ^{u+δ}(A)) + vᵀ M v`, where
`M = ((u + δ) I - A)⁻¹`. When the upper barrier moves from `u` to `u + δ`, the matrix
`A + t v vᵀ` keeps the upper potential at most `Φ^u(A)` as long as `t U_A(v) ≤ 1`, provided
`u I - A` is positive definite and `δ > 0` (`Matrix.upperPotential_add_le`). -/
def upperBarrierCost (A : Matrix n n ℝ) (u δ : ℝ) (v : n → ℝ) : ℝ :=
  v ⬝ᵥ (((u + δ) • 1 - A)⁻¹ ^ 2 *ᵥ v) / (A.upperPotential u - A.upperPotential (u + δ)) +
    v ⬝ᵥ (((u + δ) • 1 - A)⁻¹ *ᵥ v)

/-- The lower barrier cost `L_A(v) = vᵀ M² v / (Φ_{l+δ}(A) - Φ_l(A)) - vᵀ M v`, where
`M = (A - (l + δ) I)⁻¹`. When the lower barrier moves from `l` to `l + δ`, the matrix
`A + t v vᵀ` keeps the lower potential at most `Φ_l(A)` as soon as `1 ≤ t L_A(v)`, provided
`A - l I` is positive definite, `Φ_l(A) ≤ 1 / δ` and `t ≥ 0` (`Matrix.lowerPotential_add_le`). -/
def lowerBarrierCost (A : Matrix n n ℝ) (l δ : ℝ) (v : n → ℝ) : ℝ :=
  v ⬝ᵥ ((A - (l + δ) • 1)⁻¹ ^ 2 *ᵥ v) / (A.lowerPotential (l + δ) - A.lowerPotential l) -
    v ⬝ᵥ ((A - (l + δ) • 1)⁻¹ *ᵥ v)

theorem upperPotential_def (A : Matrix n n ℝ) (u : ℝ) :
    A.upperPotential u = ((u • 1 - A)⁻¹).trace := (rfl)

theorem lowerPotential_def (A : Matrix n n ℝ) (l : ℝ) :
    A.lowerPotential l = ((A - l • 1)⁻¹).trace := (rfl)

theorem upperBarrierCost_def (A : Matrix n n ℝ) (u δ : ℝ) (v : n → ℝ) :
    A.upperBarrierCost u δ v =
      v ⬝ᵥ (((u + δ) • 1 - A)⁻¹ ^ 2 *ᵥ v) / (A.upperPotential u - A.upperPotential (u + δ)) +
        v ⬝ᵥ (((u + δ) • 1 - A)⁻¹ *ᵥ v) := (rfl)

theorem lowerBarrierCost_def (A : Matrix n n ℝ) (l δ : ℝ) (v : n → ℝ) :
    A.lowerBarrierCost l δ v =
      v ⬝ᵥ ((A - (l + δ) • 1)⁻¹ ^ 2 *ᵥ v) / (A.lowerPotential (l + δ) - A.lowerPotential l) -
        v ⬝ᵥ ((A - (l + δ) • 1)⁻¹ *ᵥ v) := (rfl)

variable {A : Matrix n n ℝ}

/-- The upper potential is positive when `u I - A` is positive definite and `n` is nonempty. -/
theorem upperPotential_pos [Nonempty n] {u : ℝ} (hu : (u • 1 - A).PosDef) :
    0 < A.upperPotential u :=
  hu.inv.trace_pos

/-- The lower potential is positive when `A - l I` is positive definite and `n` is nonempty. -/
theorem lowerPotential_pos [Nonempty n] {l : ℝ} (hl : (A - l • 1).PosDef) :
    0 < A.lowerPotential l :=
  hl.inv.trace_pos

/-- Raising the upper barrier strictly lowers the upper potential: if `u I - A` is positive
definite and `u < u'`, then `Φ^{u'}(A) < Φ^u(A)`. -/
theorem upperPotential_lt_upperPotential [Nonempty n] {u u' : ℝ} (hu : (u • 1 - A).PosDef)
    (huu' : u < u') : A.upperPotential u' < A.upperPotential u := by
  have h := hu.trace_inv_add_smul_one_lt (sub_pos.mpr huu')
  rwa [show u • 1 - A + (u' - u) • 1 = u' • 1 - A by rw [sub_smul]; abel] at h

/-- Lowering the lower barrier strictly lowers the lower potential: if `A - l' I` is positive
definite and `l < l'`, then `Φ_l(A) < Φ_{l'}(A)`. -/
theorem lowerPotential_lt_lowerPotential [Nonempty n] {l l' : ℝ} (hl' : (A - l' • 1).PosDef)
    (hll' : l < l') : A.lowerPotential l < A.lowerPotential l' := by
  have h := hl'.trace_inv_add_smul_one_lt (sub_pos.mpr hll')
  rwa [show A - l' • 1 + (l' - l) • 1 = A - l • 1 by rw [sub_smul]; abel] at h

/-- **A bounded lower potential keeps the spectrum away from the barrier.** If `A - l I` is
positive definite and `Φ_l(A) ≤ 1 / δ`, then `A - (l + δ) I` is positive semidefinite: every
eigenvalue of `A` is at least `l + δ`. -/
theorem posSemidef_sub_add_smul_one_of_lowerPotential_le {l δ : ℝ} (hl : (A - l • 1).PosDef)
    (hΦ : A.lowerPotential l ≤ 1 / δ) : (A - (l + δ) • 1).PosSemidef := by
  have hNX : A - (l + δ) • 1 = (A - l • 1) + (-δ) • 1 := by
    rw [add_smul, neg_smul, sub_add_eq_sub_sub, sub_eq_add_neg]
  rw [hNX]
  rcases le_or_gt δ 0 with hδ | hδ
  · exact hl.posSemidef.add (PosSemidef.one.smul (neg_nonneg.mpr hδ))
  -- For `δ > 0`, `δ ‖x‖² ≤ xᵀ (A - l I) x`, since `‖x‖² ≤ xᵀ (A - l I) x · tr (A - l I)⁻¹`.
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (hl.isHermitian.add (isHermitian_one.smul (IsSelfAdjoint.all _))) fun x => ?_
  have h1 := hl.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv x
  have h2 : 0 ≤ x ⬝ᵥ ((A - l • 1) *ᵥ x) := by
    simpa using hl.posSemidef.dotProduct_mulVec_nonneg x
  have h3 : x ⬝ᵥ x * δ ≤ x ⬝ᵥ ((A - l • 1) *ᵥ x) := by
    have h4 := h1.trans (mul_le_mul_of_nonneg_left hΦ h2)
    rwa [mul_one_div, le_div_iff₀ hδ] at h4
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  linarith

/-- **Upper barrier shift.** If `u I - A` is positive definite and `δ > 0`, then for every vector
`v` and every real `t` with `t U_A(v) ≤ 1`, the matrix `(u + δ) I - (A + t v vᵀ)` is positive
definite and `Φ^{u+δ}(A + t v vᵀ) ≤ Φ^u(A)`. -/
theorem upperPotential_add_le {u δ : ℝ} (hu : (u • 1 - A).PosDef) (hδ : 0 < δ) (v : n → ℝ)
    {t : ℝ} (ht : t * A.upperBarrierCost u δ v ≤ 1) :
    ((u + δ) • 1 - (A + t • vecMulVec v v)).PosDef ∧
      (A + t • vecMulVec v v).upperPotential (u + δ) ≤ A.upperPotential u := by
  set M := (u + δ) • (1 : Matrix n n ℝ) - A
  have hM : M.PosDef := by
    have h := hu.add (PosDef.one.smul hδ)
    rwa [sub_add_eq_add_sub, ← add_smul] at h
  have hB : (u + δ) • 1 - (A + t • vecMulVec v v) = M - t • vecMulVec v v :=
    sub_add_eq_sub_sub _ _ _
  set q := v ⬝ᵥ (M⁻¹ *ᵥ v)
  set s := v ⬝ᵥ (M⁻¹ ^ 2 *ᵥ v)
  set D := A.upperPotential u - A.upperPotential (u + δ)
  have hq : 0 ≤ q := by simpa using hM.inv.posSemidef.dotProduct_mulVec_nonneg v
  have hcost : A.upperBarrierCost u δ v = s / D + q := upperBarrierCost_def A u δ v
  have hD (_ : Nonempty n) : 0 < D :=
    sub_pos.mpr (upperPotential_lt_upperPotential hu (lt_add_of_pos_right u hδ))
  -- It suffices that `t q < 1` and `t s ≤ D (1 - t q)`.
  suffices key : t * q < 1 ∧ t * s ≤ D * (1 - t * q) by
    obtain ⟨htq, hts⟩ := key
    have hpos : 0 < 1 - t * q := sub_pos.mpr htq
    refine ⟨hB ▸ (hM.sub_smul_vecMulVec_iff t v).mpr htq, ?_⟩
    rw [upperPotential_def, hB, trace_inv_sub_smul_vecMulVec hM.isUnit t v htq.ne]
    have hle : t * s / (1 - t * q) ≤ D := (div_le_iff₀ hpos).mpr hts
    have hMtr : M⁻¹.trace = A.upperPotential (u + δ) := (upperPotential_def A (u + δ)).symm
    linarith
  rcases eq_or_ne v 0 with rfl | hv
  · rcases isEmpty_or_nonempty n with hn | hn
    · simp [q, s, D, upperPotential_def, trace]
    · simpa [q, s] using (hD hn).le
  obtain ⟨i, -⟩ := Function.ne_iff.mp hv
  have hDpos := hD ⟨i⟩
  have hs : 0 < s := by
    simpa only [star_trivial] using ((hM.inv.posSemidef.pow 2).posDef_iff_isUnit.mpr
      (hM.inv.isUnit.pow 2)).dotProduct_mulVec_pos hv
  have h1 : t * s / D ≤ 1 - t * q := by
    rw [hcost] at ht
    have : t * (s / D + q) = t * s / D + t * q := by ring
    linarith
  refine ⟨?_, by linarith [(div_le_iff₀ hDpos).mp h1]⟩
  rcases le_or_gt t 0 with ht0 | ht0
  · nlinarith
  · linarith [div_pos (mul_pos ht0 hs) hDpos]

/-- **Lower barrier shift.** If `A - l I` is positive definite and `Φ_l(A) ≤ 1 / δ`, then for
every vector `v` and every `t ≥ 0` with `1 ≤ t L_A(v)`, the matrix `A + t v vᵀ - (l + δ) I` is
positive definite and `Φ_{l+δ}(A + t v vᵀ) ≤ Φ_l(A)`. -/
theorem lowerPotential_add_le {l δ : ℝ} (hl : (A - l • 1).PosDef)
    (hΦ : A.lowerPotential l ≤ 1 / δ) (v : n → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (htL : 1 ≤ t * A.lowerBarrierCost l δ v) :
    (A + t • vecMulVec v v - (l + δ) • 1).PosDef ∧
      (A + t • vecMulVec v v).lowerPotential (l + δ) ≤ A.lowerPotential l := by
  set N := A - (l + δ) • (1 : Matrix n n ℝ) with hNdef
  set D := A.lowerPotential (l + δ) - A.lowerPotential l
  have hcost : A.lowerBarrierCost l δ v =
      v ⬝ᵥ (N⁻¹ ^ 2 *ᵥ v) / D - v ⬝ᵥ (N⁻¹ *ᵥ v) := lowerBarrierCost_def A l δ v
  have hL : A.lowerBarrierCost l δ v ≠ 0 := fun h => by norm_num [h] at htL
  -- The hypothesis `1 ≤ t L_A(v)` forces `v ≠ 0`, so `n` is nonempty and `δ > 0`.
  have hv : v ≠ 0 := by
    rintro rfl
    simp [hcost] at hL
  obtain ⟨i, -⟩ := Function.ne_iff.mp hv
  have : Nonempty n := ⟨i⟩
  have hδ : 0 < δ := one_div_pos.mp ((lowerPotential_pos hl).trans_le hΦ)
  have hNsemi : N.PosSemidef := posSemidef_sub_add_smul_one_of_lowerPotential_le hl hΦ
  -- `N` is invertible, since otherwise `N⁻¹ = 0` and `L_A(v) = 0`.
  have hNunit : IsUnit N := by
    by_contra h
    have h0 : N⁻¹ = 0 := nonsing_inv_apply_not_isUnit N (mt (isUnit_iff_isUnit_det N).mpr h)
    exact hL (by simp [hcost, h0])
  have hN : N.PosDef := hNsemi.posDef_iff_isUnit.mpr hNunit
  have hB : A + t • vecMulVec v v - (l + δ) • 1 = N - (-t) • vecMulVec v v := by
    rw [hNdef, neg_smul, sub_neg_eq_add]
    abel
  set q := v ⬝ᵥ (N⁻¹ *ᵥ v)
  set s := v ⬝ᵥ (N⁻¹ ^ 2 *ᵥ v)
  have hq : 0 ≤ q := by simpa using hN.inv.posSemidef.dotProduct_mulVec_nonneg v
  have hDpos : 0 < D :=
    sub_pos.mpr (lowerPotential_lt_lowerPotential hN (lt_add_of_pos_right l hδ))
  have htq : -t * q < 1 := by nlinarith
  refine ⟨hB ▸ (hN.sub_smul_vecMulVec_iff (-t) v).mpr htq, ?_⟩
  rw [lowerPotential_def, hB, trace_inv_sub_smul_vecMulVec hN.isUnit (-t) v htq.ne]
  have hpos : 0 < 1 + t * q := by nlinarith
  -- From `1 ≤ t (s / D - q)`: `D (1 + t q) ≤ t s`.
  have hle : D ≤ t * s / (1 + t * q) := by
    rw [hcost, show t * (s / D - q) = t * s / D - t * q by ring] at htL
    have h1 : (1 + t * q) * D ≤ t * s := (le_div_iff₀ hDpos).mp (by linarith)
    rw [le_div_iff₀ hpos]
    linarith
  have heq : -t * s / (1 - -t * q) = -(t * s / (1 + t * q)) := by ring
  have hNtr : N⁻¹.trace = A.lowerPotential (l + δ) := (lowerPotential_def A (l + δ)).symm
  rw [heq, hNtr]
  linarith

end Matrix
