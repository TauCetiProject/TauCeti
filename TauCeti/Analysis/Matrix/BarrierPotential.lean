/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Data.Matrix.DotProduct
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
(`Matrix.posSemidef_sub_add_smul_one_of_lowerPotential_le`), and a strict bound keeps every
eigenvalue above `l + δ` (`Matrix.posDef_sub_add_smul_one_of_lowerPotential_lt`).

For vectors `v₁, …, v_m` in isotropic position, `∑ᵢ vᵢ vᵢᵀ = I`, the costs average well:
`∑ᵢ U_A(vᵢ) ≤ 1 / δ + Φ^u(A)` (`Matrix.sum_upperBarrierCost_le`) and
`1 / δ - Φ_l(A) ≤ ∑ᵢ L_A(vᵢ)` (`Matrix.le_sum_lowerBarrierCost`, Claim 3.6 of the source). When
`1 / δ_U + ε_U ≤ 1 / δ_L - ε_L` bounds the two potentials, some `vᵢ` therefore has
`U_A(vᵢ) ≤ L_A(vᵢ)`, and adding `vᵢ vᵢᵀ / U_A(vᵢ)` moves both barriers at once without raising
either potential (`Matrix.exists_barrier_step`). Iterating this step `q` times adds at most `q`
weighted rank-one matrices and moves the barriers by `q δ_U` and `q δ_L`
(`Matrix.exists_barrier_steps`); starting from `A = 0`, whose potentials are `n / u` and
`-(n / l)` (`Matrix.upperPotential_zero`, `Matrix.lowerPotential_zero`), this builds the
linear-size spectral sparsifiers.

The source states the upper shift for `t > 0` only; the statement here allows every real `t`. In
the lower shift the source asserts that `A - (l + δ) I` is positive definite; for a `1 × 1` matrix
this fails in the equality case `Φ_l(A) = 1 / δ`, where `A - (l + δ) I = 0`. There `L_A(v) = 0`, so
the hypothesis `1 ≤ t L_A(v)` excludes it.

## References

* J. Batson, D. A. Spielman, N. Srivastava, *Twice-Ramanujan sparsifiers*, SIAM J. Comput. 41
  (2012), 1704–1721, Definition 3.2, Lemmas 3.3, 3.4 and 3.5, and Claim 3.6.
* D. A. Spielman, *Spectral and Algebraic Graph Theory*, 2019, §33.5 and Lemmas 33.6.1, 33.6.2,
  33.7.1 and 33.7.2.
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

/-- The upper potential of the zero matrix is `Φ^u(0) = tr (u I)⁻¹ = n / u`, where `n` is the
size of the matrix. For `u = 0` both sides are `0`. -/
@[simp]
theorem upperPotential_zero (u : ℝ) :
    (0 : Matrix n n ℝ).upperPotential u = Fintype.card n / u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [upperPotential_def]
  rw [upperPotential_def, sub_zero, inv_eq_left_inv (B := u⁻¹ • 1)
    (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hu, one_mul, one_smul]), trace_smul, trace_one,
    smul_eq_mul, div_eq_inv_mul]

/-- The lower potential of the zero matrix is `Φ_l(0) = tr (-l I)⁻¹ = -(n / l)`, where `n` is the
size of the matrix. For `l = 0` both sides are `0`. -/
@[simp]
theorem lowerPotential_zero (l : ℝ) :
    (0 : Matrix n n ℝ).lowerPotential l = -(Fintype.card n / l) := by
  rw [lowerPotential_def, zero_sub, ← neg_smul, ← sub_zero ((-l) • 1), ← upperPotential_def,
    upperPotential_zero, div_neg]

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

omit [Fintype n] in
/-- Raising the upper barrier keeps it above the spectrum: if `u I - A` is positive definite and
`δ ≥ 0`, then `(u + δ) I - A` is positive definite. -/
theorem posDef_add_smul_one_sub {u δ : ℝ} (hu : (u • 1 - A).PosDef) (hδ : 0 ≤ δ) :
    ((u + δ) • 1 - A).PosDef := by
  have h := hu.add_posSemidef (PosSemidef.one.smul hδ)
  rwa [sub_add_eq_add_sub, ← add_smul] at h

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
  have hM : M.PosDef := posDef_add_smul_one_sub hu hδ.le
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

/-- The upper barrier cost of a nonzero vector is positive: if `u I - A` is positive definite
and `δ > 0`, then `0 < U_A(v)` for every `v ≠ 0`. -/
theorem upperBarrierCost_pos {u δ : ℝ} (hu : (u • 1 - A).PosDef) (hδ : 0 < δ) {v : n → ℝ}
    (hv : v ≠ 0) : 0 < A.upperBarrierCost u δ v := by
  obtain ⟨i, -⟩ := Function.ne_iff.mp hv
  have : Nonempty n := ⟨i⟩
  have hM : ((u + δ) • (1 : Matrix n n ℝ) - A).PosDef := posDef_add_smul_one_sub hu hδ.le
  have hD : 0 < A.upperPotential u - A.upperPotential (u + δ) :=
    sub_pos.mpr (upperPotential_lt_upperPotential hu (lt_add_of_pos_right u hδ))
  have hs : 0 ≤ v ⬝ᵥ (((u + δ) • 1 - A)⁻¹ ^ 2 *ᵥ v) := by
    simpa using (hM.inv.posSemidef.pow 2).dotProduct_mulVec_nonneg v
  have hq : 0 < v ⬝ᵥ (((u + δ) • 1 - A)⁻¹ *ᵥ v) := by
    simpa using hM.inv.dotProduct_mulVec_pos hv
  rw [upperBarrierCost_def]
  positivity

/-- **The upper costs of an isotropic family.** If `v` is in isotropic position,
`∑ᵢ vᵢ vᵢᵀ = 1`, `u I - A` is positive definite and `δ > 0`, then
`∑ᵢ U_A(vᵢ) ≤ 1 / δ + Φ^u(A)`. -/
theorem sum_upperBarrierCost_le {m : Type*} [Fintype m] {v : m → n → ℝ}
    (hv : ∑ i, vecMulVec (v i) (v i) = 1) {u δ : ℝ} (hu : (u • 1 - A).PosDef) (hδ : 0 < δ) :
    ∑ i, A.upperBarrierCost u δ (v i) ≤ 1 / δ + A.upperPotential u := by
  set M := ((u + δ) • (1 : Matrix n n ℝ) - A)⁻¹
  set R := (u • (1 : Matrix n n ℝ) - A)⁻¹
  set D := A.upperPotential u - A.upperPotential (u + δ) with hDdef
  -- By isotropy, `∑ᵢ U_A(vᵢ) = tr M² / D + tr M`.
  have hsum : ∑ i, A.upperBarrierCost u δ (v i) = (M ^ 2).trace / D + M.trace := by
    simp only [upperBarrierCost_def, Finset.sum_add_distrib, ← Finset.sum_div,
      sum_dotProduct_mulVec_eq_trace hv, M, D]
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [hsum]
    simp [trace, upperPotential_def, hδ.le]
  have hM : ((u + δ) • (1 : Matrix n n ℝ) - A).PosDef := posDef_add_smul_one_sub hu hδ.le
  have hsub : (u + δ) • (1 : Matrix n n ℝ) - A - (u • 1 - A) = δ • 1 := by
    rw [add_smul]
    abel
  -- The resolvent identity `R - M = δ M R`, so `D = δ tr (M R)`.
  have hD : D = δ * (M * R).trace := by
    rw [hDdef, upperPotential_def, upperPotential_def, ← trace_sub,
      inv_sub_inv_of_sub_eq_smul_one hu.isUnit hM.isUnit hsub, trace_smul, smul_eq_mul]
  have hDpos : 0 < D :=
    sub_pos.mpr (upperPotential_lt_upperPotential hu (lt_add_of_pos_right u hδ))
  -- `tr (M R) - tr M² = δ tr (M R M) ≥ 0`.
  have hsq : (M ^ 2).trace ≤ (M * R).trace := by
    have h1 : (M * R).trace - (M ^ 2).trace = δ * (M * R * M).trace := by
      rw [trace_mul_comm, sq]
      exact trace_inv_mul_sub_trace_inv_mul_of_sub_eq_smul_one hu.isUnit hM.isUnit hsub M
    have h2 : 0 ≤ (M * R * M).trace := by
      have h := (hu.inv.posSemidef.conjTranspose_mul_mul_same M).trace_nonneg
      rwa [hM.inv.isHermitian.eq] at h
    nlinarith
  have hMtr : M.trace ≤ A.upperPotential u := by
    have h := (upperPotential_lt_upperPotential hu (lt_add_of_pos_right u hδ)).le
    rwa [upperPotential_def A (u + δ)] at h
  have hfrac : (M ^ 2).trace / D ≤ 1 / δ := by
    rw [div_le_div_iff₀ hDpos hδ, hD]
    nlinarith
  rw [hsum]
  linarith

/-- **A strictly bounded lower potential keeps the spectrum above the moved barrier.** If
`A - l I` is positive definite and `Φ_l(A) < 1 / δ`, then `A - (l + δ) I` is positive definite:
every eigenvalue of `A` exceeds `l + δ`. -/
theorem posDef_sub_add_smul_one_of_lowerPotential_lt {l δ : ℝ} (hl : (A - l • 1).PosDef)
    (hΦ : A.lowerPotential l < 1 / δ) : (A - (l + δ) • 1).PosDef := by
  refine (posSemidef_sub_add_smul_one_of_lowerPotential_le hl hΦ.le).posDef_iff_isUnit.mpr ?_
  by_contra hX
  have hP0 : 0 ≤ A.lowerPotential l := by
    rw [lowerPotential_def]
    exact hl.inv.posSemidef.trace_nonneg
  have hδ : 0 < δ := one_div_pos.mp (hP0.trans_lt hΦ)
  -- A vector `x ≠ 0` with `A x = (l + δ) x` gives `x ⬝ᵥ x ≤ δ (x ⬝ᵥ x) Φ_l(A) < x ⬝ᵥ x`.
  obtain ⟨x, hx, hXx⟩ := exists_mulVec_eq_zero_iff.mpr
    (not_not.mp fun h => hX ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)))
  have hAx : (A - l • 1) *ᵥ x = δ • x := by
    rw [show A - l • 1 = A - (l + δ) • 1 + δ • 1 by rw [add_smul]; abel, add_mulVec, hXx,
      smul_mulVec, one_mulVec, zero_add]
  have h1 := hl.dotProduct_self_le_dotProduct_mulVec_mul_trace_inv x
  rw [hAx, dotProduct_smul, smul_eq_mul, ← lowerPotential_def] at h1
  have hxx : 0 < x ⬝ᵥ x := by simpa using (dotProduct_star_self_pos_iff (v := x)).mpr hx
  rw [lt_div_iff₀ hδ] at hΦ
  nlinarith

/-- Claim 3.6 of Batson, Spielman and Srivastava in trace form: with `N = (A - (l + δ) I)⁻¹`,
`1 / δ - Φ_l(A) ≤ tr N² / (Φ_{l+δ}(A) - Φ_l(A)) - tr N` when both shifted matrices are positive
definite and `δ Φ_l(A) ≤ 1`. -/
private theorem one_div_sub_lowerPotential_le [Nonempty n] {l δ : ℝ} (hl : (A - l • 1).PosDef)
    (hX : (A - (l + δ) • 1).PosDef) (hδ : 0 < δ) (hδP : δ * A.lowerPotential l ≤ 1) :
    1 / δ - A.lowerPotential l ≤
      ((A - (l + δ) • 1)⁻¹ ^ 2).trace / (A.lowerPotential (l + δ) - A.lowerPotential l) -
        (A - (l + δ) • 1)⁻¹.trace := by
  set N := (A - (l + δ) • (1 : Matrix n n ℝ))⁻¹
  set P := (A - l • (1 : Matrix n n ℝ))⁻¹
  rw [lowerPotential_def A (l + δ), lowerPotential_def A l] at *
  have hsub : A - l • 1 - (A - (l + δ) • (1 : Matrix n n ℝ)) = δ • 1 := by
    rw [add_smul]
    abel
  -- The resolvent identity `N - P = δ P N`, so `Φ_{l+δ}(A) - Φ_l(A) = δ tr (P N)`.
  set a := (P * N).trace
  set b := (N * P * N).trace
  have hD : N.trace - P.trace = δ * a := by
    rw [← trace_sub, inv_sub_smul_one_sub_inv_sub_smul_one_eq (iff_of_true hX.isUnit hl.isUnit),
      add_sub_cancel_left, trace_smul, smul_eq_mul, trace_mul_comm]
  have ha : 0 < a := by
    have h := lowerPotential_lt_lowerPotential hX (lt_add_of_pos_right l hδ)
    rw [lowerPotential_def, lowerPotential_def] at h
    exact pos_of_mul_pos_right (hD ▸ sub_pos.mpr h) hδ.le
  -- `tr N² - tr (P N) = δ tr (N P N)`.
  have hNsq : (N ^ 2).trace = a + δ * b := by
    have h := trace_inv_mul_sub_trace_inv_mul_of_sub_eq_smul_one hX.isUnit hl.isUnit hsub N
    rw [trace_mul_comm (P * N) N, ← Matrix.mul_assoc] at h
    rw [sq]
    linarith
  -- Cauchy–Schwarz: `tr (P N)² ≤ tr P · tr (N P N)`, and `δ tr P ≤ 1`, so `δ a² ≤ b`.
  have hCS : a ^ 2 ≤ P.trace * b := by
    have h := hl.inv.posSemidef.sq_trace_mul_le N
    rwa [hX.inv.isHermitian.eq] at h
  have hb : 0 ≤ b := by
    have h := (hl.inv.posSemidef.conjTranspose_mul_mul_same N).trace_nonneg
    rwa [hX.inv.isHermitian.eq] at h
  have key : δ * a ≤ b / a := by
    rw [le_div_iff₀ ha]
    nlinarith [hl.inv.posSemidef.trace_nonneg]
  have hfrac : (a + δ * b) / (δ * a) = 1 / δ + b / a := by
    field_simp
  rw [hD, hNsq, hfrac, show N.trace = P.trace + δ * a by linarith]
  linarith

/-- **The lower costs of an isotropic family** (Batson–Spielman–Srivastava, Claim 3.6). If `v`
is in isotropic position, `∑ᵢ vᵢ vᵢᵀ = 1`, on a nonempty index type, `A - l I` is positive
definite and `Φ_l(A) ≤ 1 / δ`, then `1 / δ - Φ_l(A) ≤ ∑ᵢ L_A(vᵢ)`. -/
theorem le_sum_lowerBarrierCost [Nonempty n] {m : Type*} [Fintype m] {v : m → n → ℝ}
    (hv : ∑ i, vecMulVec (v i) (v i) = 1) {l δ : ℝ} (hl : (A - l • 1).PosDef)
    (hΦ : A.lowerPotential l ≤ 1 / δ) :
    1 / δ - A.lowerPotential l ≤ ∑ i, A.lowerBarrierCost l δ (v i) := by
  -- By isotropy, `∑ᵢ L_A(vᵢ) = tr N² / (Φ_{l+δ}(A) - Φ_l(A)) - tr N` with
  -- `N = (A - (l + δ) I)⁻¹`.
  simp only [lowerBarrierCost_def, Finset.sum_sub_distrib, ← Finset.sum_div,
    sum_dotProduct_mulVec_eq_trace hv]
  have hδ : 0 < δ := one_div_pos.mp ((lowerPotential_pos hl).trans_le hΦ)
  by_cases hX : IsUnit (A - (l + δ) • (1 : Matrix n n ℝ))
  · refine one_div_sub_lowerPotential_le hl
      ((posSemidef_sub_add_smul_one_of_lowerPotential_le hl hΦ).posDef_iff_isUnit.mpr hX) hδ ?_
    rwa [le_div_iff₀ hδ, mul_comm] at hΦ
  -- Otherwise `N = 0`, and `Φ_l(A) = 1 / δ`, since a strict bound would make `N` invertible.
  have hN0 : (A - (l + δ) • (1 : Matrix n n ℝ))⁻¹ = 0 :=
    nonsing_inv_apply_not_isUnit _ (mt (isUnit_iff_isUnit_det _).mpr hX)
  have hge : 1 / δ ≤ A.lowerPotential l :=
    not_lt.mp fun h => hX (posDef_sub_add_smul_one_of_lowerPotential_lt hl h).isUnit
  rw [one_div] at hge
  simp [hN0]
  linarith

/-- **Moving both barriers** (Batson–Spielman–Srivastava, Lemma 3.5). Let `v : m → n → ℝ` be in
isotropic position, `∑ᵢ vᵢ vᵢᵀ = 1`, with `m` nonempty. If `u I - A` and `A - l I` are positive
definite, `Φ^u(A) ≤ ε_U`, `Φ_l(A) ≤ ε_L`, `δ_U > 0` and `1 / δ_U + ε_U ≤ 1 / δ_L - ε_L`, then
there are an index `i` and a `t > 0` such that `(u + δ_U) I - (A + t vᵢ vᵢᵀ)` and
`A + t vᵢ vᵢᵀ - (l + δ_L) I` are positive definite, `Φ^{u+δ_U}(A + t vᵢ vᵢᵀ) ≤ Φ^u(A)` and
`Φ_{l+δ_L}(A + t vᵢ vᵢᵀ) ≤ Φ_l(A)`. -/
theorem exists_barrier_step {m : Type*} [Fintype m] [Nonempty m] {v : m → n → ℝ}
    (hv : ∑ i, vecMulVec (v i) (v i) = 1) {u l δU δL εU εL : ℝ} (hu : (u • 1 - A).PosDef)
    (hl : (A - l • 1).PosDef) (hΦu : A.upperPotential u ≤ εU) (hΦl : A.lowerPotential l ≤ εL)
    (hδU : 0 < δU) (h : 1 / δU + εU ≤ 1 / δL - εL) :
    ∃ i, ∃ t : ℝ, 0 < t ∧ ((u + δU) • 1 - (A + t • vecMulVec (v i) (v i))).PosDef ∧
      (A + t • vecMulVec (v i) (v i) - (l + δL) • 1).PosDef ∧
      (A + t • vecMulVec (v i) (v i)).upperPotential (u + δU) ≤ A.upperPotential u ∧
      (A + t • vecMulVec (v i) (v i)).lowerPotential (l + δL) ≤ A.lowerPotential l := by
  rcases isEmpty_or_nonempty n with hn | hn
  · -- Over an empty index type every matrix is `1`, which is positive definite.
    obtain ⟨i⟩ := ‹Nonempty m›
    have hpd (B : Matrix n n ℝ) : B.PosDef := Subsingleton.elim (1 : Matrix n n ℝ) B ▸ PosDef.one
    exact ⟨i, 1, one_pos, hpd _, hpd _, by simp [upperPotential_def, trace],
      by simp [lowerPotential_def, trace]⟩
  have hΦl' : A.lowerPotential l ≤ 1 / δL := by
    linarith [upperPotential_pos hu, one_div_pos.mpr hδU]
  -- The lower costs of the family sum to at least its upper costs.
  have hsum : ∑ i, A.upperBarrierCost u δU (v i) ≤ ∑ i, A.lowerBarrierCost l δL (v i) := by
    linarith [sum_upperBarrierCost_le hv hu hδU, le_sum_lowerBarrierCost hv hl hΦl']
  -- Zero vectors cost nothing, so some nonzero `vᵢ` has `U_A(vᵢ) ≤ L_A(vᵢ)`.
  set s := Finset.univ.filter fun i => v i ≠ 0
  have hs : s.Nonempty := by
    by_contra hs
    have h0 : ∀ i, v i = 0 := fun i => by
      by_contra hi
      exact hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    simp [h0] at hv
  have hsub {f : (n → ℝ) → ℝ} (hf : f 0 = 0) : ∑ i ∈ s, f (v i) = ∑ i, f (v i) :=
    Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by
      rw [not_not.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩), hf]
  rw [← hsub (f := A.upperBarrierCost u δU) (by simp [upperBarrierCost_def]),
    ← hsub (f := A.lowerBarrierCost l δL) (by simp [lowerBarrierCost_def])] at hsum
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le hs hsum
  have hU := upperBarrierCost_pos hu hδU (Finset.mem_filter.mp hi).2
  obtain ⟨h1, h2⟩ := upperPotential_add_le hu hδU (v i) (t := 1 / A.upperBarrierCost u δU (v i))
    (by rw [one_div_mul_cancel hU.ne'])
  obtain ⟨h3, h4⟩ := lowerPotential_add_le hl hΦl' (v i)
    (t := 1 / A.upperBarrierCost u δU (v i)) (by positivity)
    (by rw [one_div_mul_eq_div, le_div_iff₀ hU, one_mul]; exact hle)
  exact ⟨i, _, by positivity, h1, h3, h2, h4⟩

open Finset in
/-- **Iterated barrier steps.** Let `v : m → n → ℝ` be in isotropic position,
`∑ᵢ vᵢ vᵢᵀ = 1`. If `u I - A` and `A - l I` are positive definite, `Φ^u(A) ≤ ε_U`,
`Φ_l(A) ≤ ε_L`, `δ_U > 0` and `1 / δ_U + ε_U ≤ 1 / δ_L - ε_L`, then for every `q : ℕ` there are
weights `sᵢ ≥ 0`, at most `q` of them nonzero, such that `B = A + ∑ᵢ sᵢ vᵢ vᵢᵀ` lies strictly
between the barriers `l + q δ_L` and `u + q δ_U`, with `Φ^{u + q δ_U}(B) ≤ ε_U` and
`Φ_{l + q δ_L}(B) ≤ ε_L`. Each step adds one multiple of some `vᵢ vᵢᵀ`
(`Matrix.exists_barrier_step`). -/
theorem exists_barrier_steps {m : Type*} [Fintype m] {v : m → n → ℝ}
    (hv : ∑ i, vecMulVec (v i) (v i) = 1) {u l δU δL εU εL : ℝ} (hu : (u • 1 - A).PosDef)
    (hl : (A - l • 1).PosDef) (hΦu : A.upperPotential u ≤ εU) (hΦl : A.lowerPotential l ≤ εL)
    (hδU : 0 < δU) (h : 1 / δU + εU ≤ 1 / δL - εL) (q : ℕ) :
    ∃ s : m → ℝ, (∀ i, 0 ≤ s i) ∧ #{i | s i ≠ 0} ≤ q ∧
      ((u + q * δU) • 1 - (A + ∑ i, s i • vecMulVec (v i) (v i))).PosDef ∧
      (A + ∑ i, s i • vecMulVec (v i) (v i) - (l + q * δL) • 1).PosDef ∧
      (A + ∑ i, s i • vecMulVec (v i) (v i)).upperPotential (u + q * δU) ≤ εU ∧
      (A + ∑ i, s i • vecMulVec (v i) (v i)).lowerPotential (l + q * δL) ≤ εL := by
  classical
  rcases isEmpty_or_nonempty m with hm | hm
  · -- Without vectors, isotropy forces `n` to be empty, and then every matrix is `1`.
    have hn : IsEmpty n := ⟨fun x => by simpa using congrFun (congrFun hv x) x⟩
    have hpd (B : Matrix n n ℝ) : B.PosDef := Subsingleton.elim (1 : Matrix n n ℝ) B ▸ PosDef.one
    refine ⟨0, fun _ => le_rfl, by simp, hpd _, hpd _, ?_, ?_⟩
    · simpa [upperPotential_def, trace] using hΦu
    · simpa [lowerPotential_def, trace] using hΦl
  induction q with
  | zero => exact ⟨0, fun _ => le_rfl, by simp, by simpa, by simpa, by simpa, by simpa⟩
  | succ q ih =>
    obtain ⟨s, hs0, hcard, hu', hl', hΦu', hΦl'⟩ := ih
    obtain ⟨i, t, ht, h1, h2, h3, h4⟩ := exists_barrier_step hv hu' hl' hΦu' hΦl' hδU h
    have hsum : ∑ j, (s + Pi.single i t : m → ℝ) j • vecMulVec (v j) (v j) =
        ∑ j, s j • vecMulVec (v j) (v j) + t • vecMulVec (v i) (v i) := by
      simp only [Pi.add_apply, add_smul, sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
        sum_ite_eq', mem_univ, ite_true]
    have hU : u + ((q + 1 : ℕ) : ℝ) * δU = u + q * δU + δU := by push_cast; ring
    have hL : l + ((q + 1 : ℕ) : ℝ) * δL = l + q * δL + δL := by push_cast; ring
    refine ⟨s + Pi.single i t, fun j => add_nonneg (hs0 j) ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Pi.single_apply]; split_ifs <;> positivity
    · calc #{j | (s + Pi.single i t : m → ℝ) j ≠ 0} ≤ #(insert i ({j | s j ≠ 0} : Finset m)) := by
            refine card_le_card fun j hj => ?_
            rcases eq_or_ne j i with rfl | hji
            · exact mem_insert_self _ _
            · simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.single_apply, hji,
                ite_false, add_zero] at hj ⊢
              exact mem_insert_of_mem (by simpa using hj)
        _ ≤ q + 1 := (card_insert_le _ _).trans (by omega)
    · rwa [hsum, hU, ← add_assoc]
    · rwa [hsum, hL, ← add_assoc]
    · rw [hsum, hU, ← add_assoc]; exact h3.trans hΦu'
    · rw [hsum, hL, ← add_assoc]; exact h4.trans hΦl'

end Matrix
