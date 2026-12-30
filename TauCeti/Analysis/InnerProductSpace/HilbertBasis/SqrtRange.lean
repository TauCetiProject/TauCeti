/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.SqrtRange
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Eigenspace

/-!
# The square root of an operator that is diagonal in a Hilbert basis

Let `C` be a bounded operator on a Hilbert space with `C bᵢ = aᵢ bᵢ` for a Hilbert basis `b` and
real numbers `aᵢ`. Then `C` is self-adjoint, and `C^{1/2}` (which is `0` on the `bᵢ` with
`aᵢ ≤ 0`) is diagonal in the same basis. If every `aᵢ` is positive, the range of `C^{1/2}`
consists of the vectors `y` with `∑ᵢ |⟪bᵢ, y⟫|² / aᵢ < ∞`. This is Picard's criterion for the
solvability of `C^{1/2} x = y`; in general `y` must in addition be orthogonal to the `bᵢ` with
`aᵢ ≤ 0`.

## Main results

* `HilbertBasis.isSelfAdjoint_of_apply_eq_smul`: `C` is self-adjoint.
* `HilbertBasis.cfc_sqrt_apply`: `C^{1/2} bᵢ = √aᵢ bᵢ`.
* `HilbertBasis.ker_cfc_sqrt_eq_bot_iff`: `C^{1/2}` is injective exactly when every `aᵢ` is
  positive.
* `HilbertBasis.mem_sqrtRange_iff`: the range of `C^{1/2}`.
* `HilbertBasis.sqrtRange_le_sqrtRange`: inclusion of two such ranges from a bound between the
  entries.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] (b : HilbertBasis ι 𝕜 E) {C : E →L[𝕜] E} {a : ι → ℝ}

/-- An operator that is diagonal in a Hilbert basis, with real entries, is self-adjoint. -/
theorem isSelfAdjoint_of_apply_eq_smul (hC : ∀ i, C (b i) = (a i : 𝕜) • b i) :
    IsSelfAdjoint C := by
  classical
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine b.ext_continuousLinearMap fun i ↦ b.repr.injective <| lp.ext <| funext fun j ↦ ?_
  rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, hC, hC,
    inner_smul_left, inner_smul_right, conj_ofReal]
  rcases eq_or_ne j i with rfl | hij
  · rfl
  · rw [b.orthonormal.2 hij, mul_zero, mul_zero]

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- The square root of an operator that is diagonal in a Hilbert basis is diagonal in this basis,
with the square roots of the entries. -/
theorem cfc_sqrt_apply (hC : ∀ i, C (b i) = (a i : 𝕜) • b i) (i : ι) :
    cfc Real.sqrt C (b i) = (√(a i) : 𝕜) • b i :=
  (b.isSelfAdjoint_of_apply_eq_smul hC).cfc_apply_of_apply_eq_smul Real.sqrt (hC i)

/-- The square root of an operator that is diagonal in a Hilbert basis is injective exactly when
every entry is positive. -/
theorem ker_cfc_sqrt_eq_bot_iff (hC : ∀ i, C (b i) = (a i : 𝕜) • b i) :
    (cfc Real.sqrt C).ker = ⊥ ↔ ∀ i, 0 < a i := by
  constructor
  · intro h i
    by_contra hi
    have hb : cfc Real.sqrt C (b i) = 0 := by
      rw [b.cfc_sqrt_apply hC, Real.sqrt_eq_zero_of_nonpos (not_lt.1 hi), ofReal_zero, zero_smul]
    exact b.orthonormal.ne_zero i (LinearMap.ker_eq_bot'.1 h _ hb)
  · refine fun ha ↦ LinearMap.ker_eq_bot'.2 fun x (hx : cfc Real.sqrt C x = 0) ↦
      b.eq_zero_of_forall_inner_eq_zero fun i ↦ inner_eq_zero_symm.1 ?_
    have h := b.inner_apply_of_apply_eq_smul (b.cfc_sqrt_apply hC) x i
    rw [hx, inner_zero_right] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (ofReal_ne_zero.2 (Real.sqrt_pos.2 (ha i)).ne')

/-- **Picard's criterion for the range of `C^{1/2}`.** If `C bᵢ = aᵢ bᵢ` for a Hilbert basis `b`,
then `y` lies in the range of `C^{1/2}` exactly when `⟪bᵢ, y⟫ = 0` at every `i` with `aᵢ ≤ 0` and
`∑ᵢ |⟪bᵢ, y⟫|² / aᵢ < ∞`. (The square root is `0` on negative numbers.) -/
theorem mem_sqrtRange_iff (hC : ∀ i, C (b i) = (a i : 𝕜) • b i) {y : E} :
    y ∈ C.sqrtRange ↔
      (∀ i, a i ≤ 0 → ⟪b i, y⟫_𝕜 = 0) ∧ Summable fun i ↦ ‖⟪b i, y⟫_𝕜‖ ^ 2 / a i := by
  have hcoord (x : E) (i : ι) : ⟪b i, cfc Real.sqrt C x⟫_𝕜 = √(a i) * ⟪b i, x⟫_𝕜 :=
    b.inner_apply_of_apply_eq_smul (b.cfc_sqrt_apply hC) x i
  rw [ContinuousLinearMap.mem_sqrtRange_iff]
  constructor
  · rintro ⟨x, rfl⟩
    have h0 (i : ι) (hi : a i ≤ 0) : ⟪b i, cfc Real.sqrt C x⟫_𝕜 = 0 := by
      rw [hcoord, Real.sqrt_eq_zero_of_nonpos hi, ofReal_zero, zero_mul]
    refine ⟨h0, (b.orthonormal.inner_products_summable x).of_norm_bounded fun i ↦ ?_⟩
    rcases le_or_gt (a i) 0 with hi | hi
    · simp [h0 i hi]
    · rw [hcoord, norm_mul, mul_pow, norm_ofReal, sq_abs, Real.sq_sqrt hi.le,
        mul_div_cancel_left₀ _ hi.ne', norm_pow, norm_norm]
  · rintro ⟨h0, hy⟩
    -- The solution has the coordinates `⟪bᵢ, y⟫ / √aᵢ`.
    have hmem : Memℓp (fun i ↦ ⟪b i, y⟫_𝕜 / (√(a i) : 𝕜)) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      refine hy.congr fun i ↦ ?_
      rcases le_or_gt (a i) 0 with hi | hi
      · simp [h0 i hi]
      · simp [div_pow, Real.sq_sqrt hi.le]
    refine ⟨b.repr.symm ⟨_, hmem⟩, b.repr.injective <| lp.ext <| funext fun i ↦ ?_⟩
    rw [b.repr_apply_apply, b.repr_apply_apply, hcoord, ← b.repr_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
    rcases le_or_gt (a i) 0 with hi | hi
    · rw [h0 i hi, Real.sqrt_eq_zero_of_nonpos hi, ofReal_zero, zero_mul]
    · exact mul_div_cancel₀ _ (ofReal_ne_zero.2 (Real.sqrt_pos.2 hi).ne')

/-- If two operators are diagonal in the same Hilbert basis with entries `aᵢ ≤ K a'ᵢ` and
`0 ≤ a'ᵢ`, the range of the square root of the first is contained in that of the second. -/
theorem sqrtRange_le_sqrtRange (hC : ∀ i, C (b i) = (a i : 𝕜) • b i) {C' : E →L[𝕜] E}
    {a' : ι → ℝ} (hC' : ∀ i, C' (b i) = (a' i : 𝕜) • b i) (ha' : ∀ i, 0 ≤ a' i) {K : ℝ}
    (h : ∀ i, a i ≤ K * a' i) : C.sqrtRange ≤ C'.sqrtRange := by
  intro y hy
  obtain ⟨h0, hs⟩ := (b.mem_sqrtRange_iff hC).1 hy
  refine (b.mem_sqrtRange_iff hC').2 ⟨fun i hi ↦ h0 i ?_, (hs.mul_left K).of_nonneg_of_le
    (fun i ↦ div_nonneg (sq_nonneg _) (ha' i)) fun i ↦ ?_⟩
  · simpa [hi.antisymm (ha' i)] using h i
  · rcases le_or_gt (a i) 0 with hi | hi
    · simp [h0 i hi]
    · have hi' : 0 < a' i := (ha' i).lt_of_ne fun h' ↦ hi.not_ge (by simpa [← h'] using h i)
      rw [← mul_div_assoc, div_le_div_iff₀ hi' hi]
      calc ‖⟪b i, y⟫_𝕜‖ ^ 2 * a i ≤ ‖⟪b i, y⟫_𝕜‖ ^ 2 * (K * a' i) :=
            mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
        _ = K * ‖⟪b i, y⟫_𝕜‖ ^ 2 * a' i := by ring

end HilbertBasis
