/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.SqrtRange
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Eigenspace

/-!
# The square root of an operator that is diagonal in a Hilbert basis

Let `C` be a bounded operator on a Hilbert space with `C bᵢ = aᵢ bᵢ` for a Hilbert basis `b` and
real numbers `aᵢ`. Then `C` is self-adjoint, and `C^{1/2}` (which is `0` on the `bᵢ` with
`aᵢ ≤ 0`) is diagonal in the same basis. If every `aᵢ` is positive, the range of `C^{1/2}`
consists of the vectors `y` with `∑ᵢ |⟪bᵢ, y⟫|² / aᵢ < ∞`. This is Picard's criterion for the
solvability of `C^{1/2} x = y`; in general `y` must in addition be orthogonal to the `bᵢ` with
`aᵢ ≤ 0`.

For two covariance operators diagonal in the same basis with positive entries, write
`C₂^{1/2} = C₁^{1/2} S` when such a bounded factor `S` exists. The Feldman–Hájek criterion
requires `S S† - P` to be Hilbert–Schmidt, where `P` projects onto `(ker C₁^{1/2})ᗮ`.
In this basis the condition becomes `∑ᵢ (a₂ᵢ / a₁ᵢ - 1)² < ∞`.

## Main results

* `HilbertBasis.cfc_sqrt_apply`: `C^{1/2} bᵢ = √aᵢ bᵢ`.
* `HilbertBasis.ker_cfc_sqrt_eq_bot_iff`: `C^{1/2}` is injective exactly when every `aᵢ` is
  positive.
* `HilbertBasis.mem_sqrtRange_iff`: the range of `C^{1/2}`.
* `HilbertBasis.sqrtRange_le_sqrtRange`: inclusion of two such ranges from a bound between the
  entries.
* `HilbertBasis.comp_adjoint_sub_starProjection_apply` computes the action of `S S† - P` on
  each basis vector, allowing the entries of `C₂` to vanish.
-/

public section

open RCLike
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] (b : HilbertBasis ι 𝕜 E) {C : E →L[𝕜] E} {a : ι → ℝ}

variable [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- The square root of an operator that is diagonal in a Hilbert basis is diagonal in this basis,
with the square roots of the entries. -/
theorem cfc_sqrt_apply (hC : ∀ i, C (b i) = (a i : 𝕜) • b i) (i : ι) :
    cfc Real.sqrt C (b i) = (√(a i) : 𝕜) • b i :=
  (b.isSelfAdjoint_of_apply_self_eq_smul hC).cfc_apply_of_apply_eq_smul Real.sqrt (hC i)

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
    · have hcancel (r : ℝ) : √(a i) ^ 2 * r / a i = r := by
        rw [Real.sq_sqrt hi.le, mul_div_cancel_left₀ _ hi.ne']
      simp [hcoord, mul_pow, hcancel]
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

open ContinuousLinearMap in
/-- If `C₁` and `C₂` are diagonal in `b` with strictly positive entries `a₁ᵢ` and nonnegative
entries `a₂ᵢ`, and `C₂^{1/2} = C₁^{1/2} S`, then `S S† - P` has diagonal entries `a₂ᵢ / a₁ᵢ - 1`,
where `P` is the projection onto `(ker C₁^{1/2})ᗮ`. For diagonal covariances this formula reduces
the Hilbert–Schmidt condition in the Feldman–Hájek criterion to square summability of
`a₂ᵢ / a₁ᵢ - 1`. -/
theorem comp_adjoint_sub_starProjection_apply {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ι ℝ H)
    {C₁ C₂ S : H →L[ℝ] H} {a₁ a₂ : ι → ℝ} (ha₁ : ∀ i, 0 < a₁ i) (ha₂ : ∀ i, 0 ≤ a₂ i)
    (h₁ : ∀ i, C₁ (b i) = a₁ i • b i) (h₂ : ∀ i, C₂ (b i) = a₂ i • b i)
    (hS : cfc Real.sqrt C₂ = cfc Real.sqrt C₁ ∘L S) (i : ι) :
    (S ∘L adjoint S - (cfc Real.sqrt C₁).kerᗮ.starProjection) (b i) =
      (a₂ i / a₁ i - 1) • b i := by
  have hker : (cfc Real.sqrt C₁).ker = ⊥ := (b.ker_cfc_sqrt_eq_bot_iff h₁).2 ha₁
  have hSb (j : ι) : S (b j) = (√(a₂ j) / √(a₁ j)) • b j := by
    refine LinearMap.ker_eq_bot.1 hker ?_
    have h := DFunLike.congr_fun hS (b j)
    rw [b.cfc_sqrt_apply h₂] at h
    refine h.symm.trans ?_
    simp [b.cfc_sqrt_apply h₁, smul_smul, div_mul_cancel₀ _ (Real.sqrt_pos.2 (ha₁ j)).ne']
  have hadj : adjoint S = S :=
    isSelfAdjoint_iff'.1 (b.isSelfAdjoint_of_apply_self_eq_smul
      (t := fun j ↦ √(a₂ j) / √(a₁ j)) hSb)
  have hP : (cfc Real.sqrt C₁).kerᗮ.starProjection (b i) = b i :=
    Submodule.starProjection_eq_self_iff.2 <| by
      rw [hker, Submodule.bot_orthogonal_eq_top]
      exact Submodule.mem_top
  have hratio : √(a₂ i) / √(a₁ i) * (√(a₂ i) / √(a₁ i)) = a₂ i / a₁ i := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (ha₂ i), Real.mul_self_sqrt (ha₁ i).le]
  simp only [sub_apply, comp_apply, hadj, hSb, map_smul, hP, smul_smul, hratio, sub_smul,
    one_smul]

end HilbertBasis
