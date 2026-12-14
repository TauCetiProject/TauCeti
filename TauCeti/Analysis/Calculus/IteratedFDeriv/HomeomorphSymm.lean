/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.RingInverse

/-!
# Bounds on the derivatives of the inverse of a homeomorphism

Let `e` be a `C^n` homeomorphism of a Banach space `E` whose differential `L x` at every point is
invertible with `‖(L x)⁻¹‖ ≤ b`, and whose derivatives of orders `1` to `n` are bounded by `M`.
Then the derivatives of `e⁻¹` of orders `1` to `n` are bounded by a constant depending only on
`n`, `b` and `M` (`TauCeti.exists_norm_iteratedFDeriv_homeomorph_symm_le`).

The differential of `e⁻¹` is `Ring.inverse ∘ De ∘ e⁻¹`
(`TauCeti.fderiv_homeomorph_symm_eq_ringInverse`). The derivatives of `Ring.inverse` at a unit
are controlled by the norm of its inverse (`TauCeti.norm_iteratedFDeriv_ringInverse_le`) and
those of `De` by those of `e`, so the chain-rule bounds for composites
(`TauCeti.norm_iteratedFDeriv_comp_le_factorial_mul_pow`,
`TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt`) bound the derivative of order `j + 1` of
`e⁻¹` by its derivatives of orders `1` to `j`; an induction on `j` gives the bound.

## Main results

* `TauCeti.fderiv_homeomorph_symm_eq_ringInverse`: the differential of `e⁻¹` is
  `Ring.inverse ∘ De ∘ e⁻¹` when the differential of `e` is invertible everywhere.
* `TauCeti.exists_norm_iteratedFDeriv_homeomorph_symm_le`: uniform bounds on the derivatives of
  the inverse of a homeomorphism with uniformly invertible differential and bounded derivatives.
-/

public section

open scoped Nat

namespace TauCeti

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E]

omit [CompleteSpace E] in
/-- **The differential of an inverse as a ring inverse**: if `e` has the invertible differential
`L x` at every `x`, the differential of `e⁻¹` at `y` is the ring inverse of that of `e` at
`e⁻¹ y`. -/
theorem fderiv_homeomorph_symm_eq_ringInverse {e : E ≃ₜ E} {L : E → E ≃L[𝕜] E}
    (hL : ∀ x, HasFDerivAt e (L x : E →L[𝕜] E) x) :
    fderiv 𝕜 e.symm = Ring.inverse ∘ fderiv 𝕜 e ∘ e.symm := by
  funext y
  have hy : HasFDerivAt e.symm ((L (e.symm y)).symm : E →L[𝕜] E) y :=
    .of_local_left_inverse e.symm.continuous.continuousAt (hL (e.symm y))
      (Filter.Eventually.of_forall e.apply_symm_apply)
  rw [hy.fderiv, Function.comp_apply, Function.comp_apply, (hL _).fderiv,
    ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]

/-- The bounds on the derivatives of the inverse of orders `1` to `j`, by induction on `j`. -/
private theorem exists_norm_iteratedFDeriv_homeomorph_symm_le_aux (n : ℕ) (b M : ℝ) (j : ℕ) :
    ∃ K, ∀ (e : E ≃ₜ E) (L : E → E ≃L[𝕜] E), (∀ x, HasFDerivAt e (L x : E →L[𝕜] E) x) →
      (∀ x, ‖((L x).symm : E →L[𝕜] E)‖ ≤ b) → ContDiff 𝕜 n e →
      (∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedFDeriv 𝕜 i e x‖ ≤ M) → j ≤ n →
      ∀ i, 1 ≤ i → i ≤ j → ∀ y, ‖iteratedFDeriv 𝕜 i e.symm y‖ ≤ K := by
  induction j with
  | zero => exact ⟨0, fun _ _ _ _ _ _ _ _ hi hi' ↦ by omega⟩
  | succ j ih =>
  obtain ⟨K, hK⟩ := ih
  -- `B₁` bounds the derivatives of `De ∘ e⁻¹` of orders `1` to `j`.
  set B₁ : ℝ := j ! * M * max 1 K ^ j
  refine ⟨max K (j ! * (n ! * max 1 b ^ (n + 1)) * max 1 B₁ ^ j), ?_⟩
  intro e L hL hb he hM hjn i hi hij y
  rcases Nat.lt_or_eq_of_le hij with hij | rfl
  · exact (hK e L hL hb he hM (by omega) i hi (by omega) y).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have hg : ContDiff 𝕜 n e.symm := e.contDiff_symm hL he
  have hA : ContDiff 𝕜 j (fderiv 𝕜 e) := he.fderiv_right (by exact_mod_cast hjn)
  have hgj : ContDiff 𝕜 j e.symm := hg.of_le (by exact_mod_cast (by omega))
  have hAgB (k : ℕ) (hkj : k ≤ j) : ‖iteratedFDeriv 𝕜 k (fderiv 𝕜 e ∘ e.symm) y‖ ≤ B₁ :=
    norm_iteratedFDeriv_comp_le_factorial_mul_pow hA hgj hkj y (le_max_left _ _)
      (fun l hl ↦ (norm_iteratedFDeriv_fderiv).trans_le (hM _ (by omega) (by omega) _))
      fun i hi hij ↦ (hK e L hL hb he hM (by omega) i hi hij y).trans (le_max_right _ _)
  -- The point `De (e⁻¹ y)` is the unit `L (e⁻¹ y)`, whose inverse has norm at most `b`.
  -- Both steps use the definition of `ContinuousLinearEquiv.toUnit`, which has no `val`/`inv`
  -- simp lemmas: `hv` holds because the value of `toUnit f` is `f` by definition (after unfolding
  -- `Function.comp`), and `hb _` below bounds `‖↑(toUnit (L _))⁻¹‖` because its inverse is
  -- `(L _).symm` by definition.
  have hv : (fderiv 𝕜 e ∘ e.symm) y = ((L (e.symm y)).toUnit : E →L[𝕜] E) := (hL _).fderiv
  rw [← norm_iteratedFDeriv_fderiv, fderiv_homeomorph_symm_eq_ringInverse hL]
  refine norm_iteratedFDeriv_comp_le_of_contDiffAt
    (by rw [hv]; exact contDiffAt_ringInverse 𝕜 _) (hA.comp hgj).contDiffAt (fun l hl ↦ ?_)
    fun k hk hkj ↦ (hAgB k hkj).trans
      ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega)))
  · -- The derivatives of `Ring.inverse` at `De (e⁻¹ y)` of orders at most `n` are bounded.
    rw [hv]
    refine (norm_iteratedFDeriv_ringInverse_le l _).trans ?_
    gcongr
    · omega
    · exact (pow_le_pow_left₀ (norm_nonneg _) ((hb _).trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))

/-- **Bounds on the derivatives of the inverse of a homeomorphism.** There is a constant `K`,
depending only on `n`, `b` and `M`, such that for every `C^n` homeomorphism `e` of `E` with
differential `L x` at every `x`, where `‖(L x)⁻¹‖ ≤ b` and the derivatives of `e` of orders `1` to
`n` are bounded by `M`, the derivatives of `e⁻¹` of orders `1` to `n` are bounded by `K`
everywhere. -/
theorem exists_norm_iteratedFDeriv_homeomorph_symm_le (n : ℕ) (b M : ℝ) :
    ∃ K, ∀ (e : E ≃ₜ E) (L : E → E ≃L[𝕜] E), (∀ x, HasFDerivAt e (L x : E →L[𝕜] E) x) →
      (∀ x, ‖((L x).symm : E →L[𝕜] E)‖ ≤ b) → ContDiff 𝕜 n e →
      (∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedFDeriv 𝕜 i e x‖ ≤ M) →
      ∀ i, 1 ≤ i → i ≤ n → ∀ y, ‖iteratedFDeriv 𝕜 i e.symm y‖ ≤ K := by
  obtain ⟨K, hK⟩ := exists_norm_iteratedFDeriv_homeomorph_symm_le_aux (𝕜 := 𝕜) (E := E) n b M n
  exact ⟨K, fun e L hL hb he hM ↦ hK e L hL hb he hM le_rfl⟩

end TauCeti
