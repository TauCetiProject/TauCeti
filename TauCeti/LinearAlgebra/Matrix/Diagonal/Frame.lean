/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Diagonal-power frames, entry bounds, and coordinate conjugation

This file develops the matrix algebra for diagonal-power factorizations
`B * Q = P * diag (t ^ k i)` and `U.map fRK * Y = W.map fRK * diag d` arising in the construction
of period matrices from Hodge frames:

- **Inversion and entry bounds** (`inv_mul_eq_mul_diagonal_neg_zpow`,
  `zpow_eq_algebraMap_pow_toNat_mul_zpow`,
  `apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow`,
  `inv_apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow`):
  inverting `M * Y = W * diag (t ^ k i)` gives `M⁻¹ * W = Y * diag (t ^ (-k i))`; when `P` has
  entries in `R`, `Q ∈ GL_ι(R)`, `t : Kˣ` lies in the image of `R`, and `s ≤ k i` for all `i`,
  every entry of `B` lies in `R ∙ (t ^ s : K)`, and dually `k i ≤ b` places every entry of `M⁻¹`
  in `R ∙ (t ^ (-b) : K)`.
- **Coordinatewise conjugation through a diagonal frame**
  (`mul_diagonal_mul_inv_mulVec_of_mul_eq_mul_diagonal`,
  `dvd_mulVec_apply_of_mul_eq_mul_diagonal`): if
  `U : Matrix ι ι R` satisfies `U.map fRK * Y = W.map fRK * diag d` (`W ∈ GL_ι(R)`, `Y ∈ GL_ι(K)`,
  `fRK : R →+* K` injective) and `v v' : ι → R` satisfy that each coordinate
  `(Y⁻¹ *ᵥ (fRK ∘ v')) l` equals `fRK (s l) * (Y⁻¹ *ᵥ (fRK ∘ v)) l`, then
  `(W * diag s * W⁻¹) *ᵥ (U *ᵥ v) = U *ᵥ v'`, preserving entrywise divisibility by any `e : R`.

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  file `src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean`
  (`New.Period.mem_hodgeFil_of_mul_eq_hodgeMatrix`,
  `New.Lift.Chart.exists_map_eq_pow_smul_of_hasInvariantColumns`,
  `New.Lift.Chart.mulVec_extendToBPlus_eq_of_hodge_frame`,
  `New.Lift.Chart.IsChartOf.exists_mulVec_extendToBPlus_eq_smul`).
-/

public section

namespace TauCeti

open Matrix (GeneralLinearGroup)

/-- Inverting a diagonal-power factorization `M * Y = W * diag (t ^ k i)` gives
`M⁻¹ * W = Y * diag (t ^ (-k i))`. -/
theorem inv_mul_eq_mul_diagonal_neg_zpow
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Semiring K]
    {M : GeneralLinearGroup ι K} {W Y : Matrix ι ι K} {t : Kˣ} {k : ι → ℤ}
    (hM : M.val * Y = W * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) :
    M⁻¹.val * W = Y * Matrix.diagonal fun i ↦ ((t ^ (-k i) : Kˣ) : K) := by
  have hdiag : (Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) *
      (Matrix.diagonal fun i ↦ ((t ^ (-k i) : Kˣ) : K)) = 1 := by
    simp [Matrix.diagonal_mul_diagonal, ← Units.val_mul]
  have h1 := congrArg (fun X ↦ M⁻¹.val * X * Matrix.diagonal fun i ↦ ((t ^ (-k i) : Kˣ) : K)) hM
  simpa [Matrix.mul_assoc, hdiag] using h1.symm

/-- If `t : Kˣ` is the image of `t₀ : R` under `algebraMap R K` and `s ≤ k`, then `(t ^ k : K)`
factors as `algebraMap R K (t₀ ^ (k - s).toNat) * (t ^ s : K)`. -/
theorem zpow_eq_algebraMap_pow_toNat_mul_zpow
    {R K : Type*} [CommSemiring R] [Semiring K] [Algebra R K]
    {t₀ : R} {t : Kˣ} (ht : algebraMap R K t₀ = t) {s k : ℤ} (h : s ≤ k) :
    ((t ^ k : Kˣ) : K) = algebraMap R K (t₀ ^ (k - s).toNat) * ((t ^ s : Kˣ) : K) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
  have hk : k = (n : ℤ) + s := eq_add_of_sub_eq hn
  simp [hk, ht, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, zpow_add]

section DiagonalZPow

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] [CommSemiring K]
  [Algebra R K]

/-- If `B * Q = P * diag (t ^ k i)` over `K` with `P` over `R`, `Q ∈ GL_ι(R)`, `t : Kˣ` in the
image of `R`, and `s ≤ k i` for all `i`, then every entry of `B` lies in `R ∙ (t ^ s : K)`. -/
theorem apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow
    {t₀ : R} {t : Kˣ} (ht : algebraMap R K t₀ = t)
    {B : Matrix ι ι K} {P : Matrix ι ι R} (Q : GeneralLinearGroup ι R) {k : ι → ℤ} {s : ℤ}
    (hk : ∀ i, s ≤ k i)
    (hB : B * Q.val.map (algebraMap R K) =
      P.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) (i l : ι) :
    B i l ∈ Submodule.span R {((t ^ s : Kˣ) : K)} := by
  have hB' : B = P.map (algebraMap R K) * (Matrix.diagonal fun m ↦ ((t ^ k m : Kˣ) : K)) *
      Q⁻¹.val.map (algebraMap R K) := by
    simpa [Matrix.mul_assoc, ← Matrix.map_mul] using congrArg (· * Q⁻¹.val.map (algebraMap R K)) hB
  refine Submodule.mem_span_singleton.mpr
    ⟨∑ m : ι, P i m * Q⁻¹.val m l * t₀ ^ (k m - s).toNat, ?_⟩
  rw [hB', Algebra.smul_def, map_sum, Finset.sum_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.map_apply,
    zpow_eq_algebraMap_pow_toNat_mul_zpow ht (hk m), map_mul]
  ring

/-- If `M * Y = W * diag (t ^ k i)` with `M ∈ GL_ι(K)`, `W ∈ GL_ι(R)`, `Y` over `R`, `t : Kˣ` in
the image of `R`, and `k i ≤ b` for all `i`, then every entry of `M⁻¹` lies in
`R ∙ (t ^ (-b) : K)`. -/
theorem inv_apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow
    {t₀ : R} {t : Kˣ} (ht : algebraMap R K t₀ = t)
    {M : GeneralLinearGroup ι K} {W : GeneralLinearGroup ι R} {Y : Matrix ι ι R}
    {k : ι → ℤ} {b : ℤ} (hk : ∀ i, k i ≤ b)
    (hM : M.val * Y.map (algebraMap R K) =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) (i l : ι) :
    M⁻¹.val i l ∈ Submodule.span R {((t ^ (-b) : Kˣ) : K)} :=
  apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow ht W (fun j ↦ neg_le_neg (hk j))
    (inv_mul_eq_mul_diagonal_neg_zpow hM) i l

end DiagonalZPow

section DiagonalConjugation

open scoped Matrix

/-- If `U : Matrix ι ι R` satisfies `U.map fRK * Y = W.map fRK * diag d` with `W ∈ GL_ι(R)`,
`Y ∈ GL_ι(K)`, and `fRK : R →+* K` injective, and `v v' : ι → R` satisfy that each coordinate
`(Y⁻¹ *ᵥ (fRK ∘ v')) l` equals `fRK (s l) * (Y⁻¹ *ᵥ (fRK ∘ v)) l`, then
`(W * diag s * W⁻¹) *ᵥ (U *ᵥ v) = U *ᵥ v'`. -/
theorem mul_diagonal_mul_inv_mulVec_of_mul_eq_mul_diagonal
    {ι R K : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [CommSemiring K]
    {fRK : R →+* K} (hfRK : Function.Injective fRK)
    {U : Matrix ι ι R} {W : GeneralLinearGroup ι R} {Y : GeneralLinearGroup ι K} {d : ι → K}
    (hU : U.map fRK * Y.val = W.val.map fRK * Matrix.diagonal d)
    {v v' s : ι → R}
    (hs : ∀ l : ι, (Y⁻¹.val *ᵥ (fRK ∘ v')) l = fRK (s l) * (Y⁻¹.val *ᵥ (fRK ∘ v)) l) :
    (W.val * Matrix.diagonal s * W⁻¹.val) *ᵥ (U *ᵥ v) = U *ᵥ v' := by
  have hU' : U.map fRK = W.val.map fRK * Matrix.diagonal d * Y⁻¹.val := by
    simpa [Matrix.mul_assoc] using congrArg (· * Y⁻¹.val) hU
  have hrows : Y⁻¹.val *ᵥ (fRK ∘ v') = Matrix.diagonal (fRK ∘ s) *ᵥ (Y⁻¹.val *ᵥ (fRK ∘ v)) :=
    funext fun l ↦ by simpa [Matrix.mulVec_diagonal] using hs l
  have hW : W⁻¹.val.map fRK * W.val.map fRK = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one fRK (map_zero fRK) (map_one fRK)]
  -- Cancel `W⁻¹ * W` and commute the two diagonal matrices over `K`.
  have hmat : (W.val.map fRK * Matrix.diagonal (fRK ∘ s) * W⁻¹.val.map fRK) *
      (W.val.map fRK * Matrix.diagonal d * Y⁻¹.val) =
      W.val.map fRK * Matrix.diagonal d * (Matrix.diagonal (fRK ∘ s) * Y⁻¹.val) := by
    calc (W.val.map fRK * Matrix.diagonal (fRK ∘ s) * W⁻¹.val.map fRK) *
          (W.val.map fRK * Matrix.diagonal d * Y⁻¹.val)
        = W.val.map fRK * Matrix.diagonal (fRK ∘ s) *
          ((W⁻¹.val.map fRK * W.val.map fRK) * Matrix.diagonal d * Y⁻¹.val) := by
            simp only [Matrix.mul_assoc]
      _ = W.val.map fRK * (Matrix.diagonal (fRK ∘ s) * Matrix.diagonal d) * Y⁻¹.val := by
            simp only [hW, Matrix.one_mul, Matrix.mul_assoc]
      _ = W.val.map fRK * Matrix.diagonal d * (Matrix.diagonal (fRK ∘ s) * Y⁻¹.val) := by
            rw [(Matrix.commute_diagonal (fRK ∘ s) d).eq]
            simp only [Matrix.mul_assoc]
  refine funext fun i ↦ hfRK ?_
  have hlhs : fRK (((W.val * Matrix.diagonal s * W⁻¹.val) *ᵥ (U *ᵥ v)) i) =
      ((W.val.map fRK * Matrix.diagonal (fRK ∘ s) * W⁻¹.val.map fRK) *ᵥ
        (U.map fRK *ᵥ (fRK ∘ v))) i := by
    simp [Function.comp_def, Matrix.map_mul, Matrix.diagonal_map (map_zero fRK), fRK.map_mulVec]
  have hrhs : fRK ((U *ᵥ v') i) = (U.map fRK *ᵥ (fRK ∘ v')) i :=
    fRK.map_mulVec U v' i
  rw [hlhs, hrhs, hU', Matrix.mulVec_mulVec, hmat]
  simp only [← Matrix.mulVec_mulVec, hrows]

/-- Under the hypotheses of `mul_diagonal_mul_inv_mulVec_of_mul_eq_mul_diagonal`, any common
divisor `e : R` of the entries of `U *ᵥ v` also divides every entry of `U *ᵥ v'`. -/
theorem dvd_mulVec_apply_of_mul_eq_mul_diagonal
    {ι R K : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] [CommSemiring K]
    {fRK : R →+* K} (hfRK : Function.Injective fRK)
    {U : Matrix ι ι R} {W : GeneralLinearGroup ι R} {Y : GeneralLinearGroup ι K} {d : ι → K}
    (hU : U.map fRK * Y.val = W.val.map fRK * Matrix.diagonal d)
    {v v' s : ι → R}
    (hs : ∀ l : ι, (Y⁻¹.val *ᵥ (fRK ∘ v')) l = fRK (s l) * (Y⁻¹.val *ᵥ (fRK ∘ v)) l)
    {e : R} (hv : ∀ l : ι, e ∣ (U *ᵥ v) l) (i : ι) :
    e ∣ (U *ᵥ v') i :=
  congrFun (mul_diagonal_mul_inv_mulVec_of_mul_eq_mul_diagonal hfRK hU hs) i ▸
    Matrix.dvd_mulVec_apply hv _ i

end DiagonalConjugation

end TauCeti
