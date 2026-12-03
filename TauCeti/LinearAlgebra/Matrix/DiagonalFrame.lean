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
# Diagonal-power frames, entry bounds, and coordinate-map conjugation

This file develops the matrix algebra for diagonal-power factorizations
`B * Q = P * diag (t ^ k i)` and `M * Y = W * diag d` arising in the construction of period
matrices from Hodge frames:

- **Inversion and entry bounds** (`inv_mul_eq_mul_diagonal_neg_zpow`,
  `mem_span_zpow_of_mul_eq_mul_diagonal_zpow`, `inv_mem_span_zpow_of_mul_eq_mul_diagonal_zpow`):
  inverting `M * Y = W * diag (t ^ k i)` gives `M⁻¹ * W = Y * diag (t ^ (-k i))`; when `P` has
  entries in `R`, `Q ∈ GL_ι(R)`, `t : Kˣ` lies in the image of `R`, and `s ≤ k i` for all `i`,
  every entry of `B` lies in `R ∙ (t ^ s : K)`, and dually `k i ≤ b` places every entry of `M⁻¹`
  in `R ∙ (t ^ (-b) : K)`.
- **Coordinatewise conjugation through a diagonal frame**
  (`mulVec_map_comp_eq_of_mul_eq_mul_diagonal`, `dvd_mulVec_comp_of_mul_eq_mul_diagonal`): if `U`
  maps to `c • M` with `M * Y = W * diag d` (`W ∈ GL_ι(R)`, `Y ∈ GL_ι(K)`) and a map `g : B → B`
  scales each row `(Y⁻¹ *ᵥ y) l` by `s l : R`, then `U *ᵥ (g ∘ y) = (W * diag s * W⁻¹) *ᵥ (U *ᵥ y)`
  over `R`, preserving entrywise divisibility by any `e : R`.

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
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ ((t ^ k i : Kˣ) : K) * ((t ^ (-k i) : Kˣ) : K)) = fun _ ↦ (1 : K) :=
      funext fun i ↦ by rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    rw [h1, Matrix.diagonal_one]
  have h1 := congrArg (fun X ↦ M⁻¹.val * X * Matrix.diagonal fun i ↦ ((t ^ (-k i) : Kˣ) : K)) hM
  simpa [Matrix.mul_assoc, hdiag] using h1.symm

section DiagonalZPow

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] [CommSemiring K]
  [Algebra R K]

/-- If `B * Q = P * diag (t ^ k i)` over `K` with `P` over `R`, `Q ∈ GL_ι(R)`, `t : Kˣ` in the
image of `R`, and `s ≤ k i` for all `i`, then every entry of `B` lies in `R ∙ (t ^ s : K)`. -/
theorem mem_span_zpow_of_mul_eq_mul_diagonal_zpow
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
  have hpow : ((t ^ k m : Kˣ) : K) =
      algebraMap R K (t₀ ^ (k m - s).toNat) * ((t ^ s : Kˣ) : K) := by
    rw [map_pow, ht, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      Int.toNat_of_nonneg (sub_nonneg.mpr (hk m)), sub_add_cancel]
  simp only [Matrix.mul_diagonal, Matrix.map_apply, hpow, map_mul]
  ring

/-- If `M * Y = W * diag (t ^ k i)` with `M ∈ GL_ι(K)`, `W ∈ GL_ι(R)`, `Y` over `R`, `t : Kˣ` in
the image of `R`, and `k i ≤ b` for all `i`, then every entry of `M⁻¹` lies in
`R ∙ (t ^ (-b) : K)`. -/
theorem inv_mem_span_zpow_of_mul_eq_mul_diagonal_zpow
    {t₀ : R} {t : Kˣ} (ht : algebraMap R K t₀ = t)
    {M : GeneralLinearGroup ι K} {W : GeneralLinearGroup ι R} {Y : Matrix ι ι R}
    {k : ι → ℤ} {b : ℤ} (hk : ∀ i, k i ≤ b)
    (hM : M.val * Y.map (algebraMap R K) =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ ((t ^ k i : Kˣ) : K)) (i l : ι) :
    M⁻¹.val i l ∈ Submodule.span R {((t ^ (-b) : Kˣ) : K)} :=
  mem_span_zpow_of_mul_eq_mul_diagonal_zpow ht W (fun j ↦ neg_le_neg (hk j))
    (inv_mul_eq_mul_diagonal_neg_zpow hM) i l

end DiagonalZPow

section DiagonalConjugation

open scoped Matrix

/-- If `U` over `B` maps into `K` as `c • M` where `M * Y = W * diag d` with `W ∈ GL_ι(R)` and
`Y ∈ GL_ι(K)`, and a map `g : B → B` scales each row `(Y⁻¹ *ᵥ y) l` by `s l : R`, then over `R`
the vector `U *ᵥ (g ∘ y)` equals `(W * diag s * W⁻¹) *ᵥ (U *ᵥ y)`. -/
theorem mulVec_map_comp_eq_of_mul_eq_mul_diagonal
    {ι B R K : Type*} [Fintype ι] [DecidableEq ι] [Semiring B] [Semiring R] [CommSemiring K]
    {fBR : B →+* R} {fRK : R →+* K} (hfRK : Function.Injective fRK)
    {U : Matrix ι ι B} {M : Matrix ι ι K} {c : K} (hU : U.map (fRK.comp fBR) = c • M)
    {W : GeneralLinearGroup ι R} {Y : GeneralLinearGroup ι K} {d : ι → K}
    (hM : M * Y.val = W.val.map fRK * Matrix.diagonal d) {g : B → B} {y : ι → B} {s : ι → R}
    (hs : ∀ l : ι,
      (Y⁻¹.val *ᵥ (fRK ∘ fBR ∘ g ∘ y)) l = fRK (s l) * (Y⁻¹.val *ᵥ (fRK ∘ fBR ∘ y)) l) :
    (W.val * Matrix.diagonal s * W⁻¹.val) *ᵥ (fBR ∘ (U *ᵥ y)) = fBR ∘ (U *ᵥ (g ∘ y)) := by
  have hM' : M = W.val.map fRK * Matrix.diagonal d * Y⁻¹.val := by
    simpa [Matrix.mul_assoc] using congrArg (· * Y⁻¹.val) hM
  have hrows : Y⁻¹.val *ᵥ (fRK ∘ fBR ∘ g ∘ y) =
      Matrix.diagonal (fRK ∘ s) *ᵥ (Y⁻¹.val *ᵥ (fRK ∘ fBR ∘ y)) :=
    funext fun l ↦ by simpa [Matrix.mulVec_diagonal] using hs l
  have hcomm : Matrix.diagonal (fRK ∘ s) * Matrix.diagonal d =
      Matrix.diagonal d * Matrix.diagonal (fRK ∘ s) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun l ↦ mul_comm _ _)
  have hmap (v : ι → B) : fRK ∘ fBR ∘ (U *ᵥ v) = U.map (fRK.comp fBR) *ᵥ (fRK ∘ fBR ∘ v) :=
    funext fun i ↦ by
      simpa [Function.comp_def, RingHom.comp_apply] using (fRK.comp fBR).map_mulVec U v i
  refine funext fun i ↦ hfRK ?_
  have h1 : fRK (((W.val * Matrix.diagonal s * W⁻¹.val) *ᵥ (fBR ∘ (U *ᵥ y))) i) =
      ((W.val.map fRK * Matrix.diagonal (fRK ∘ s) * W⁻¹.val.map fRK) *ᵥ
        (fRK ∘ fBR ∘ (U *ᵥ y))) i := by
    simpa [Function.comp_def, Matrix.map_mul, Matrix.diagonal_map (map_zero fRK)] using
      fRK.map_mulVec (W.val * Matrix.diagonal s * W⁻¹.val) (fBR ∘ (U *ᵥ y)) i
  rw [h1, hmap y, hU, hM', Matrix.smul_mulVec, Matrix.mulVec_smul]
  have hW : W⁻¹.val.map fRK * W.val.map fRK = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one fRK (map_zero fRK) (map_one fRK)]
  have hstep : (W.val.map fRK * Matrix.diagonal (fRK ∘ s) * W⁻¹.val.map fRK) *ᵥ
      ((W.val.map fRK * Matrix.diagonal d * Y⁻¹.val) *ᵥ (fRK ∘ fBR ∘ y)) =
      (W.val.map fRK * Matrix.diagonal d * Y⁻¹.val) *ᵥ (fRK ∘ fBR ∘ g ∘ y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (W.val.map fRK * Matrix.diagonal (fRK ∘ s)),
      ← Matrix.mul_assoc (W⁻¹.val.map fRK), ← Matrix.mul_assoc (W⁻¹.val.map fRK), hW,
      Matrix.one_mul, ← Matrix.mul_assoc (W.val.map fRK * Matrix.diagonal (fRK ∘ s)),
      Matrix.mul_assoc (W.val.map fRK), hcomm, ← Matrix.mul_assoc,
      Matrix.mul_assoc (W.val.map fRK * Matrix.diagonal d), ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hrows, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  rw [hstep, ← Matrix.smul_mulVec, ← hM', ← hU, ← hmap (g ∘ y)]
  rfl

/-- Under the hypotheses of `mulVec_map_comp_eq_of_mul_eq_mul_diagonal`, any common divisor `e : R`
of the entries of `fBR ∘ (U *ᵥ y)` also divides every entry of `fBR ∘ (U *ᵥ (g ∘ y))`. -/
theorem dvd_mulVec_comp_of_mul_eq_mul_diagonal
    {ι B R K : Type*} [Fintype ι] [DecidableEq ι] [Semiring B] [CommSemiring R] [CommSemiring K]
    {fBR : B →+* R} {fRK : R →+* K} (hfRK : Function.Injective fRK)
    {U : Matrix ι ι B} {M : Matrix ι ι K} {c : K} (hU : U.map (fRK.comp fBR) = c • M)
    {W : GeneralLinearGroup ι R} {Y : GeneralLinearGroup ι K} {d : ι → K}
    (hM : M * Y.val = W.val.map fRK * Matrix.diagonal d) {g : B → B} {y : ι → B} {s : ι → R}
    (hs : ∀ l : ι,
      (Y⁻¹.val *ᵥ (fRK ∘ fBR ∘ g ∘ y)) l = fRK (s l) * (Y⁻¹.val *ᵥ (fRK ∘ fBR ∘ y)) l)
    {e : R} (hy : ∀ l : ι, e ∣ fBR ((U *ᵥ y) l)) (i : ι) :
    e ∣ fBR ((U *ᵥ (g ∘ y)) i) := by
  have h := congrFun (mulVec_map_comp_eq_of_mul_eq_mul_diagonal hfRK hU hM hs) i
  rw [Function.comp_apply] at h
  exact h ▸ Matrix.dvd_mulVec_apply hy _ i

end DiagonalConjugation

end TauCeti
