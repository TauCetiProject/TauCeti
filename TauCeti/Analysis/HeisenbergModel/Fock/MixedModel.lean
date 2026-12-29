/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
import TauCeti.Analysis.Matrix.LinftyOpMulVec

/-!
# Mixed Schrödinger–Fock models

Let `ε'` be signs on `ι'` and `ε` signs on `ι`. A *mixed model* of the Fock space `𝓕(ε')` along
`ℂ^p` reads a vector `v ∈ 𝓕(ε')` as the function `a ↦ slice a v` on `ℂ^p` with values in the smaller
Fock space `𝓕(ε)`. It is described by a decomposition `ℂ^{ι'} = L ℂ^p + I ℂ^ι + K ℂ^p` and two laws:
the Heisenberg operator of `L a' + I w + K b` translates the argument by `a'`, acts by `w` on the
value and multiplies by the phase `β₁(2a + a', b) = exp (i Im b* (2a + a'))`, and the vacuum is
read as `exp (-|a|²)` times the vacuum of `𝓕(ε)`.

The values of a mixed model decay rapidly: their moments, weighted by any power of `1 + ‖a‖`, are
bounded by a higher moment of `v`. In particular the values of a vector with finite moments have
finite moments.

## Main definitions

* `TauCeti.Fock.MixedModel`: a mixed model from the signs `ε'` to the signs `ε` along `p`.

## Main results

* `TauCeti.Fock.MixedModel.slice_eq_slice_zero_heisenbergRep`: `slice a v = slice 0 (ϱ(L a) v)`.
* `TauCeti.Fock.MixedModel.continuous_slice`: `(a, v) ↦ slice a v` is jointly continuous.
* `TauCeti.Fock.MixedModel.exists_moment_slice_le`: for all `N`, `M` there is a finite `C` with
  `(1 + ‖a‖) ^ M M_N(slice a v) ≤ C M_{N + M}(v)`.
* `TauCeti.Fock.MixedModel.hasFiniteMoments_slice`: the values of a vector with finite moments have
  finite moments.

## Provenance

Adapted from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean), at commit `bc0e48a9c6`, file
`src/Lib/Weil/MixedModel/FockSections.lean` (`New.Fock.MixedModel`,
`New.Fock.MixedModel.exists_fockMoment_slice_le`, `New.Fock.MixedModel.isSchwartzVector_slice`).

## References

* G. B. Folland, *Harmonic analysis in phase space*, Ann. of Math. Stud. 122 (1989), Chapter 1.
-/

public noncomputable section

open MeasureTheory Complex Matrix
open scoped ENNReal ComplexOrder

namespace TauCeti.Fock

variable {ι ι' p : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype p]
  [DecidableEq p]

variable (p) in
/-- A *mixed (Schrödinger–Fock) model* of `𝓕(ε')` along `ℂ^p` with values in `𝓕(ε)`, for a
decomposition `ℂ^{ι'} = L ℂ^p + I ℂ^ι + K ℂ^p`: a vector `v` is read as the function
`a ↦ slice a v`. The Heisenberg operator of `L a' + I w + K b` translates the argument by `a'`, acts
by `w` on the value and multiplies by `β₁(2a + a', b)`; the vacuum is read as `exp (-|a|²)` times
the vacuum. -/
@[ext]
structure MixedModel (ε' : ι' → ℤˣ) (ε : ι → ℤˣ) where
  /-- The directions that translate the argument in `ℂ^p`. -/
  L : Matrix ι' p ℂ
  /-- The directions that multiply by a character of `ℂ^p`. -/
  K : Matrix ι' p ℂ
  /-- The directions that act on the values, in the small Fock space. -/
  I : Matrix ι' ι ℂ
  /-- The value at `a ∈ ℂ^p`, a bounded map from the large Fock space to the small one. -/
  slice : (p → ℂ) → FockSpace ε' →L[ℂ] FockSpace ε
  /-- Every vector `y` is `L (A y) + I (W y) + K (B y)` for some matrices `A`, `W`, `B`. -/
  exists_decomp :
    ∃ (A : Matrix p ι' ℂ) (W : Matrix ι ι' ℂ) (B : Matrix p ι' ℂ),
      ∀ y : ι' → ℂ, L *ᵥ A *ᵥ y + I *ᵥ W *ᵥ y + K *ᵥ B *ᵥ y = y
  /-- The Heisenberg operator of `L a' + I w + K b` translates the argument by `a'`, acts by `w` on
  the value and multiplies by the phase `β₁(2a + a', b)`. -/
  slice_heisenbergRep (a a' : p → ℂ) (w : ι → ℂ) (b : p → ℂ) (v : FockSpace ε') :
    slice a (ReproducingModel.heisenbergRep (L *ᵥ a' + I *ᵥ w + K *ᵥ b) v) =
      heisenbergDatum (1 : p → ℤˣ) (2 • a + a') b •
        ReproducingModel.heisenbergRep w (slice (a + a') v)
  /-- The vacuum is read as the Gaussian `exp (-|a|²)` times the vacuum of the small space. -/
  slice_vacuum (a : p → ℂ) :
    slice a ReproducingModel.vacuum = cexp (-(star a ⬝ᵥ a)) • ReproducingModel.vacuum

namespace MixedModel

variable {ε' : ι' → ℤˣ} {ε : ι → ℤˣ} (h : MixedModel p ε' ε)

/-- The slice at `a` is the slice at `0` composed with Heisenberg translation along `L a`. -/
theorem slice_eq_slice_zero_heisenbergRep (a : p → ℂ) (v : FockSpace ε') :
    h.slice a v = h.slice 0 (ReproducingModel.heisenbergRep (h.L *ᵥ a) v) := by
  simpa using (h.slice_heisenbergRep 0 a 0 0 v).symm

/-- The slice map `(a, v) ↦ slice a v` of a mixed model is jointly continuous. -/
@[fun_prop]
theorem continuous_slice : Continuous fun q : (p → ℂ) × FockSpace ε' ↦ h.slice q.1 q.2 := by
  have h_eq : (fun q : (p → ℂ) × FockSpace ε' ↦ h.slice q.1 q.2) =
      fun q ↦ h.slice 0 (ReproducingModel.heisenbergRep (h.L *ᵥ q.1) q.2) :=
    funext fun q ↦ h.slice_eq_slice_zero_heisenbergRep q.1 q.2
  rw [h_eq]
  exact (h.slice 0).continuous.comp <|
    ReproducingModel.heisenbergRep.continuous_uncurry.comp <|
      (Matrix.mulVecLin h.L).continuous_of_finiteDimensional.comp continuous_fst |>.prodMk
        continuous_snd

open scoped Matrix.Norms.Operator in
/-- *Rapid decay of the values* of a mixed model: for all `N`, `M` there is a finite `C` with
`(1 + ‖a‖) ^ M M_N(slice a v) ≤ C M_{N + M}(v)` for all `a` and `v`. -/
theorem exists_moment_slice_le (N M : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (a : p → ℂ) (v : FockSpace ε'),
      (1 + ‖a‖ₑ) ^ M * moment N (h.slice a v) ≤ C * moment (N + M) v := by
  -- Expand `v` into translates `ϱ(y) e` and split `y = L (A y) + I (W y) + K (B y)`. Up to a phase,
  -- `slice a (ϱ(y) e)` is `exp (-|a + A y|²)` times the translate of the small vacuum by `W y`, and
  -- the Gaussian turns the weight `(1 + ‖a‖) ^ M` into a multiple of `(1 + ‖A y‖) ^ M`.
  obtain ⟨A, W, B, h_span⟩ := h.exists_decomp
  -- The Gaussian of `slice_vacuum` absorbs polynomial weights:
  -- `(1 + ‖a‖) ^ M |exp (-|a + b|²)| ≤ exp (M²) (1 + ‖b‖) ^ M`, as `|exp (-|u|²)| ≤ |e(u)|`.
  have h_gauss (a b : p → ℂ) :
      (1 + ‖a‖ₑ) ^ M * ‖cexp (-(star (a + b) ⬝ᵥ (a + b)))‖ₑ ≤
        ENNReal.ofReal (Real.exp (M ^ 2)) * (1 + ‖b‖ₑ) ^ M := by
    have h_tri : 1 + ‖a‖ ≤ (‖a + b‖ + 1) * (1 + ‖b‖) := by
      nlinarith only [norm_le_add_norm_add a b, norm_nonneg (a + b), norm_nonneg b]
    have h_half : ‖cexp (-(star (a + b) ⬝ᵥ (a + b)))‖ ≤ ‖gaussian p (a + b)‖ := by
      have h_nonneg := (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (a + b))).1
      rw [gaussian_eq_exp_star_dotProduct, norm_exp, norm_exp, Real.exp_le_exp, neg_re,
        div_ofNat_re, neg_re]
      linarith
    have h_le : (1 + ‖a‖) ^ M * ‖cexp (-(star (a + b) ⬝ᵥ (a + b)))‖ ≤
        Real.exp (M ^ 2) * (1 + ‖b‖) ^ M :=
      (mul_le_mul_of_nonneg_left h_half (by positivity)).trans
        (pow_mul_norm_gaussian_le M h_tri (by positivity))
    simpa (disch := positivity) [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.ofReal_add,
      ofReal_norm] using ENNReal.ofReal_le_ofReal h_le
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.exp (M ^ 2)) * (1 + ‖A‖ₑ) ^ M *
    ((1 + ‖W‖ₑ) ^ N * moment N (ReproducingModel.vacuum : FockSpace ε))
  have h_translate (a : p → ℂ) (y : ι' → ℂ) :
      (1 + ‖a‖ₑ) ^ M * moment N (h.slice a (ReproducingModel.heisenbergRep y
        ReproducingModel.vacuum)) ≤ C * (1 + ‖y‖ₑ) ^ (N + M) := by
    calc
      _ = (1 + ‖a‖ₑ) ^ M * ‖cexp (-(star (a + A *ᵥ y) ⬝ᵥ (a + A *ᵥ y)))‖ₑ *
          moment N (ReproducingModel.heisenbergRep (W *ᵥ y)
            (ReproducingModel.vacuum : FockSpace ε)) := by
        conv_lhs => rw [← h_span y, slice_heisenbergRep, slice_vacuum, map_smul]
        simp [moment_smul, mul_assoc, HeisenbergDatum.enorm_apply]
      _ ≤ ENNReal.ofReal (Real.exp (M ^ 2)) * ((1 + ‖A‖ₑ) * (1 + ‖y‖ₑ)) ^ M *
          (((1 + ‖W‖ₑ) * (1 + ‖y‖ₑ)) ^ N *
            moment N (ReproducingModel.vacuum : FockSpace ε)) := by
        grw [h_gauss, moment_heisenbergRep_le,
          linfty_op_one_add_enorm_mulVec_le A y,
          linfty_op_one_add_enorm_mulVec_le W y]
      _ = _ := by simp only [C, mul_pow, pow_add, mul_assoc, mul_comm, mul_left_comm]
  refine ⟨C, by simp [C, hasFiniteMoments_vacuum.moment_ne_top N, ENNReal.mul_eq_top],
    fun a v ↦ ?_⟩
  -- Integrate `h_translate` against `v`, with the finite non-zero weight moved to the right.
  obtain ⟨h_ne_zero, h_ne_top⟩ : (1 + ‖a‖ₑ) ^ M ≠ 0 ∧ (1 + ‖a‖ₑ) ^ M ≠ ⊤ := by simp
  rw [ENNReal.mul_le_iff_le_inv h_ne_zero h_ne_top, ← mul_assoc,
    ReproducingModel.map_eq_integral v (h.slice a)]
  refine (moment_integral_le N).trans (lintegral_moment_smul_le (fun y ↦ ?_) v)
  rw [mul_assoc, ← ENNReal.mul_le_iff_le_inv h_ne_zero h_ne_top]
  exact h_translate a y

/-- The values of a vector with finite moments have finite moments. -/
theorem hasFiniteMoments_slice (a : p → ℂ) {v : FockSpace ε'} (hv : HasFiniteMoments v) :
    HasFiniteMoments (h.slice a v) := hasFiniteMoments_iff.2 fun N ↦ by
  obtain ⟨C, hC, h_le⟩ := h.exists_moment_slice_le N 0
  have h_bound : moment N (h.slice a v) ≤ C * moment N v := by simpa using h_le a v
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (hv.moment_ne_top N)) h_bound

end MixedModel

end TauCeti.Fock
