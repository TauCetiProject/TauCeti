/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Probability.HiddenMarkovModel.Forward
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Identifiability of finite hidden Markov models from three observations

For any hidden Markov model `M : HMM S Y`, relabelling the hidden states by an equivalence
`σ : S ≃ S'` relabels the forward variable (`forward_eq_of_equiv`) and leaves the observation
likelihood unchanged at every horizon (`likelihood_eq_of_equiv`).

Conversely, for a finite-state discrete model `ofPMF init trans emit` on a discrete observation
space `Y`, if `init` has full support (`∀ s, init s ≠ 0`), the real transition matrix
`(trans s s').toReal` has nonzero determinant, and the emission rows `s ↦ (v ↦ (emit s v).toReal)`
are linearly independent over `ℝ`, then the law of the first three consecutive observations
(`likelihood y 2`) uniquely determines the model parameters among all discrete models on the same
state space up to a unique state permutation (`existsUnique_perm_of_likelihood_two_eq`,
`exists_perm_of_likelihood_two_eq`). No finiteness assumption on `Y` is needed, and no regularity
hypothesis is placed on the second model.

## Proof outline

Linear independence of the emission rows `B : S → Y → ℝ` yields a finite witness embedding
`e : S ↪ Y` (`LinearIndependent.exists_det_submatrix_ne_zero`) for which the square `S × S`
submatrix `B_e(s, t) = B(s, e t)` is invertible. Restricting the three-observation slice
`N_a(u, w) = ∑ s₁, F(u, s₁) B(s₁, a) G(s₁, w)` and its `a`-marginal
`N(u, w) = ∑ s₁, F(u, s₁) G(s₁, w)` to `u, w ∈ range e` gives square matrix identities
`Fe * Ge = Fe' * Ge'` and `Fe * diag(B · a) * Ge = Fe' * diag(B' · a) * Ge'` with `Fe, Ge`
invertible. Hence `Fe', Ge'` are invertible, `P := Fe⁻¹ * Fe'` satisfies
`diag(B · a) * P = P * diag(B' · a)` for every `a : Y`, and taking a linear combination of `e t`
with `B_e *ᵥ c` injective forces `P` to be a monomial matrix `P r s = δ_{r, σ s} lam s`
(`TauCeti.exists_perm_apply_eq_of_mul_diagonal_eq_diagonal_mul`,
`TauCeti.apply_eq_zero_of_mul_diagonal_eq_diagonal_mul`). Probability summation of `G` forces
`lam s = 1` and yields `emit' s = emit (σ s)`, linear independence of `B` gives
`trans' s s' = trans (σ s) (σ s')`, and summing `Fe' = Fe * P` over the second state and
cancelling `B_eᵀ` recovers `init' s = init (σ s)`.

## Main statements

* `TauCeti.HMM.forward_eq_of_equiv`: relabelling the states relabels the forward variable.
* `TauCeti.HMM.likelihood_eq_of_equiv`: relabelling the states preserves the likelihood at every
  horizon.
* `TauCeti.HMM.existsUnique_perm_of_likelihood_two_eq`: identifiability up to a unique state
  permutation from the horizon-2 likelihood.
* `TauCeti.HMM.exists_perm_of_likelihood_two_eq`: existential form of three-observation
  identifiability.
* `TauCeti.HMM.likelihood_two_eq_iff_exists_perm`: under the identifiability hypotheses, agreement
  at horizon `2` is equivalent to state-permutation equivalence.

## References

* E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure
  models with many observed variables*, Ann. Statist. **37** (2009), Section 6.1, Theorem 6.
* A. Anandkumar, D. Hsu and S. M. Kakade, *A method of moments for mixture models and hidden
  Markov models*, COLT 2012, Condition 3.1 and Section 4.2, Proposition 4.2.
-/

public section

noncomputable section

open Finset
open scoped ENNReal Matrix

namespace TauCeti

namespace HMM

/-! ### State-relabelling invariance -/

section Relabelling

variable {S S' Y : Type*} [MeasurableSpace Y] (M : HMM S Y) {M' : HMM S' Y}

/-- Relabelling the hidden states of `M` by an equivalence `σ : S ≃ S'` relabels the forward
variable at every time `t`. -/
theorem forward_eq_of_equiv (σ : S ≃ S') (hinit : ∀ s, M.init s = M'.init (σ s))
    (htrans : ∀ s s', M.trans s s' = M'.trans (σ s) (σ s'))
    (hdens : ∀ s v, M.dens s v = M'.dens (σ s) v) (y : ℕ → Y) (t : ℕ) (s : S) :
    M.forward y t s = M'.forward y t (σ s) := by
  induction t generalizing s with
  | zero =>
    simp [forward_zero, hinit, hdens]
  | succ t ih =>
    simp only [forward_succ, hdens]
    congr 1
    calc ∑' r, M.forward y t r * M.trans r s
        = ∑' r, M'.forward y t (σ r) * M'.trans (σ r) (σ s) := by
          simp_rw [ih, htrans]
      _ = ∑' r, M'.forward y t r * M'.trans r (σ s) :=
          σ.tsum_eq fun r ↦ M'.forward y t r * M'.trans r (σ s)

/-- Relabelling the hidden states of `M` by an equivalence `σ : S ≃ S'` preserves the likelihood
at every horizon `n`. -/
theorem likelihood_eq_of_equiv (σ : S ≃ S') (hinit : ∀ s, M.init s = M'.init (σ s))
    (htrans : ∀ s s', M.trans s s' = M'.trans (σ s) (σ s'))
    (hdens : ∀ s v, M.dens s v = M'.dens (σ s) v) (y : ℕ → Y) (n : ℕ) :
    M.likelihood y n = M'.likelihood y n := by
  simp only [likelihood_def, M.forward_eq_of_equiv σ hinit htrans hdens]
  exact σ.tsum_eq fun s ↦ M'.forward y n s

end Relabelling

/-! ### Factorization of the three-observation likelihood -/

section ThreeObsFactor

variable {S Y : Type*} [Fintype S]

/-- An observation sequence starting with `u, a, w`. -/
private def seq3 (u a w : Y) : ℕ → Y
  | 0 => u
  | 1 => a
  | _ => w

/-- The `ℝ≥0∞`-valued joint mass of the first observation `u` and the second state `s₁`. -/
private def fFactorENN (init : PMF S) (trans : S → PMF S) (emit : S → PMF Y) (u : Y)
    (s₁ : S) : ℝ≥0∞ :=
  ∑ s₀ : S, init s₀ * emit s₀ u * trans s₀ s₁

/-- The `ℝ≥0∞`-valued conditional mass of emitting `w` one step after state `s₁`. -/
private def gFactorENN (trans : S → PMF S) (emit : S → PMF Y) (s₁ : S) (w : Y) : ℝ≥0∞ :=
  ∑ s₂ : S, trans s₁ s₂ * emit s₂ w

/-- Real version of `fFactorENN`. -/
private def fFactor (init : PMF S) (trans : S → PMF S) (emit : S → PMF Y) (u : Y)
    (s₁ : S) : ℝ :=
  ∑ s₀ : S, (init s₀).toReal * (emit s₀ u).toReal * (trans s₀ s₁).toReal

/-- Real version of `gFactorENN`. -/
private def gFactor (trans : S → PMF S) (emit : S → PMF Y) (s₁ : S) (w : Y) : ℝ :=
  ∑ s₂ : S, (trans s₁ s₂).toReal * (emit s₂ w).toReal

private theorem fFactorENN_ne_top (init : PMF S) (trans : S → PMF S) (emit : S → PMF Y)
    (u : Y) (s₁ : S) : fFactorENN init trans emit u s₁ ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ ↦
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (PMF.apply_ne_top _ _)

private theorem gFactorENN_ne_top (trans : S → PMF S) (emit : S → PMF Y) (s₁ : S) (w : Y) :
    gFactorENN trans emit s₁ w ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private theorem toReal_fFactorENN (init : PMF S) (trans : S → PMF S) (emit : S → PMF Y)
    (u : Y) (s₁ : S) :
    (fFactorENN init trans emit u s₁).toReal = fFactor init trans emit u s₁ := by
  rw [fFactorENN, ENNReal.toReal_sum fun s₀ _ ↦ ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)) (PMF.apply_ne_top _ _)]
  simp [fFactor, ENNReal.toReal_mul]

private theorem toReal_gFactorENN (trans : S → PMF S) (emit : S → PMF Y) (s₁ : S) (w : Y) :
    (gFactorENN trans emit s₁ w).toReal = gFactor trans emit s₁ w := by
  rw [gFactorENN, ENNReal.toReal_sum fun s₂ _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp [gFactor, ENNReal.toReal_mul]

/-- For each state `s`, the conditional one-step emission probabilities `w ↦ gFactor s w` sum to
`1` over `Y`. -/
private theorem hasSum_gFactor (trans : S → PMF S) (emit : S → PMF Y) (s : S) :
    HasSum (fun w : Y ↦ gFactor trans emit s w) 1 := by
  have hsum := hasSum_sum fun s₂ (_ : s₂ ∈ (Finset.univ : Finset S)) ↦
    ((emit s₂).hasSum_coe_one.toReal ENNReal.one_ne_top).mul_left (trans s s₂).toReal
  simpa only [gFactor, ENNReal.toReal_one, mul_one, PMF.sum_toReal_eq_one] using hsum

variable [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- The horizon-2 likelihood factors through the middle hidden state `s₁`. -/
private theorem likelihood_seq3_two (init : PMF S) (trans : S → PMF S) (emit : S → PMF Y)
    (u a w : Y) :
    (ofPMF init trans emit).likelihood (seq3 u a w) 2 =
      ∑ s₁ : S, fFactorENN init trans emit u s₁ * emit s₁ a * gFactorENN trans emit s₁ w := by
  simp only [likelihood_def, forward_succ, forward_zero, ofPMF_init, ofPMF_trans, coe_ofPMF_dens,
    seq3, tsum_fintype, fFactorENN, gFactorENN]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ by ring

/-- Real form of the horizon-2 likelihood factorization. -/
private theorem toReal_likelihood_seq3_two (init : PMF S) (trans : S → PMF S) (emit : S → PMF Y)
    (u a w : Y) :
    ((ofPMF init trans emit).likelihood (seq3 u a w) 2).toReal =
      ∑ s₁ : S, fFactor init trans emit u s₁ * (emit s₁ a).toReal * gFactor trans emit s₁ w := by
  rw [likelihood_seq3_two, ENNReal.toReal_sum fun s₁ _ ↦ ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (fFactorENN_ne_top _ _ _ _ _) (PMF.apply_ne_top _ _))
    (gFactorENN_ne_top _ _ _ _)]
  simp_rw [ENNReal.toReal_mul, toReal_fFactorENN, toReal_gFactorENN]

/-- Marginalizing the middle observation `a : Y` out of the horizon-2 likelihood yields
`∑ s₁, fFactor u s₁ * gFactor s₁ w`. -/
private theorem sum_fFactor_mul_gFactor_eq {init init' : PMF S} {trans trans' : S → PMF S}
    {emit emit' : S → PMF Y}
    (h : ∀ y, (ofPMF init trans emit).likelihood y 2 = (ofPMF init' trans' emit').likelihood y 2)
    (u w : Y) :
    ∑ s₁ : S, fFactor init trans emit u s₁ * gFactor trans emit s₁ w =
      ∑ s₁ : S, fFactor init' trans' emit' u s₁ * gFactor trans' emit' s₁ w := by
  have hmarg (init₀ : PMF S) (trans₀ : S → PMF S) (emit₀ : S → PMF Y) :
      ∑' a : Y, (ofPMF init₀ trans₀ emit₀).likelihood (seq3 u a w) 2 =
        ∑ s₁ : S, fFactorENN init₀ trans₀ emit₀ u s₁ * gFactorENN trans₀ emit₀ s₁ w := by
    simp_rw [likelihood_seq3_two]
    rw [(hasSum_sum fun s₁ (_ : s₁ ∈ Finset.univ) ↦ CompleteLattice.summable.hasSum).tsum_eq]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have heq : ∑ s₁ : S, fFactorENN init trans emit u s₁ * gFactorENN trans emit s₁ w =
      ∑ s₁ : S, fFactorENN init' trans' emit' u s₁ * gFactorENN trans' emit' s₁ w := by
    rw [← hmarg, ← hmarg]
    exact tsum_congr fun a ↦ h (seq3 u a w)
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_sum fun s₁ _ ↦
        ENNReal.mul_ne_top (fFactorENN_ne_top _ _ _ _ _) (gFactorENN_ne_top _ _ _ _),
      ENNReal.toReal_sum fun s₁ _ ↦
        ENNReal.mul_ne_top (fFactorENN_ne_top _ _ _ _ _) (gFactorENN_ne_top _ _ _ _)] at hreal
  simpa only [ENNReal.toReal_mul, toReal_fFactorENN, toReal_gFactorENN] using hreal

end ThreeObsFactor

/-! ### Parameter recovery given a witness evaluation tuple -/

section Recovery

variable {S Y : Type*} [Fintype S] [DecidableEq S]

/-- Invertibility of the restricted forward-factor matrix `Fe = B_eᵀ * diag(init) * A`. -/
private theorem det_fFactor_matrix_ne_zero {init : PMF S} {trans : S → PMF S} {emit : S → PMF Y}
    (hinit : ∀ s, init s ≠ 0) (htrans : (Matrix.of fun s s' ↦ (trans s s').toReal).det ≠ 0)
    {e : S → Y} (hBe : (Matrix.of fun s t ↦ (emit s (e t)).toReal).det ≠ 0) :
    (Matrix.of fun t s₁ ↦ fFactor init trans emit (e t) s₁).det ≠ 0 := by
  have hFe : (Matrix.of fun t s₁ ↦ fFactor init trans emit (e t) s₁) =
      (Matrix.of fun s t ↦ (emit s (e t)).toReal)ᵀ *
        Matrix.diagonal (fun s ↦ (init s).toReal) *
        (Matrix.of fun s s' ↦ (trans s s').toReal) := by
    ext t s₁
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, fFactor, Matrix.mul_diagonal, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun s₀ _ ↦ by ring
  have hD : (Matrix.diagonal fun s ↦ (init s).toReal).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    exact fun s _ ↦ ENNReal.toReal_ne_zero.mpr ⟨hinit s, PMF.apply_ne_top _ _⟩
  rw [hFe, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hBe hD) htrans

/-- Invertibility of the restricted backward-factor matrix `Ge = A * B_e`. -/
private theorem det_gFactor_matrix_ne_zero {trans : S → PMF S} {emit : S → PMF Y}
    (htrans : (Matrix.of fun s s' ↦ (trans s s').toReal).det ≠ 0) {e : S → Y}
    (hBe : (Matrix.of fun s t ↦ (emit s (e t)).toReal).det ≠ 0) :
    (Matrix.of fun s₁ t ↦ gFactor trans emit s₁ (e t)).det ≠ 0 := by
  have hGe : (Matrix.of fun s₁ t ↦ gFactor trans emit s₁ (e t)) =
      (Matrix.of fun s s' ↦ (trans s s').toReal) *
        (Matrix.of fun s t ↦ (emit s (e t)).toReal) := by
    ext s₁ t
    simp only [Matrix.of_apply, gFactor, Matrix.mul_apply]
  rw [hGe, Matrix.det_mul]
  exact mul_ne_zero htrans hBe

/-- The restricted slice identity `Fe * diag(emit · a) * Ge = Fe' * diag(emit' · a) * Ge'` for
each middle observation `a : Y`. -/
private theorem restricted_slice_eq [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    {init init' : PMF S} {trans trans' : S → PMF S} {emit emit' : S → PMF Y} (e : S → Y) (a : Y)
    (h : ∀ y, (ofPMF init trans emit).likelihood y 2 = (ofPMF init' trans' emit').likelihood y 2) :
    (Matrix.of fun t s₁ ↦ fFactor init trans emit (e t) s₁) *
        Matrix.diagonal (fun s ↦ (emit s a).toReal) *
        (Matrix.of fun s₁ t ↦ gFactor trans emit s₁ (e t)) =
      (Matrix.of fun t s₁ ↦ fFactor init' trans' emit' (e t) s₁) *
        Matrix.diagonal (fun s ↦ (emit' s a).toReal) *
        (Matrix.of fun s₁ t ↦ gFactor trans' emit' s₁ (e t)) := by
  ext t₁ t₂
  have hlik := congrArg ENNReal.toReal (h (seq3 (e t₁) a (e t₂)))
  rw [toReal_likelihood_seq3_two, toReal_likelihood_seq3_two] at hlik
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simpa [Matrix.mul_diagonal] using hlik

/-- Constructing the invertible intertwiner `P = Fe⁻¹ * Fe'` from the horizon-2 likelihood. -/
private theorem exists_intertwiner [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    {init init' : PMF S} {trans trans' : S → PMF S} {emit emit' : S → PMF Y}
    (hinit : ∀ s, init s ≠ 0) (htrans : (Matrix.of fun s s' ↦ (trans s s').toReal).det ≠ 0)
    {e : S → Y} (hBe : (Matrix.of fun s t ↦ (emit s (e t)).toReal).det ≠ 0)
    (h : ∀ y, (ofPMF init trans emit).likelihood y 2 = (ofPMF init' trans' emit').likelihood y 2) :
    ∃ P : Matrix S S ℝ, P.det ≠ 0 ∧
      (Matrix.of fun t s₁ ↦ fFactor init' trans' emit' (e t) s₁) =
        (Matrix.of fun t s₁ ↦ fFactor init trans emit (e t) s₁) * P ∧
      (∀ w : Y, (fun s₁ ↦ gFactor trans emit s₁ w) =
        P *ᵥ fun s₁ ↦ gFactor trans' emit' s₁ w) ∧
      ∀ a : Y, Matrix.diagonal (fun s ↦ (emit s a).toReal) * P =
        P * Matrix.diagonal (fun s ↦ (emit' s a).toReal) := by
  set Fe := Matrix.of fun t s₁ ↦ fFactor init trans emit (e t) s₁
  set Ge := Matrix.of fun s₁ t ↦ gFactor trans emit s₁ (e t)
  set Fe' := Matrix.of fun t s₁ ↦ fFactor init' trans' emit' (e t) s₁
  set Ge' := Matrix.of fun s₁ t ↦ gFactor trans' emit' s₁ (e t)
  have hFe : Fe.det ≠ 0 := det_fFactor_matrix_ne_zero hinit htrans hBe
  have hGe : Ge.det ≠ 0 := det_gFactor_matrix_ne_zero htrans hBe
  have hFeU : IsUnit Fe := (Matrix.isUnit_iff_isUnit_det Fe).mpr (isUnit_iff_ne_zero.mpr hFe)
  have hFG : Fe * Ge = Fe' * Ge' := by
    ext t₁ t₂
    simpa [Fe, Ge, Fe', Ge', Matrix.mul_apply] using sum_fFactor_mul_gFactor_eq h (e t₁) (e t₂)
  have hdet' : Fe'.det * Ge'.det ≠ 0 := by
    rw [← Matrix.det_mul, ← hFG, Matrix.det_mul]
    exact mul_ne_zero hFe hGe
  have hGe'U : IsUnit Ge' :=
    (Matrix.isUnit_iff_isUnit_det Ge').mpr (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hdet'))
  let P : Matrix S S ℝ := Fe⁻¹ * Fe'
  have hFeP : Fe' = Fe * P := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Fe (isUnit_iff_ne_zero.mpr hFe), Matrix.one_mul]
  have hP : P.det ≠ 0 :=
    right_ne_zero_of_mul (by rw [← Matrix.det_mul, ← hFeP]; exact left_ne_zero_of_mul hdet')
  have hPGe' : Ge = P * Ge' := hFeU.mul_left_cancel (by rw [← Matrix.mul_assoc, ← hFeP, hFG])
  refine ⟨P, hP, hFeP, fun w ↦ ?_, fun a ↦ ?_⟩
  · refine Matrix.mulVec_injective_of_isUnit hFeU ?_
    change Fe *ᵥ (fun s₁ ↦ gFactor trans emit s₁ w) =
      Fe *ᵥ (P *ᵥ fun s₁ ↦ gFactor trans' emit' s₁ w)
    rw [Matrix.mulVec_mulVec, ← hFeP]
    ext t
    simpa [Fe, Fe', Matrix.mulVec, dotProduct] using sum_fFactor_mul_gFactor_eq h (e t) w
  · refine hFeU.mul_left_cancel (hGe'U.mul_right_cancel ?_)
    change Fe * (Matrix.diagonal (fun s ↦ (emit s a).toReal) * P) * Ge' =
      Fe * (P * Matrix.diagonal (fun s ↦ (emit' s a).toReal)) * Ge'
    rw [Matrix.mul_assoc Fe, Matrix.mul_assoc (Matrix.diagonal _), ← hPGe',
      ← Matrix.mul_assoc Fe, ← Matrix.mul_assoc Fe P, ← hFeP]
    exact restricted_slice_eq e a h

/-- Combine the per-symbol diagonal intertwining relations along `c = B_e⁻¹ *ᵥ v` for an injective
vector `v : S → ℝ`. -/
private theorem exists_inj_diagonal_intertwiner {emit emit' : S → PMF Y} {e : S → Y}
    (hBe : (Matrix.of fun s t ↦ (emit s (e t)).toReal).det ≠ 0) {P : Matrix S S ℝ}
    (hdiag : ∀ a : Y, Matrix.diagonal (fun s ↦ (emit s a).toReal) * P =
      P * Matrix.diagonal (fun s ↦ (emit' s a).toReal)) :
    ∃ v v' : S → ℝ, Function.Injective v ∧ Matrix.diagonal v * P = P * Matrix.diagonal v' := by
  set Be := Matrix.of fun s t ↦ (emit s (e t)).toReal
  let v : S → ℝ := fun s ↦ ((Fintype.equivFin S s : ℕ) : ℝ)
  have hv : Function.Injective v := fun s₁ s₂ hs ↦
    (Fintype.equivFin S).injective (Fin.ext (Nat.cast_injective hs))
  let c : S → ℝ := Be⁻¹ *ᵥ v
  have hBc : Be *ᵥ c = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Be (isUnit_iff_ne_zero.mpr hBe),
      Matrix.one_mulVec]
  refine ⟨v, fun s ↦ ∑ t, (emit' s (e t)).toReal * c t, hv, ?_⟩
  ext r s
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hvr : v r = ∑ t, (emit r (e t)).toReal * c t := by
    simpa [Matrix.mulVec, dotProduct, Be] using (congrFun hBc r).symm
  rw [hvr, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht := congrFun (congrFun (hdiag (e t)) r) s
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at ht
  linear_combination c t * ht

/-- From a scaled-permutation intertwiner `P`, normalize its scale to `1` via `HasSum` and recover
`emit' s a = emit (σ s) a` and `gFactor (σ s) w = gFactor' s w`. -/
private theorem recover_emit_and_gFactor {trans trans' : S → PMF S} {emit emit' : S → PMF Y}
    {P : Matrix S S ℝ} {σ : Equiv.Perm S} {lam : S → ℝ}
    (hPeq : ∀ r s, P r s = if r = σ s then lam s else 0)
    (hGw : ∀ w : Y, (fun s₁ ↦ gFactor trans emit s₁ w) = P *ᵥ fun s₁ ↦ gFactor trans' emit' s₁ w)
    (hdiag : ∀ a : Y, Matrix.diagonal (fun s ↦ (emit s a).toReal) * P =
      P * Matrix.diagonal (fun s ↦ (emit' s a).toReal)) :
    (∀ r s, P r s = if r = σ s then 1 else 0) ∧
      (∀ s v, emit' s v = emit (σ s) v) ∧
      ∀ s w, gFactor trans emit (σ s) w = gFactor trans' emit' s w := by
  have hg_scale (s : S) (w : Y) :
      gFactor trans emit (σ s) w = lam s * gFactor trans' emit' s w := by
    have h := congrFun (hGw w) (σ s)
    simp only [Matrix.mulVec, dotProduct, hPeq, σ.injective.eq_iff, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hlam1 (s : S) : lam s = 1 := by
    have h1 := hasSum_gFactor trans emit (σ s)
    have h2 : HasSum (fun w : Y ↦ gFactor trans emit (σ s) w) (lam s) := by
      simpa only [hg_scale, mul_one] using (hasSum_gFactor trans' emit' s).mul_left (lam s)
    exact h2.unique h1
  refine ⟨fun r s ↦ by rw [hPeq r s, hlam1 s], fun s a ↦ ?_, fun s w ↦ by
    rw [hg_scale s w, hlam1 s, one_mul]⟩
  have ha := congrFun (congrFun (hdiag a) (σ s)) s
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, hPeq, ↓reduceIte, hlam1 s, mul_one,
    one_mul] at ha
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ha.symm

omit [DecidableEq S] in
/-- Recover the transition laws `trans' s s' = trans (σ s) (σ s')` from `gFactor` and linear
independence of the emission rows. -/
private theorem recover_trans {trans trans' : S → PMF S} {emit emit' : S → PMF Y}
    (hemit : LinearIndependent ℝ fun s v ↦ (emit s v).toReal) (σ : Equiv.Perm S)
    (hemit' : ∀ s v, emit' s v = emit (σ s) v)
    (hg : ∀ s w, gFactor trans emit (σ s) w = gFactor trans' emit' s w) (s s' : S) :
    trans' s s' = trans (σ s) (σ s') := by
  have hlin : ∑ r : S, ((trans (σ s) r).toReal - (trans' s (σ.symm r)).toReal) •
      (fun w : Y ↦ (emit r w).toReal) = 0 := by
    ext w
    have hgw := hg s w
    simp only [gFactor, hemit'] at hgw
    have hreidx : ∑ r : S, (trans' s r).toReal * (emit (σ r) w).toReal =
        ∑ r : S, (trans' s (σ.symm r)).toReal * (emit r w).toReal :=
      (Equiv.sum_comp σ.symm fun r ↦ (trans' s r).toReal * (emit (σ r) w).toReal).symm.trans
        (Finset.sum_congr rfl fun r _ ↦ by simp)
    rw [hreidx] at hgw
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, hgw, sub_self]
  have hcoeff := Fintype.linearIndependent_iff.mp hemit _ hlin (σ s')
  have heq : (trans' s s').toReal = (trans (σ s) (σ s')).toReal :=
    (sub_eq_zero.mp (by simpa using hcoeff)).symm
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp heq

/-- Recover the initial law `init' s = init (σ s)` by summing `Fe' = Fe * P` over the second state
and cancelling `B_eᵀ`. -/
private theorem recover_init {init init' : PMF S} {trans trans' : S → PMF S}
    {emit emit' : S → PMF Y} {e : S → Y}
    (hBe : (Matrix.of fun s t ↦ (emit s (e t)).toReal).det ≠ 0) {P : Matrix S S ℝ}
    (hFeP : (Matrix.of fun t s₁ ↦ fFactor init' trans' emit' (e t) s₁) =
      (Matrix.of fun t s₁ ↦ fFactor init trans emit (e t) s₁) * P)
    (σ : Equiv.Perm S) (hPeq : ∀ r s, P r s = if r = σ s then 1 else 0)
    (hemit' : ∀ s v, emit' s v = emit (σ s) v) (s : S) :
    init' s = init (σ s) := by
  set Be := Matrix.of fun s t ↦ (emit s (e t)).toReal
  have hsum_f (init₀ : PMF S) (trans₀ : S → PMF S) (emit₀ : S → PMF Y) (u : Y) :
      ∑ s₁ : S, fFactor init₀ trans₀ emit₀ u s₁ =
        ∑ s₀ : S, (init₀ s₀).toReal * (emit₀ s₀ u).toReal := by
    simp only [fFactor]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  have hvec : Beᵀ *ᵥ (fun r ↦ (init' (σ.symm r)).toReal) = Beᵀ *ᵥ (fun r ↦ (init r).toReal) := by
    ext t
    have hFP (s₁ : S) :
        fFactor init' trans' emit' (e t) s₁ = fFactor init trans emit (e t) (σ s₁) := by
      simpa [Matrix.mul_apply, hPeq, mul_ite, Finset.sum_ite_eq'] using
        congrFun (congrFun hFeP t) s₁
    have hrow : ∑ s₁ : S, fFactor init' trans' emit' (e t) s₁ =
        ∑ s₁ : S, fFactor init trans emit (e t) s₁ := by
      simp_rw [hFP]
      exact Equiv.sum_comp σ fun s₁ ↦ fFactor init trans emit (e t) s₁
    rw [hsum_f, hsum_f] at hrow
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Be]
    simp_rw [mul_comm ((emit _ _).toReal)]
    rw [← hrow]
    refine (Equiv.sum_comp σ fun r ↦
      (init' (σ.symm r)).toReal * (emit r (e t)).toReal).symm.trans ?_
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [hemit', Equiv.symm_apply_apply]
  have hBeT : IsUnit Beᵀ :=
    (Matrix.isUnit_iff_isUnit_det Beᵀ).mpr (isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_transpose]))
  have hreal : (init' s).toReal = (init (σ s)).toReal := by
    simpa using congrFun (Matrix.mulVec_injective_of_isUnit hBeT hvec) (σ s)
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hreal

end Recovery

/-! ### Three-observation identifiability -/

section Identifiability

variable {S Y : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- **Identifiability of finite hidden Markov models from three consecutive observations**
(unique permutation form): if `init` has full support, the real transition matrix is invertible,
and the emission rows are linearly independent over `ℝ`, then any discrete model on `S` with the
same horizon-2 likelihood is obtained from `ofPMF init trans emit` by a unique permutation of the
states. -/
theorem existsUnique_perm_of_likelihood_two_eq (init : PMF S) (trans : S → PMF S)
    (emit : S → PMF Y) (init' : PMF S) (trans' : S → PMF S) (emit' : S → PMF Y)
    (hinit : ∀ s, init s ≠ 0) (htrans : (Matrix.of fun s s' ↦ (trans s s').toReal).det ≠ 0)
    (hemit : LinearIndependent ℝ fun s v ↦ (emit s v).toReal)
    (h : ∀ y, (ofPMF init trans emit).likelihood y 2 = (ofPMF init' trans' emit').likelihood y 2) :
    ∃! σ : Equiv.Perm S, (∀ s, init' s = init (σ s)) ∧
      (∀ s s', trans' s s' = trans (σ s) (σ s')) ∧ ∀ s v, emit' s v = emit (σ s) v := by
  obtain ⟨e, hBe⟩ := LinearIndependent.exists_det_submatrix_ne_zero
    (A := Matrix.of fun s v ↦ (emit s v).toReal) hemit
  obtain ⟨P, hP, hFeP, hGw, hdiag⟩ := exists_intertwiner hinit htrans hBe h
  obtain ⟨v, v', hv, hdiag_v⟩ := exists_inj_diagonal_intertwiner hBe hdiag
  obtain ⟨σ, hmatch⟩ := exists_perm_apply_eq_of_mul_diagonal_eq_diagonal_mul hP hdiag_v.symm
  have hPeq_lam (r s : S) : P r s = if r = σ s then P (σ s) s else 0 := by
    split_ifs with hr
    · rw [hr]
    · exact apply_eq_zero_of_mul_diagonal_eq_diagonal_mul hdiag_v.symm (hmatch s ▸ hv.ne hr)
  obtain ⟨hPeq, hemit', hg⟩ := recover_emit_and_gFactor hPeq_lam hGw hdiag
  have htrans' : ∀ s s', trans' s s' = trans (σ s) (σ s') :=
    recover_trans hemit σ hemit' hg
  have hinit' : ∀ s, init' s = init (σ s) :=
    recover_init hBe hFeP σ hPeq hemit'
  refine ⟨σ, ⟨hinit', htrans', hemit'⟩, fun τ hτ ↦ ?_⟩
  ext s
  apply hemit.injective
  ext v
  exact congrArg ENNReal.toReal ((hτ.right.right s v).symm.trans (hemit' s v))

/-- **Identifiability of finite hidden Markov models from three consecutive observations**: if
`init` has full support, the real transition matrix is invertible, and the emission rows are
linearly independent over `ℝ`, then every model on the same states with the same law of the first
three observations is obtained from `ofPMF init trans emit` by relabelling the states. -/
theorem exists_perm_of_likelihood_two_eq (init : PMF S) (trans : S → PMF S) (emit : S → PMF Y)
    (init' : PMF S) (trans' : S → PMF S) (emit' : S → PMF Y)
    (hinit : ∀ s, init s ≠ 0) (htrans : (Matrix.of fun s s' ↦ (trans s s').toReal).det ≠ 0)
    (hemit : LinearIndependent ℝ fun s v ↦ (emit s v).toReal)
    (h : ∀ y, (ofPMF init trans emit).likelihood y 2 = (ofPMF init' trans' emit').likelihood y 2) :
    ∃ σ : Equiv.Perm S, (∀ s, init' s = init (σ s)) ∧
      (∀ s s', trans' s s' = trans (σ s) (σ s')) ∧ ∀ s v, emit' s v = emit (σ s) v :=
  (existsUnique_perm_of_likelihood_two_eq init trans emit init' trans' emit'
    hinit htrans hemit h).exists

/-- Under the three-observation identifiability hypotheses, two models agree at horizon `2` if and
only if one is obtained from the other by a state permutation (in which case they agree at every
horizon). -/
theorem likelihood_two_eq_iff_exists_perm (init : PMF S) (trans : S → PMF S) (emit : S → PMF Y)
    (init' : PMF S) (trans' : S → PMF S) (emit' : S → PMF Y)
    (hinit : ∀ s, init s ≠ 0) (htrans : (Matrix.of fun s s' ↦ (trans s s').toReal).det ≠ 0)
    (hemit : LinearIndependent ℝ fun s v ↦ (emit s v).toReal) :
    (∀ y, (ofPMF init trans emit).likelihood y 2 = (ofPMF init' trans' emit').likelihood y 2) ↔
      ∃ σ : Equiv.Perm S, (∀ s, init' s = init (σ s)) ∧
        (∀ s s', trans' s s' = trans (σ s) (σ s')) ∧ ∀ s v, emit' s v = emit (σ s) v :=
  ⟨exists_perm_of_likelihood_two_eq init trans emit init' trans' emit' hinit htrans hemit,
    fun ⟨σ, hi, ht, he⟩ y ↦ ((ofPMF init' trans' emit').likelihood_eq_of_equiv
      (M' := ofPMF init trans emit) σ
      (fun s ↦ by simp [hi s]) (fun s s' ↦ by simp [ht s s'])
      (fun s v ↦ by simp [ofPMF_dens, he s v]) y 2).symm⟩

end Identifiability

/-! ### Examples and sharpness checks -/

section Examples

private def twoPMF (p q : ℝ≥0∞) (h : p + q = 1) : PMF (Fin 2) :=
  PMF.ofFintype ![p, q] (by simpa [Fin.sum_univ_two] using h)

private lemma twoPMF_zero (p q : ℝ≥0∞) (h : p + q = 1) : twoPMF p q h 0 = p := rfl
private lemma twoPMF_one (p q : ℝ≥0∞) (h : p + q = 1) : twoPMF p q h 1 = q := rfl

private lemma three_quarter_add_quarter : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private def unif2 : PMF (Fin 2) := twoPMF (1 / 2) (1 / 2) (ENNReal.add_halves 1)
private def bias0 : PMF (Fin 2) := twoPMF (3 / 4) (1 / 4) three_quarter_add_quarter
private def bias1 : PMF (Fin 2) :=
  twoPMF (1 / 4) (3 / 4) ((add_comm (1 / 4 : ℝ≥0∞) _).trans three_quarter_add_quarter)

private def step0 : PMF (Fin 2) :=
  twoPMF (5 / 8) (3 / 8) <| by
    rw [← ENNReal.add_div, show (5 : ℝ≥0∞) + 3 = 8 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]

private def step1 : PMF (Fin 2) :=
  twoPMF (3 / 8) (5 / 8) <| by
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 5 = 8 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]

private def biasPair : Fin 2 → PMF (Fin 2) := ![bias0, bias1]
private def purePair : Fin 2 → PMF (Fin 2) := ![PMF.pure 0, PMF.pure 1]
private def stepPair : Fin 2 → PMF (Fin 2) := ![step0, step1]

private lemma unif2_ne_zero (s : Fin 2) : unif2 s ≠ 0 := by
  fin_cases s <;> simp [unif2, twoPMF]

private lemma det_biasPair :
    (Matrix.of fun s s' : Fin 2 ↦ (biasPair s s').toReal).det = 1 / 2 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, biasPair, bias0, bias1, Matrix.cons_val_zero, Matrix.cons_val_one,
    twoPMF_zero, twoPMF_one, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  norm_num

private lemma det_purePair_ne_zero :
    (Matrix.of fun s s' : Fin 2 ↦ (purePair s s').toReal).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp [purePair]

private lemma not_exists_perm_biasPair_purePair :
    ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ s v, biasPair s v = purePair (σ s) v := by
  rintro ⟨σ, hσ⟩
  have hreal := congrArg ENNReal.toReal (hσ 0 0)
  generalize hx : σ 0 = x
  rw [hx] at hreal
  fin_cases x <;> simp [purePair, biasPair, bias0, twoPMF] at hreal
  norm_num at hreal

/-- The symmetric two-state model with `init = (1/2, 1/2)` and transition and emission matrices
`((3/4, 1/4), (1/4, 3/4))` satisfies all three identifiability hypotheses, with transition and
emission determinant `1/2`. -/
example :
    (∀ s : Fin 2, unif2 s ≠ 0) ∧
      (Matrix.of fun s s' : Fin 2 ↦ (biasPair s s').toReal).det = 1 / 2 ∧
      LinearIndependent ℝ fun s v : Fin 2 ↦ (biasPair s v).toReal :=
  ⟨unif2_ne_zero, det_biasPair,
    Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun s v ↦ (biasPair s v).toReal)
      (by rw [det_biasPair]; norm_num)⟩

/-- Sharpness of `htrans`: dropping `det A ≠ 0` breaks identifiability. With
`trans s = (1/2, 1/2)`, both `emit = (pure 0, pure 1)` and `emit' = ((3/4, 1/4), (1/4, 3/4))` yield
i.i.d. uniform observations at horizon `2`, while no state permutation maps `emit` to `emit'`. -/
example :
    (∀ s : Fin 2, unif2 s ≠ 0) ∧
      (LinearIndependent ℝ fun s v : Fin 2 ↦ (purePair s v).toReal) ∧
      (∀ y : ℕ → Fin 2,
        (ofPMF unif2 (fun _ ↦ unif2) purePair).likelihood y 2 =
          (ofPMF unif2 (fun _ ↦ unif2) biasPair).likelihood y 2) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ s v, biasPair s v = purePair (σ s) v := by
  have hlik (y : ℕ → Fin 2) :
      (ofPMF unif2 (fun _ ↦ unif2) purePair).likelihood y 2 =
        (ofPMF unif2 (fun _ ↦ unif2) biasPair).likelihood y 2 := by
    have hside (em : Fin 2 → PMF (Fin 2)) (hcol : ∀ v : Fin 2, em 0 v + em 1 v = 1) :
        (ofPMF unif2 (fun _ ↦ unif2) em).likelihood y 2 = 1 / 2 * (1 / 2) * (1 / 2) := by
      simp only [likelihood_def, forward_succ, forward_zero, ofPMF_init, ofPMF_trans,
        coe_ofPMF_dens, tsum_fintype, Fin.sum_univ_two, unif2, twoPMF_zero, twoPMF_one]
      have h0 := hcol (y 0)
      have h1 := hcol (y (0 + 1))
      have h2 := hcol (y (1 + 1))
      calc _ = 1 / 2 * (1 / 2) * (1 / 2) * (em 0 (y 0) + em 1 (y 0)) *
              (em 0 (y (0 + 1)) + em 1 (y (0 + 1))) * (em 0 (y (1 + 1)) + em 1 (y (1 + 1))) := by
            ring
        _ = 1 / 2 * (1 / 2) * (1 / 2) := by rw [h0, h1, h2]; ring
    rw [hside purePair (fun v ↦ by fin_cases v <;> simp [purePair]),
      hside biasPair (fun v ↦ by
        fin_cases v
        · simpa [biasPair, bias0, bias1, twoPMF] using three_quarter_add_quarter
        · simpa [biasPair, bias0, bias1, twoPMF] using
            (add_comm (1 / 4 : ℝ≥0∞) _).trans three_quarter_add_quarter)]
  exact ⟨unif2_ne_zero, Matrix.linearIndependent_rows_of_det_ne_zero det_purePair_ne_zero,
    hlik, not_exists_perm_biasPair_purePair⟩

/-- Sharpness of `hemit`: dropping linear independence of emission rows breaks identifiability.
Replacing both emission rows with `(1/2, 1/2)` gives the same horizon-2 likelihood for
`trans = biasPair` (`det = 1/2`) and `trans' = unif2`, yet no permutation maps `trans` to
`trans'`. -/
example :
    (∀ s : Fin 2, unif2 s ≠ 0) ∧
      (Matrix.of fun s s' : Fin 2 ↦ (biasPair s s').toReal).det ≠ 0 ∧
      (∀ y : ℕ → Fin 2,
        (ofPMF unif2 biasPair (fun _ ↦ unif2)).likelihood y 2 =
          (ofPMF unif2 (fun _ ↦ unif2) (fun _ ↦ unif2)).likelihood y 2) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ s s', unif2 s' = biasPair (σ s) (σ s') := by
  have hlik (y : ℕ → Fin 2) :
      (ofPMF unif2 biasPair (fun _ ↦ unif2)).likelihood y 2 =
        (ofPMF unif2 (fun _ ↦ unif2) (fun _ ↦ unif2)).likelihood y 2 := by
    have hconst (tr : Fin 2 → PMF (Fin 2)) (h0 : tr 0 0 + tr 0 1 = 1) (h1 : tr 1 0 + tr 1 1 = 1) :
        (ofPMF unif2 tr (fun _ ↦ unif2)).likelihood y 2 = 1 / 2 * (1 / 2) * (1 / 2) := by
      have hu (v : Fin 2) : unif2 v = 1 / 2 := by fin_cases v <;> rfl
      simp only [likelihood_def, forward_succ, forward_zero, ofPMF_init, ofPMF_trans,
        coe_ofPMF_dens, tsum_fintype, Fin.sum_univ_two, hu]
      calc _ = 1 / 2 * (1 / 2) * (1 / 2) * (1 / 2) *
              ((tr 0 0 + tr 1 0) * (tr 0 0 + tr 0 1) + (tr 0 1 + tr 1 1) * (tr 1 0 + tr 1 1)) := by
            ring
        _ = 1 / 2 * (1 / 2) * (1 / 2) * (1 / 2) *
              ((tr 0 0 + tr 1 0) * 1 + (tr 0 1 + tr 1 1) * 1) := by rw [h0, h1]
        _ = 1 / 2 * (1 / 2) * (1 / 2) * (1 / 2) * ((tr 0 0 + tr 0 1) + (tr 1 0 + tr 1 1)) := by
            ring
        _ = 1 / 2 * (1 / 2) * (1 / 2) * ((1 / 2) * 2) := by
            rw [h0, h1, show (1 : ℝ≥0∞) + 1 = 2 by norm_num]; ring
        _ = 1 / 2 * (1 / 2) * (1 / 2) := by
            rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num), mul_one]
    rw [hconst biasPair three_quarter_add_quarter
          ((add_comm (1 / 4 : ℝ≥0∞) _).trans three_quarter_add_quarter),
      hconst (fun _ ↦ unif2) (ENNReal.add_halves 1) (ENNReal.add_halves 1)]
  refine ⟨unif2_ne_zero, by rw [det_biasPair]; norm_num, hlik, ?_⟩
  rintro ⟨σ, hσ⟩
  have h0 := congrArg ENNReal.toReal (hσ 0 0)
  have hdiag : (biasPair (σ 0) (σ 0)).toReal = 3 / 4 := by
    generalize σ 0 = x
    fin_cases x <;> simp [biasPair, bias0, bias1, twoPMF]
  rw [hdiag] at h0
  simp only [unif2, twoPMF_zero, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h0
  norm_num at h0

/-- Sharpness of `hinit`: dropping full support of `init` breaks identifiability. With
`init = pure 0`, `emit = (pure 0, pure 1)`, and `trans 0 = pure 0`, changing `trans 1` from
`pure 1` to `(1/2, 1/2)` keeps both transition matrices invertible and leaves the horizon-2
likelihood unchanged, while no permutation relates the two models. -/
example :
    (Matrix.of fun s s' : Fin 2 ↦ (purePair s s').toReal).det ≠ 0 ∧
      (LinearIndependent ℝ fun s v : Fin 2 ↦ (purePair s v).toReal) ∧
      (∀ y : ℕ → Fin 2,
        (ofPMF (PMF.pure 0) purePair purePair).likelihood y 2 =
          (ofPMF (PMF.pure 0) ![PMF.pure 0, unif2] purePair).likelihood y 2) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ s s',
        (![PMF.pure 0, unif2] : Fin 2 → PMF (Fin 2)) s s' = purePair (σ s) (σ s') := by
  have hlik (y : ℕ → Fin 2) :
      (ofPMF (PMF.pure 0) purePair purePair).likelihood y 2 =
        (ofPMF (PMF.pure 0) ![PMF.pure 0, unif2] purePair).likelihood y 2 := by
    simp [likelihood_def, forward_succ, forward_zero, tsum_fintype, purePair]
  refine ⟨det_purePair_ne_zero,
    Matrix.linearIndependent_rows_of_det_ne_zero det_purePair_ne_zero, hlik, ?_⟩
  rintro ⟨σ, hσ⟩
  have hval : (1 / 2 : ℝ≥0∞) = purePair (σ 1) (σ 0) := by
    simpa [unif2, twoPMF] using hσ 1 0
  generalize hx1 : σ 1 = x1
  generalize hx0 : σ 0 = x0
  rw [hx1, hx0] at hval
  fin_cases x1 <;> fin_cases x0 <;> simp [purePair] at hval

/-- State relabelling cannot be avoided: swapping the two states of the symmetric model preserves
its likelihood at every horizon `n` while strictly changing the emission law of state `0`. -/
example :
    (∀ y : ℕ → Fin 2, ∀ n : ℕ,
      (ofPMF unif2 biasPair biasPair).likelihood y n =
        (ofPMF unif2 biasPair ![bias1, bias0]).likelihood y n) ∧
      (![bias1, bias0] : Fin 2 → PMF (Fin 2)) 0 0 ≠ biasPair 0 0 := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨fun y n ↦ (ofPMF unif2 biasPair biasPair).likelihood_eq_of_equiv σ
    (fun s ↦ by fin_cases s <;> simp [σ, unif2, twoPMF])
    (fun s s' ↦ by fin_cases s <;> fin_cases s' <;> simp [σ, biasPair, bias0, bias1, twoPMF])
    (fun s v ↦ by fin_cases s <;> fin_cases v <;>
      simp [σ, biasPair, bias0, bias1, twoPMF, ofPMF_dens]) y n, ?_⟩
  intro h
  have hreal := congrArg ENNReal.toReal h
  simp only [biasPair, bias0, bias1, Matrix.cons_val_zero, twoPMF_zero, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] at hreal
  norm_num at hreal

/-- Sharpness of horizon `2`: two models both satisfying all three identifiability hypotheses can
agree at horizon `1` (all pairs of observations) without being state-permutation equivalent. -/
example :
    (∀ s : Fin 2, unif2 s ≠ 0) ∧
      (Matrix.of fun s s' : Fin 2 ↦ (stepPair s s').toReal).det ≠ 0 ∧
      (LinearIndependent ℝ fun s v : Fin 2 ↦ (purePair s v).toReal) ∧
      (Matrix.of fun s s' : Fin 2 ↦ (purePair s s').toReal).det ≠ 0 ∧
      (LinearIndependent ℝ fun s v : Fin 2 ↦ (biasPair s v).toReal) ∧
      (∀ y : ℕ → Fin 2,
        (ofPMF unif2 stepPair purePair).likelihood y 1 =
          (ofPMF unif2 purePair biasPair).likelihood y 1) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ s v, biasPair s v = purePair (σ s) v := by
  have hdetS : (Matrix.of fun s s' : Fin 2 ↦ (stepPair s s').toReal).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, stepPair, step0, step1, Matrix.cons_val_zero, Matrix.cons_val_one,
      twoPMF_zero, twoPMF_one, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    norm_num
  have hlik1 (y : ℕ → Fin 2) :
      (ofPMF unif2 stepPair purePair).likelihood y 1 =
        (ofPMF unif2 purePair biasPair).likelihood y 1 := by
    simp only [likelihood_def, forward_succ, forward_zero, ofPMF_init, ofPMF_trans,
      coe_ofPMF_dens, tsum_fintype, Fin.sum_univ_two, unif2, twoPMF_zero, twoPMF_one]
    generalize y 0 = a0
    generalize y (0 + 1) = a1
    fin_cases a0 <;> fin_cases a1 <;>
      simp only [Fin.zero_eta, Fin.mk_one, purePair, stepPair, biasPair, step0, step1, bias0, bias1,
        Matrix.cons_val_zero, Matrix.cons_val_one, twoPMF_zero, twoPMF_one,
        PMF.pure_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        mul_one, mul_zero, zero_mul, add_zero, zero_add] <;>
      · apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat]
        norm_num
  exact ⟨unif2_ne_zero, hdetS, Matrix.linearIndependent_rows_of_det_ne_zero det_purePair_ne_zero,
    det_purePair_ne_zero,
    Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun s v ↦ (biasPair s v).toReal)
      (by rw [det_biasPair]; norm_num),
    hlik1, not_exists_perm_biasPair_purePair⟩

end Examples

end HMM

end TauCeti
