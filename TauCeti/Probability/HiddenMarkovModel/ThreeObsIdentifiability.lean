/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Probability.HiddenMarkovModel.Forward
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Identifiability of finite hidden Markov models from three observations

For a finite-state hidden Markov model `M = HMM.ofPMF init trans emit` on a discrete observation
space `Y`, relabelling the hidden states by a permutation `σ : Equiv.Perm S` leaves the observation
likelihood unchanged at every horizon (`likelihood_ofPMF_eq_of_perm`).

Conversely, if `init` has full support (`∀ s, init s ≠ 0`), the real transition matrix
`(trans s s').toReal` has nonzero determinant, and the emission rows `s ↦ (v ↦ (emit s v).toReal)`
are linearly independent over `ℝ`, then the law of the first three consecutive observations
(`likelihood y 2`) uniquely determines the model parameters among all discrete models on the same
state space up to a unique state permutation (`existsUnique_perm_of_likelihood_two_eq`,
`exists_perm_of_likelihood_two_eq`). No finiteness assumption on `Y` is needed, and no regularity
hypothesis is placed on the second model.

## Proof outline

Linear independence of the emission rows `B : S → Y → ℝ` yields a finite witness tuple `e : S → Y`
for which the square `S × S` submatrix `B_e(s, t) = B(s, e t)` is invertible. Restricting the
three-observation slice `N_a(u, w) = ∑ s₁, F(u, s₁) B(s₁, a) G(s₁, w)` and its `a`-marginal
`N(u, w) = ∑ s₁, F(u, s₁) G(s₁, w)` to `u, w ∈ range e` gives square matrix identities
`Fe * Ge = Fe' * Ge'` and `Fe * diag(B · a) * Ge = Fe' * diag(B' · a) * Ge'` with `Fe, Ge`
invertible. Hence `Fe', Ge'` are invertible, `P := Fe⁻¹ * Fe'` satisfies `diag(B · a) * P = P *
diag(B' · a)` for every `a : Y`, and taking a linear combination of `e t` with `B_e *ᵥ c` injective
forces `P` to be a monomial matrix `P r s = δ_{r, σ s} lam s`. This immediately yields
`emit' s = emit (σ s)`, probability summation of `G` forces `lam s = 1`, linear independence of
`B` gives `trans' s s' = trans (σ s) (σ s')`, and cancelling `B_eᵀ` and `A` from `Fe' = Fe * P`
recovers `init' s = init (σ s)`.

## Main statements

* `TauCeti.HMM.forward_ofPMF_eq_of_perm`: permuting the states relabels the forward variable.
* `TauCeti.HMM.likelihood_ofPMF_eq_of_perm`: permuting the states preserves the likelihood at every
  horizon.
* `TauCeti.HMM.existsUnique_perm_of_likelihood_two_eq`: identifiability up to a unique state
  permutation from the horizon-2 likelihood.
* `TauCeti.HMM.exists_perm_of_likelihood_two_eq`: existential form of three-observation
  identifiability.
* `TauCeti.HMM.likelihood_two_eq_iff_exists_perm`: under the identifiability hypotheses, agreement
  at horizon `2` is equivalent to state-permutation equivalence.

## References

* E. S. Allman, C. Matias and J. A. Rhodes, *Identifiability of parameters in latent structure
  models with many observed variables*, Ann. Statist. 37 (2009), Section 6.1, Theorem 6.
* A. Anandkumar, D. Hsu and S. M. Kakade, *A method of moments for mixture models and hidden
  Markov models*, COLT 2012, Condition 3.1 and Section 4.2, Proposition 4.2.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal NNReal Matrix

namespace TauCeti

namespace HMM

/-! ### State-permutation invariance -/

section PermInvariance

variable {S Y : Type*} [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- Relabelling the hidden states of `ofPMF` by a permutation `σ` relabels the forward variable at
every time `t`. -/
theorem forward_ofPMF_eq_of_perm {init init' : PMF S} {trans trans' : S → PMF S}
    {emit emit' : S → PMF Y} (σ : Equiv.Perm S) (hinit : ∀ s, init' s = init (σ s))
    (htrans : ∀ s s', trans' s s' = trans (σ s) (σ s'))
    (hemit : ∀ s v, emit' s v = emit (σ s) v) (y : ℕ → Y) (t : ℕ) (s : S) :
    (ofPMF init' trans' emit').forward y t s = (ofPMF init trans emit).forward y t (σ s) := by
  induction t generalizing s with
  | zero =>
    simp [forward_zero, hinit, hemit]
  | succ t ih =>
    simp only [forward_succ, ofPMF_trans, coe_ofPMF_dens, hemit]
    congr 1
    calc ∑' r, (ofPMF init' trans' emit').forward y t r * trans' r s
        = ∑' r, (ofPMF init trans emit).forward y t (σ r) * trans (σ r) (σ s) := by
          simp_rw [ih, htrans]
      _ = ∑' r, (ofPMF init trans emit).forward y t r * trans r (σ s) :=
          σ.tsum_eq fun r ↦ (ofPMF init trans emit).forward y t r * trans r (σ s)

/-- Relabelling the hidden states of `ofPMF` by a permutation `σ` preserves the likelihood at every
horizon `n`. -/
theorem likelihood_ofPMF_eq_of_perm {init init' : PMF S} {trans trans' : S → PMF S}
    {emit emit' : S → PMF Y} (σ : Equiv.Perm S) (hinit : ∀ s, init' s = init (σ s))
    (htrans : ∀ s s', trans' s s' = trans (σ s) (σ s'))
    (hemit : ∀ s v, emit' s v = emit (σ s) v) (y : ℕ → Y) (n : ℕ) :
    (ofPMF init trans emit).likelihood y n = (ofPMF init' trans' emit').likelihood y n := by
  simp only [likelihood_def, forward_ofPMF_eq_of_perm σ hinit htrans hemit]
  exact (σ.tsum_eq fun s ↦ (ofPMF init trans emit).forward y n s).symm

end PermInvariance

/-! ### Linear algebra for square submatrices and diagonal intertwiners -/

section MatrixHelpers

/-- A linearly independent family of `S`-indexed functions on `Y` has an `S`-tuple of evaluation
points producing an invertible `S × S` evaluation matrix. -/
private theorem exists_eval_det_ne_zero {S Y : Type*} [Fintype S] [DecidableEq S]
    {B : S → Y → ℝ} (hB : LinearIndependent ℝ B) :
    ∃ e : S → Y, (Matrix.of fun s t ↦ B s (e t)).det ≠ 0 := by
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' ℝ (flip B)
  have htop : Submodule.span ℝ (Set.range (flip B ∘ a)) = ⊤ :=
    hspan.trans (span_flip_eq_top_iff_linearIndependent.mpr hB)
  let b : Module.Basis κ ℝ (S → ℝ) := Module.Basis.mk hli htop.ge
  have hfin : Finite κ := Module.Finite.finite_basis b
  obtain ⟨_⟩ := nonempty_fintype κ
  have hcard : Fintype.card S = Fintype.card κ := by
    simpa [Module.finrank_fintype_fun_eq_card] using Module.finrank_eq_card_basis b
  let eqv : S ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ eqv, fun hdet ↦ ?_⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hcol : LinearIndependent ℝ (fun t : S ↦ fun s : S ↦ B s (a (eqv t))) :=
    hli.comp eqv eqv.injective
  have hsum : ∑ t : S, v t • (fun s : S ↦ B s (a (eqv t))) = 0 := by
    ext s
    have hs := congrFun hv s
    simpa [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply] using hs
  exact hv0 (funext fun t ↦ Fintype.linearIndependent_iff.mp hcol v hsum t)

/-- An invertible matrix intertwining a diagonal matrix with distinct diagonal entries and another
diagonal matrix is a scaled permutation matrix. -/
private theorem exists_perm_of_diagonal_mul_eq_mul_diagonal {S : Type*} [Fintype S]
    [DecidableEq S] {P : Matrix S S ℝ} (hP : P.det ≠ 0) {v v' : S → ℝ}
    (hv : Function.Injective v) (hdiag : Matrix.diagonal v * P = P * Matrix.diagonal v') :
    ∃ (σ : Equiv.Perm S) (lam : S → ℝ), (∀ s, lam s ≠ 0) ∧
      ∀ r s, P r s = if r = σ s then lam s else 0 := by
  have hentry (r s : S) : v r * P r s = P r s * v' s := by
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using congrFun (congrFun hdiag r) s
  have hcol (s : S) : ∃ r : S, P r s ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hP (Matrix.exists_mulVec_eq_zero_iff.mp ⟨Pi.single s (1 : ℝ),
      fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h s),
      by ext r; simp [Matrix.mulVec_single, hzero r]⟩)
  choose f hf using hcol
  have hPeq (r s : S) : P r s = if r = f s then P (f s) s else 0 := by
    by_cases hr : r = f s
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      by_contra hne
      have h1 : v r = v' s := mul_right_cancel₀ hne (by rw [hentry r s, mul_comm])
      have h2 : v (f s) = v' s := mul_right_cancel₀ (hf s) (by rw [hentry (f s) s, mul_comm])
      exact hr (hv (h1.trans h2.symm))
  have hfinj : Function.Injective f := by
    intro s₁ s₂ hfeq
    by_contra hne
    let u : S → ℝ := fun t ↦
      (if t = s₁ then P (f s₂) s₂ else 0) - (if t = s₂ then P (f s₁) s₁ else 0)
    have hu0 : u ≠ 0 := fun hu ↦ hf s₂ (by simpa [u, hne] using congrFun hu s₁)
    have hPu : P *ᵥ u = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, u, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hPeq r s₁, hPeq r s₂, hfeq]
      split_ifs <;> ring
    exact hP (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu0, hPu⟩)
  let σ : Equiv.Perm S := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  exact ⟨σ, fun s ↦ P (σ s) s, fun s ↦ hf s, fun r s ↦ hPeq r s⟩

/-- Left cancellation for an invertible square matrix over `ℝ`. -/
private theorem matrix_mul_left_cancel {S : Type*} [Fintype S] [DecidableEq S]
    {A B C : Matrix S S ℝ} (hA : A.det ≠ 0) (h : A * B = A * C) : B = C := by
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  calc B = A⁻¹ * A * B := by rw [hinv, Matrix.one_mul]
    _ = A⁻¹ * (A * C) := by rw [Matrix.mul_assoc, h]
    _ = C := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

/-- Right cancellation for an invertible square matrix over `ℝ`. -/
private theorem matrix_mul_right_cancel {S : Type*} [Fintype S] [DecidableEq S]
    {A B C : Matrix S S ℝ} (hA : A.det ≠ 0) (h : B * A = C * A) : B = C := by
  have hinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  calc B = B * (A * A⁻¹) := by rw [hinv, Matrix.mul_one]
    _ = C * A * A⁻¹ := by rw [← Matrix.mul_assoc, h]
    _ = C := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- Left cancellation of `mulVec` for an invertible square matrix over `ℝ`. -/
private theorem matrix_mulVec_left_cancel {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} {x y : S → ℝ} (hA : A.det ≠ 0) (h : A *ᵥ x = A *ᵥ y) : x = y := by
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  calc x = (A⁻¹ * A) *ᵥ x := by rw [hinv, Matrix.one_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ y) := by rw [← Matrix.mulVec_mulVec, h]
    _ = (A⁻¹ * A) *ᵥ y := by rw [Matrix.mulVec_mulVec]
    _ = y := by rw [hinv, Matrix.one_mulVec]

end MatrixHelpers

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
  have hpmf (s₂ : S) : HasSum (fun w : Y ↦ (emit s₂ w).toReal) 1 := by
    have hsum := ENNReal.hasSum_toReal (f := fun w : Y ↦ emit s₂ w)
      (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
    rw [← ENNReal.tsum_toReal_eq fun w ↦ PMF.apply_ne_top _ _, PMF.tsum_coe,
      ENNReal.toReal_one] at hsum
    exact hsum
  have htrans : ∑ s₂ : S, (trans s s₂).toReal = 1 := by
    have ht := (trans s).tsum_coe
    rw [tsum_fintype] at ht
    rw [← ENNReal.toReal_sum fun s₂ _ ↦ PMF.apply_ne_top _ _, ht, ENNReal.toReal_one]
  have hsum := hasSum_sum fun s₂ (_ : s₂ ∈ (Finset.univ : Finset S)) ↦
    (hpmf s₂).mul_left (trans s s₂).toReal
  simpa only [gFactor, mul_one, htrans] using hsum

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

/-- Product-matrix formulas and invertibility for the restricted matrices `Fe` and `Ge`. -/
private theorem restricted_matrices_det_ne_zero {init : PMF S} {trans : S → PMF S}
    {emit : S → PMF Y} (hinit : ∀ s, init s ≠ 0)
    (htrans : (Matrix.of fun s s' ↦ (trans s s').toReal).det ≠ 0) {e : S → Y}
    (hBe : (Matrix.of fun s t ↦ (emit s (e t)).toReal).det ≠ 0) :
    (Matrix.of fun t s₁ ↦ fFactor init trans emit (e t) s₁) =
        (Matrix.of fun s t ↦ (emit s (e t)).toReal)ᵀ *
          Matrix.diagonal (fun s ↦ (init s).toReal) *
          (Matrix.of fun s s' ↦ (trans s s').toReal) ∧
      (Matrix.of fun s₁ t ↦ gFactor trans emit s₁ (e t)) =
        (Matrix.of fun s s' ↦ (trans s s').toReal) *
          (Matrix.of fun s t ↦ (emit s (e t)).toReal) ∧
      (Matrix.of fun t s₁ ↦ fFactor init trans emit (e t) s₁).det ≠ 0 ∧
      (Matrix.of fun s₁ t ↦ gFactor trans emit s₁ (e t)).det ≠ 0 := by
  have hFe : (Matrix.of fun t s₁ ↦ fFactor init trans emit (e t) s₁) =
      (Matrix.of fun s t ↦ (emit s (e t)).toReal)ᵀ *
        Matrix.diagonal (fun s ↦ (init s).toReal) *
        (Matrix.of fun s s' ↦ (trans s s').toReal) := by
    ext t s₁
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, fFactor, Matrix.mul_diagonal, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun s₀ _ ↦ by ring
  have hGe : (Matrix.of fun s₁ t ↦ gFactor trans emit s₁ (e t)) =
      (Matrix.of fun s s' ↦ (trans s s').toReal) *
        (Matrix.of fun s t ↦ (emit s (e t)).toReal) := by
    ext s₁ t
    simp only [Matrix.of_apply, gFactor, Matrix.mul_apply]
  have hD : (Matrix.diagonal fun s ↦ (init s).toReal).det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro s _
    exact ENNReal.toReal_ne_zero.mpr ⟨hinit s, PMF.apply_ne_top _ _⟩
  refine ⟨hFe, hGe, ?_, ?_⟩
  · rw [hFe, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hBe hD) htrans
  · rw [hGe, Matrix.det_mul]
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
  obtain ⟨_, _, hFe, hGe⟩ := restricted_matrices_det_ne_zero hinit htrans hBe
  have hFG : Fe * Ge = Fe' * Ge' := by
    ext t₁ t₂
    simpa [Fe, Ge, Fe', Ge', Matrix.mul_apply] using sum_fFactor_mul_gFactor_eq h (e t₁) (e t₂)
  have hdet' : Fe'.det * Ge'.det ≠ 0 := by
    rw [← Matrix.det_mul, ← hFG, Matrix.det_mul]
    exact mul_ne_zero hFe hGe
  let P : Matrix S S ℝ := Fe⁻¹ * Fe'
  have hFeP : Fe' = Fe * P := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Fe (isUnit_iff_ne_zero.mpr hFe), Matrix.one_mul]
  have hP : P.det ≠ 0 :=
    right_ne_zero_of_mul (by rw [← Matrix.det_mul, ← hFeP]; exact left_ne_zero_of_mul hdet')
  have hPGe' : Ge = P * Ge' := matrix_mul_left_cancel hFe (by rw [← Matrix.mul_assoc, ← hFeP, hFG])
  refine ⟨P, hP, hFeP, fun w ↦ ?_, fun a ↦ ?_⟩
  · refine matrix_mulVec_left_cancel hFe ?_
    change Fe *ᵥ (fun s₁ ↦ gFactor trans emit s₁ w) =
      Fe *ᵥ (P *ᵥ fun s₁ ↦ gFactor trans' emit' s₁ w)
    rw [Matrix.mulVec_mulVec, ← hFeP]
    ext t
    simpa [Fe, Fe', Matrix.mulVec, dotProduct] using sum_fFactor_mul_gFactor_eq h (e t) w
  · refine matrix_mul_left_cancel hFe (matrix_mul_right_cancel (right_ne_zero_of_mul hdet') ?_)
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

/-- From the intertwiner `P`, extract the state permutation `σ` and show `emit' s a = emit (σ s) a`
and `gFactor (σ s) w = gFactor' s w`. -/
private theorem recover_emit_and_gFactor {trans trans' : S → PMF S}
    {emit emit' : S → PMF Y} {e : S → Y}
    (hBe : (Matrix.of fun s t ↦ (emit s (e t)).toReal).det ≠ 0) {P : Matrix S S ℝ}
    (hP : P.det ≠ 0)
    (hGw : ∀ w : Y, (fun s₁ ↦ gFactor trans emit s₁ w) = P *ᵥ fun s₁ ↦ gFactor trans' emit' s₁ w)
    (hdiag : ∀ a : Y, Matrix.diagonal (fun s ↦ (emit s a).toReal) * P =
      P * Matrix.diagonal (fun s ↦ (emit' s a).toReal)) :
    ∃ σ : Equiv.Perm S, (∀ r s, P r s = if r = σ s then 1 else 0) ∧
      (∀ s v, emit' s v = emit (σ s) v) ∧
      ∀ s w, gFactor trans emit (σ s) w = gFactor trans' emit' s w := by
  obtain ⟨v, v', hv, hdiag_v⟩ := exists_inj_diagonal_intertwiner hBe hdiag
  obtain ⟨σ, lam, _, hPeq⟩ := exists_perm_of_diagonal_mul_eq_mul_diagonal hP hv hdiag_v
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
  refine ⟨σ, fun r s ↦ by rw [hPeq r s, hlam1 s], fun s a ↦ ?_, fun s w ↦ by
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

/-- Recover the initial law `init' s = init (σ s)` from `Fe' = Fe * P` once `emit'` and `trans'`
are recovered. -/
private theorem recover_init {init init' : PMF S} {trans trans' : S → PMF S}
    {emit emit' : S → PMF Y} (hinit : ∀ s, init s ≠ 0)
    (htrans : (Matrix.of fun s s' ↦ (trans s s').toReal).det ≠ 0) {e : S → Y}
    (hBe : (Matrix.of fun s t ↦ (emit s (e t)).toReal).det ≠ 0) {P : Matrix S S ℝ}
    (hFeP : (Matrix.of fun t s₁ ↦ fFactor init' trans' emit' (e t) s₁) =
      (Matrix.of fun t s₁ ↦ fFactor init trans emit (e t) s₁) * P)
    (σ : Equiv.Perm S) (hPeq : ∀ r s, P r s = if r = σ s then 1 else 0)
    (hemit' : ∀ s v, emit' s v = emit (σ s) v)
    (htrans' : ∀ s s', trans' s s' = trans (σ s) (σ s')) (s : S) :
    init' s = init (σ s) := by
  set Be := Matrix.of fun s t ↦ (emit s (e t)).toReal
  set A := Matrix.of fun s s' ↦ (trans s s').toReal
  have hFe_eq := (restricted_matrices_det_ne_zero hinit htrans hBe).left
  have hmat : Beᵀ * Matrix.diagonal (fun r ↦ (init' (σ.symm r)).toReal) * A =
      Beᵀ * Matrix.diagonal (fun r ↦ (init r).toReal) * A := by
    ext t s'
    have hFP := congrFun (congrFun hFeP t) (σ.symm s')
    simp only [Matrix.mul_apply, hPeq, mul_ite, mul_one, mul_zero, Equiv.apply_symm_apply,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply] at hFP
    have hR : (Beᵀ * Matrix.diagonal (fun r ↦ (init r).toReal) * A) t s' =
        fFactor init trans emit (e t) s' := by
      simpa [Be, A] using (congrFun (congrFun hFe_eq t) s').symm
    rw [hR, ← hFP, Matrix.mul_apply]
    simp only [fFactor, hemit', htrans', Equiv.apply_symm_apply, Matrix.mul_diagonal,
      Matrix.transpose_apply, Matrix.of_apply, Be, A]
    refine (Equiv.sum_comp σ fun r ↦
      (emit r (e t)).toReal * (init' (σ.symm r)).toReal * (trans r s').toReal).symm.trans ?_
    refine Finset.sum_congr rfl fun r _ ↦ by simp only [Equiv.symm_apply_apply]; ring
  have hBeT : Beᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hdiag : Matrix.diagonal (fun r ↦ (init' (σ.symm r)).toReal) =
      Matrix.diagonal (fun r ↦ (init r).toReal) :=
    matrix_mul_left_cancel hBeT (matrix_mul_right_cancel htrans hmat)
  have hreal : (init' s).toReal = (init (σ s)).toReal := by
    simpa using congrFun (congrFun hdiag (σ s)) (σ s)
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp hreal

end Recovery

/-! ### Three-observation identifiability -/

section Identifiability

variable {S Y : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- **Identifiability of finite hidden Markov models from three consecutive observations**
(unique permutation form): if `init` has full support, the real transition matrix is invertible,
and the emission rows are linearly independent over `ℝ`, then any discrete model on `S` with the
same horizon-2 likelihood is obtained from `M` by a unique permutation of the states. -/
theorem existsUnique_perm_of_likelihood_two_eq (init : PMF S) (trans : S → PMF S)
    (emit : S → PMF Y) (init' : PMF S) (trans' : S → PMF S) (emit' : S → PMF Y)
    (hinit : ∀ s, init s ≠ 0) (htrans : (Matrix.of fun s s' ↦ (trans s s').toReal).det ≠ 0)
    (hemit : LinearIndependent ℝ fun s v ↦ (emit s v).toReal)
    (h : ∀ y, (ofPMF init trans emit).likelihood y 2 = (ofPMF init' trans' emit').likelihood y 2) :
    ∃! σ : Equiv.Perm S, (∀ s, init' s = init (σ s)) ∧
      (∀ s s', trans' s s' = trans (σ s) (σ s')) ∧ ∀ s v, emit' s v = emit (σ s) v := by
  obtain ⟨e, hBe⟩ := exists_eval_det_ne_zero hemit
  obtain ⟨P, hP, hFeP, hGw, hdiag⟩ := exists_intertwiner hinit htrans hBe h
  obtain ⟨σ, hPeq, hemit', hg⟩ := recover_emit_and_gFactor hBe hP hGw hdiag
  have htrans' : ∀ s s', trans' s s' = trans (σ s) (σ s') :=
    recover_trans hemit σ hemit' hg
  have hinit' : ∀ s, init' s = init (σ s) :=
    recover_init hinit htrans hBe hFeP σ hPeq hemit' htrans'
  refine ⟨σ, ⟨hinit', htrans', hemit'⟩, fun τ hτ ↦ ?_⟩
  ext s
  apply hemit.injective
  ext v
  have hveq : emit (τ s) v = emit (σ s) v := (hτ.right.right s v).symm.trans (hemit' s v)
  exact congrArg ENNReal.toReal hveq

/-- **Identifiability of finite hidden Markov models from three consecutive observations**: if
`init` has full support, the real transition matrix is invertible, and the emission rows are
linearly independent over `ℝ`, then every model on the same states with the same law of the first
three observations is obtained from `M` by relabelling the states. -/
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
    fun ⟨σ, hi, ht, he⟩ y ↦ likelihood_ofPMF_eq_of_perm σ hi ht he y 2⟩

end Identifiability

/-! ### Examples and sharpness checks -/

section Examples

private def twoPMF (p q : ℝ≥0∞) (h : p + q = 1) : PMF (Fin 2) :=
  PMF.ofFintype ![p, q] (by simpa [Fin.sum_univ_two] using h)

private lemma twoPMF_zero (p q : ℝ≥0∞) (h : p + q = 1) : twoPMF p q h 0 = p := rfl
private lemma twoPMF_one (p q : ℝ≥0∞) (h : p + q = 1) : twoPMF p q h 1 = q := rfl

private lemma half_add_half : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
  rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma three_quarter_add_quarter : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma quarter_add_three_quarter : (1 / 4 : ℝ≥0∞) + 3 / 4 = 1 := by
  rw [add_comm, three_quarter_add_quarter]

private lemma five_eighth_add_three_eighth : (5 / 8 : ℝ≥0∞) + 3 / 8 = 1 := by
  rw [← ENNReal.add_div, show (5 : ℝ≥0∞) + 3 = 8 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

private lemma three_eighth_add_five_eighth : (3 / 8 : ℝ≥0∞) + 5 / 8 = 1 := by
  rw [add_comm, five_eighth_add_three_eighth]

private def unif2 : PMF (Fin 2) := twoPMF (1 / 2) (1 / 2) half_add_half
private def bias0 : PMF (Fin 2) := twoPMF (3 / 4) (1 / 4) three_quarter_add_quarter
private def bias1 : PMF (Fin 2) := twoPMF (1 / 4) (3 / 4) quarter_add_three_quarter
private def step0 : PMF (Fin 2) := twoPMF (5 / 8) (3 / 8) five_eighth_add_three_eighth
private def step1 : PMF (Fin 2) := twoPMF (3 / 8) (5 / 8) three_eighth_add_five_eighth

private def biasPair : Fin 2 → PMF (Fin 2) := ![bias0, bias1]
private def purePair : Fin 2 → PMF (Fin 2) := ![PMF.pure 0, PMF.pure 1]
private def stepPair : Fin 2 → PMF (Fin 2) := ![step0, step1]

private lemma toReal_div_nat (a b : ℕ) : ((a : ℝ≥0∞) / (b : ℝ≥0∞)).toReal = (a : ℝ) / (b : ℝ) := by
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma linearIndependent_fin2_of_det_ne_zero {B : Fin 2 → Fin 2 → ℝ}
    (hdet : (Matrix.of B).det ≠ 0) : LinearIndependent ℝ B :=
  Matrix.linearIndependent_rows_of_det_ne_zero hdet

private lemma fin2_eq (x : Fin 2) : x = 0 ∨ x = 1 := by omega

private lemma not_exists_perm_biasPair_purePair :
    ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ s v, biasPair s v = purePair (σ s) v := by
  rintro ⟨σ, hσ⟩
  have hreal := congrArg ENNReal.toReal (hσ 0 0)
  rcases fin2_eq (σ 0) with h | h <;> simp [h, purePair, biasPair, bias0, twoPMF] at hreal
  norm_num at hreal

/-- Check 1: the symmetric two-state model with `init = (1/2, 1/2)` and transition and emission
matrices `((3/4, 1/4), (1/4, 3/4))` satisfies all three identifiability hypotheses, with transition
and emission determinant `1/2`. -/
example :
    (∀ s : Fin 2, unif2 s ≠ 0) ∧
      (Matrix.of fun s s' : Fin 2 ↦ (biasPair s s').toReal).det = 1 / 2 ∧
      LinearIndependent ℝ fun s v : Fin 2 ↦ (biasPair s v).toReal := by
  have hdet : (Matrix.of fun s s' : Fin 2 ↦ (biasPair s s').toReal).det = 1 / 2 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, biasPair, bias0, bias1, Matrix.cons_val_zero, Matrix.cons_val_one,
      twoPMF_zero, twoPMF_one, show (3 / 4 : ℝ≥0∞) = (3 : ℕ) / (4 : ℕ) by norm_num,
      show (1 / 4 : ℝ≥0∞) = (1 : ℕ) / (4 : ℕ) by norm_num, toReal_div_nat]
    norm_num
  refine ⟨fun s ↦ by fin_cases s <;> simp [unif2, twoPMF], hdet,
    linearIndependent_fin2_of_det_ne_zero (by rw [hdet]; norm_num)⟩

/-- Check 2 (sharpness of `htrans`): dropping `det A ≠ 0` breaks identifiability. With
`trans s = (1/2, 1/2)`, both `emit = (pure 0, pure 1)` and `emit' = ((3/4, 1/4), (1/4, 3/4))` yield
i.i.d. uniform observations at horizon `2`, while no state permutation maps `emit` to `emit'`. -/
example :
    (∀ s : Fin 2, unif2 s ≠ 0) ∧
      (LinearIndependent ℝ fun s v : Fin 2 ↦ (purePair s v).toReal) ∧
      (∀ y : ℕ → Fin 2,
        (ofPMF unif2 (fun _ ↦ unif2) purePair).likelihood y 2 =
          (ofPMF unif2 (fun _ ↦ unif2) biasPair).likelihood y 2) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ s v, biasPair s v = purePair (σ s) v := by
  have hli : LinearIndependent ℝ fun s v : Fin 2 ↦ (purePair s v).toReal := by
    refine linearIndependent_fin2_of_det_ne_zero ?_
    rw [Matrix.det_fin_two]
    simp [purePair]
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
        · simpa [biasPair, bias0, bias1, twoPMF] using quarter_add_three_quarter)]
  exact ⟨fun s ↦ by fin_cases s <;> simp [unif2, twoPMF], hli, hlik,
    not_exists_perm_biasPair_purePair⟩

/-- Check 3 (sharpness of `hemit`): dropping linear independence of emission rows breaks
identifiability. Replacing both emission rows with `(1/2, 1/2)` gives the same horizon-2 likelihood
for `trans = biasPair` (`det = 1/2`) and `trans' = unif2`, yet no permutation maps `trans` to
`trans'`. -/
example :
    (∀ s : Fin 2, unif2 s ≠ 0) ∧
      (Matrix.of fun s s' : Fin 2 ↦ (biasPair s s').toReal).det ≠ 0 ∧
      (∀ y : ℕ → Fin 2,
        (ofPMF unif2 biasPair (fun _ ↦ unif2)).likelihood y 2 =
          (ofPMF unif2 (fun _ ↦ unif2) (fun _ ↦ unif2)).likelihood y 2) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ s s', unif2 s' = biasPair (σ s) (σ s') := by
  have hdet : (Matrix.of fun s s' : Fin 2 ↦ (biasPair s s').toReal).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, biasPair, bias0, bias1, Matrix.cons_val_zero, Matrix.cons_val_one,
      twoPMF_zero, twoPMF_one, show (3 / 4 : ℝ≥0∞) = (3 : ℕ) / (4 : ℕ) by norm_num,
      show (1 / 4 : ℝ≥0∞) = (1 : ℕ) / (4 : ℕ) by norm_num, toReal_div_nat]
    norm_num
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
    rw [hconst biasPair three_quarter_add_quarter quarter_add_three_quarter,
      hconst (fun _ ↦ unif2) half_add_half half_add_half]
  refine ⟨fun s ↦ by fin_cases s <;> simp [unif2, twoPMF], hdet, hlik, ?_⟩
  rintro ⟨σ, hσ⟩
  have h0 := congrArg ENNReal.toReal (hσ 0 0)
  have hdiag : (biasPair (σ 0) (σ 0)).toReal = 3 / 4 := by
    rcases fin2_eq (σ 0) with h | h <;> simp [h, biasPair, bias0, bias1, twoPMF]
  rw [hdiag, show unif2 0 = (1 : ℕ) / (2 : ℕ) by simp [unif2, twoPMF], toReal_div_nat] at h0
  norm_num at h0

/-- Check 4 (sharpness of `hinit`): dropping full support of `init` breaks identifiability. With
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
  have hdet : (Matrix.of fun s s' : Fin 2 ↦ (purePair s s').toReal).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [purePair]
  have hlik (y : ℕ → Fin 2) :
      (ofPMF (PMF.pure 0) purePair purePair).likelihood y 2 =
        (ofPMF (PMF.pure 0) ![PMF.pure 0, unif2] purePair).likelihood y 2 := by
    simp [likelihood_def, forward_succ, forward_zero, tsum_fintype, purePair]
  refine ⟨hdet, linearIndependent_fin2_of_det_ne_zero hdet, hlik, ?_⟩
  rintro ⟨σ, hσ⟩
  have hval : (1 / 2 : ℝ≥0∞) = purePair (σ 1) (σ 0) := by
    simpa [unif2, twoPMF] using hσ 1 0
  rcases fin2_eq (σ 1) with h1 | h1 <;>
    rcases fin2_eq (σ 0) with h0 | h0 <;> simp [h1, h0, purePair] at hval

/-- Check 5: relabelling cannot be avoided — swapping the two states of the symmetric model
preserves its likelihood at every horizon `n` while strictly changing the emission law of state
`0`. -/
example :
    (∀ y : ℕ → Fin 2, ∀ n : ℕ,
      (ofPMF unif2 biasPair biasPair).likelihood y n =
        (ofPMF unif2 biasPair ![bias1, bias0]).likelihood y n) ∧
      (![bias1, bias0] : Fin 2 → PMF (Fin 2)) 0 0 ≠ biasPair 0 0 := by
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨fun y n ↦ likelihood_ofPMF_eq_of_perm σ
    (fun s ↦ by fin_cases s <;> simp [σ, unif2, twoPMF])
    (fun s s' ↦ by fin_cases s <;> fin_cases s' <;> simp [σ, biasPair, bias0, bias1, twoPMF])
    (fun s v ↦ by fin_cases s <;> fin_cases v <;> simp [σ, biasPair, bias0, bias1, twoPMF]) y n, ?_⟩
  intro h
  have hreal := congrArg ENNReal.toReal h
  simp only [biasPair, bias0, bias1, Matrix.cons_val_zero, twoPMF_zero,
    show (1 / 4 : ℝ≥0∞) = (1 : ℕ) / (4 : ℕ) by norm_num,
    show (3 / 4 : ℝ≥0∞) = (3 : ℕ) / (4 : ℕ) by norm_num, toReal_div_nat] at hreal
  norm_num at hreal

/-- Check 6 (sharpness of horizon `2`): two models both satisfying all three identifiability
hypotheses can agree at horizon `1` (all pairs of observations) without being state-permutation
equivalent. -/
example :
    (∀ s : Fin 2, unif2 s ≠ 0) ∧
      (Matrix.of fun s s' : Fin 2 ↦ (stepPair s s').toReal).det ≠ 0 ∧
      (LinearIndependent ℝ fun s v : Fin 2 ↦ (purePair s v).toReal) ∧
      (∀ y : ℕ → Fin 2,
        (ofPMF unif2 stepPair purePair).likelihood y 1 =
          (ofPMF unif2 purePair biasPair).likelihood y 1) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ s v, biasPair s v = purePair (σ s) v := by
  have hdetS : (Matrix.of fun s s' : Fin 2 ↦ (stepPair s s').toReal).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, stepPair, step0, step1, Matrix.cons_val_zero, Matrix.cons_val_one,
      twoPMF_zero, twoPMF_one, show (5 / 8 : ℝ≥0∞) = (5 : ℕ) / (8 : ℕ) by norm_num,
      show (3 / 8 : ℝ≥0∞) = (3 : ℕ) / (8 : ℕ) by norm_num, toReal_div_nat]
    norm_num
  have hliP : LinearIndependent ℝ fun s v : Fin 2 ↦ (purePair s v).toReal := by
    refine linearIndependent_fin2_of_det_ne_zero ?_
    rw [Matrix.det_fin_two]
    simp [purePair]
  have hlik1 (y : ℕ → Fin 2) :
      (ofPMF unif2 stepPair purePair).likelihood y 1 =
        (ofPMF unif2 purePair biasPair).likelihood y 1 := by
    simp only [likelihood_def, forward_succ, forward_zero, ofPMF_init, ofPMF_trans,
      coe_ofPMF_dens, tsum_fintype, Fin.sum_univ_two, unif2, twoPMF_zero, twoPMF_one]
    rcases fin2_eq (y 0) with h0 | h0 <;>
      rcases fin2_eq (y (0 + 1)) with h1 | h1 <;>
      simp only [h0, h1, purePair, stepPair, biasPair, step0, step1, bias0, bias1,
        Matrix.cons_val_zero, Matrix.cons_val_one, twoPMF_zero, twoPMF_one,
        PMF.pure_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        mul_one, mul_zero, zero_mul, add_zero, zero_add] <;>
      · apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat]
        norm_num
  exact ⟨fun s ↦ by fin_cases s <;> simp [unif2, twoPMF], hdetS, hliP, hlik1,
    not_exists_perm_biasPair_purePair⟩

end Examples

end HMM

end TauCeti
