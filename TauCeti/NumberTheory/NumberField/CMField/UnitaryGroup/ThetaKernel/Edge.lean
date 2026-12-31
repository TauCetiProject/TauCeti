/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Uniqueness

/-!
# Corresponding parameters and the chosen joint harmonic

Let `E` be a CM field, `s`, `t` sign vectors on `n` and `n'`, and `γ`, `γ'` integer weights
and doubled Harish-Chandra parameters `l`, `l'` at the infinite places. The parameters
**correspond** when they satisfy the block rule with gap `500 (n + n') ^ 3` at every infinite
place (`TauCeti.ParamsCorrespond`); the correspondence is symmetric and is preserved by
negating the parameters. At each infinite place a **joint harmonic** for the dual pair of the
two sign vectors is chosen by choice (`TauCeti.jointHarmonicAt`), and
`TauCeti.jointHarmonic` is the product of these polynomials over the infinite places, each
in its own variables. These are the parameter data from which the edge construction is
built.

## Main definitions

* `TauCeti.ParamsCorrespond`: corresponding doubled parameters at every infinite place.
* `TauCeti.jointHarmonicAt`, `TauCeti.jointHarmonic`: the chosen joint harmonic at one place,
  and the product over the infinite places.

## Main results

* `TauCeti.paramsCorrespond_iff`: the parameters correspond if and only if they satisfy the
  block rule at every infinite place.
* `TauCeti.ParamsCorrespond.isMatching`: corresponding parameters match at every infinite
  place.
* `TauCeti.ParamsCorrespond.symm`: the correspondence is symmetric.
* `TauCeti.ParamsCorrespond.neg`: negating the parameters preserves the correspondence, with
  the signs `(-s, t)` and the weights `card n - γ`, `card n' - γ'`.
* `TauCeti.ParamsCorrespond.le_div_two_add`: for the signs `1`, the second weight satisfies
  `γ' w ≤ l w i / 2 + card n / 2`.
* `TauCeti.jointHarmonic_def`: the joint harmonic is the product over the infinite places of
  the renamed chosen polynomials.
* `TauCeti.isJointHarmonic_jointHarmonicAt`: the chosen polynomial is a joint harmonic
  whenever one exists at that place.
* `TauCeti.ParamsCorrespond.exists_prod_rename_eq_smul_jointHarmonic`: the product of
  place-wise joint harmonics for corresponding parameters is a nonzero multiple of
  `TauCeti.jointHarmonic`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Weil/Lift.lean`, declarations `New.ParamsCorrespond`,
`New.jointHarmonicAt` and `New.jointHarmonic`. Here the block rule is
`TauCeti.DiscreteSeries.IsBlockRule` with the gap `500 (n + n') ^ 3` made explicit, and the
joint harmonics are those of `TauCeti.IsJointHarmonic`.

`TauCeti.ParamsCorrespond.le_div_two_add` is adapted from
`New.Exchange.le_div_two_add_of_paramsCorrespond` in
`src/New/Determinant/AuxiliaryForms/LastPath.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean. Here the ranks are not compared.
-/

public section

noncomputable section

open NumberField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ}

/-! ### Corresponding parameters and the chosen joint harmonic -/

section ParamsCorrespondDef

variable (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ)

/-- The doubled parameters `l` for the signs `s` and `l'` for the signs `t` **correspond** for
the weights `γ`, `γ'`: at every infinite place `w` they satisfy the block rule
(`TauCeti.DiscreteSeries.IsBlockRule`) with gap `500 (card n + card n') ^ 3` for the weights
`γ w` and `γ' w`. -/
def ParamsCorrespond (s : n → ℤˣ) (t : n' → ℤˣ) : Prop :=
  ∀ w : InfinitePlace E, DiscreteSeries.IsBlockRule
    (500 * (Fintype.card n + Fintype.card n') ^ 3) s t (γ w) (γ' w) (l w) (l' w)

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- The parameters correspond if and only if they satisfy the block rule at every infinite
place. -/
theorem paramsCorrespond_iff :
    ParamsCorrespond γ γ' l l' s t ↔ ∀ w : InfinitePlace E, DiscreteSeries.IsBlockRule
      (500 * (Fintype.card n + Fintype.card n') ^ 3) s t (γ w) (γ' w) (l w) (l' w) :=
  Iff.rfl

end ParamsCorrespondDef

section ParamsCorrespondLemmas

variable {γ γ' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}
  {l' : InfinitePlace E → n' → ℤ}

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- If the parameters `l` and `l'` correspond for the weights `γ`, `γ'`, then they **match**
(`TauCeti.DiscreteSeries.IsMatching`) at every infinite place. -/
theorem ParamsCorrespond.isMatching (h : ParamsCorrespond γ γ' l l' s t) (w : InfinitePlace E) :
    DiscreteSeries.IsMatching (500 * (Fintype.card n + Fintype.card n') ^ 3) s t
      (γ w) (γ' w) (l w) (l' w) :=
  DiscreteSeries.isBlockRule_iff_isMatching.1 (h w)

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- The correspondence of parameters is symmetric: if `l`, `l'` correspond for the signs
`s`, `t` and the weights `γ`, `γ'`, then `l'`, `l` correspond for `t`, `s` and `γ'`, `γ`. -/
theorem ParamsCorrespond.symm (h : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond γ' γ l' l t s := by
  intro w
  have hw := (h w).symm
  rwa [Nat.add_comm (Fintype.card n) (Fintype.card n')] at hw

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- If the parameters `l`, `l'` correspond for the signs `s`, `t` and the weights `γ`, `γ'`,
then the negated parameters `-l`, `-l'` correspond for the signs `-s`, `t` and the weights
`card n - γ`, `card n' - γ'`. -/
theorem ParamsCorrespond.neg (h : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond (fun w ↦ Fintype.card n - γ w) (fun w ↦ Fintype.card n' - γ' w)
      (-l) (-l') (-s) t :=
  fun w ↦ (h w).neg

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- If the parameters `l` and `l'` correspond for the signs `1` and the weights `γ`, `γ'`, then
the second weight is bounded by half the entries of the first parameter:
`γ' w ≤ l w i / 2 + card n / 2` at every infinite place `w` and index `i` (in integer
division). -/
theorem ParamsCorrespond.le_div_two_add (h : ParamsCorrespond γ γ' l l' 1 1)
    (w : InfinitePlace E) (i : n) : γ' w ≤ l w i / 2 + Fintype.card n / 2 :=
  (h.isMatching w).le_div_two_add i fun _ ↦ rfl

end ParamsCorrespondLemmas

section JointHarmonicDef

variable (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ)

/-- A chosen **joint harmonic** at the infinite place `w`: a polynomial in the variables
indexed by `n' × n` satisfying `TauCeti.IsJointHarmonic` for the rows indexed by `n'` with
signs `t`, row shift `γ w` and row parameter `l' w`, and the columns indexed by `n` with
signs `s`, column shift `γ' w` and column parameter `l w`, if one exists, and an arbitrary
polynomial otherwise. -/
def jointHarmonicAt (s : n → ℤˣ) (t : n' → ℤˣ) (w : InfinitePlace E) :
    MvPolynomial (n' × n) ℂ :=
  Classical.epsilon fun P ↦ TauCeti.IsJointHarmonic ℂ (fun a ↦ decide (t a = 1))
    (fun c ↦ decide (s c = 1)) (γ w) (γ' w) (l' w) (l w) P

/-- The **joint harmonic** for the parameters `l`, `l'`: the product over the infinite places
`w` of the chosen polynomials `jointHarmonicAt γ γ' l l' w`, each in the variables of `w`. -/
def jointHarmonic (s : n → ℤˣ) (t : n' → ℤˣ) :
    MvPolynomial (InfinitePlace E × n' × n) ℂ :=
  ∏ w : InfinitePlace E, MvPolynomial.rename (fun p : n' × n ↦ (w, p))
    (jointHarmonicAt γ γ' l l' s t w)

omit [IsCMField E] in
/-- The joint harmonic is the product over the infinite places of the chosen polynomials,
each renamed into its own variables. -/
theorem jointHarmonic_def :
    jointHarmonic γ γ' l l' s t = ∏ w : InfinitePlace E, MvPolynomial.rename
      (fun p : n' × n ↦ (w, p)) (jointHarmonicAt γ γ' l l' s t w) := by
  simp only [jointHarmonic]

omit [NumberField E] [IsCMField E] in
/-- If a joint harmonic for the signs `t`, `s`, the weights `γ w`, `γ' w` and the parameters
`l' w`, `l w` exists at the infinite place `w`, then the chosen polynomial
`jointHarmonicAt γ γ' l l' s t w` is one. -/
theorem isJointHarmonic_jointHarmonicAt (w : InfinitePlace E)
    (h : ∃ P : MvPolynomial (n' × n) ℂ, TauCeti.IsJointHarmonic ℂ (fun a ↦ decide (t a = 1))
      (fun c ↦ decide (s c = 1)) (γ w) (γ' w) (l' w) (l w) P) :
    TauCeti.IsJointHarmonic ℂ (fun a ↦ decide (t a = 1)) (fun c ↦ decide (s c = 1))
      (γ w) (γ' w) (l' w) (l w) (jointHarmonicAt γ γ' l l' s t w) :=
  Classical.epsilon_spec h

omit [IsCMField E] in
/-- **Uniqueness of the product of place-wise joint harmonics.** If the parameters `l` and `l'`
correspond for the weights `γ`, `γ'` and signs `s`, `t`, and `P w` is a joint harmonic at every
infinite place `w`, then the product over the infinite places of `P w` (each renamed into its own
variables) is a nonzero scalar multiple of `TauCeti.jointHarmonic γ γ' l l' s t`. -/
theorem ParamsCorrespond.exists_prod_rename_eq_smul_jointHarmonic
    {γ γ' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ} {l' : InfinitePlace E → n' → ℤ}
    (h : ParamsCorrespond γ γ' l l' s t)
    {P : InfinitePlace E → MvPolynomial (n' × n) ℂ}
    (hP : ∀ w, TauCeti.IsJointHarmonic ℂ (fun a ↦ decide (t a = 1))
      (fun c ↦ decide (s c = 1)) (γ w) (γ' w) (l' w) (l w) (P w)) :
    ∃ c : ℂ, c ≠ 0 ∧
      ∏ w : InfinitePlace E, MvPolynomial.rename (Prod.mk w) (P w) =
        c • jointHarmonic γ γ' l l' s t := by
  have hplace (w : InfinitePlace E) :
      ∃ c : ℂ, c ≠ 0 ∧ P w = c • jointHarmonicAt γ γ' l l' s t w := by
    have hQ := isJointHarmonic_jointHarmonicAt γ γ' l l' w ⟨P w, hP w⟩
    obtain ⟨c, hc⟩ := (h.symm.isMatching w).exists_eq_smul_of_isPreJointHarmonic
      (DiscreteSeries.sub_le_five_hundred_mul_add_pow_three _ _)
      (hP w).isPreJointHarmonic hQ.isPreJointHarmonic
    exact ⟨c, fun h0 ↦ (hP w).ne_zero (by simp [hc, h0]), hc⟩
  choose c hc_ne hc_eq using hplace
  refine ⟨∏ w, c w, Finset.prod_ne_zero_iff.mpr fun w _ ↦ hc_ne w, ?_⟩
  rw [jointHarmonic_def, ← Finset.prod_smul]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [hc_eq w, map_smul]

end JointHarmonicDef

end TauCeti
