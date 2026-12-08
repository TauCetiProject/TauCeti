/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair
public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.HeisenbergModel.Fock.HarmonicCoefficient
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Kronecker

/-!
# Positivity of the unitary pair actions at positive definite elements

For signs `ε` on rows `R` and `ε'` on columns `C`, the determinant-twisted actions
`π(h) = pairWeil ε ε' γ γ' (h, 1)` of `U(ε)` and `π'(g) = pairWeil ε ε' γ γ' (1, g)` of `U(ε')` act
on the Fock space of `R × C` matrices (`TauCeti.Fock.pairWeil`). At a positive definite `h ∈ U(ε)`
the determinant twist is trivial and `x ↦ h x` is block diagonal for the columns, so the
positivity of harmonic matrix coefficients
(`TauCeti.Fock.innerSL_polyVector_weilRep_polyVector_pos`) gives `⟨v_P, π(h) v_P⟩ > 0` for every
`P ≠ 0` killed by `∂_{(r,c)} ∂_{(r',c)}` whenever `ε r ≠ ε r'`. The same holds for `π'`, with
rows and columns exchanged.

## Main results

* `TauCeti.Fock.det_eq_one_of_posDef`: a positive definite element of `U(ε)` has determinant `1`.
* `TauCeti.Fock.innerSL_polyVector_pairWeil_left_pos`: positivity for the row action `π`.
* `TauCeti.Fock.innerSL_polyVector_pairWeil_right_pos`: positivity for the column action `π'`.

## Provenance

Adapted from leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file `src/Lib/Weil/Fock/OscillatorPair.lean`
(`New.Fock.fockInner_detTwist_pos` and the `inner_pos` fields of
`New.Fock.oscillatorPair_detTwist`).

## References

* M. Kashiwara, M. Vergne, *On the Segal–Shale–Weil representations and harmonic polynomials*,
  Invent. Math. 44 (1978), 1–47.
-/

public section

open Matrix MvPolynomial
open scoped Kronecker ComplexOrder

namespace TauCeti.Fock

open ReproducingModel

/-- A positive definite element of `U(ε)` has determinant `1`: the determinant is positive and
has modulus one. -/
theorem det_eq_one_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}
    {g : unitaryGroup ε} (hg : ((g : GL ι ℂ) : Matrix ι ι ℂ).PosDef) :
    ((g : GL ι ℂ) : Matrix ι ι ℂ).det = 1 := by
  have h_norm := Matrix.norm_det_eq_one_of_mem_unitaryGroupOf (isUnit_signMatrix (ε := ε))
    g.property
  rw [Complex.eq_coe_norm_of_nonneg hg.det_pos.le]
  simpa using h_norm

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ}

/-- Let `h ∈ U(ε)` be positive definite and let `P ≠ 0` be a polynomial in the entries of
`R × C` matrices with `∂_{(r,c)} ∂_{(r',c)} P = 0` whenever `ε r ≠ ε r'`. Then the coefficient
`⟨v_P, π(h) v_P⟩` of the row action `π(h) = pairWeil ε ε' γ γ' (h, 1)` is a positive real
number. -/
theorem innerSL_polyVector_pairWeil_left_pos (γ γ' : ℤ) {h : unitaryGroup ε}
    (hh : ((h : GL R ℂ) : Matrix R R ℂ).PosDef) {P : MvPolynomial (R × C) ℂ} (hP_ne : P ≠ 0)
    (hP : ∀ r r' c, ε r ≠ ε r' → pderiv (r, c) (pderiv (r', c) P) = 0) :
    0 < innerSL (polyVector _ P) (pairWeil ε ε' γ γ' (h, 1) (polyVector _ P)) := by
  have h_char : (pairCharacter ε ε' γ γ' (h, 1) : ℂ) = 1 := by
    simp [pairCharacter_apply, det_eq_one_of_posDef hh]
  rw [pairWeil_apply, h_char, one_smul]
  -- The matrix of `x ↦ h x` is `h ⊗ 1`, block diagonal for the columns.
  refine innerSL_polyVector_weilRep_polyVector_pos _ (d := Prod.snd) ?_ (fun i j hij ↦ ?_) hP_ne
    fun i j hij h_sign ↦ ?_
  · simpa using hh.kronecker PosDef.one
  · simp [Ne.symm hij]
  · obtain ⟨r, c⟩ := i
    obtain ⟨r', c'⟩ := j
    obtain rfl : c = c' := hij
    exact hP r r' c fun h ↦ h_sign (by simp [h])

/-- Let `g ∈ U(ε')` be positive definite and let `P ≠ 0` be a polynomial in the entries of
`R × C` matrices with `∂_{(r,c)} ∂_{(r,c')} P = 0` whenever `ε' c ≠ ε' c'`. Then the coefficient
`⟨v_P, π'(g) v_P⟩` of the column action `π'(g) = pairWeil ε ε' γ γ' (1, g)` is a positive real
number. -/
theorem innerSL_polyVector_pairWeil_right_pos (γ γ' : ℤ) {g : unitaryGroup ε'}
    (hg : ((g : GL C ℂ) : Matrix C C ℂ).PosDef) {P : MvPolynomial (R × C) ℂ} (hP_ne : P ≠ 0)
    (hP : ∀ r c c', ε' c ≠ ε' c' → pderiv (r, c) (pderiv (r, c') P) = 0) :
    0 < innerSL (polyVector _ P) (pairWeil ε ε' γ γ' (1, g) (polyVector _ P)) := by
  have h_char : (pairCharacter ε ε' γ γ' (1, g) : ℂ) = 1 := by
    simp [pairCharacter_apply, det_eq_one_of_posDef hg]
  rw [pairWeil_apply, h_char, one_smul]
  -- The matrix of `x ↦ x g⁻¹` is `1 ⊗ (g⁻¹)ᵀ`, block diagonal for the rows.
  refine innerSL_polyVector_weilRep_polyVector_pos _ (d := Prod.fst) ?_ (fun i j hij ↦ ?_) hP_ne
    fun i j hij h_sign ↦ ?_
  · simpa using PosDef.one.kronecker hg.inv.transpose
  · simp [hij]
  · obtain ⟨r, c⟩ := i
    obtain ⟨r', c'⟩ := j
    obtain rfl : r = r' := hij
    exact hP r c c' fun h ↦ h_sign (by simp [h])

end TauCeti.Fock
