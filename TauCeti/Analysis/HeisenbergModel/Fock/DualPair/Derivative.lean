/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Basic
public import TauCeti.Analysis.HeisenbergModel.Fock.WeilDerivative
import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Kronecker
import Mathlib.Analysis.Calculus.Deriv.ZPow
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Derivatives of the unitary pair action on matrix Fock space

The action of a unitary pair on matrices is `x ↦ h x g⁻¹`. At the identity its
velocity is `Y ⊗ 1 - 1 ⊗ Zᵀ`. We compute the derivative of the determinant-twisted
Weil action on every polynomial vector, including the scalar contribution
`γ trace Y + γ' trace Z` of the two determinant characters.

In particular the row action differentiates to
`∑ a b c, Y a b • A_(a,c) B_(b,c) + γ trace Y`, and the column action to
`-∑ a b r, Z a b • A_(r,b) B_(r,a) + γ' trace Z`. These formulas identify the
continuous unitary actions with their polynomial oscillator actions, as needed
when applying local theta correspondence to polynomial vectors.

The derivative formulas correspond to `New.Fock.isDerivedAction_detTwist` and
`New.Fock.oscillatorPair_detTwist` in [ShortProof],
`grh/src/Lib/Weil/Fock/OscillatorPair.lean` of lsernau/grh-lean at revision
72fead102f663d5c7a407964a13dc0cf9d977207 (Apache 2.0, Copyright 2026 Anthropic, PBC).
The proofs here use the existing derivative of the Fock Weil representation.

## References

* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1–48.
-/

public noncomputable section

open Complex Matrix MvPolynomial
open scoped Kronecker Matrix.Norms.L2Operator

namespace TauCeti.Fock

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ}
  {h : ℝ → unitaryGroup ε} {g : ℝ → unitaryGroup ε'}
  {Y : Matrix R R ℂ} {Z : Matrix C C ℂ} {t : ℝ}

/-- At a pair of identity matrices, the velocity of `x ↦ h x g⁻¹` is
`Y ⊗ 1 - 1 ⊗ Zᵀ`. -/
theorem hasDerivAt_pairHom_of_eq_one (hh₀ : h t = 1) (hg₀ : g t = 1)
    (hh : HasDerivAt (fun s ↦ ((h s : GL R ℂ) : Matrix R R ℂ)) Y t)
    (hg : HasDerivAt (fun s ↦ ((g s : GL C ℂ) : Matrix C C ℂ)) Z t) :
    HasDerivAt (fun s ↦ ((pairHom ε ε' (h s, g s) : GL (R × C) ℂ) :
      Matrix (R × C) (R × C) ℂ)) (Y ⊗ₖ 1 - 1 ⊗ₖ Zᵀ) t := by
  have hi : HasDerivAt (fun s ↦ ((g s : GL C ℂ) : Matrix C C ℂ)⁻¹) (-Z) t := by
    have hd := ((Matrix.hasFDerivAt_inv (A := ((g t : GL C ℂ) : Matrix C C ℂ))
      (by simp [hg₀])).restrictScalars ℝ).comp_hasDerivAt t hg
    convert! hd using 1
    -- Restriction of scalars leaves the underlying function of the differential unchanged.
    simp only [hg₀, OneMemClass.coe_one, Units.val_one, inv_one]
    change -Z = -(1 * Z * 1)
    simp
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hij := (hasDerivAt_pi.mp (hasDerivAt_pi.mp hh i.1) j.1).mul
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hi j.2) i.2)
  simpa only [pairHom_apply, GeneralLinearGroup.coe_inv, hh₀, hg₀,
    OneMemClass.coe_one, Units.val_one, kroneckerMap_apply, transpose_apply,
    Matrix.sub_apply, Matrix.neg_apply, mul_neg, sub_eq_add_neg, inv_one,
    Matrix.one_apply, eq_comm] using! hij

/-- At the identity the two determinant twists contribute
`γ trace Y + γ' trace Z`. -/
theorem hasDerivAt_pairCharacter_of_eq_one (γ γ' : ℤ) (hh₀ : h t = 1) (hg₀ : g t = 1)
    (hh : HasDerivAt (fun s ↦ ((h s : GL R ℂ) : Matrix R R ℂ)) Y t)
    (hg : HasDerivAt (fun s ↦ ((g s : GL C ℂ) : Matrix C C ℂ)) Z t) :
    HasDerivAt (fun s ↦ (pairCharacter ε ε' γ γ' (h s, g s) : ℂ))
      ((γ : ℂ) * Y.trace + (γ' : ℂ) * Z.trace) t := by
  have dh : HasDerivAt (fun s ↦ (((h s : GL R ℂ) : Matrix R R ℂ)).det) Y.trace t := by
    simpa [hh₀] using hasDerivAt_det_of_entries_adjugate
      (fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hh i) j)
  have dg : HasDerivAt (fun s ↦ (((g s : GL C ℂ) : Matrix C C ℂ)).det) Z.trace t := by
    simpa [hg₀] using hasDerivAt_det_of_entries_adjugate
      (fun i j ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hg i) j)
  have dhp := ((hasDerivAt_zpow γ (((h t : GL R ℂ) : Matrix R R ℂ).det)
    (by simp [hh₀])).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t dh
  have dgp := ((hasDerivAt_zpow γ' (((g t : GL C ℂ) : Matrix C C ℂ).det)
    (by simp [hg₀])).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t dg
  simpa [pairCharacter_apply, hh₀, hg₀, mul_comm] using! dhp.mul dgp

/-- The derivative of the determinant-twisted pair action on a polynomial vector,
along two differentiable unitary curves through the identity. -/
theorem hasDerivAt_pairWeil_polyVector_of_eq_one (γ γ' : ℤ)
    (hh₀ : h t = 1) (hg₀ : g t = 1)
    (hh : HasDerivAt (fun s ↦ ((h s : GL R ℂ) : Matrix R R ℂ)) Y t)
    (hg : HasDerivAt (fun s ↦ ((g s : GL C ℂ) : Matrix C C ℂ)) Z t)
    (P : MvPolynomial (R × C) ℂ) :
    HasDerivAt (fun s ↦ pairWeil ε ε' γ γ' (h s, g s) (polyVector _ P))
      (polyVector (pairSigns ε ε')
        (oscillatorHom ℂ (fun i ↦ pairSigns ε ε' i = 1) (Y ⊗ₖ 1 - 1 ⊗ₖ Zᵀ) P +
          ((γ : ℂ) * Y.trace + (γ' : ℂ) * Z.trace) • P)) t := by
  have hw := hasDerivAt_weilRep_polyVector_of_eq_one
    (γ := fun s ↦ pairHom ε ε' (h s, g s))
    (by simp [hh₀, hg₀, ← Prod.one_eq_mk])
    (hasDerivAt_pairHom_of_eq_one hh₀ hg₀ hh hg) P
  have hc := hasDerivAt_pairCharacter_of_eq_one γ γ' hh₀ hg₀ hh hg
  simpa only [pairWeil_apply, hh₀, hg₀, ← Prod.one_eq_mk, map_one,
    Units.val_one, one_smul, one_apply_eq_self, map_add, map_smul,
    add_comm] using! hc.smul hw

/-- The infinitesimal row action is the sum of the row raising–lowering
operators, with the trace shift from its determinant twist. -/
theorem hasDerivAt_pairWeil_left_polyVector_of_eq_one (γ γ' : ℤ) (hh₀ : h t = 1)
    (hh : HasDerivAt (fun s ↦ ((h s : GL R ℂ) : Matrix R R ℂ)) Y t)
    (P : MvPolynomial (R × C) ℂ) :
    HasDerivAt (fun s ↦ pairWeil ε ε' γ γ' (h s, 1) (polyVector _ P))
      (polyVector (pairSigns ε ε')
        ((∑ a, ∑ b, ∑ c, Y a b •
          raiseOp (pairSigns ε ε') (a, c) (lowerOp (pairSigns ε ε') (b, c) P)) +
          ((γ : ℂ) * Y.trace) • P)) t := by
  have hd := hasDerivAt_pairWeil_polyVector_of_eq_one (g := fun _ ↦ 1) (Z := 0) (ε' := ε')
    γ γ' hh₀ rfl hh
    (hasDerivAt_const t (1 : Matrix C C ℂ)) P
  simpa only [transpose_zero, kronecker_zero, sub_zero, trace_zero, mul_zero, add_zero,
    oscillatorHom_kronecker_one_apply, ← raiseOp_eq_oscRaise, ← lowerOp_eq_oscLower] using hd

/-- The infinitesimal column action has the opposite sign and transposed indices,
with the trace shift from its determinant twist. -/
theorem hasDerivAt_pairWeil_right_polyVector_of_eq_one (γ γ' : ℤ) (hg₀ : g t = 1)
    (hg : HasDerivAt (fun s ↦ ((g s : GL C ℂ) : Matrix C C ℂ)) Z t)
    (P : MvPolynomial (R × C) ℂ) :
    HasDerivAt (fun s ↦ pairWeil ε ε' γ γ' (1, g s) (polyVector _ P))
      (polyVector (pairSigns ε ε')
        (-(∑ a, ∑ b, ∑ r, Z a b •
          raiseOp (pairSigns ε ε') (r, b) (lowerOp (pairSigns ε ε') (r, a) P)) +
          ((γ' : ℂ) * Z.trace) • P)) t := by
  have hd := hasDerivAt_pairWeil_polyVector_of_eq_one (h := fun _ ↦ 1) (Y := 0) (ε := ε)
    γ γ' rfl hg₀
    (hasDerivAt_const t (1 : Matrix R R ℂ)) hg P
  simp only [zero_kronecker, zero_sub, map_neg, LinearMap.neg_apply, trace_zero,
    mul_zero, zero_add, oscillatorHom_one_kronecker_apply, transpose_apply,
    ← raiseOp_eq_oscRaise, ← lowerOp_eq_oscLower] at hd
  convert hd using 2
  congr 2
  exact Finset.sum_comm

end TauCeti.Fock
