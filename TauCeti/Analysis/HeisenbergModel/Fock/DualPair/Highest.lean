/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Derivative
public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Staircase

/-!
# Weights of the unitary pair action on staircase products

The unitary pair `U(ε) × U(ε')` acts on the matrix Fock space by the determinant-twisted Weil
action `TauCeti.Fock.pairWeil` of `x ↦ h x g⁻¹`. Its derivative on polynomial vectors
(`TauCeti/Analysis/HeisenbergModel/Fock/DualPair/Derivative.lean`) is the oscillator action of
`Y ⊗ 1 - 1 ⊗ Zᵀ` plus a trace term. This file identifies it with the algebraic actions
`TauCeti.fockRowHom` and `TauCeti.fockColHom` of the Fock module of the dual pair, for the Boolean
signs `ε r = 1` and `ε' c = 1`, which are the oscillator actions of `Y ⊗ 1` and `1 ⊗ Z` up to a
trace shift (`TauCeti.fockRowHom_apply`, `TauCeti.fockColHom_apply`):

* along curves with velocities `Y` and `Z`, the derivative is
  `fockRowHom Y - fockColHom Zᵀ + (γ - |C| / 2) tr Y + (γ' + |R| / 2) tr Z`
  (`TauCeti.Fock.hasDerivAt_pairWeil_polyVector_fockRowHom_sub_fockColHom`);
* in particular, along a row curve with velocity `Y`, the derivative is
  `fockRowHom Y + (γ - |C| / 2) tr Y`
  (`TauCeti.Fock.hasDerivAt_pairWeil_left_polyVector_fockRowHom`);
* along a column curve with velocity `Z`, it is `-fockColHom Zᵀ + (γ' + |R| / 2) tr Z`
  (`TauCeti.Fock.hasDerivAt_pairWeil_right_polyVector_fockColHom`).

So a weight vector of weight `ν` for the diagonal matrix units, such as a `K`-highest polynomial,
gives a weight vector of the analytic action along diagonal curves
(`TauCeti.Fock.hasDerivAt_pairWeil_left_polyVector_of_map_single_self`,
`TauCeti.Fock.hasDerivAt_pairWeil_right_polyVector_of_map_single_self`). For the staircase products
of nested minors (`TauCeti.staircaseProd`), the jointly highest vectors of the dual pair of a
definite and an indefinite unitary group, this computes their two weights for the analytic pair
action (`TauCeti.Fock.hasDerivAt_pairWeil_left_polyVector_staircaseProd`,
`TauCeti.Fock.hasDerivAt_pairWeil_right_polyVector_staircaseProd`).

## References

* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1–48.
* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `grh/src/Lib/Weil/Lift.lean` and `grh/src/Lib/Weil/Fock/OscillatorPair.lean`, declarations
  `New.isJointHighest_prod_det_pow_staircaseWeight` and `New.Fock.oscillatorPair_detTwist`.
-/

public section

open Matrix Finset Function MvPolynomial
open scoped Kronecker Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Fock

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ}
  {h : ℝ → unitaryGroup ε} {g : ℝ → unitaryGroup ε'}
  {Y : Matrix R R ℂ} {Z : Matrix C C ℂ} {t : ℝ}

/-- The parity of the pair signs is that of the Boolean signs `ε r = 1`, `ε' c = 1`. -/
theorem oscillatorHom_pairSigns :
    oscillatorHom ℂ (fun i ↦ pairSigns ε ε' i = 1) =
      oscillatorHom ℂ (IsEvenPair (fun r ↦ decide (ε r = 1)) (fun c ↦ decide (ε' c = 1))) := by
  refine oscillatorHom_congr ℂ fun ⟨r, c⟩ ↦ ?_
  rcases Int.units_eq_one_or (ε r) with h₁ | h₁ <;>
    rcases Int.units_eq_one_or (ε' c) with h₂ | h₂ <;>
    simp [pairSigns_apply, isEvenPair_iff, h₁, h₂]

/-- **The infinitesimal pair action is the Fock row action minus the contragredient column
action.** Along unitary curves through the identity with velocities `Y` and `Z`, the derivative
of the pair action on a polynomial vector is that of `TauCeti.fockRowHom Y - TauCeti.fockColHom Zᵀ`,
shifted by `(γ - |C| / 2) tr Y + (γ' + |R| / 2) tr Z`. -/
theorem hasDerivAt_pairWeil_polyVector_fockRowHom_sub_fockColHom (γ γ' : ℤ) (hh₀ : h t = 1)
    (hg₀ : g t = 1) (hh : HasDerivAt (fun s ↦ ((h s : GL R ℂ) : Matrix R R ℂ)) Y t)
    (hg : HasDerivAt (fun s ↦ ((g s : GL C ℂ) : Matrix C C ℂ)) Z t)
    (P : MvPolynomial (R × C) ℂ) :
    HasDerivAt (fun s ↦ pairWeil ε ε' γ γ' (h s, g s) (polyVector _ P))
      (polyVector (pairSigns ε ε')
        (fockRowHom ℂ (fun r ↦ decide (ε r = 1)) (fun c ↦ decide (ε' c = 1)) Y P -
          fockColHom ℂ (fun r ↦ decide (ε r = 1)) (fun c ↦ decide (ε' c = 1)) Zᵀ P +
          ((((γ : ℂ) - Fintype.card C / 2) * Y.trace +
            ((γ' : ℂ) + Fintype.card R / 2) * Z.trace) • P))) t := by
  convert hasDerivAt_pairWeil_polyVector_of_eq_one γ γ' hh₀ hg₀ hh hg P using 2
  rw [fockRowHom_apply, fockColHom_apply, ← oscillatorHom_pairSigns, map_sub]
  simp only [trace_transpose, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    one_apply_eq_self]
  module

/-- **The infinitesimal row action is the Fock row action.** Along a unitary curve through the
identity with velocity `Y`, the derivative of the pair action on a polynomial vector is that of
`TauCeti.fockRowHom Y`, shifted by `(γ - |C| / 2) tr Y`. -/
theorem hasDerivAt_pairWeil_left_polyVector_fockRowHom (γ γ' : ℤ) (hh₀ : h t = 1)
    (hh : HasDerivAt (fun s ↦ ((h s : GL R ℂ) : Matrix R R ℂ)) Y t)
    (P : MvPolynomial (R × C) ℂ) :
    HasDerivAt (fun s ↦ pairWeil ε ε' γ γ' (h s, 1) (polyVector _ P))
      (polyVector (pairSigns ε ε')
        (fockRowHom ℂ (fun r ↦ decide (ε r = 1)) (fun c ↦ decide (ε' c = 1)) Y P +
          (((γ : ℂ) - Fintype.card C / 2) * Y.trace) • P)) t := by
  simpa using hasDerivAt_pairWeil_polyVector_fockRowHom_sub_fockColHom (g := fun _ ↦ 1)
    (Z := 0) (ε' := ε') γ γ' hh₀ rfl hh (hasDerivAt_const t (1 : Matrix C C ℂ)) P

/-- **The infinitesimal column action is the contragredient Fock column action.** Along a
unitary curve through the identity with velocity `Z`, the derivative of the pair action on a
polynomial vector is that of `-TauCeti.fockColHom Zᵀ`, shifted by `(γ' + |R| / 2) tr Z`. -/
theorem hasDerivAt_pairWeil_right_polyVector_fockColHom (γ γ' : ℤ) (hg₀ : g t = 1)
    (hg : HasDerivAt (fun s ↦ ((g s : GL C ℂ) : Matrix C C ℂ)) Z t)
    (P : MvPolynomial (R × C) ℂ) :
    HasDerivAt (fun s ↦ pairWeil ε ε' γ γ' (1, g s) (polyVector _ P))
      (polyVector (pairSigns ε ε')
        (-fockColHom ℂ (fun r ↦ decide (ε r = 1)) (fun c ↦ decide (ε' c = 1)) Zᵀ P +
          (((γ' : ℂ) + Fintype.card R / 2) * Z.trace) • P)) t := by
  simpa [sub_eq_neg_add] using hasDerivAt_pairWeil_polyVector_fockRowHom_sub_fockColHom
    (h := fun _ ↦ 1) (Y := 0) (ε := ε) γ γ' rfl hg₀ (hasDerivAt_const t (1 : Matrix R R ℂ)) hg P

/-- **Diagonal weight vectors are weight vectors of the row action.** If each `E a a` acts on `P`
by `ν a` under the Fock row action (e.g. `P` is `K`-highest of weight `ν`), then along a unitary
curve through the identity with diagonal velocity `diagonal y` the pair action on `P` has
derivative `∑ a, y a (ν a + γ - |C| / 2)` times `P`. -/
theorem hasDerivAt_pairWeil_left_polyVector_of_map_single_self {ν : R → ℂ}
    {P : MvPolynomial (R × C) ℂ} (hP : ∀ a, fockRowHom ℂ (fun r ↦ decide (ε r = 1))
      (fun c ↦ decide (ε' c = 1)) (single a a 1) P = ν a • P)
    (γ γ' : ℤ) (y : R → ℂ) (hh₀ : h t = 1)
    (hh : HasDerivAt (fun s ↦ ((h s : GL R ℂ) : Matrix R R ℂ)) (diagonal y) t) :
    HasDerivAt (fun s ↦ pairWeil ε ε' γ γ' (h s, 1) (polyVector _ P))
      ((∑ a, y a * (ν a + γ - Fintype.card C / 2)) • polyVector (pairSigns ε ε') P) t := by
  convert hasDerivAt_pairWeil_left_polyVector_fockRowHom γ γ' hh₀ hh P using 1
  rw [map_diagonal_apply_of_map_single_self hP, trace_diagonal, ← add_smul, map_smul]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Diagonal weight vectors are weight vectors of the column action.** If each `E c c` acts on
`P` by `ν' c` under the Fock column action (e.g. `P` is `K`-highest of weight `ν'`), then along a
unitary curve through the identity with diagonal velocity `diagonal z` the pair action on `P` has
derivative `∑ c, z c (γ' + |R| / 2 - ν' c)` times `P`. -/
theorem hasDerivAt_pairWeil_right_polyVector_of_map_single_self {ν' : C → ℂ}
    {P : MvPolynomial (R × C) ℂ} (hP : ∀ c, fockColHom ℂ (fun r ↦ decide (ε r = 1))
      (fun c ↦ decide (ε' c = 1)) (single c c 1) P = ν' c • P)
    (γ γ' : ℤ) (z : C → ℂ) (hg₀ : g t = 1)
    (hg : HasDerivAt (fun s ↦ ((g s : GL C ℂ) : Matrix C C ℂ)) (diagonal z) t) :
    HasDerivAt (fun s ↦ pairWeil ε ε' γ γ' (1, g s) (polyVector _ P))
      ((∑ c, z c * (γ' + Fintype.card R / 2 - ν' c)) • polyVector (pairSigns ε ε') P) t := by
  convert hasDerivAt_pairWeil_right_polyVector_fockColHom γ γ' hg₀ hg P using 1
  rw [diagonal_transpose, map_diagonal_apply_of_map_single_self hP, trace_diagonal, ← neg_smul,
    ← add_smul, map_smul]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable (ε') (l' : R → ℤ) (l : C → ℤ)

/-- **The row weight of a staircase product.** For definite rows, a staircase product of nested
minors is a weight vector of the pair action along diagonal row curves, of the row weight
`ν₀ + ∑_{q₊(a) < j < |R|} k true j - ∑_{q₋(a) < j < |R|} k false j` of
`TauCeti.isKHighest_fockRowHom_staircaseProd`, shifted by `γ - |C| / 2`. -/
theorem hasDerivAt_pairWeil_left_polyVector_staircaseProd (hl : Injective l)
    {k : Bool → ℕ → ℕ}
    (hk : ∀ η, ∀ p < Fintype.card R, #{c | decide (ε' c = 1) = η} < p → k η p = 0)
    (γ γ' : ℤ) {h : ℝ → unitaryGroup (fun _ : R ↦ (1 : ℤˣ))} (y : R → ℂ) (hh₀ : h t = 1)
    (hh : HasDerivAt (fun s ↦ ((h s : GL R ℂ) : Matrix R R ℂ)) (diagonal y) t) :
    HasDerivAt (fun s ↦ pairWeil (fun _ ↦ 1) ε' γ γ' (h s, 1)
        (polyVector _ (staircaseProd (fun c ↦ decide (ε' c = 1)) l' l ℂ k)))
      ((∑ a, y a * (((#{c | ε' c = 1} : ℂ) - #{c | ε' c ≠ 1}) / 2 +
          ∑ j ∈ Ioo #{b | l' a < l' b} (Fintype.card R), (k true j : ℂ) -
          ∑ j ∈ Ioo #{b | l' b < l' a} (Fintype.card R), (k false j : ℂ) +
          γ - Fintype.card C / 2)) •
        polyVector (pairSigns (fun _ ↦ 1) ε') (staircaseProd (fun c ↦ decide (ε' c = 1)) l' l ℂ k))
      t := by
  have hP := isKHighest_fockRowHom_staircaseProd (ε' := fun c ↦ decide (ε' c = 1)) (l' := l')
    (K := ℂ) hl hk
  have hrow : (fun r : R ↦ decide (((fun _ ↦ 1) : R → ℤˣ) r = 1)) = fun _ ↦ true := by
    funext; simp
  rw [← hrow] at hP
  convert hasDerivAt_pairWeil_left_polyVector_of_map_single_self hP.map_single_self_apply γ γ' y hh₀
    hh using 6
  simp

/-- **The column weight of a staircase product.** For definite rows, a staircase product of nested
minors is a weight vector of the pair action along diagonal column curves, of weight
`γ' + |R| / 2 - ν'(c)` at the column `c`, where `ν'(c) = s_c (|R| / 2 + ∑_{o(c) < j < |R|} k s_c j)`
is the column weight of `TauCeti.isKHighest_fockColHom_staircaseProd`. -/
theorem hasDerivAt_pairWeil_right_polyVector_staircaseProd (hl' : Injective l')
    (k : Bool → ℕ → ℕ) (γ γ' : ℤ) {g : ℝ → unitaryGroup ε'} (z : C → ℂ) (hg₀ : g t = 1)
    (hg : HasDerivAt (fun s ↦ ((g s : GL C ℂ) : Matrix C C ℂ)) (diagonal z) t) :
    HasDerivAt (fun s ↦ pairWeil (fun _ : R ↦ 1) ε' γ γ' (1, g s)
        (polyVector _ (staircaseProd (fun c ↦ decide (ε' c = 1)) l' l ℂ k)))
      ((∑ c, z c * (γ' + Fintype.card R / 2 - if ε' c = 1 then
          (Fintype.card R : ℂ) / 2 + ∑ j ∈ Ioo #{d | ε' d = 1 ∧ l c < l d} (Fintype.card R),
            (k true j : ℂ)
        else -((Fintype.card R : ℂ) / 2 + ∑ j ∈ Ioo #{d | ε' d ≠ 1 ∧ l d < l c}
            (Fintype.card R), (k false j : ℂ)))) •
        polyVector (pairSigns (fun _ ↦ 1) ε') (staircaseProd (fun c ↦ decide (ε' c = 1)) l' l ℂ k))
      t := by
  have hP := isKHighest_fockColHom_staircaseProd (ε' := fun c ↦ decide (ε' c = 1)) (l := l)
    (K := ℂ) hl' k
  have hrow : (fun r : R ↦ decide (((fun _ ↦ 1) : R → ℤˣ) r = 1)) = fun _ ↦ true := by
    funext; simp
  rw [← hrow] at hP
  convert hasDerivAt_pairWeil_right_polyVector_of_map_single_self hP.map_single_self_apply γ γ' z
    hg₀ hg using 6 <;> simp

end TauCeti.Fock
