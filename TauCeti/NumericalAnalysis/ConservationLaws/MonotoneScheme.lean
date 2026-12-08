/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import TauCeti.NumericalAnalysis.ConservationLaws.ConservativeScheme
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Monotone schemes and Harten's lemma

The total variation of a grid function `v : ℤ → E` is `gridTV v = ∑ⱼ ‖v (j + 1) - v j‖`, in
`ℝ≥0∞`. A grid operator `S` is monotone on the data with values in a set `I` of states if it is
`MonotoneOn` the set `Set.univ.pi fun _ ↦ I` of grid functions.

## Main definitions

* `TauCeti.gridTV v`: the total variation of a grid function.

## Main results

* `TauCeti.gridTV_incremental_le` (Harten's lemma): the incremental form
  `u j - A (j - 1) (u j - u (j - 1)) + B j (u (j + 1) - u j)` does not increase the total
  variation if `A j, B j ≥ 0` and `A j + B j ≤ 1`.
* `TauCeti.incremental_mem_Icc` (maximum principle): if `A (j - 1), B j ≥ 0` and
  `A (j - 1) + B j ≤ 1`, the value of the incremental form at `j` lies in every interval that
  contains `u (j - 1)`, `u j` and `u (j + 1)`.
* `TauCeti.monotoneOn_conservativeUpdate_laxFriedrichsFlux`: the Lax–Friedrichs update is
  monotone on the data with values in `I` if `f` is `L`-Lipschitz on `I`, `μ ≥ 0` and `μ L ≤ 1`.
* `TauCeti.abs_apply_sub_le_of_monotoneOn`: for a monotone operator `S` and a constant `k` fixed
  by `S`, `|S v j - k| ≤ S (v ⊔ k) j - S (v ⊓ k) j`.
* `TauCeti.monotoneUpdate_entropy_inequality` (Crandall–Majda): a monotone conservative update
  satisfies the cell entropy inequality `|S v j - k| ≤ |v j - k| - μ (G_{j+1/2} - G_{j-1/2})`
  for the Kruzhkov entropies, with the numerical entropy flux `G = F (v ⊔ k) - F (v ⊓ k)`.

## References

* H. Holden and N. H. Risebro, *Front Tracking for Hyperbolic Conservation Laws*, 2nd ed.,
  Springer, 2015: Example 3.7, p. 109 (Lax–Friedrichs), (3.32)–(3.33), p. 111 (the cell entropy
  inequality), Lemma 3.12, p. 118 (Harten's lemma).
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, Theorem 6.1, p. 116.
* E. Godlewski and P.-A. Raviart, *Numerical Approximation of Hyperbolic Systems of
  Conservation Laws*, 2nd ed., Springer, 2021, Chapter IV, Proposition 1.3, p. 221.
* M. G. Crandall and A. Majda, *Monotone difference approximations for scalar conservation
  laws*, Mathematics of Computation 34 (1980), 1–21.

The cell entropy inequality is adapted from `monotoneUpdate_entropy_inequality` (the three-point
case) in `NASC/ConservationLaws/Basic.lean` of B. Braams, `lean-NASC`,
<https://github.com/bjbraams/lean-NASC>.
-/

public section

open Set
open scoped ENNReal NNReal

namespace TauCeti

section GridVariation

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The total variation `∑ⱼ ‖v (j + 1) - v j‖` of a grid function, in `ℝ≥0∞`. -/
noncomputable def gridTV (v : ℤ → E) : ℝ≥0∞ := ∑' j, ‖v (j + 1) - v j‖ₑ

/-- The defining formula of `gridTV`. -/
theorem gridTV_def (v : ℤ → E) : gridTV v = ∑' j, ‖v (j + 1) - v j‖ₑ :=
  (rfl)

/-- A constant grid function has no variation. -/
@[simp]
theorem gridTV_const (c : E) : gridTV (fun _ : ℤ ↦ c) = 0 := by
  simp [gridTV_def]

/-- **Harten's lemma, variation.** With `A j` and `B j` the coefficients of the interface
`j + 1/2`, the incremental form `u j - A (j - 1) (u j - u (j - 1)) + B j (u (j + 1) - u j)` does
not increase the total variation if `A j, B j ≥ 0` and `A j + B j ≤ 1` for all `j`. -/
theorem gridTV_incremental_le (u A B : ℤ → ℝ) (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (hAB : ∀ j, A j + B j ≤ 1) :
    gridTV (fun j ↦ u j - A (j - 1) * (u j - u (j - 1)) + B j * (u (j + 1) - u j)) ≤
      gridTV u := by
  set d : ℤ → ℝ := fun j ↦ u (j + 1) - u j with hd
  -- A jump of the update is a combination of three consecutive jumps of `u`.
  have hjump (j : ℤ) :
      u (j + 1) - A (j + 1 - 1) * (u (j + 1) - u (j + 1 - 1)) +
          B (j + 1) * (u (j + 1 + 1) - u (j + 1)) -
        (u j - A (j - 1) * (u j - u (j - 1)) + B j * (u (j + 1) - u j)) =
      (1 - A j - B j) * d j + A (j - 1) * d (j - 1) + B (j + 1) * d (j + 1) := by
    simp only [hd, add_sub_cancel_right, sub_add_cancel]
    ring
  have hstep (j : ℤ) :
      ‖u (j + 1) - A (j + 1 - 1) * (u (j + 1) - u (j + 1 - 1)) +
          B (j + 1) * (u (j + 1 + 1) - u (j + 1)) -
        (u j - A (j - 1) * (u j - u (j - 1)) + B j * (u (j + 1) - u j))‖ₑ ≤
      ‖(1 - A j - B j) * d j‖ₑ + ‖A (j - 1) * d (j - 1)‖ₑ + ‖B (j + 1) * d (j + 1)‖ₑ :=
    (hjump j).symm ▸ (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
  -- The three coefficients are nonnegative with sum `1`.
  have hcoef (j : ℤ) : ‖1 - A j - B j‖ₑ + ‖A j‖ₑ + ‖B j‖ₑ = 1 := by
    rw [Real.eNorm_of_nonneg (hA j), Real.eNorm_of_nonneg (hB j),
      Real.eNorm_of_nonneg (by linarith [hAB j] : 0 ≤ 1 - A j - B j),
      ← ENNReal.ofReal_add (by linarith [hAB j]) (hA j),
      ← ENNReal.ofReal_add (by linarith [hA j, hAB j]) (hB j),
      show 1 - A j - B j + A j + B j = 1 by ring, ENNReal.ofReal_one]
  have hsum (j : ℤ) : ‖(1 - A j - B j) * d j‖ₑ + ‖A j * d j‖ₑ + ‖B j * d j‖ₑ = ‖d j‖ₑ := by
    rw [eNorm_mul, eNorm_mul, eNorm_mul, ← add_mul, ← add_mul, hcoef, one_mul]
  calc gridTV (fun j ↦ u j - A (j - 1) * (u j - u (j - 1)) + B j * (u (j + 1) - u j))
    _ ≤ ∑' j, (‖(1 - A j - B j) * d j‖ₑ + ‖A (j - 1) * d (j - 1)‖ₑ +
          ‖B (j + 1) * d (j + 1)‖ₑ) := by
      rw [gridTV_def]
      exact tsum_le_tsum hstep
    _ = ∑' j, ‖(1 - A j - B j) * d j‖ₑ + ∑' j, ‖A j * d j‖ₑ + ∑' j, ‖B j * d j‖ₑ := by
      have hA' : ∑' j, ‖A (j - 1) * d (j - 1)‖ₑ = ∑' j, ‖A j * d j‖ₑ :=
        (Equiv.subRight (1 : ℤ)).tsum_eq fun j ↦ ‖A j * d j‖ₑ
      have hB' : ∑' j, ‖B (j + 1) * d (j + 1)‖ₑ = ∑' j, ‖B j * d j‖ₑ :=
        (Equiv.addRight (1 : ℤ)).tsum_eq fun j ↦ ‖B j * d j‖ₑ
      rw [tsum_add, tsum_add, hA', hB']
    _ = gridTV u := by
      rw [← tsum_add, ← tsum_add, gridTV_def]
      exact tsum_congr hsum

/-- **Harten's lemma, maximum principle.** If `A (j - 1), B j ≥ 0` and `A (j - 1) + B j ≤ 1`,
the value `u j - A (j - 1) (u j - u (j - 1)) + B j (u (j + 1) - u j)` of the incremental form
lies in every interval `[m, M]` that contains `u (j - 1)`, `u j` and `u (j + 1)`. -/
theorem incremental_mem_Icc (u A B : ℤ → ℝ) {m M : ℝ} (j : ℤ) (hA : 0 ≤ A (j - 1))
    (hB : 0 ≤ B j) (hAB : A (j - 1) + B j ≤ 1) (hu₁ : u (j - 1) ∈ Icc m M)
    (hu₂ : u j ∈ Icc m M) (hu₃ : u (j + 1) ∈ Icc m M) :
    u j - A (j - 1) * (u j - u (j - 1)) + B j * (u (j + 1) - u j) ∈ Icc m M := by
  have hC : 0 ≤ 1 - A (j - 1) - B j := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu₂.1 hC, mul_le_mul_of_nonneg_left hu₁.1 hA,
      mul_le_mul_of_nonneg_left hu₃.1 hB]
  · linarith [mul_le_mul_of_nonneg_left hu₂.2 hC, mul_le_mul_of_nonneg_left hu₁.2 hA,
      mul_le_mul_of_nonneg_left hu₃.2 hB]

end GridVariation

section Monotone

variable {p q : ℕ}

/-- **The Lax–Friedrichs scheme is monotone under the CFL condition.** If `f` is `L`-Lipschitz
on `I`, `μ ≥ 0` and `μ L ≤ 1`, the Lax–Friedrichs update is monotone on the grid functions with
values in `I`. -/
theorem monotoneOn_conservativeUpdate_laxFriedrichsFlux {f : ℝ → ℝ} {L : ℝ≥0} {I : Set ℝ}
    {μ : ℝ} (hf : LipschitzOnWith L f I) (hμ : 0 ≤ μ) (hCFL : μ * L ≤ 1) :
    MonotoneOn (conservativeUpdate 0 1 (laxFriedrichsFlux f μ) μ) (Set.univ.pi fun _ ↦ I) := by
  intro v hv w hw hvw j
  rcases hμ.eq_or_lt with rfl | hμ
  · rw [conservativeUpdate_laxFriedrichsFlux_zero, conservativeUpdate_laxFriedrichsFlux_zero]
    exact hvw j
  -- `μ |f b - f a| ≤ b - a` for `a ≤ b` in `I`, written without the absolute value.
  have key {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
      μ * (f b - f a) ≤ b - a ∧ μ * (f a - f b) ≤ b - a := by
    have h := hf.dist_le_mul b hb a ha
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hab)] at h
    have hL : μ * (L * (b - a)) ≤ b - a :=
      calc μ * (L * (b - a)) = μ * L * (b - a) := (mul_assoc _ _ _).symm
        _ ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right hCFL (sub_nonneg.2 hab)
        _ = b - a := one_mul _
    exact ⟨(mul_le_mul_of_nonneg_left (abs_le.1 h).2 hμ.le).trans hL,
      (mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h).1]) hμ.le).trans hL⟩
  have h₁ := key (hv (j + 1) (Set.mem_univ _)) (hw (j + 1) (Set.mem_univ _)) (hvw (j + 1))
  have h₂ := key (hv (j - 1) (Set.mem_univ _)) (hw (j - 1) (Set.mem_univ _)) (hvw (j - 1))
  rw [conservativeUpdate_laxFriedrichsFlux f hμ.ne', conservativeUpdate_laxFriedrichsFlux f hμ.ne']
  linarith [h₁.1, h₂.2]

section Abstract

variable {ι κ G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- **The Crandall–Majda inequality for a monotone operator.** Let `S` be monotone on the
families with values in `I`, let `v` have values in `I` and let `k ∈ I` be a constant with
`S k j = k`. Then `|S v j - k| ≤ S (v ⊔ k) j - S (v ⊓ k) j`. -/
theorem abs_apply_sub_le_of_monotoneOn {S : (ι → G) → κ → G} {I : Set G}
    (hmono : MonotoneOn S (Set.univ.pi fun _ ↦ I)) {v : ι → G} (hv : ∀ i, v i ∈ I) {k : G}
    (hk : k ∈ I) {j : κ} (hfix : S (fun _ ↦ k) j = k) :
    |S v j - k| ≤ S (v ⊔ fun _ ↦ k) j - S (v ⊓ fun _ ↦ k) j := by
  have hv' : v ∈ Set.univ.pi fun _ : ι ↦ I := fun i _ ↦ hv i
  have hk' : (fun _ ↦ k) ∈ Set.univ.pi fun _ : ι ↦ I := fun _ _ ↦ hk
  have hsup : (v ⊔ fun _ ↦ k) ∈ Set.univ.pi fun _ : ι ↦ I := fun i _ ↦ by
    rcases le_total (v i) k with h | h
    · rwa [Pi.sup_apply, sup_eq_right.2 h]
    · rw [Pi.sup_apply, sup_eq_left.2 h]; exact hv i
  have hinf : (v ⊓ fun _ ↦ k) ∈ Set.univ.pi fun _ : ι ↦ I := fun i _ ↦ by
    rcases le_total (v i) k with h | h
    · rw [Pi.inf_apply, inf_eq_left.2 h]; exact hv i
    · rwa [Pi.inf_apply, inf_eq_right.2 h]
  have h₁ := hmono hv' hsup le_sup_left j
  have h₂ := hmono hk' hsup le_sup_right j
  have h₃ := hmono hinf hv' inf_le_left j
  have h₄ := hmono hinf hk' inf_le_right j
  rw [hfix] at h₂ h₄
  exact abs_sub_le_iff.2 ⟨sub_le_sub h₁ h₄, sub_le_sub h₂ h₃⟩

end Abstract

variable {R : Type*} [NonUnitalNonAssocRing R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- **The cell entropy inequality of Crandall and Majda.** For a conservative update that is
monotone on the grid functions with values in `I`, data `v` with values in `I` and `k ∈ I`, the
Kruzhkov entropy `|v - k|` satisfies the discrete entropy inequality
`|S v j - k| ≤ |v j - k| - μ (G_{j+1/2} - G_{j-1/2})` with the numerical entropy flux
`G = F (v ⊔ k) - F (v ⊓ k)`. -/
theorem monotoneUpdate_entropy_inequality {F : (Fin (p + q + 1) → R) → R} {μ : R} {I : Set R}
    (hmono : MonotoneOn (conservativeUpdate p q F μ) (Set.univ.pi fun _ ↦ I))
    {v : ℤ → R} (hv : ∀ j, v j ∈ I) {k : R} (hk : k ∈ I) (j : ℤ) :
    |conservativeUpdate p q F μ v j - k| ≤ |v j - k| -
      μ * ((numericalFlux p q F (v ⊔ fun _ ↦ k) j - numericalFlux p q F (v ⊓ fun _ ↦ k) j) -
        (numericalFlux p q F (v ⊔ fun _ ↦ k) (j - 1) -
          numericalFlux p q F (v ⊓ fun _ ↦ k) (j - 1))) := by
  refine (abs_apply_sub_le_of_monotoneOn hmono hv hk
    (conservativeUpdate_const p q F μ k j)).trans_eq ?_
  rw [conservativeUpdate_def, conservativeUpdate_def, Pi.sup_apply, Pi.inf_apply,
    ← max_sub_min_eq_abs' (v j) k, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub]
  abel

end Monotone

end TauCeti
