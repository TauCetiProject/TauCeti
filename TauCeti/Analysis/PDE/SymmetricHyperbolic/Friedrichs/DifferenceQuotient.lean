/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Scheme
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Leibniz
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
import Mathlib.Algebra.Order.Sub.Prod

/-!
# Difference quotients of Friedrichs' scheme

This file differentiates one step of Friedrichs' scheme (`friedrichsStep`) by an iterated forward
difference quotient `D₊^α`. Write `α` also for the lattice vector `(α₁, …, αₙ)`.

* `fwdQuotPow_fieldMulVec`: the Leibniz rule split into its top term and the rest,
  `D₊^α (b v) = (τ_α b) (D₊^α v) + Σ_{β < α} (α choose β) (D₊^{α−β} b)(· + β) D₊^β v`;
* `friedrichsOp_eq_sum_sub_smul_sum`: `P v = Σᵢ (2n)⁻¹ (τ_{eᵢ} v + τ_{−eᵢ} v) − k Σᵢ aᵢ D₀ᵢ v`;
* `friedrichsRemainder h α a b g v` is the remainder
  `R_α = Σ_{β < α} (α choose β) [−Σᵢ (D₊^{α−β}aᵢ)(·+β) D₀ᵢ D₊^β v − (D₊^{α−β}b)(·+β) D₊^β v]
    − b(·+α) D₊^α v + D₊^α g`;
* `fwdQuotPow_friedrichsStep`: **the differentiated scheme**,
  `D₊^α (Q v) = P^{(α)} D₊^α v + k R_α`, where `P^{(α)}` is the Friedrichs operator with the
  coefficients translated by `α`;
* `gridNorm_friedrichsRemainder_le`: the bound of `‖R_α‖_h` by the norms of `D₊^β v` for `β < α`,
  of `D₀ᵢ D₊^β v`, of `D₊^α v` and of `D₊^α g`, with constants the bounds of the difference
  quotients of the coefficients; `gridNorm_ctrQuot_le` bounds `‖D₀ᵢ w‖_h` by `‖D₊ᵢ w‖_h`, so
  every term is of order at most `|α|` in `v`.

This is §5.1 of the SymmetricHyperbolicSystems roadmap (John, *Partial Differential Equations*
(1982), Ch. 5 §3 (b)).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-! ### Leibniz rule with the top term split off -/

/-- **Leibniz rule with the top term split off.** For a lattice matrix field `b` and a state `v`,
`D₊^α (b v) = (τ_α b) (D₊^α v) + Σ_{β < α} (α choose β) (D₊^{α−β} b)(· + β) D₊^β v`. -/
theorem fwdQuotPow_fieldMulVec (h : ℝ) (α : Fin n → ℕ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) :
    fwdQuotPow h α (fieldMulVec b v) =
      fieldMulVec (translate (fun l ↦ (α l : ℤ)) b) (fwdQuotPow h α v) +
        ∑ β ∈ Finset.Iio α, multiIndexChoose α β •
          fieldMulVec (fun j ↦ fwdQuotFunPow h (α - β) b (j + fun l ↦ (β l : ℤ)))
            (fwdQuotPow h β v) := by
  ext j : 1
  rw [fwdQuotPow_fieldMulVec_apply, ← Finset.insert_Iio, Finset.sum_insert Finset.notMem_Iio_self]
  rw [tsub_self, fwdQuotFunPow_zero, one_apply_eq_self, multiIndexChoose_self, one_smul]
  simp only [
    Finsupp.add_apply, Finset.sum_apply', Finsupp.smul_apply, fieldMulVec_apply, translate_apply]

/-! ### The Friedrichs operator as averaging minus centred transport -/

/-- The Friedrichs operator is averaging minus centred transport:
`P v = Σᵢ (2n)⁻¹ (τ_{eᵢ} v + τ_{−eᵢ} v) − k Σᵢ aᵢ D₀ᵢ v`. -/
theorem friedrichsOp_eq_sum_sub_smul_sum (h k : ℝ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) :
    friedrichsOp h k a v =
      ∑ i, (2 * n : ℝ)⁻¹ • (shift (Pi.single i 1) v + shift (-Pi.single i 1) v) -
        k • ∑ i, fieldMulVec (a i) (ctrQuot h (Pi.single i 1) v) := by
  ext j : 1
  simp only [friedrichsOp_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finset.sum_apply',
    Finsupp.add_apply, shift_apply, fieldMulVec_apply, ctrQuot_apply, mulVec_smul, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← sub_eq_add_neg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, div_eq_mul_inv]

/-- Centred difference quotients commute with iterated forward quotients. -/
theorem ctrQuot_fwdQuotPow (h : ℝ) (d : Fin n → ℤ) (α : Fin n → ℕ) (v : State n N) :
    ctrQuot h d (fwdQuotPow h α v) = fwdQuotPow h α (ctrQuot h d v) := by
  rw [ctrQuot_eq_smul_sub, ctrQuot_eq_smul_sub, map_smul, map_sub, shift_fwdQuotPow,
    shift_fwdQuotPow]

/-! ### The differentiated scheme -/

/-- The remainder `R_α` of the differentiated Friedrichs scheme:
`R_α = Σ_{β < α} (α choose β) [−Σᵢ (D₊^{α−β}aᵢ)(·+β) D₀ᵢ D₊^β v − (D₊^{α−β}b)(·+β) D₊^β v]
− b(·+α) D₊^α v + D₊^α g`. -/
noncomputable def friedrichsRemainder (h : ℝ) (α : Fin n → ℕ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (g v : State n N) : State n N :=
  ∑ β ∈ Finset.Iio α, multiIndexChoose α β •
      (-∑ i, fieldMulVec (fun j ↦ fwdQuotFunPow h (α - β) (a i) (j + fun l ↦ (β l : ℤ)))
          (ctrQuot h (Pi.single i 1) (fwdQuotPow h β v)) -
        fieldMulVec (fun j ↦ fwdQuotFunPow h (α - β) b (j + fun l ↦ (β l : ℤ)))
          (fwdQuotPow h β v)) -
    fieldMulVec (translate (fun l ↦ (α l : ℤ)) b) (fwdQuotPow h α v) + fwdQuotPow h α g

/-- The defining formula of the remainder `R_α`. -/
theorem friedrichsRemainder_def (h : ℝ) (α : Fin n → ℕ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (g v : State n N) :
    friedrichsRemainder h α a b g v =
      ∑ β ∈ Finset.Iio α, multiIndexChoose α β •
          (-∑ i, fieldMulVec (fun j ↦ fwdQuotFunPow h (α - β) (a i) (j + fun l ↦ (β l : ℤ)))
              (ctrQuot h (Pi.single i 1) (fwdQuotPow h β v)) -
            fieldMulVec (fun j ↦ fwdQuotFunPow h (α - β) b (j + fun l ↦ (β l : ℤ)))
              (fwdQuotPow h β v)) -
        fieldMulVec (translate (fun l ↦ (α l : ℤ)) b) (fwdQuotPow h α v) + fwdQuotPow h α g := by
  rw [friedrichsRemainder]

/-- **The differentiated scheme.** `D₊^α (Q v) = P^{(α)} D₊^α v + k R_α`, where `P^{(α)}` is the
Friedrichs operator with the coefficients `aᵢ(· + α)` translated by `α`, and `R_α` is
`friedrichsRemainder`. -/
theorem fwdQuotPow_friedrichsStep (h k : ℝ) (α : Fin n → ℕ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ)
    (b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (g v : State n N) :
    fwdQuotPow h α (friedrichsStep h k a b g v) =
      friedrichsOp h k (fun i ↦ translate (fun l ↦ (α l : ℤ)) (a i)) (fwdQuotPow h α v) +
        k • friedrichsRemainder h α a b g v := by
  rw [friedrichsStep_def, friedrichsOp_eq_sum_sub_smul_sum, friedrichsOp_eq_sum_sub_smul_sum,
    friedrichsRemainder_def]
  simp only [map_add, map_sub, map_smul, map_sum, ← shift_fwdQuotPow, fwdQuotPow_fieldMulVec,
    ← ctrQuot_fwdQuotPow, Finset.smul_sum, Finset.sum_add_distrib, smul_add, smul_sub, smul_neg,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, smul_comm k]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  abel

/-! ### The bound on the remainder -/

/-- The centred difference quotient is bounded in the discrete norm by the forward one:
`‖D₀ w‖_h ≤ ‖D₊ w‖_h`. -/
theorem gridNorm_ctrQuot_le {h : ℝ} (hh : 0 ≤ h) (d : Fin n → ℤ) (w : State n N) :
    gridNorm h (ctrQuot h d w) ≤ gridNorm h (fwdQuot h d w) := by
  rw [ctrQuot_eq_smul_add, gridNorm_smul, bwdQuot_eq_fwdQuot_shift_neg, ← shift_fwdQuot]
  have := gridNorm_add_le hh (fwdQuot h d w) (shift (-d) (fwdQuot h d w))
  rw [gridNorm_shift] at this
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- **The bound on the remainder.** If the difference quotients of order `γ ≤ α` of the
coefficients satisfy `|(D₊^γ aᵢ)(j) ξ| ≤ A γ i |ξ|` and `|(D₊^γ b)(j) ξ| ≤ B γ |ξ|`, then
`‖R_α‖_h ≤ Σ_{β < α} (α choose β) (Σᵢ A (α−β) i ‖D₀ᵢ D₊^β v‖_h + B (α−β) ‖D₊^β v‖_h)
  + B 0 ‖D₊^α v‖_h + ‖D₊^α g‖_h`. Every norm on the right is of a difference quotient of `v` of
order at most `|α|` (with `gridNorm_ctrQuot_le` for the centred ones). -/
theorem gridNorm_friedrichsRemainder_le {h : ℝ} (hh : 0 ≤ h) (α : Fin n → ℕ)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {A : (Fin n → ℕ) → Fin n → ℝ}
    {B : (Fin n → ℕ) → ℝ} (hA0 : ∀ γ i, 0 ≤ A γ i) (hB0 : ∀ γ, 0 ≤ B γ)
    (hA : ∀ γ ≤ α, ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (a i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (a i) j *ᵥ ξ) ≤
        A γ i ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ γ ≤ α, ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ b j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ b j *ᵥ ξ) ≤ B γ ^ 2 * (ξ ⬝ᵥ ξ))
    (g v : State n N) :
    gridNorm h (friedrichsRemainder h α a b g v) ≤
      ∑ β ∈ Finset.Iio α, multiIndexChoose α β *
          (∑ i, A (α - β) i * gridNorm h (ctrQuot h (Pi.single i 1) (fwdQuotPow h β v)) +
            B (α - β) * gridNorm h (fwdQuotPow h β v)) +
        B 0 * gridNorm h (fwdQuotPow h α v) + gridNorm h (fwdQuotPow h α g) := by
  have hsum {ι : Type} (s : Finset ι) (f : ι → State n N) :
      gridNorm h (∑ x ∈ s, f x) ≤ ∑ x ∈ s, gridNorm h (f x) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact (gridNorm_add_le hh _ _).trans (by linarith)
  have hb0 : ∀ j (ξ : Fin N → ℝ), (translate (fun l ↦ (α l : ℤ)) b j *ᵥ ξ) ⬝ᵥ
      (translate (fun l ↦ (α l : ℤ)) b j *ᵥ ξ) ≤ B 0 ^ 2 * (ξ ⬝ᵥ ξ) := fun j ξ ↦ by
    simpa [one_apply_eq_self] using hB 0 (fun _ ↦ Nat.zero_le _) (j + fun l ↦ (α l : ℤ)) ξ
  rw [friedrichsRemainder_def]
  refine (gridNorm_add_le hh _ _).trans (add_le_add ((gridNorm_sub_le hh _ _).trans
    (add_le_add ((hsum _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_))
      (gridNorm_fieldMulVec_le hh (hB0 0) hb0 _))) le_rfl)
  have hβα : α - β ≤ α := tsub_le_self
  rw [← Nat.cast_smul_eq_nsmul ℝ, gridNorm_smul, abs_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((gridNorm_sub_le hh _ _).trans (add_le_add ?_ ?_))
    (Nat.cast_nonneg _)
  · rw [gridNorm_neg]
    exact (hsum _ _).trans (Finset.sum_le_sum fun i _ ↦ gridNorm_fieldMulVec_le hh (hA0 _ i)
      (fun j ξ ↦ hA _ hβα i _ ξ) _)
  · exact gridNorm_fieldMulVec_le hh (hB0 _) (fun j ξ ↦ hB _ hβα _ ξ) _

end TauCeti.SymmetricHyperbolic.LatticeGrid
