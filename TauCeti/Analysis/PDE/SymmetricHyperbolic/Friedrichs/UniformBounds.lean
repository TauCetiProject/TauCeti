/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.DifferenceQuotient
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Energy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds for the difference quotients of Friedrichs' scheme

For `r : ℕ` let `E_r(v) = Σ_{|α| ≤ r} ‖D₊^α v‖_h` (`higherGridNorm h r v`), the sum running over
the multi-indices `α : Fin n → ℕ` of order `|α| = Σᵢ αᵢ ≤ r` (`multiIndicesLE n r`). Assume the
hypotheses of the one-step inequality `gridNorm_friedrichsStep_le` (symmetric coefficients, the
CFL condition and the lattice Lipschitz bound with constant `L`), and that every difference
quotient of order at most `r` of the coefficients `aᵢ` and `b` is bounded by `Λ`:
`|(D₊^γ aᵢ)(j) ξ| ≤ Λ |ξ|` and `|(D₊^γ b)(j) ξ| ≤ Λ |ξ|` for `|γ| ≤ r`. Then:

* `higherGridNorm_friedrichsStep_le`, the **one-step inequality of order `r`**:
  `E_r(Q v) ≤ (1 + k (nL/2 + C)) E_r(v) + k E_r(g)` with
  `C = Λ Σ_{|α| ≤ r} ((n + 1) Σ_{β < α} (α choose β) + 1)` (`friedrichsOrderConst n r Λ`).
  Each `D₊^α (Q v) = P^{(α)} D₊^α v + k R_α` (`fwdQuotPow_friedrichsStep`); the translated
  operator `P^{(α)}` satisfies the one-step inequality of order `0`, and every term of the
  remainder `R_α` is bounded by `E_r(v)` (`gridNorm_friedrichsRemainder_le`,
  `gridNorm_ctrQuot_le`), since `β < α` gives `|β| + 1 ≤ |α|`;
* `higherGridNorm_friedrichsIter_le`, the **uniform bound**: by Mathlib's `discrete_gronwall`,
  `E_r(u^m) ≤ e^{(nL/2 + C) m k} (E_r(u⁰) + k Σ_{l < m} E_r(g l))`; on a time interval
  `m k ≤ T` with `E_r(u⁰) ≤ U` and `E_r(g l) ≤ G` this is
  `E_r(u^m) ≤ e^{(nL/2 + C) T} (U + T G)` (`higherGridNorm_friedrichsIter_le_of_le`).

Reference: F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-! ### Multi-indices of bounded order -/

/-- The multi-indices `α : Fin n → ℕ` of order `|α| = Σᵢ αᵢ ≤ r`. -/
def multiIndicesLE (n r : ℕ) : Finset (Fin n → ℕ) :=
  (Finset.Iic fun _ ↦ r).filter fun α ↦ ∑ i, α i ≤ r

/-- A multi-index lies in `multiIndicesLE n r` exactly when its order is at most `r`. -/
@[simp] theorem mem_multiIndicesLE {r : ℕ} {α : Fin n → ℕ} :
    α ∈ multiIndicesLE n r ↔ ∑ i, α i ≤ r := by
  rw [multiIndicesLE, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro hα i
  exact (Finset.single_le_sum (fun l _ ↦ Nat.zero_le (α l)) (Finset.mem_univ i)).trans hα

/-- The zero multi-index has order `0`. -/
theorem zero_mem_multiIndicesLE (r : ℕ) : (0 : Fin n → ℕ) ∈ multiIndicesLE n r := by
  simp

/-- A multi-index strictly below `α` has strictly smaller order. -/
theorem sum_lt_sum_of_lt {α β : Fin n → ℕ} (hβ : β < α) : ∑ i, β i < ∑ i, α i := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 hβ
  exact Finset.sum_lt_sum (fun l _ ↦ hle l) ⟨i, Finset.mem_univ i, hi⟩

/-! ### The discrete norm of order `r` -/

/-- The discrete norm of order `r`, `E_r(v) = Σ_{|α| ≤ r} ‖D₊^α v‖_h`. -/
noncomputable def higherGridNorm (h : ℝ) (r : ℕ) (v : State n N) : ℝ :=
  ∑ α ∈ multiIndicesLE n r, gridNorm h (fwdQuotPow h α v)

/-- The defining formula of the discrete norm of order `r`. -/
theorem higherGridNorm_def (h : ℝ) (r : ℕ) (v : State n N) :
    higherGridNorm h r v = ∑ α ∈ multiIndicesLE n r, gridNorm h (fwdQuotPow h α v) := by
  rw [higherGridNorm]

/-- The discrete norm of order `r` is nonnegative. -/
theorem higherGridNorm_nonneg (h : ℝ) (r : ℕ) (v : State n N) : 0 ≤ higherGridNorm h r v :=
  Finset.sum_nonneg fun _ _ ↦ gridNorm_nonneg h _

/-- Every difference quotient of order at most `r` is bounded by the discrete norm of order `r`. -/
theorem gridNorm_fwdQuotPow_le_higherGridNorm (h : ℝ) {r : ℕ} {α : Fin n → ℕ}
    (hα : ∑ i, α i ≤ r) (v : State n N) : gridNorm h (fwdQuotPow h α v) ≤ higherGridNorm h r v :=
  Finset.single_le_sum (f := fun β ↦ gridNorm h (fwdQuotPow h β v))
    (fun _ _ ↦ gridNorm_nonneg h _) (mem_multiIndicesLE.2 hα)

/-- The discrete norm of order `0` is the discrete norm. -/
@[simp] theorem higherGridNorm_zero (h : ℝ) (v : State n N) :
    higherGridNorm h 0 v = gridNorm h v := by
  have hS : multiIndicesLE n 0 = {0} := by
    ext α
    simp only [mem_multiIndicesLE, Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
      true_implies, Finset.mem_singleton]
    exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩
  rw [higherGridNorm_def, hS, Finset.sum_singleton, fwdQuotPow_zero_apply]

/-! ### The one-step inequality of order `r` -/

/-- The constant `C = Λ Σ_{|α| ≤ r} ((n + 1) Σ_{β < α} (α choose β) + 1)` of the one-step
inequality of order `r`, for coefficients whose difference quotients of order at most `r` are
bounded by `Λ`. -/
noncomputable def friedrichsOrderConst (n r : ℕ) (Λ : ℝ) : ℝ :=
  Λ * ∑ α ∈ multiIndicesLE n r,
    ((n + 1) * ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) + 1)

/-- The defining formula of `friedrichsOrderConst`. -/
theorem friedrichsOrderConst_def (n r : ℕ) (Λ : ℝ) :
    friedrichsOrderConst n r Λ = Λ * ∑ α ∈ multiIndicesLE n r,
      ((n + 1) * ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) + 1) := by
  rw [friedrichsOrderConst]

/-- The constant of the one-step inequality of order `r` is nonnegative. -/
theorem friedrichsOrderConst_nonneg (n r : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    0 ≤ friedrichsOrderConst n r Λ := by
  rw [friedrichsOrderConst_def]
  exact mul_nonneg hΛ (Finset.sum_nonneg fun _ _ ↦ add_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) zero_le_one)

/-- The translated Friedrichs operator `P^{(α)}` satisfies the one-step inequality of order `0`:
`‖P^{(α)} w‖_h ≤ (1 + k nL/2) ‖w‖_h`. -/
private theorem gridNorm_friedrichsOp_translate_le {h k L : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hn : n ≠ 0) {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a i (j + Pi.single i 1) - a i (j - Pi.single i 1)) *ᵥ ξ) ≤ 2 * h * L * (ξ ⬝ᵥ ξ))
    (d : Fin n → ℤ) (w : State n N) :
    gridNorm h (friedrichsOp h k (fun i ↦ translate d (a i)) w) ≤
      (1 + k * (n * L / 2)) * gridNorm h w := by
  have hstep := gridNorm_friedrichsStep_le hh hk hn (a := fun i ↦ translate d (a i))
    (fun i j ↦ by rw [translate_apply]; exact hsymm i _)
    (fun i j ξ ↦ by rw [translate_apply]; exact hcfl i _ ξ) hL0
    (fun i j ξ ↦ by
      rw [translate_apply, translate_apply, add_right_comm j, sub_add_eq_add_sub]
      exact hL i (j + d) ξ)
    le_rfl (b := fun _ ↦ 0) (fun _ ξ ↦ by simp) 0 w
  have h0 : fieldMulVec (fun _ ↦ (0 : Matrix (Fin N) (Fin N) ℝ)) w = 0 := by
    ext j : 1
    simp [fieldMulVec_apply]
  simpa [friedrichsStep_def, h0] using hstep

/-- The remainder `R_α` of the differentiated scheme is bounded by the discrete norm of order
`r ≥ |α|`: `‖R_α‖_h ≤ Λ ((n + 1) Σ_{β < α} (α choose β) + 1) E_r(v) + ‖D₊^α g‖_h`. -/
theorem gridNorm_friedrichsRemainder_le_higherGridNorm {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ)
    {r : ℕ} {α : Fin n → ℕ} (hα : ∑ i, α i ≤ r)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ γ : Fin n → ℕ, ∑ i, γ i ≤ r → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (a i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (a i) j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ γ : Fin n → ℕ, ∑ i, γ i ≤ r → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ b j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ b j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (g v : State n N) :
    gridNorm h (friedrichsRemainder h α a b g v) ≤
      Λ * ((n + 1) * ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) + 1) *
          higherGridNorm h r v + gridNorm h (fwdQuotPow h α g) := by
  have hle (γ : Fin n → ℕ) (hγ : γ ≤ α) : ∑ i, γ i ≤ r :=
    (Finset.sum_le_sum fun i _ ↦ hγ i).trans hα
  have hR := gridNorm_friedrichsRemainder_le hh α (A := fun _ _ ↦ Λ) (B := fun _ ↦ Λ)
    (fun _ _ ↦ hΛ) (fun _ ↦ hΛ) (fun γ hγ ↦ hA γ (hle γ hγ)) (fun γ hγ ↦ hB γ (hle γ hγ)) g v
  set E := higherGridNorm h r v
  have hβ (β : Fin n → ℕ) (hβ : β ∈ Finset.Iio α) :
      ∑ i, Λ * gridNorm h (ctrQuot h (Pi.single i 1) (fwdQuotPow h β v)) +
          Λ * gridNorm h (fwdQuotPow h β v) ≤ (n + 1) * Λ * E := by
    have hlt := sum_lt_sum_of_lt (Finset.mem_Iio.1 hβ)
    have hβE : gridNorm h (fwdQuotPow h β v) ≤ E :=
      gridNorm_fwdQuotPow_le_higherGridNorm h (hlt.le.trans hα) v
    have hiE (i : Fin n) : gridNorm h (ctrQuot h (Pi.single i 1) (fwdQuotPow h β v)) ≤ E := by
      refine (gridNorm_ctrQuot_le hh _ _).trans ?_
      rw [← fwdQuotPow_add_single]
      refine gridNorm_fwdQuotPow_le_higherGridNorm h ?_ v
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true]
      omega
    calc ∑ i, Λ * gridNorm h (ctrQuot h (Pi.single i 1) (fwdQuotPow h β v)) +
          Λ * gridNorm h (fwdQuotPow h β v)
        ≤ ∑ _i : Fin n, Λ * E + Λ * E := by gcongr with i; exact hiE i
      _ = (n + 1) * Λ * E := by simp; ring
  have hαE : gridNorm h (fwdQuotPow h α v) ≤ E := gridNorm_fwdQuotPow_le_higherGridNorm h hα v
  refine hR.trans ?_
  have hsum : ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) *
      (∑ i, Λ * gridNorm h (ctrQuot h (Pi.single i 1) (fwdQuotPow h β v)) +
        Λ * gridNorm h (fwdQuotPow h β v)) ≤
      ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) * ((n + 1) * Λ * E) :=
    Finset.sum_le_sum fun β hb ↦ mul_le_mul_of_nonneg_left (hβ β hb) (Nat.cast_nonneg _)
  calc _ ≤ ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) * ((n + 1) * Λ * E) + Λ * E +
        gridNorm h (fwdQuotPow h α g) := by gcongr
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- **The one-step inequality of order `r`.** Under the hypotheses of
`gridNorm_friedrichsStep_le`, if every difference quotient of order at most `r` of the
coefficients `aᵢ` and `b` is bounded by `Λ ≥ 0`, then one step `Q v = P v + k (g − b v)` of
Friedrichs' scheme satisfies `E_r(Q v) ≤ (1 + k (nL/2 + C)) E_r(v) + k E_r(g)` with
`C = friedrichsOrderConst n r Λ`. -/
theorem higherGridNorm_friedrichsStep_le {h k L Λ : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a i (j + Pi.single i 1) - a i (j - Pi.single i 1)) *ᵥ ξ) ≤ 2 * h * L * (ξ ⬝ᵥ ξ))
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hΛ : 0 ≤ Λ) {r : ℕ}
    (hA : ∀ γ : Fin n → ℕ, ∑ i, γ i ≤ r → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (a i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (a i) j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ γ : Fin n → ℕ, ∑ i, γ i ≤ r → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ b j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ b j *ᵥ ξ) ≤ Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (g v : State n N) :
    higherGridNorm h r (friedrichsStep h k a b g v) ≤
      (1 + k * (n * L / 2 + friedrichsOrderConst n r Λ)) * higherGridNorm h r v +
        k * higherGridNorm h r g := by
  have hα (α : Fin n → ℕ) (hα : α ∈ multiIndicesLE n r) :
      gridNorm h (fwdQuotPow h α (friedrichsStep h k a b g v)) ≤
        (1 + k * (n * L / 2)) * gridNorm h (fwdQuotPow h α v) +
          k * (Λ * ((n + 1) * ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) + 1) *
            higherGridNorm h r v + gridNorm h (fwdQuotPow h α g)) := by
    rw [fwdQuotPow_friedrichsStep]
    refine (gridNorm_add_le hh.le _ _).trans (add_le_add
      (gridNorm_friedrichsOp_translate_le hh hk hn hsymm hcfl hL0 hL _ _) ?_)
    rw [gridNorm_smul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (gridNorm_friedrichsRemainder_le_higherGridNorm hh.le hΛ
      (mem_multiIndicesLE.1 hα) hA hB g v) hk
  rw [higherGridNorm_def h r (friedrichsStep h k a b g v)]
  refine (Finset.sum_le_sum hα).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← higherGridNorm_def, ← higherGridNorm_def, friedrichsOrderConst_def,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ### The uniform bound -/

/-- **The uniform bound for Friedrichs' scheme.** If at every step `m` the coefficients `a m`
are symmetric and satisfy the CFL condition and the lattice Lipschitz bound with constant
`L ≥ 0`, and the difference quotients of order at most `r` of `a m` and `b m` are bounded by
`Λ ≥ 0`, then the iterates satisfy
`E_r(u^m) ≤ e^{(nL/2 + C) m k} (E_r(u⁰) + k Σ_{l < m} E_r(g l))` with
`C = friedrichsOrderConst n r Λ`. -/
theorem higherGridNorm_friedrichsIter_le {h k L Λ : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * h * L * (ξ ⬝ᵥ ξ))
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hΛ : 0 ≤ Λ) {r : ℕ}
    (hA : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ r → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (a m i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (a m i) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ r → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (b m) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (b m) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (g : ℕ → State n N) (u₀ : State n N) (m : ℕ) :
    higherGridNorm h r (friedrichsIter h k a b g u₀ m) ≤
      Real.exp ((n * L / 2 + friedrichsOrderConst n r Λ) * (m * k)) *
        (higherGridNorm h r u₀ + k * ∑ l ∈ Finset.range m, higherGridNorm h r (g l)) := by
  have hC := friedrichsOrderConst_nonneg n r hΛ
  have hc : 0 ≤ k * (n * L / 2 + friedrichsOrderConst n r Λ) := by positivity
  have key := discrete_gronwall (u := fun m ↦ higherGridNorm h r (friedrichsIter h k a b g u₀ m))
    (c := fun _ ↦ k * (n * L / 2 + friedrichsOrderConst n r Λ))
    (b := fun l ↦ k * higherGridNorm h r (g l)) (n₀ := 0)
    (higherGridNorm_nonneg h r _) (fun l _ ↦ by
      simpa only [friedrichsIter_succ] using higherGridNorm_friedrichsStep_le hh hk hn (hsymm l)
        (hcfl l) hL0 (hL l) hΛ (hA l) (hB l) (g l) _)
    (fun _ _ ↦ hc) (fun l _ ↦ mul_nonneg hk (higherGridNorm_nonneg h r _)) (Nat.zero_le m)
  simp only [friedrichsIter_zero, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.range_eq_Ico, Finset.card_range] at key
  refine key.trans_eq ?_
  rw [mul_comm]
  congr 2
  ring

/-- **The uniform bound on a time interval.** Under the hypotheses of
`higherGridNorm_friedrichsIter_le`, if `E_r(u⁰) ≤ U`, `E_r(g l) ≤ G` for `l < m` with `G ≥ 0`, and
`m k ≤ T`, then `E_r(u^m) ≤ e^{(nL/2 + C) T} (U + T G)` with `C = friedrichsOrderConst n r Λ`. -/
theorem higherGridNorm_friedrichsIter_le_of_le {h k L Λ U G T : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hn : n ≠ 0) {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * h * L * (ξ ⬝ᵥ ξ))
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hΛ : 0 ≤ Λ) {r : ℕ}
    (hA : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ r → ∀ i j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (a m i) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (a m i) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    (hB : ∀ m (γ : Fin n → ℕ), ∑ i, γ i ≤ r → ∀ j (ξ : Fin N → ℝ),
      (fwdQuotFunPow h γ (b m) j *ᵥ ξ) ⬝ᵥ (fwdQuotFunPow h γ (b m) j *ᵥ ξ) ≤
        Λ ^ 2 * (ξ ⬝ᵥ ξ))
    {g : ℕ → State n N} {u₀ : State n N} {m : ℕ} (hu₀ : higherGridNorm h r u₀ ≤ U)
    (hG : 0 ≤ G) (hg : ∀ l < m, higherGridNorm h r (g l) ≤ G) (hT : m * k ≤ T) :
    higherGridNorm h r (friedrichsIter h k a b g u₀ m) ≤
      Real.exp ((n * L / 2 + friedrichsOrderConst n r Λ) * T) * (U + T * G) := by
  have hc : 0 ≤ n * L / 2 + friedrichsOrderConst n r Λ :=
    add_nonneg (by positivity) (friedrichsOrderConst_nonneg n r hΛ)
  have hsum : k * ∑ l ∈ Finset.range m, higherGridNorm h r (g l) ≤ T * G :=
    calc k * ∑ l ∈ Finset.range m, higherGridNorm h r (g l) ≤ k * (m * G) := by
          gcongr
          simpa using Finset.sum_le_card_nsmul _ _ _ fun l hl ↦ hg l (Finset.mem_range.1 hl)
      _ = (m * k) * G := by ring
      _ ≤ T * G := by gcongr
  refine (higherGridNorm_friedrichsIter_le hh hk hn hsymm hcfl hL0 hL hΛ hA hB g u₀ m).trans
    (mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT hc)) (by linarith)
      (add_nonneg (higherGridNorm_nonneg h r u₀)
        (mul_nonneg hk (Finset.sum_nonneg fun l _ ↦ higherGridNorm_nonneg h r (g l))))
      (Real.exp_pos _).le)

end TauCeti.SymmetricHyperbolic.LatticeGrid
