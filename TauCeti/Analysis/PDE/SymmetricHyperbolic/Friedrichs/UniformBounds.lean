/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.DifferenceQuotient
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Energy
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.HigherNorm
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Sobolev
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uniform bounds for the difference quotients of Friedrichs' scheme

For `r : ℕ` let `E_r(v) = Σ_{|α| ≤ r} ‖D₊^α v‖_h` be the discrete norm of order `r`
(`higherGridNorm h r v`), the sum running over the multi-indices `α : Fin n → ℕ` of order
`|α| = Σᵢ αᵢ ≤ r` (`TauCeti.multiIndicesLE (Fin n) r`). Assume the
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
* `higherGridNorm_friedrichsIter_le`, the **uniform bound**: by `apply_friedrichsIter_le`,
  `E_r(u^m) ≤ e^{(nL/2 + C) m k} (E_r(u⁰) + k Σ_{l < m} E_r(g l))`; on a time interval
  `m k ≤ T` with `E_r(u⁰) ≤ U` and `E_r(g l) ≤ G` this is
  `E_r(u^m) ≤ e^{(nL/2 + C) T} (U + T G)` (`higherGridNorm_friedrichsIter_le_of_le`);
* `dotProduct_self_fwdQuotPow_friedrichsIter_le_of_le`, the **pointwise bound**: with the discrete
  Sobolev inequality `dotProduct_self_fwdQuotPow_le_higherGridNorm_sq`, every value of a
  difference quotient `D₊^β u^m` with `|β| + n ≤ r` satisfies
  `|D₊^β u^m (j)| ≤ e^{(nL/2 + C) T} (U + T G)`. For `r = n + 3` this bounds `D₊^β u^m`
  uniformly for `|β| ≤ 3`.

Reference: F. John, *Partial Differential Equations*, 4th ed., Springer, 1982, Ch. 5 §3 (b).
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-! ### The one-step inequality of order `r` -/

/-- The constant `C = Λ Σ_{|α| ≤ r} ((n + 1) Σ_{β < α} (α choose β) + 1)` of the one-step
inequality of order `r`, for coefficients whose difference quotients of order at most `r` are
bounded by `Λ`. -/
noncomputable def friedrichsOrderConst (n r : ℕ) (Λ : ℝ) : ℝ :=
  Λ * ∑ α ∈ multiIndicesLE (Fin n) r,
    ((n + 1) * ∑ β ∈ Finset.Iio α, (multiIndexChoose α β : ℝ) + 1)

/-- The defining formula of `friedrichsOrderConst`. -/
theorem friedrichsOrderConst_def (n r : ℕ) (Λ : ℝ) :
    friedrichsOrderConst n r Λ = Λ * ∑ α ∈ multiIndicesLE (Fin n) r,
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
      (1 + k * (n * L / 2)) * gridNorm h w :=
  gridNorm_friedrichsOp_le hh hk hn (a := fun i ↦ translate d (a i))
    (fun i j ↦ by rw [translate_apply]; exact hsymm i _)
    (fun i j ξ ↦ by rw [translate_apply]; exact hcfl i _ ξ) hL0
    (fun i j ξ ↦ by
      rw [translate_apply, translate_apply, add_right_comm j, sub_add_eq_add_sub]
      exact hL i (j + d) ξ) w

/-- If `Λ ≥ 0` bounds every difference quotient of order at most `r` of the coefficients `aᵢ`
and `b` (`|(D₊^γ aᵢ)(j) ξ| ≤ Λ |ξ|` and `|(D₊^γ b)(j) ξ| ≤ Λ |ξ|` for `|γ| ≤ r`), then the
remainder `R_α` of the differentiated scheme is bounded by the discrete norm of order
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
    have hlt : ∑ i, β i < ∑ i, α i := Fintype.sum_strictMono (Finset.mem_Iio.1 hβ)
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
      _ = (n + 1) * Λ * E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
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
  have hα (α : Fin n → ℕ) (hα : α ∈ multiIndicesLE (Fin n) r) :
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
        (higherGridNorm h r u₀ + k * ∑ l ∈ Finset.range m, higherGridNorm h r (g l)) :=
  apply_friedrichsIter_le (higherGridNorm_nonneg h r) hk
    (add_nonneg (by positivity) (friedrichsOrderConst_nonneg n r hΛ))
    (fun l ↦ higherGridNorm_friedrichsStep_le hh hk hn (hsymm l) (hcfl l) hL0 (hL l) hΛ (hA l)
      (hB l) (g l)) u₀ m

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
      Real.exp ((n * L / 2 + friedrichsOrderConst n r Λ) * T) * (U + T * G) :=
  apply_friedrichsIter_le_of_le (higherGridNorm_nonneg h r) hk
    (add_nonneg (by positivity) (friedrichsOrderConst_nonneg n r hΛ))
    (fun l ↦ higherGridNorm_friedrichsStep_le hh hk hn (hsymm l) (hcfl l) hL0 (hL l) hΛ (hA l)
      (hB l) (g l)) hu₀ hG hg hT

/-! ### Pointwise bounds -/

/-- **The pointwise bound for Friedrichs' scheme.** Under the hypotheses of
`higherGridNorm_friedrichsIter_le_of_le`, every value of a difference quotient `D₊^β u^m` of order
`|β| ≤ r − n` satisfies `|D₊^β u^m (j)|² ≤ (e^{(nL/2 + C) T} (U + T G))²` with
`C = friedrichsOrderConst n r Λ`. -/
theorem dotProduct_self_fwdQuotPow_friedrichsIter_le_of_le {h k L Λ U G T : ℝ} (hh : 0 < h)
    (hk : 0 ≤ k) (hn : n ≠ 0) {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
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
    (hG : 0 ≤ G) (hg : ∀ l < m, higherGridNorm h r (g l) ≤ G) (hT : m * k ≤ T)
    {β : Fin n → ℕ} (hβ : ∑ i, β i + n ≤ r) (j : Fin n → ℤ) :
    fwdQuotPow h β (friedrichsIter h k a b g u₀ m) j ⬝ᵥ
        fwdQuotPow h β (friedrichsIter h k a b g u₀ m) j ≤
      (Real.exp ((n * L / 2 + friedrichsOrderConst n r Λ) * T) * (U + T * G)) ^ 2 :=
  (dotProduct_self_fwdQuotPow_le_higherGridNorm_sq hh hβ _ j).trans
    (pow_le_pow_left₀ (higherGridNorm_nonneg h r _)
      (higherGridNorm_friedrichsIter_le_of_le hh hk hn hsymm hcfl hL0 hL hΛ hA hB hu₀ hG hg hT) 2)

end TauCeti.SymmetricHyperbolic.LatticeGrid
