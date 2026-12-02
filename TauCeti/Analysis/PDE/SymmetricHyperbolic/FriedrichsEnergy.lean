/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.FriedrichsScheme
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.GridNorm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The one-step energy inequality for Friedrichs' scheme

For symmetric lattice coefficient fields `a i` (standing for `Aⁱ(t, x_j)`) and mesh ratio
`μ = k/h`, the Friedrichs operator is a sum of the shifted states `v(j ± eᵢ)` with the matrix
weights `(2n)⁻¹ ∓ (μ/2) aᵢ(j)`, which sum to `1`. Under the **CFL condition**
`n μ |⟪aᵢ(j) ξ, ξ⟫| ≤ |ξ|²` they are positive semidefinite
(`posSemidef_inv_two_mul_smul_one_add_smul`), and the positive-weights inequality
`TauCeti.star_sum_mulVec_dotProduct_self_le` gives the pointwise bound
`friedrichsOp_apply_dotProduct_self_le`. Summing over the lattice and shifting:

* `gridNormSq_friedrichsOp_le`: if `⟪(aᵢ(j + eᵢ) − aᵢ(j − eᵢ)) ξ, ξ⟫ ≤ ℓ |ξ|²`, then
  `‖P v‖²_h ≤ (1 + n (k/2h) ℓ) ‖v‖²_h`;
* `gridNorm_friedrichsStep_le`, the **one-step inequality**: with the lattice Lipschitz bound
  `ℓ = 2hL` and `|b(j) ξ| ≤ M |ξ|`,
  `‖Q v‖_h ≤ (1 + k (nL/2 + M)) ‖v‖_h + k ‖g‖_h`;
* `gridNorm_friedrichsStep_le_of_lipschitz`: the same for coefficients sampled at grid points,
  `a i j = Aⁱ(gridPoint h j)`, from `|⟪(Aⁱ(x) − Aⁱ(y)) ξ, ξ⟫| ≤ L ‖x − y‖ |ξ|²`;
* `gridNorm_friedrichsIter_le`, **stability**: if these hypotheses hold at every step,
  `‖u^m‖_h ≤ e^{(nL/2 + M) m k} (‖u⁰‖_h + k Σ_{l < m} ‖g l‖_h)` for the iterates, by
  Mathlib's `discrete_gronwall`.

See Lax, *Hyperbolic Partial Differential Equations* (2006), Theorem 8.1, p. 85, and (8.11),
p. 85; John, *Partial Differential Equations* (1982), Ch. 5 §3 (b); compare Friedrichs,
*Symmetric hyperbolic linear differential equations* (1954), §19, (19.18)–(19.20),
pp. 381–382.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- **The CFL weights are positive semidefinite.** If `A` is symmetric, `0 ≤ μ`, `n ≠ 0` and
`n μ |⟪A ξ, ξ⟫| ≤ |ξ|²` for all `ξ`, then `(2n)⁻¹ + (μ/2) A` is positive semidefinite. Applied to
`-A` this also gives `(2n)⁻¹ − (μ/2) A`. -/
theorem posSemidef_inv_two_mul_smul_one_add_smul {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    {μ : ℝ} (hμ : 0 ≤ μ) (hn : n ≠ 0)
    (hcfl : ∀ ξ : Fin N → ℝ, n * μ * |ξ ⬝ᵥ (A *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ) :
    ((2 * n : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) + (μ / 2) • A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((isSymm_one.smul _).add (hA.smul _))) fun ξ ↦ ?_
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hq := mul_le_mul_of_nonneg_left (neg_abs_le (ξ ⬝ᵥ (A *ᵥ ξ)))
    (mul_nonneg hnpos.le hμ)
  have hsum : 0 ≤ ξ ⬝ᵥ ξ + n * μ * (ξ ⬝ᵥ (A *ᵥ ξ)) := by nlinarith [hcfl ξ]
  have key : (2 * n : ℝ)⁻¹ * (ξ ⬝ᵥ ξ) + μ / 2 * (ξ ⬝ᵥ (A *ᵥ ξ)) =
      (2 * n : ℝ)⁻¹ * (ξ ⬝ᵥ ξ + n * μ * (ξ ⬝ᵥ (A *ᵥ ξ))) := by
    field_simp
  rw [key]
  exact mul_nonneg (by positivity) hsum

/-- The Friedrichs operator at a lattice point as a sum of shifted values with the matrix
weights `(2n)⁻¹ ∓ (k/2h) aᵢ(j)`. -/
theorem friedrichsOp_apply_eq_sum_weights (h k : ℝ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) (j : Fin n → ℤ) :
    friedrichsOp h k a v j = ∑ i,
      ((((2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a i j) *ᵥ v (j + Pi.single i 1)) +
        (((2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j) *ᵥ v (j - Pi.single i 1))) := by
  rw [friedrichsOp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_sub]
  module

/-- **The pointwise positive-weights bound** for the Friedrichs operator: under the CFL
condition with symmetric coefficients,
`|P v (j)|² ≤ Σᵢ (⟪Wᵢ⁺(j) v(j + eᵢ), v(j + eᵢ)⟫ + ⟪Wᵢ⁻(j) v(j − eᵢ), v(j − eᵢ)⟫)` with
`Wᵢ^± = (2n)⁻¹ ∓ (k/2h) aᵢ`. -/
theorem friedrichsOp_apply_dotProduct_self_le {h k : ℝ} (hn : n ≠ 0) (hμ : 0 ≤ k / h)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (v : State n N) (j : Fin n → ℤ) :
    friedrichsOp h k a v j ⬝ᵥ friedrichsOp h k a v j ≤ ∑ i,
      (v (j + Pi.single i 1) ⬝ᵥ
          (((2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a i j) *ᵥ v (j + Pi.single i 1)) +
        v (j - Pi.single i 1) ⬝ᵥ
          (((2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j) *ᵥ v (j - Pi.single i 1))) := by
  classical
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hk2 : k / (2 * h) = k / h / 2 := by ring
  let W : Fin n × Bool → Matrix (Fin N) (Fin N) ℝ := fun p ↦
    if p.2 then (2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a p.1 j
    else (2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a p.1 j
  let w : Fin n × Bool → Fin N → ℝ := fun p ↦
    if p.2 then v (j + Pi.single p.1 1) else v (j - Pi.single p.1 1)
  have hW : ∀ p ∈ (Finset.univ : Finset (Fin n × Bool)), (W p).PosSemidef := by
    rintro ⟨i, _ | _⟩ -
    · simpa only [W, hk2, Bool.false_eq_true, ite_false] using
        posSemidef_inv_two_mul_smul_one_add_smul (hsymm i j) hμ hn (hcfl i j)
    · have hneg : ∀ ξ : Fin N → ℝ, n * (k / h) * |ξ ⬝ᵥ (-a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ := by
        intro ξ
        simpa only [neg_mulVec, dotProduct_neg, abs_neg] using hcfl i j ξ
      simpa only [W, hk2, ite_true, smul_neg, ← sub_eq_add_neg] using
        posSemidef_inv_two_mul_smul_one_add_smul (hsymm i j).neg hμ hn hneg
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin n × Bool)), W p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, W, ite_true, Bool.false_eq_true, ite_false]
    have hterm (i : Fin n) : (2 * n : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) -
        (k / (2 * h)) • a i j + ((2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j) =
          (n : ℝ)⁻¹ • 1 := by
      rw [← sub_eq_zero]
      have : (2 * n : ℝ)⁻¹ + (2 * n : ℝ)⁻¹ - (n : ℝ)⁻¹ = 0 := by field_simp; ring
      rw [show (2 * n : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) - (k / (2 * h)) • a i j +
          ((2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j) - (n : ℝ)⁻¹ • 1 =
          ((2 * n : ℝ)⁻¹ + (2 * n : ℝ)⁻¹ - (n : ℝ)⁻¹) • 1 by module, this, zero_smul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnR, one_smul]
  have key := TauCeti.star_sum_mulVec_dotProduct_self_le Finset.univ W hW hsum w
  have hPv : ∑ p ∈ (Finset.univ : Finset (Fin n × Bool)), W p *ᵥ w p =
      friedrichsOp h k a v j := by
    rw [friedrichsOp_apply_eq_sum_weights, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, W, w, ite_true, Bool.false_eq_true, ite_false]
  rw [hPv, Fintype.sum_prod_type] at key
  simpa only [star_trivial, Fintype.sum_bool, W, w, ite_true, Bool.false_eq_true, ite_false]
    using key

/-- Pairing a shifted state against a matrix field applied to it is pairing the state against
the translated field applied to it. -/
theorem gridPairing_shift_fieldMulVec_shift (h : ℝ) (d : Fin n → ℤ)
    (W : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (v : State n N) :
    gridPairing h (shift d v) (fieldMulVec W (shift d v)) =
      gridPairing h v (fieldMulVec (translate (-d) W) v) := by
  rw [gridPairing_shift_left]
  congr 1
  funext y
  simp [neg_add_cancel_right]

/-- The squared norm of a matrix field applied to a state, under the bound `|b(j) ξ| ≤ M |ξ|`. -/
theorem gridNormSq_fieldMulVec_le {h M : ℝ} (hh : 0 ≤ h)
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hb : ∀ j (ξ : Fin N → ℝ), (b j *ᵥ ξ) ⬝ᵥ (b j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ)) (v : State n N) :
    gridNormSq h (fieldMulVec b v) ≤ M ^ 2 * gridNormSq h v := by
  rw [gridNormSq_eq_sum_of_subset h _ (support_fieldMulVec_subset b v),
    gridNormSq_eq_sum_of_subset h v subset_rfl]
  calc h ^ n * ∑ j ∈ v.support, fieldMulVec b v j ⬝ᵥ fieldMulVec b v j
      ≤ h ^ n * ∑ j ∈ v.support, M ^ 2 * (v j ⬝ᵥ v j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
          simpa only [fieldMulVec_apply] using hb j (v j)) (pow_nonneg hh n)
    _ = M ^ 2 * (h ^ n * ∑ j ∈ v.support, v j ⬝ᵥ v j) := by
        rw [← Finset.mul_sum]
        ring

/-- **The squared-norm bound for the Friedrichs operator.** Under the CFL condition with
symmetric coefficients, if `⟪(aᵢ(j + eᵢ) − aᵢ(j − eᵢ)) ξ, ξ⟫ ≤ ℓ |ξ|²` for all `i`, `j`, `ξ`,
then `‖P v‖²_h ≤ (1 + n (k/2h) ℓ) ‖v‖²_h`. -/
theorem gridNormSq_friedrichsOp_le {h k ℓ : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hℓ : ∀ (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a i (j + Pi.single i 1) - a i (j - Pi.single i 1)) *ᵥ ξ) ≤ ℓ * (ξ ⬝ᵥ ξ))
    (v : State n N) :
    gridNormSq h (friedrichsOp h k a v) ≤ (1 + n * (k / (2 * h)) * ℓ) * gridNormSq h v := by
  classical
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  set κ := k / (2 * h) with hκ
  have hκ0 : 0 ≤ κ := div_nonneg hk (by positivity)
  set e : Fin n → Fin n → ℤ := fun i ↦ Pi.single i 1
  let Wp : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ :=
    fun i j ↦ (2 * n : ℝ)⁻¹ • 1 - κ • a i j
  let Wm : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ :=
    fun i j ↦ (2 * n : ℝ)⁻¹ • 1 + κ • a i j
  set S : Finset (Fin n → ℤ) := (friedrichsOp h k a v).support ∪
    Finset.univ.biUnion fun i ↦ (shift (e i) v).support ∪ (shift (-e i) v).support
  have hSp (i : Fin n) : (shift (e i) v).support ⊆ S := fun j hj ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ hj⟩)
  have hSm (i : Fin n) : (shift (-e i) v).support ⊆ S := fun j hj ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_right _ hj⟩)
  -- the pointwise matrix identity after shifting
  have hmat (y : Fin n → ℤ) : ∑ i, (translate (-(e i)) (Wp i) y + translate (e i) (Wm i) y) =
      1 + κ • ∑ i, (a i (y + e i) - a i (y - e i)) := by
    have hconst : ∑ _i : Fin n, ((2 * n : ℝ)⁻¹ + (2 * n : ℝ)⁻¹) •
        (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, show (n : ℝ) * ((2 * n : ℝ)⁻¹ + (2 * n : ℝ)⁻¹) = 1 by field_simp; ring,
        one_smul]
    rw [← hconst, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [translate_apply, Wp, Wm, ← sub_eq_add_neg]
    module
  calc gridNormSq h (friedrichsOp h k a v)
      = h ^ n * ∑ j ∈ S, friedrichsOp h k a v j ⬝ᵥ friedrichsOp h k a v j :=
        gridNormSq_eq_sum_of_subset h _ Finset.subset_union_left
    _ ≤ h ^ n * ∑ j ∈ S, ∑ i,
          (shift (e i) v j ⬝ᵥ (Wp i j *ᵥ shift (e i) v j) +
            shift (-e i) v j ⬝ᵥ (Wm i j *ᵥ shift (-e i) v j)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (pow_nonneg hh.le n)
        simpa only [shift_apply, ← sub_eq_add_neg, Wp, Wm, hκ] using
          friedrichsOp_apply_dotProduct_self_le hn (div_nonneg hk hh.le) hsymm hcfl v j
    _ = ∑ i, (gridPairing h (shift (e i) v) (fieldMulVec (Wp i) (shift (e i) v)) +
          gridPairing h (shift (-e i) v) (fieldMulVec (Wm i) (shift (-e i) v))) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [gridPairing_eq_sum_of_subset h _ _ (hSp i),
          gridPairing_eq_sum_of_subset h _ _ (hSm i), ← mul_add, ← Finset.sum_add_distrib]
        simp only [fieldMulVec_apply]
    _ = ∑ i, (gridPairing h v (fieldMulVec (translate (-(e i)) (Wp i)) v) +
          gridPairing h v (fieldMulVec (translate (e i) (Wm i)) v)) := by
        simp only [gridPairing_shift_fieldMulVec_shift, neg_neg]
    _ = h ^ n * ∑ y ∈ v.support, v y ⬝ᵥ
          ((1 + κ • ∑ i, (a i (y + e i) - a i (y - e i))) *ᵥ v y) := by
        simp only [gridPairing_eq_sum_of_subset h v _ subset_rfl, fieldMulVec_apply, ← mul_add,
          ← Finset.mul_sum, ← Finset.sum_add_distrib, ← hmat]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [sum_mulVec, add_mulVec, dotProduct_sum, dotProduct_add]
    _ ≤ h ^ n * ∑ y ∈ v.support, (1 + n * κ * ℓ) * (v y ⬝ᵥ v y) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (pow_nonneg hh.le n)
        rw [add_mulVec, one_mulVec, smul_mulVec, sum_mulVec, dotProduct_add, dotProduct_smul,
          dotProduct_sum, smul_eq_mul]
        have hb : ∑ i, v y ⬝ᵥ ((a i (y + e i) - a i (y - e i)) *ᵥ v y) ≤
            n * (ℓ * (v y ⬝ᵥ v y)) := by
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
            Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hℓ i y (v y)
        nlinarith [mul_le_mul_of_nonneg_left hb hκ0]
    _ = (1 + n * κ * ℓ) * gridNormSq h v := by
        rw [gridNormSq_eq_sum_of_subset h v subset_rfl, ← Finset.mul_sum]
        ring

/-- **The one-step energy inequality for Friedrichs' scheme.** Assume `0 < h`, `0 ≤ k`,
`n ≠ 0`, symmetric coefficients `aᵢ(j)`, the CFL condition `n (k/h) |⟪aᵢ(j) ξ, ξ⟫| ≤ |ξ|²`, the
lattice Lipschitz bound `⟪(aᵢ(j + eᵢ) − aᵢ(j − eᵢ)) ξ, ξ⟫ ≤ 2hL |ξ|²` with `0 ≤ L`, and
`|b(j) ξ| ≤ M |ξ|` with `0 ≤ M`. Then one step `Q v = P v + k (g − b v)` satisfies
`‖Q v‖_h ≤ (1 + k (nL/2 + M)) ‖v‖_h + k ‖g‖_h`. -/
theorem gridNorm_friedrichsStep_le {h k L M : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a i (j + Pi.single i 1) - a i (j - Pi.single i 1)) *ᵥ ξ) ≤ 2 * h * L * (ξ ⬝ᵥ ξ))
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hM : 0 ≤ M)
    (hb : ∀ j (ξ : Fin N → ℝ), (b j *ᵥ ξ) ⬝ᵥ (b j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ)) (g v : State n N) :
    gridNorm h (friedrichsStep h k a b g v) ≤
      (1 + k * (n * L / 2 + M)) * gridNorm h v + k * gridNorm h g := by
  have hP : gridNorm h (friedrichsOp h k a v) ≤ (1 + n * k * L / 2) * gridNorm h v := by
    have hsq := gridNormSq_friedrichsOp_le hh hk hn hsymm hcfl hL v
    have hc : n * (k / (2 * h)) * (2 * h * L) = n * k * L := by field_simp
    rw [hc] at hsq
    refine gridNorm_le_of_gridNormSq_le (mul_nonneg (by positivity) (gridNorm_nonneg h v)) ?_
    rw [mul_pow, sq_gridNorm hh.le]
    nlinarith [gridNormSq_nonneg hh.le v, sq_nonneg (n * k * L / 2)]
  have hB : gridNorm h (fieldMulVec b v) ≤ M * gridNorm h v := by
    refine gridNorm_le_of_gridNormSq_le (mul_nonneg hM (gridNorm_nonneg h v)) ?_
    rw [mul_pow, sq_gridNorm hh.le]
    exact gridNormSq_fieldMulVec_le hh.le hb v
  rw [friedrichsStep_def]
  calc gridNorm h (friedrichsOp h k a v + k • (g - fieldMulVec b v))
      ≤ gridNorm h (friedrichsOp h k a v) + k * (gridNorm h g + gridNorm h (fieldMulVec b v)) := by
        refine (gridNorm_add_le hh.le _ _).trans ?_
        rw [gridNorm_smul, abs_of_nonneg hk]
        gcongr
        exact gridNorm_sub_le hh.le g _
    _ ≤ (1 + n * k * L / 2) * gridNorm h v + k * (gridNorm h g + M * gridNorm h v) := by
        gcongr
    _ = (1 + k * (n * L / 2 + M)) * gridNorm h v + k * gridNorm h g := by ring

/-- Grid points two steps apart in a coordinate direction are at distance `2h`. -/
theorem norm_gridPoint_add_single_sub_gridPoint_sub_single {h : ℝ} (hh : 0 ≤ h)
    (j : Fin n → ℤ) (i : Fin n) :
    ‖gridPoint h (j + Pi.single i 1) - gridPoint h (j - Pi.single i 1)‖ = 2 * h := by
  rw [gridPoint_add, gridPoint_sub, gridPoint_single, add_sub_sub_cancel, ← two_smul ℝ,
    norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_two,
    abs_of_nonneg hh]

/-- **The one-step energy inequality for sampled coefficients.** For coefficient matrices
`Aⁱ` on `ℝⁿ` sampled at grid points, `a i j = Aⁱ(gridPoint h j)`, the Lipschitz bound
`|⟪(Aⁱ(x) − Aⁱ(y)) ξ, ξ⟫| ≤ L ‖x − y‖ |ξ|²` gives the hypothesis of
`gridNorm_friedrichsStep_le`, so `‖Q v‖_h ≤ (1 + k (nL/2 + M)) ‖v‖_h + k ‖g‖_h`. -/
theorem gridNorm_friedrichsStep_le_of_lipschitz {h k L M : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hn : n ≠ 0) {A : Fin n → EuclideanSpace ℝ (Fin n) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ i x, (A i x).IsSymm)
    (hcfl : ∀ i x (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (A i x *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ i x y (ξ : Fin N → ℝ),
      |ξ ⬝ᵥ ((A i x - A i y) *ᵥ ξ)| ≤ L * ‖x - y‖ * (ξ ⬝ᵥ ξ))
    {b : (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hM : 0 ≤ M)
    (hb : ∀ j (ξ : Fin N → ℝ), (b j *ᵥ ξ) ⬝ᵥ (b j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ)) (g v : State n N) :
    gridNorm h (friedrichsStep h k (fun i j ↦ A i (gridPoint h j)) b g v) ≤
      (1 + k * (n * L / 2 + M)) * gridNorm h v + k * gridNorm h g := by
  refine gridNorm_friedrichsStep_le hh hk hn (fun i j ↦ hsymm i _) (fun i j ↦ hcfl i _) hL0
    (fun i j ξ ↦ ?_) hM hb g v
  have := (le_abs_self _).trans (hL i (gridPoint h (j + Pi.single i 1))
    (gridPoint h (j - Pi.single i 1)) ξ)
  rw [norm_gridPoint_add_single_sub_gridPoint_sub_single hh.le] at this
  exact this.trans_eq (by ring)

/-- **Stability of Friedrichs' scheme.** If at every step `m` the coefficients `a m` are
symmetric and satisfy the CFL condition and the lattice Lipschitz bound with constant `L ≥ 0`,
and `|b m (j) ξ| ≤ M |ξ|` with `M ≥ 0`, then the iterates satisfy
`‖u^m‖_h ≤ e^{(nL/2 + M) m k} (‖u⁰‖_h + k Σ_{l < m} ‖g l‖_h)`. -/
theorem gridNorm_friedrichsIter_le {h k L M : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * h * L * (ξ ⬝ᵥ ξ))
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hM : 0 ≤ M)
    (hb : ∀ m j (ξ : Fin N → ℝ), (b m j *ᵥ ξ) ⬝ᵥ (b m j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ))
    (g : ℕ → State n N) (u₀ : State n N) (m : ℕ) :
    gridNorm h (friedrichsIter h k a b g u₀ m) ≤
      Real.exp ((n * L / 2 + M) * (m * k)) *
        (gridNorm h u₀ + k * ∑ l ∈ Finset.range m, gridNorm h (g l)) := by
  have hc : 0 ≤ k * (n * L / 2 + M) := by positivity
  have key := discrete_gronwall (u := fun m ↦ gridNorm h (friedrichsIter h k a b g u₀ m))
    (c := fun _ ↦ k * (n * L / 2 + M)) (b := fun l ↦ k * gridNorm h (g l)) (n₀ := 0)
    (gridNorm_nonneg h _) (fun l _ ↦ by
      simpa only [friedrichsIter_succ] using gridNorm_friedrichsStep_le hh hk hn (hsymm l)
        (hcfl l) hL0 (hL l) hM (hb l) (g l) _)
    (fun _ _ ↦ hc) (fun l _ ↦ mul_nonneg hk (gridNorm_nonneg h _)) (Nat.zero_le m)
  simp only [friedrichsIter_zero, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.range_eq_Ico, Finset.card_range] at key
  refine key.trans_eq ?_
  rw [mul_comm]
  congr 2
  ring

end TauCeti.SymmetricHyperbolic.LatticeGrid
