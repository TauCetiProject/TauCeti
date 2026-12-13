/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.Scheme
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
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
(`Matrix.IsSymm.posSemidef_smul_one_add`, `Matrix.IsSymm.posSemidef_smul_one_sub`), and the
positive-weights inequality `TauCeti.star_sum_mulVec_dotProduct_self_le` gives the pointwise
bound `friedrichsOp_apply_dotProduct_self_le`. Summing over the lattice and shifting:

* `gridNormSq_friedrichsOp_le`: if `⟪(aᵢ(j + eᵢ) − aᵢ(j − eᵢ)) ξ, ξ⟫ ≤ ℓ |ξ|²`, then
  `‖P v‖²_h ≤ (1 + n (k/2h) ℓ) ‖v‖²_h`; with `ℓ = 2hL` this is
  `‖P v‖_h ≤ (1 + k nL/2) ‖v‖_h` (`gridNorm_friedrichsOp_le`);
* `gridNorm_friedrichsStep_le`, the **one-step inequality**: with the lattice Lipschitz bound
  `ℓ = 2hL` and `|b(j) ξ| ≤ M |ξ|`,
  `‖Q v‖_h ≤ (1 + k (nL/2 + M)) ‖v‖_h + k ‖g‖_h`;
* `gridNorm_friedrichsStep_le_of_lipschitz`: the same for coefficients sampled at grid points,
  `a i j = Aⁱ(gridPoint h j)`, from `|⟪(Aⁱ(x) − Aⁱ(y)) ξ, ξ⟫| ≤ L ‖x − y‖ |ξ|²`;
* `apply_friedrichsIter_le`: by Mathlib's `discrete_gronwall`, a one-step inequality
  `Φ(Q v) ≤ (1 + k c) Φ(v) + k Φ(g)` for a nonnegative functional `Φ` at every step gives
  `Φ(u^m) ≤ e^{c m k} (Φ(u⁰) + k Σ_{l < m} Φ(g l))` for the iterates, and
  `Φ(u^m) ≤ e^{c T} (U + T G)` on a time interval (`apply_friedrichsIter_le_of_le`);
* `gridNorm_friedrichsIter_le`, **stability**: if these hypotheses hold at every step,
  `‖u^m‖_h ≤ e^{(nL/2 + M) m k} (‖u⁰‖_h + k Σ_{l < m} ‖g l‖_h)` for the iterates; on
  a time interval `m k ≤ T` with `‖g l‖_h ≤ G` this is
  `‖u^m‖_h ≤ e^{(nL/2 + M) T} (‖u⁰‖_h + T G)` (`gridNorm_friedrichsIter_le_of_le`), and for grid
  restrictions of data vanishing outside a fixed box and `0 < h ≤ 1` the bound is independent of
  the mesh (`gridNorm_friedrichsIter_le_of_comp_gridPoint`).

See Lax, *Hyperbolic Partial Differential Equations* (2006), Theorem 8.1, p. 85, and (8.11),
p. 85; John, *Partial Differential Equations* (1982), Ch. 5 §3 (b); compare Friedrichs,
*Symmetric hyperbolic linear differential equations* (1954), §19, (19.18)–(19.20),
pp. 381–382.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- The Friedrichs weights `(2n)⁻¹ − cᵢ` and `(2n)⁻¹ + c'ᵢ` sum to `1 + Σᵢ (c'ᵢ − cᵢ)`. -/
private theorem sum_inv_two_mul_smul_one_sub_add (hn : n ≠ 0)
    (c c' : Fin n → Matrix (Fin N) (Fin N) ℝ) :
    ∑ i, ((2 * n : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) - c i + ((2 * n : ℝ)⁻¹ • 1 + c' i)) =
      1 + ∑ i, (c' i - c i) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hterm (i : Fin n) : (2 * n : ℝ)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ) - c i +
      ((2 * n : ℝ)⁻¹ • 1 + c' i) = (n : ℝ)⁻¹ • 1 + (c' i - c i) := by
    module
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnR, one_smul]

/-- The CFL condition `n μ |⟪A ξ, ξ⟫| ≤ |ξ|²` bounds the quadratic form of `(μ/2) A` by
`(2n)⁻¹ |ξ|²`. -/
private theorem abs_dotProduct_smul_mulVec_le_of_cfl {A : Matrix (Fin N) (Fin N) ℝ} {μ : ℝ}
    (hn : n ≠ 0) (hμ : 0 ≤ μ) (hcfl : ∀ ξ : Fin N → ℝ, n * μ * |ξ ⬝ᵥ (A *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (ξ : Fin N → ℝ) : |ξ ⬝ᵥ (((μ / 2) • A) *ᵥ ξ)| ≤ (2 * n : ℝ)⁻¹ * (ξ ⬝ᵥ ξ) := by
  have hnpos : (0 : ℝ) < 2 * n := by positivity
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity),
    le_inv_mul_iff₀ hnpos]
  calc 2 * n * (μ / 2 * |ξ ⬝ᵥ (A *ᵥ ξ)|) = n * μ * |ξ ⬝ᵥ (A *ᵥ ξ)| := by ring
    _ ≤ ξ ⬝ᵥ ξ := hcfl ξ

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
  have hk2 : k / (2 * h) = k / h / 2 := by ring
  -- index the weights and shifted states by `Fin n ⊕ Fin n`: `inl` for `j + eᵢ`, `inr` for `j − eᵢ`
  let W : Fin n ⊕ Fin n → Matrix (Fin N) (Fin N) ℝ :=
    Sum.elim (fun i ↦ (2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a i j)
      (fun i ↦ (2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j)
  let w : Fin n ⊕ Fin n → Fin N → ℝ :=
    Sum.elim (fun i ↦ v (j + Pi.single i 1)) (fun i ↦ v (j - Pi.single i 1))
  have hW : ∀ p ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), (W p).PosSemidef := by
    rintro (i | i) - <;> have hb := abs_dotProduct_smul_mulVec_le_of_cfl hn hμ (hcfl i j)
    · simpa only [W, Sum.elim_inl, hk2] using ((hsymm i j).smul (k / h / 2)).posSemidef_smul_one_sub
        fun ξ ↦ (le_abs_self _).trans (hb ξ)
    · simpa only [W, Sum.elim_inr, hk2] using ((hsymm i j).smul (k / h / 2)).posSemidef_smul_one_add
        fun ξ ↦ (neg_le_abs _).trans (hb ξ)
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)), W p = 1 := by
    simp only [W, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib,
      sum_inv_two_mul_smul_one_sub_add hn, sub_self, Finset.sum_const_zero, add_zero]
  rw [friedrichsOp_apply_eq_sum_weights]
  simpa only [W, w, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, star_trivial,
    ← Finset.sum_add_distrib] using
    TauCeti.star_sum_mulVec_dotProduct_self_le Finset.univ W hW hsum w

/-- Summing the pointwise positive-weights bound over the lattice: `‖P v‖²_h` is at most the sum
over `i` of the pairings of the shifted states `v(· ± eᵢ)` with the weights
`(2n)⁻¹ ∓ (k/2h) aᵢ` applied to them. -/
private theorem gridNormSq_friedrichsOp_le_sum_gridPairing {h k : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hn : n ≠ 0) {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ) (v : State n N) :
    gridNormSq h (friedrichsOp h k a v) ≤ ∑ i,
      (gridPairing h (shift (Pi.single i 1) v)
          (fieldMulVec (fun j ↦ (2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a i j)
            (shift (Pi.single i 1) v)) +
        gridPairing h (shift (-Pi.single i 1) v)
          (fieldMulVec (fun j ↦ (2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j)
            (shift (-Pi.single i 1) v))) := by
  classical
  set e : Fin n → Fin n → ℤ := fun i ↦ Pi.single i 1
  -- a common finite set carrying `P v` and every shifted state
  set S : Finset (Fin n → ℤ) := (friedrichsOp h k a v).support ∪
    Finset.univ.biUnion fun i ↦ (shift (e i) v).support ∪ (shift (-e i) v).support
  have hSp (i : Fin n) : (shift (e i) v).support ⊆ S := fun j hj ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ hj⟩)
  have hSm (i : Fin n) : (shift (-e i) v).support ⊆ S := fun j hj ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_right _ hj⟩)
  calc gridNormSq h (friedrichsOp h k a v)
      = h ^ n * ∑ j ∈ S, friedrichsOp h k a v j ⬝ᵥ friedrichsOp h k a v j :=
        gridNormSq_eq_sum_of_subset h _ Finset.subset_union_left
    _ ≤ h ^ n * ∑ j ∈ S, ∑ i,
          (shift (e i) v j ⬝ᵥ (((2 * n : ℝ)⁻¹ • 1 - (k / (2 * h)) • a i j) *ᵥ shift (e i) v j) +
            shift (-e i) v j ⬝ᵥ
              (((2 * n : ℝ)⁻¹ • 1 + (k / (2 * h)) • a i j) *ᵥ shift (-e i) v j)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (pow_nonneg hh.le n)
        simpa only [shift_apply, ← sub_eq_add_neg] using
          friedrichsOp_apply_dotProduct_self_le hn (div_nonneg hk hh.le) hsymm hcfl v j
    _ = _ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [gridPairing_eq_sum_of_subset h _ _ (hSp i),
          gridPairing_eq_sum_of_subset h _ _ (hSm i), ← mul_add, ← Finset.sum_add_distrib]
        simp only [fieldMulVec_apply, e]

/-- The Friedrichs weights translated to the shifted states sum to
`1 + κ Σᵢ (aᵢ(y + eᵢ) − aᵢ(y − eᵢ))` at each lattice point `y`. -/
private theorem sum_translate_friedrichs_weights (hn : n ≠ 0) (κ : ℝ)
    (a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ) (y : Fin n → ℤ) :
    ∑ i, (translate (-Pi.single i 1) (fun j ↦ (2 * n : ℝ)⁻¹ • 1 - κ • a i j) y +
        translate (Pi.single i 1) (fun j ↦ (2 * n : ℝ)⁻¹ • 1 + κ • a i j) y) =
      1 + κ • ∑ i, (a i (y + Pi.single i 1) - a i (y - Pi.single i 1)) := by
  simp only [translate_apply, ← sub_eq_add_neg]
  rw [sum_inv_two_mul_smul_one_sub_add hn, Finset.smul_sum]
  simp only [smul_sub]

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
  have hκ0 : 0 ≤ k / (2 * h) := div_nonneg hk (by positivity)
  calc gridNormSq h (friedrichsOp h k a v)
      ≤ _ := gridNormSq_friedrichsOp_le_sum_gridPairing hh hk hn hsymm hcfl v
    -- move the shifts onto the weights
    _ = h ^ n * ∑ y ∈ v.support, v y ⬝ᵥ ((1 + (k / (2 * h)) •
          ∑ i, (a i (y + Pi.single i 1) - a i (y - Pi.single i 1))) *ᵥ v y) := by
        simp only [gridPairing_shift_fieldMulVec_shift, neg_neg,
          gridPairing_eq_sum_of_subset h v _ subset_rfl, fieldMulVec_apply, ← mul_add,
          ← Finset.mul_sum, ← Finset.sum_add_distrib, ← sum_translate_friedrichs_weights hn]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [sum_mulVec, add_mulVec, dotProduct_sum, dotProduct_add]
    -- apply the lattice bound `hℓ` pointwise
    _ ≤ h ^ n * ∑ y ∈ v.support, (1 + n * (k / (2 * h)) * ℓ) * (v y ⬝ᵥ v y) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (pow_nonneg hh.le n)
        simp only [add_mulVec, one_mulVec, smul_mulVec, sum_mulVec, dotProduct_add,
          dotProduct_smul, dotProduct_sum, smul_eq_mul]
        have hb : ∑ i, v y ⬝ᵥ ((a i (y + Pi.single i 1) - a i (y - Pi.single i 1)) *ᵥ v y) ≤
            n * (ℓ * (v y ⬝ᵥ v y)) := by
          simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
            Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hℓ i y (v y)
        nlinarith [mul_le_mul_of_nonneg_left hb hκ0]
    _ = (1 + n * (k / (2 * h)) * ℓ) * gridNormSq h v := by
        rw [gridNormSq_eq_sum_of_subset h v subset_rfl, ← Finset.mul_sum]
        ring

/-- **The norm bound for the Friedrichs operator.** Under the CFL condition with symmetric
coefficients and the lattice Lipschitz bound `⟪(aᵢ(j + eᵢ) − aᵢ(j − eᵢ)) ξ, ξ⟫ ≤ 2hL |ξ|²` with
`0 ≤ L`, `‖P v‖_h ≤ (1 + k nL/2) ‖v‖_h`. -/
theorem gridNorm_friedrichsOp_le {h k L : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i j, (a i j).IsSymm)
    (hcfl : ∀ i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a i (j + Pi.single i 1) - a i (j - Pi.single i 1)) *ᵥ ξ) ≤ 2 * h * L * (ξ ⬝ᵥ ξ))
    (v : State n N) :
    gridNorm h (friedrichsOp h k a v) ≤ (1 + k * (n * L / 2)) * gridNorm h v := by
  have hsq := gridNormSq_friedrichsOp_le hh hk hn hsymm hcfl hL v
  have hc : n * (k / (2 * h)) * (2 * h * L) = n * k * L := by field_simp
  rw [hc] at hsq
  refine gridNorm_le_of_gridNormSq_le (mul_nonneg (by positivity) (gridNorm_nonneg h v)) ?_
  rw [mul_pow, sq_gridNorm hh.le]
  nlinarith [gridNormSq_nonneg hh.le v, sq_nonneg (n * k * L / 2)]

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
  have hP := gridNorm_friedrichsOp_le hh hk hn hsymm hcfl hL0 hL v
  have hB := gridNorm_fieldMulVec_le hh.le hM hb v
  rw [friedrichsStep_def]
  calc gridNorm h (friedrichsOp h k a v + k • (g - fieldMulVec b v))
      ≤ gridNorm h (friedrichsOp h k a v) + k * (gridNorm h g + gridNorm h (fieldMulVec b v)) := by
        refine (gridNorm_add_le hh.le _ _).trans ?_
        rw [gridNorm_smul, abs_of_nonneg hk]
        gcongr
        exact gridNorm_sub_le hh.le g _
    _ ≤ (1 + k * (n * L / 2)) * gridNorm h v + k * (gridNorm h g + M * gridNorm h v) := by
        gcongr
    _ = (1 + k * (n * L / 2 + M)) * gridNorm h v + k * gridNorm h g := by ring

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

/-- **Discrete Gronwall for Friedrichs' scheme.** If a nonnegative functional `Φ` on states
satisfies the one-step inequality `Φ(Q_l v) ≤ (1 + k c) Φ(v) + k Φ(g l)` with `c ≥ 0` for the step
`Q_l v = P_l v + k (g l − b l v)` of every time level `l`, then the iterates satisfy
`Φ(u^m) ≤ e^{c m k} (Φ(u⁰) + k Σ_{l < m} Φ(g l))`, by Mathlib's `discrete_gronwall`. -/
theorem apply_friedrichsIter_le {h k c : ℝ} {Φ : State n N → ℝ} (hΦ : ∀ v, 0 ≤ Φ v)
    (hk : 0 ≤ k) (hc : 0 ≤ c) {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ℕ → State n N}
    (hstep : ∀ l v, Φ (friedrichsStep h k (a l) (b l) (g l) v) ≤ (1 + k * c) * Φ v + k * Φ (g l))
    (u₀ : State n N) (m : ℕ) :
    Φ (friedrichsIter h k a b g u₀ m) ≤
      Real.exp (c * (m * k)) * (Φ u₀ + k * ∑ l ∈ Finset.range m, Φ (g l)) := by
  have key := discrete_gronwall (u := fun m ↦ Φ (friedrichsIter h k a b g u₀ m))
    (c := fun _ ↦ k * c) (b := fun l ↦ k * Φ (g l)) (n₀ := 0) (hΦ _)
    (fun l _ ↦ by simpa only [friedrichsIter_succ] using hstep l _)
    (fun _ _ ↦ mul_nonneg hk hc) (fun l _ ↦ mul_nonneg hk (hΦ _)) (Nat.zero_le m)
  simp only [friedrichsIter_zero, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.range_eq_Ico, Finset.card_range] at key
  refine key.trans_eq ?_
  rw [mul_comm]
  congr 2
  ring

/-- **Discrete Gronwall for Friedrichs' scheme on a time interval.** Under the hypotheses of
`apply_friedrichsIter_le`, if `Φ(u⁰) ≤ U`, `Φ(g l) ≤ G` for `l < m` with `G ≥ 0`, and `m k ≤ T`,
then `Φ(u^m) ≤ e^{c T} (U + T G)`. -/
theorem apply_friedrichsIter_le_of_le {h k c U G T : ℝ} {Φ : State n N → ℝ}
    (hΦ : ∀ v, 0 ≤ Φ v) (hk : 0 ≤ k) (hc : 0 ≤ c)
    {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} {g : ℕ → State n N}
    (hstep : ∀ l v, Φ (friedrichsStep h k (a l) (b l) (g l) v) ≤ (1 + k * c) * Φ v + k * Φ (g l))
    {u₀ : State n N} {m : ℕ} (hu₀ : Φ u₀ ≤ U) (hG : 0 ≤ G) (hg : ∀ l < m, Φ (g l) ≤ G)
    (hT : m * k ≤ T) :
    Φ (friedrichsIter h k a b g u₀ m) ≤ Real.exp (c * T) * (U + T * G) := by
  have hsum : k * ∑ l ∈ Finset.range m, Φ (g l) ≤ T * G :=
    calc k * ∑ l ∈ Finset.range m, Φ (g l) ≤ k * (m * G) := by
          gcongr
          simpa using Finset.sum_le_card_nsmul _ _ _ fun l hl ↦ hg l (Finset.mem_range.1 hl)
      _ = (m * k) * G := by ring
      _ ≤ T * G := by gcongr
  refine (apply_friedrichsIter_le hΦ hk hc hstep u₀ m).trans
    (mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT hc)) (by linarith)
      (add_nonneg (hΦ u₀) (mul_nonneg hk (Finset.sum_nonneg fun l _ ↦ hΦ (g l))))
      (Real.exp_pos _).le)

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
        (gridNorm h u₀ + k * ∑ l ∈ Finset.range m, gridNorm h (g l)) :=
  apply_friedrichsIter_le (gridNorm_nonneg h) hk (by positivity)
    (fun l ↦ gridNorm_friedrichsStep_le hh hk hn (hsymm l) (hcfl l) hL0 (hL l) hM (hb l) (g l)) u₀ m

/-- **Stability on a time interval.** Under the hypotheses of `gridNorm_friedrichsIter_le`, if
`‖u⁰‖_h ≤ U`, `‖g l‖_h ≤ G` for `l < m` with `G ≥ 0`, and `m k ≤ T`, then
`‖u^m‖_h ≤ e^{(nL/2 + M) T} (U + T G)`. -/
theorem gridNorm_friedrichsIter_le_of_le {h k L M U G T : ℝ} (hh : 0 < h) (hk : 0 ≤ k)
    (hn : n ≠ 0) {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * h * L * (ξ ⬝ᵥ ξ))
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hM : 0 ≤ M)
    (hb : ∀ m j (ξ : Fin N → ℝ), (b m j *ᵥ ξ) ⬝ᵥ (b m j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ))
    {g : ℕ → State n N} {u₀ : State n N} {m : ℕ} (hu₀ : gridNorm h u₀ ≤ U) (hG : 0 ≤ G)
    (hg : ∀ l < m, gridNorm h (g l) ≤ G) (hT : m * k ≤ T) :
    gridNorm h (friedrichsIter h k a b g u₀ m) ≤ Real.exp ((n * L / 2 + M) * T) * (U + T * G) :=
  apply_friedrichsIter_le_of_le (gridNorm_nonneg h) hk (by positivity)
    (fun l ↦ gridNorm_friedrichsStep_le hh hk hn (hsymm l) (hcfl l) hL0 (hL l) hM (hb l) (g l))
    hu₀ hG hg hT

/-- **Stability, uniformly in the mesh.** Let `0 < h ≤ 1`, let the initial value `u⁰` and the
sources `g l` be the grid restrictions of `f₀` and of `F l`, all vanishing outside the box
`‖x‖_∞ ≤ R` with `|f₀|² ≤ M₀` and `|F l|² ≤ M_F`, and assume the hypotheses of
`gridNorm_friedrichsIter_le`. Then for `m k ≤ T`,
`‖u^m‖_h ≤ e^{(nL/2 + M) T} (√((2R + 2)ⁿ M₀) + T √((2R + 2)ⁿ M_F))`, a bound independent
of `h`. -/
theorem gridNorm_friedrichsIter_le_of_comp_gridPoint {h k L M R M₀ M_F T : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hk : 0 ≤ k) (hn : n ≠ 0)
    {a : ℕ → Fin n → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ}
    (hsymm : ∀ m i j, (a m i j).IsSymm)
    (hcfl : ∀ m i j (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (a m i j *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (hL0 : 0 ≤ L) (hL : ∀ m (i : Fin n) (j : Fin n → ℤ) (ξ : Fin N → ℝ),
      ξ ⬝ᵥ ((a m i (j + Pi.single i 1) - a m i (j - Pi.single i 1)) *ᵥ ξ) ≤
        2 * h * L * (ξ ⬝ᵥ ξ))
    {b : ℕ → (Fin n → ℤ) → Matrix (Fin N) (Fin N) ℝ} (hM : 0 ≤ M)
    (hb : ∀ m j (ξ : Fin N → ℝ), (b m j *ᵥ ξ) ⬝ᵥ (b m j *ᵥ ξ) ≤ M ^ 2 * (ξ ⬝ᵥ ξ)) (hR : 0 ≤ R)
    {f₀ : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf₀ : ∀ x, f₀ x ≠ 0 → ∀ i, |x i| ≤ R)
    (hM₀ : ∀ x, f₀ x ⬝ᵥ f₀ x ≤ M₀) {F : ℕ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hF : ∀ l x, F l x ≠ 0 → ∀ i, |x i| ≤ R) (hM_F : ∀ l x, F l x ⬝ᵥ F l x ≤ M_F) {m : ℕ}
    (hT : m * k ≤ T) :
    gridNorm h (friedrichsIter h k a b
        (fun l ↦ Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh (hF l)))
        (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf₀)) m) ≤
      Real.exp ((n * L / 2 + M) * T) *
        (√((2 * R + 2) ^ n * M₀) + T * √((2 * R + 2) ^ n * M_F)) :=
  gridNorm_friedrichsIter_le_of_le hh hk hn hsymm hcfl hL0 hL hM hb
    (gridNorm_ofSupportFinite_comp_gridPoint_le_sqrt hh hh1 hR hf₀ hM₀) (Real.sqrt_nonneg _)
    (fun l _ ↦ gridNorm_ofSupportFinite_comp_gridPoint_le_sqrt hh hh1 hR (hF l) (hM_F l)) hT

end TauCeti.SymmetricHyperbolic.LatticeGrid
