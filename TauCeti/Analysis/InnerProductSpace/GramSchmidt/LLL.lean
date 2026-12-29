/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho

/-!
# LLL-reduced families

For an ordered family `b₀, …, b_(n-1)` in a real inner product space with Gram–Schmidt residuals
`b*ᵢ = gramSchmidt ℝ b i`, the Gram–Schmidt coefficients `μᵢⱼ = ⟪bᵢ, b*ⱼ⟫ / ‖b*ⱼ‖²` express each
input in the orthogonal frame, `bᵢ = b*ᵢ + ∑_{j < i} μᵢⱼ b*ⱼ`. The family is *LLL-reduced*, in the
sense of Lenstra, Lenstra and Lovász with parameters `δ = 3/4` and `η = 1/2`, when it is linearly
independent, size-reduced (`|μᵢⱼ| ≤ 1/2` for `j < i`) and satisfies the Lovász condition
`(3/4 - μ²ᵢⱼ) ‖b*ⱼ‖² ≤ ‖b*ᵢ‖²` for consecutive indices `i = j + 1`.

The squared lengths of the residuals of an LLL-reduced family decay at most geometrically,
`‖b*ⱼ‖² ≤ 2 ^ (i - j) ‖b*ᵢ‖²` for `j ≤ i`. Combined with the fact that a nonzero integer
combination of the family is at least as long as one of its residuals
(`InnerProductSpace.exists_norm_gramSchmidt_le_norm_of_mem_span_int`), this shows that the first
vector of an LLL-reduced basis of a lattice is a shortest nonzero lattice vector up to the factor
`2 ^ ((n - 1) / 2)`: `‖b₀‖² ≤ 2 ^ (n - 1) ‖x‖²` for every nonzero `x` in the integer span of `b`.

## Main definitions

* `InnerProductSpace.lllCoefficient b i j`: the Gram–Schmidt coefficient `μᵢⱼ`.
* `InnerProductSpace.IsLLLReduced b`: the family `b : Fin n → E` is LLL-reduced at `δ = 3/4`.

## Main results

* `InnerProductSpace.gramSchmidt_add_sum_lllCoefficient_smul`: `b*ᵢ + ∑_{j < i} μᵢⱼ b*ⱼ = bᵢ`.
* `InnerProductSpace.norm_gramSchmidt_sq_pos`: the denominators `‖b*ⱼ‖²` of a linearly
  independent family are strictly positive.
* `InnerProductSpace.IsLLLReduced.norm_gramSchmidt_sq_le_two_pow_mul`: the residuals of an
  LLL-reduced family satisfy `‖b*ⱼ‖² ≤ 2 ^ (i - j) ‖b*ᵢ‖²` for `j ≤ i`.
* `InnerProductSpace.IsLLLReduced.norm_sq_le_two_pow_mul_norm_sq`: the LLL approximation factor
  `‖b₀‖² ≤ 2 ^ (n - 1) ‖x‖²` for every nonzero `x` in the integer span of an LLL-reduced family.
* `TauCeti.norm_div_sqrt_two_pow_le_norm_gramSchmidt`: the unsquared form
  `‖b₀‖ / √2ⁿ ≤ ‖b*ᵢ‖` of a residual-length estimate `‖b₀‖² ≤ 2ⁿ ‖b*ᵢ‖²` for `b₀, …, bₙ`.
* `Orthonormal.isLLLReduced`: an orthonormal family is LLL-reduced.

## References

* A. K. Lenstra, H. W. Lenstra, Jr., L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), 515–534: §1, (1.2)–(1.5), Proposition 1.6 and
  Proposition 1.11.
-/

public section

open Finset

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Coefficient

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- The Gram–Schmidt coefficient `μᵢⱼ = ⟪bᵢ, b*ⱼ⟫ / ‖b*ⱼ‖²` of an ordered family `b`, where
`b*ⱼ = gramSchmidt ℝ b j`. It is the coordinate of `bᵢ` along `b*ⱼ` for `j < i`; it is `1` on the
diagonal when `b*ᵢ ≠ 0`, `0` for `i < j`, and `0` by the convention `x / 0 = 0` when `b*ⱼ = 0`. -/
noncomputable def lllCoefficient (b : ι → E) (i j : ι) : ℝ :=
  inner ℝ (b i) (gramSchmidt ℝ b j) / ‖gramSchmidt ℝ b j‖ ^ 2

theorem lllCoefficient_def (b : ι → E) (i j : ι) :
    lllCoefficient b i j = inner ℝ (b i) (gramSchmidt ℝ b j) / ‖gramSchmidt ℝ b j‖ ^ 2 := (rfl)

/-- Multiplying `μᵢⱼ` by `‖b*ⱼ‖²` recovers the pairing `⟪bᵢ, b*ⱼ⟫`, also when `b*ⱼ = 0`. -/
theorem lllCoefficient_mul_norm_sq (b : ι → E) (i j : ι) :
    lllCoefficient b i j * ‖gramSchmidt ℝ b j‖ ^ 2 = inner ℝ (b i) (gramSchmidt ℝ b j) := by
  by_cases h : gramSchmidt ℝ b j = 0
  · simp [h]
  · rw [lllCoefficient_def, div_mul_cancel₀ _ (by positivity)]

/-- Each input is its Gram–Schmidt residual plus the earlier residuals weighted by the
Gram–Schmidt coefficients: `b*ᵢ + ∑_{j < i} μᵢⱼ b*ⱼ = bᵢ`. -/
theorem gramSchmidt_add_sum_lllCoefficient_smul (b : ι → E) (i : ι) :
    gramSchmidt ℝ b i + ∑ j ∈ Iio i, lllCoefficient b i j • gramSchmidt ℝ b j = b i := by
  conv_rhs => rw [gramSchmidt_def'' ℝ b i]
  simp only [lllCoefficient_def, real_inner_comm, RCLike.ofReal_real_eq_id, id]

/-- The diagonal Gram–Schmidt coefficient is `1` when the residual is nonzero. -/
@[simp]
theorem lllCoefficient_self {b : ι → E} {i : ι} (h : gramSchmidt ℝ b i ≠ 0) :
    lllCoefficient b i i = 1 := by
  rw [lllCoefficient_def, real_inner_comm, inner_gramSchmidt_eq_norm_sq,
    RCLike.ofReal_real_eq_id, id, div_self (by positivity)]

/-- The Gram–Schmidt coefficients above the diagonal vanish: `μᵢⱼ = 0` for `i < j`. -/
@[simp]
theorem lllCoefficient_eq_zero_of_lt (b : ι → E) {i j : ι} (h : i < j) :
    lllCoefficient b i j = 0 := by
  rw [lllCoefficient_def, real_inner_comm, gramSchmidt_inv_triangular ℝ b h, zero_div]

/-- The off-diagonal Gram–Schmidt coefficients of a pairwise orthogonal family vanish. -/
@[simp]
theorem lllCoefficient_eq_zero_of_orthogonal {b : ι → E}
    (hb : Pairwise fun i j ↦ inner ℝ (b i) (b j) = 0) {i j : ι} (h : i ≠ j) :
    lllCoefficient b i j = 0 := by
  rw [lllCoefficient_def, gramSchmidt_of_orthogonal ℝ hb, hb h, zero_div]

/-- The denominator `‖b*ⱼ‖²` of the Gram–Schmidt coefficients of a linearly independent family is
strictly positive. -/
theorem norm_gramSchmidt_sq_pos {b : ι → E} (hb : LinearIndependent ℝ b) (j : ι) :
    0 < ‖gramSchmidt ℝ b j‖ ^ 2 :=
  pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero j hb)) 2

end Coefficient

variable {n : ℕ}

/-- A family `b : Fin n → E` is *LLL-reduced* (at the Lovász parameter `δ = 3/4` and the size
parameter `η = 1/2`) when it is linearly independent, size-reduced, `|μᵢⱼ| ≤ 1/2` for `j < i`,
and satisfies the Lovász condition `(3/4 - μ²ᵢⱼ) ‖b*ⱼ‖² ≤ ‖b*ᵢ‖²` for consecutive indices
`i = j + 1`. Here `μᵢⱼ = lllCoefficient b i j` and `b*ⱼ = gramSchmidt ℝ b j`. The empty family is
LLL-reduced. -/
structure IsLLLReduced (b : Fin n → E) : Prop where
  /-- An LLL-reduced family is linearly independent. -/
  linearIndependent : LinearIndependent ℝ b
  /-- An LLL-reduced family is size-reduced. -/
  abs_lllCoefficient_le {i j : Fin n} : j < i → |lllCoefficient b i j| ≤ 1 / 2
  /-- The Lovász condition at `δ = 3/4` for consecutive indices. -/
  lovasz {i j : Fin n} : j.val + 1 = i.val →
    (3 / 4 - lllCoefficient b i j ^ 2) * ‖gramSchmidt ℝ b j‖ ^ 2 ≤ ‖gramSchmidt ℝ b i‖ ^ 2

namespace IsLLLReduced

variable {b : Fin n → E}

/-- The diagonal Gram–Schmidt coefficients of an LLL-reduced family are `1`. -/
theorem lllCoefficient_self (hb : IsLLLReduced b) (i : Fin n) : lllCoefficient b i i = 1 :=
  InnerProductSpace.lllCoefficient_self (gramSchmidt_ne_zero i hb.linearIndependent)

/-- In an LLL-reduced family the squared length of a Gram–Schmidt residual at most doubles from
one index to the previous one. -/
theorem norm_gramSchmidt_sq_le_two_mul (hb : IsLLLReduced b) {i j : Fin n}
    (hij : j.val + 1 = i.val) :
    ‖gramSchmidt ℝ b j‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  have hμ : lllCoefficient b i j ^ 2 ≤ 1 / 4 := by
    have := hb.abs_lllCoefficient_le (i := i) (j := j) (Fin.lt_def.mpr (by omega))
    nlinarith [sq_abs (lllCoefficient b i j), abs_nonneg (lllCoefficient b i j)]
  nlinarith [hb.lovasz hij, sq_nonneg ‖gramSchmidt ℝ b j‖]

/-- **Decay of the Gram–Schmidt lengths of an LLL-reduced family**: for `j ≤ i`, the squared
length of the `j`-th Gram–Schmidt residual is at most `2 ^ (i - j)` times that of the `i`-th. -/
theorem norm_gramSchmidt_sq_le_two_pow_mul (hb : IsLLLReduced b) {i j : Fin n} (hji : j ≤ i) :
    ‖gramSchmidt ℝ b j‖ ^ 2 ≤ 2 ^ (i.val - j.val) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hji)
  induction d generalizing i with
  | zero => simp [Fin.ext (hd.trans (add_zero _)).symm]
  | succ d ih =>
    set k : Fin n := ⟨j.val + d, by omega⟩
    calc ‖gramSchmidt ℝ b j‖ ^ 2 ≤ 2 ^ (k.val - j.val) * ‖gramSchmidt ℝ b k‖ ^ 2 :=
          ih (Fin.le_def.mpr (by simp [k])) rfl
      _ ≤ 2 ^ (k.val - j.val) * (2 * ‖gramSchmidt ℝ b i‖ ^ 2) := by
          gcongr
          exact hb.norm_gramSchmidt_sq_le_two_mul (by simp [k]; omega)
      _ = 2 ^ (i.val - j.val) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
          -- `i = j + (d + 1)` and `k = j + d`, so one more doubling reaches the exponent `i - j`.
          have hexp : k.val - j.val + 1 = i.val - j.val := by simp [k]; omega
          rw [← mul_assoc, ← pow_succ, hexp]

/-- **The LLL approximation factor**: the first vector `b₀` of an LLL-reduced family is a shortest
nonzero vector of its integer span up to the factor `2 ^ ((n - 1) / 2)`, that is,
`‖b₀‖² ≤ 2 ^ (n - 1) ‖x‖²` for every nonzero `x` in the integer span of `b`. -/
theorem norm_sq_le_two_pow_mul_norm_sq (hb : IsLLLReduced b) (hn : 0 < n) {x : E}
    (hx : x ∈ Submodule.span ℤ (Set.range b)) (hx0 : x ≠ 0) :
    ‖b ⟨0, hn⟩‖ ^ 2 ≤ 2 ^ (n - 1) * ‖x‖ ^ 2 := by
  obtain ⟨k, hk⟩ := exists_norm_gramSchmidt_le_norm_of_mem_span_int (𝕜 := ℝ) hx hx0
  have h0 : gramSchmidt ℝ b ⟨0, hn⟩ = b ⟨0, hn⟩ := by
    rw [gramSchmidt_def, Finset.sum_eq_zero fun j hj ↦ ?_, sub_zero]
    simp [Fin.lt_def] at hj
  calc ‖b ⟨0, hn⟩‖ ^ 2 ≤ 2 ^ (k.val - 0) * ‖gramSchmidt ℝ b k‖ ^ 2 := by
        rw [← h0]
        exact hb.norm_gramSchmidt_sq_le_two_pow_mul (Fin.le_def.mpr (Nat.zero_le _))
    _ ≤ 2 ^ (n - 1) * ‖x‖ ^ 2 := by
        gcongr 2 ^ ?_ * ?_ ^ 2
        · exact one_le_two
        · omega

end IsLLLReduced

/-- If `‖c 0‖² ≤ 2ⁿ ‖c*ᵢ‖²` for the Gram–Schmidt vector `c*ᵢ` of `c₀, …, cₙ`, as for an
LLL-reduced basis, then `c*ᵢ` has length at least `‖c 0‖ / √2ⁿ`. -/
theorem _root_.TauCeti.norm_div_sqrt_two_pow_le_norm_gramSchmidt {n : ℕ} {c : Fin (n + 1) → E}
    {i : Fin (n + 1)} (hc : ‖c 0‖ ^ 2 ≤ 2 ^ n * ‖gramSchmidt ℝ c i‖ ^ 2) :
    ‖c 0‖ / √2 ^ n ≤ ‖gramSchmidt ℝ c i‖ := by
  rw [div_le_iff₀ (by positivity)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, ← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt zero_le_two, mul_comm]
  exact hc

end InnerProductSpace

/-- An orthonormal family is LLL-reduced: its Gram–Schmidt residuals are the family itself, all
off-diagonal Gram–Schmidt coefficients vanish and all residuals have length `1`. -/
theorem Orthonormal.isLLLReduced {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {b : Fin n → E} (hb : Orthonormal ℝ b) : InnerProductSpace.IsLLLReduced b where
  linearIndependent := hb.linearIndependent
  abs_lllCoefficient_le {_ _} h := by
    rw [InnerProductSpace.lllCoefficient_eq_zero_of_orthogonal hb.2 h.ne', abs_zero]
    norm_num
  lovasz {i j} h := by
    have hij : i ≠ j := fun hij ↦ by subst hij; omega
    rw [InnerProductSpace.gramSchmidt_of_orthogonal ℝ hb.2, hb.1 i, hb.1 j,
      InnerProductSpace.lllCoefficient_eq_zero_of_orthogonal hb.2 hij]
    norm_num
