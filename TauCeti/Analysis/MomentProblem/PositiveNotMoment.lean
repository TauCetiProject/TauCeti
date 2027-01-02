/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MomentProblem.Haviland
public import TauCeti.Algebra.MvPolynomial.Motzkin
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.Order.BigOperators.Ring.SchurTest
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval.OpenPos
import TauCeti.MeasureTheory.Measure.Haar.InfinitePi
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Functionals that are positive on squares and have no representing measure

A moment functional on the real polynomials in the variables `ι`, that is, integration against a
measure on `ℝ^ι` with finite moments, is nonnegative on squares. In one variable the converse holds,
by Hamburger's theorem. In two or more variables it fails: some linear functional is strictly
positive on every nonzero square and is not a moment functional
(`TauCeti.exists_pos_sq_not_isMomentFunctional`). The functional constructed here is negative at
the Motzkin polynomial in two of the variables, which is nonnegative on `ℝ^ι`.

## Main statements

* `TauCeti.exists_pos_sq_not_isMomentFunctional`: for at least two variables, a linear functional
  that is positive on nonzero squares and is not a moment functional.
* `TauCeti.exists_pos_sq_map_rename_motzkin_neg`: a linear functional that is positive on nonzero
  squares and negative at the Motzkin polynomial in two given distinct variables.
* `TauCeti.exists_isMomentFunctional_pos_sq`: in any number of variables, a moment functional that
  is positive on nonzero squares.

## Implementation notes

In two variables the functional is explicit. Its moments are
`16 ^ F₁ γ + 16 ^ F₂ γ + 1_{γ = (2, 2)}`, for two quadratic polynomials `F₁` and `F₂` in the
exponent `γ`. Both families `16 ^ Fᵢ γ` have a moment matrix that is diagonally dominant after its
diagonal is normalized to `1`, by the finite Schur test, so their values at `p ^ 2` are bounded
below by half of the sum of the diagonal terms. The exponents are chosen so that these diagonal
terms absorb the cross terms `p_α p_β`, `α + β = (2, 2)`, of the third family, while the first two
families are small at the monomials `1`, `x⁴y²` and `x²y⁴` of the Motzkin polynomial; the value at
that polynomial is then negative, because its coefficient at `x²y²` is `-3`. For other sets of
variables, this functional is tensored with a strictly positive one in the remaining variables.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Proposition 13.5 (p. 319), which proves the statement for two variables with another functional.
-/

public section

open Finset MeasureTheory MvPolynomial
open scoped TensorProduct

namespace TauCeti

/-! ### Functionals with prescribed moments -/

/-- The linear functional with moments `m`: it sends the monomial `x^α` to `m α`. -/
private noncomputable def ofMoments {σ : Type*} (m : (σ →₀ ℕ) → ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ :=
  (basisMonomials σ ℝ).constr ℝ m

/-- The value of `ofMoments m` at `c x^α` is `c * m α`. -/
private theorem ofMoments_monomial {σ : Type*} (m : (σ →₀ ℕ) → ℝ) (α : σ →₀ ℕ) (c : ℝ) :
    ofMoments m (monomial α c) = c * m α := by
  have h : monomial α c = c • basisMonomials σ ℝ α := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, ofMoments, Module.Basis.constr_basis, smul_eq_mul]

/-- The value of `ofMoments m` at a square is the quadratic form of the moment matrix. -/
private theorem ofMoments_sq {σ : Type*} (m : (σ →₀ ℕ) → ℝ) (p : MvPolynomial σ ℝ) :
    ofMoments m (p ^ 2) =
      ∑ α ∈ p.support, ∑ β ∈ p.support, p.coeff α * p.coeff β * m (α + β) := by
  conv_lhs => rw [sq, p.as_sum, sum_mul_sum]
  simp only [map_sum, monomial_mul_monomial, ofMoments_monomial]

/-! ### The functional in two variables -/

/-- The kernel `16⁻¹ ^ (|a - c| + |b - d|)` has row sums at most `(17 / 15) ^ 2` on `ℕ²`. -/
private theorem sum_inv_pow_natAbs_le (s : Finset (Fin 2 →₀ ℕ)) (α : Fin 2 →₀ ℕ) :
    ∑ β ∈ s, (16⁻¹ : ℝ) ^ ((α 0 - β 0 : ℤ).natAbs + (α 1 - β 1 : ℤ).natAbs) ≤ (17 / 15) ^ 2 := by
  have h0 : (0 : ℝ) ≤ 16⁻¹ := by norm_num
  have h1 : (16⁻¹ : ℝ) < 1 := by norm_num
  have hs := summable_pow_natAbs h0 h1
  have hs2 := hs.mul_of_nonneg hs (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hinj : Function.Injective fun β : Fin 2 →₀ ℕ ↦ ((α 0 - β 0 : ℤ), (α 1 - β 1 : ℤ)) := by
    intro β γ h
    simp only [Prod.mk.injEq] at h
    ext i
    fin_cases i
    · simpa using h.1
    · simpa using h.2
  calc _ = ∑ β ∈ s, (fun x : ℤ × ℤ ↦ (16⁻¹ : ℝ) ^ x.1.natAbs * 16⁻¹ ^ x.2.natAbs)
        ((α 0 - β 0 : ℤ), (α 1 - β 1 : ℤ)) := by simp only [pow_add]
    _ ≤ ∑' x : ℤ × ℤ, (16⁻¹ : ℝ) ^ x.1.natAbs * 16⁻¹ ^ x.2.natAbs := by
        rw [← sum_image (f := fun x : ℤ × ℤ ↦ (16⁻¹ : ℝ) ^ x.1.natAbs * 16⁻¹ ^ x.2.natAbs)
          (fun _ _ _ _ h ↦ hinj h)]
        exact hs2.sum_le_tsum _ fun _ _ ↦ by positivity
    _ = (17 / 15) ^ 2 := by
        rw [← hs.tsum_mul_tsum hs hs2, tsum_pow_natAbs h0 h1]
        norm_num

/-- If `F (α + α) = 2 * g α`, the value at `p ^ 2` of the functional with moments `16 ^ F γ` is the
sum of its diagonal form `∑ α, (16 ^ g α * pα) ^ 2` and of its off-diagonal part, normalized by the
diagonal. -/
private theorem ofMoments_sq_eq_sum_sq_add {F g : (Fin 2 →₀ ℕ) → ℤ}
    (hd : ∀ α, F (α + α) = g α + g α) (p : MvPolynomial (Fin 2) ℝ) :
    ofMoments (fun γ ↦ (16 : ℝ) ^ F γ) (p ^ 2) =
      ∑ α ∈ p.support, (16 ^ g α * p.coeff α) ^ 2 + ∑ α ∈ p.support, ∑ β ∈ p.support,
        (if α = β then 0 else 16 ^ (F (α + β) - g α - g β)) * (16 ^ g α * p.coeff α) *
          (16 ^ g β * p.coeff β) := by
  rw [ofMoments_sq, ← sum_add_distrib]
  refine sum_congr rfl fun α hα ↦ ?_
  have hdiag : (16 ^ g α * p.coeff α) ^ 2 = ∑ β ∈ p.support,
      if α = β then 16 ^ g α * p.coeff α * (16 ^ g β * p.coeff β) else 0 := by
    rw [sum_ite_eq, ite_eq_left hα, sq]
  rw [hdiag, ← sum_add_distrib]
  refine sum_congr rfl fun β _ ↦ ?_
  by_cases h : α = β
  · subst h
    simp only [hd, zpow_add₀ (by norm_num : (16 : ℝ) ≠ 0), ite_true]
    ring
  · simp only [h, ite_false, zpow_sub₀ (by norm_num : (16 : ℝ) ≠ 0)]
    field_simp
    ring

/-- If `F (α + β) ≤ g α + g β - |α - β|₁`, with equality for `α = β`, then the functional with
moments `16 ^ F γ` is at least half the diagonal form `∑ α, (16 ^ g α * pα) ^ 2` at `p ^ 2`. -/
private theorem half_sum_sq_le_ofMoments {F g : (Fin 2 →₀ ℕ) → ℤ}
    (hd : ∀ α, F (α + α) = g α + g α)
    (ho : ∀ α β : Fin 2 →₀ ℕ, F (α + β) + ((α 0 - β 0 : ℤ).natAbs + (α 1 - β 1 : ℤ).natAbs : ℕ) ≤
      g α + g β) (p : MvPolynomial (Fin 2) ℝ) :
    (∑ α ∈ p.support, (16 ^ g α * p.coeff α) ^ 2) / 2 ≤
      ofMoments (fun γ ↦ (16 : ℝ) ^ F γ) (p ^ 2) := by
  -- The off-diagonal part of the moment matrix, after normalizing the diagonal to `1`.
  set B : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) → ℝ :=
    fun α β ↦ if α = β then 0 else 16 ^ (F (α + β) - g α - g β) with hB
  have hBsymm (α β) : B α β = B β α := by
    simp only [hB, eq_comm (a := α), add_comm α β, sub_right_comm]
  have hrow (α) (hα : α ∈ p.support) : ∑ β ∈ p.support, |B α β| ≤ 1 / 2 := by
    have hle : ∑ β ∈ p.support.erase α, |B α β| ≤ ∑ β ∈ p.support.erase α,
        (16⁻¹ : ℝ) ^ ((α 0 - β 0 : ℤ).natAbs + (α 1 - β 1 : ℤ).natAbs) := by
      refine sum_le_sum fun β hβ ↦ ?_
      rw [hB]
      simp only [(ne_of_mem_erase hβ).symm, ite_false]
      rw [abs_of_nonneg (by positivity), inv_pow, ← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ (by norm_num) (by linarith [ho α β])
    have htot := sum_inv_pow_natAbs_le p.support α
    rw [← add_sum_erase _ _ hα] at htot ⊢
    have hαα : B α α = 0 := by simp [hB]
    simp only [sub_self, Int.natAbs_zero, add_zero, pow_zero] at htot
    rw [hαα, abs_zero, zero_add]
    linarith
  have hoff := two_mul_abs_sum_sum_mul_mul_le hrow
    (fun β hβ ↦ by simpa only [hBsymm _ β] using hrow β hβ)
    (fun α ↦ 16 ^ g α * p.coeff α) (fun α ↦ 16 ^ g α * p.coeff α)
  rw [ofMoments_sq_eq_sum_sq_add hd]
  linarith [neg_abs_le (∑ α ∈ p.support, ∑ β ∈ p.support,
    B α β * (16 ^ g α * p.coeff α) * (16 ^ g β * p.coeff β))]

/-- If `x * x' ≥ 4` or `y * y' ≥ 4`, the weights `(x ^ 2 + y ^ 2) / 4` and `(x' ^ 2 + y' ^ 2) / 4`
control the product `a * b`. -/
private theorem neg_weighted_sq_le_mul {x x' y y' : ℝ} (h : 4 ≤ x * x' ∨ 4 ≤ y * y') (a b : ℝ) :
    -(((x * a) ^ 2 + (y * a) ^ 2) / 4 + ((x' * b) ^ 2 + (y' * b) ^ 2) / 4) / 2 ≤ a * b := by
  -- It suffices to use the pair of weights whose product is at least `4`.
  have key {z z' : ℝ} (hz : 4 ≤ z * z') : -((z * a) ^ 2 + (z' * b) ^ 2) / 8 ≤ a * b := by
    have h1 : 4 * |a * b| ≤ z * z' * |a * b| := by gcongr
    have h2 : z * z' * |a * b| ≤ |z * a * (z' * b)| := by
      rw [mul_mul_mul_comm, abs_mul (z * z')]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    have h3 := two_mul_le_add_sq |z * a| |z' * b|
    rw [sq_abs, sq_abs, mul_assoc, ← abs_mul] at h3
    linarith [neg_abs_le (a * b)]
  rcases h with h | h
  · linarith [key h, sq_nonneg (y * a), sq_nonneg (y' * b)]
  · linarith [key h, sq_nonneg (x * a), sq_nonneg (x' * b)]

/-- Exponents of the first family of moments: large at `x^4 y^4`, small at the three vertices of the
Newton polygon of the Motzkin polynomial. -/
private def F₁ (γ : Fin 2 →₀ ℕ) : ℤ :=
  3 * ((γ 0 : ℤ) ^ 2 + (γ 1 : ℤ) ^ 2) - 10 * (γ 0 + γ 1) - 2

/-- Exponents of the second family of moments: large at `x^2`, `y^2`, `x^4` and `y^4`, small at the
three vertices of the Newton polygon of the Motzkin polynomial. -/
private def F₂ (γ : Fin 2 →₀ ℕ) : ℤ :=
  6 * ((γ 0 : ℤ) ^ 2 + (γ 1 : ℤ) ^ 2) - 9 * (γ 0 * γ 1) - 8 * (γ 0 + γ 1) - 2

/-- Half of `F₁ (α + α)`. -/
private def g₁ (α : Fin 2 →₀ ℕ) : ℤ :=
  6 * ((α 0 : ℤ) ^ 2 + (α 1 : ℤ) ^ 2) - 10 * (α 0 + α 1) - 1

/-- Half of `F₂ (α + α)`. -/
private def g₂ (α : Fin 2 →₀ ℕ) : ℤ :=
  12 * ((α 0 : ℤ) ^ 2 + (α 1 : ℤ) ^ 2) - 18 * (α 0 * α 1) - 8 * (α 0 + α 1) - 1

/-- The exponent of the monomial `x^2 y^2`. -/
private noncomputable def δ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2

/-- A functional on the polynomials in two variables that is positive on nonzero squares and
negative at the Motzkin polynomial. -/
private noncomputable def L₂ : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
  ofMoments (fun γ ↦ 16 ^ F₁ γ) + ofMoments (fun γ ↦ 16 ^ F₂ γ) + lcoeff ℝ δ

/-- The first family of moments satisfies the hypotheses of `half_sum_sq_le_ofMoments`. -/
private theorem half_sum_sq_le_ofMoments_F₁ (p : MvPolynomial (Fin 2) ℝ) :
    (∑ α ∈ p.support, (16 ^ g₁ α * p.coeff α) ^ 2) / 2 ≤
      ofMoments (fun γ ↦ (16 : ℝ) ^ F₁ γ) (p ^ 2) := by
  refine half_sum_sq_le_ofMoments (fun α ↦ ?_) (fun α β ↦ ?_) p
  · simp only [F₁, g₁, add_apply]
    push_cast
    ring
  · have h0 := Int.natAbs_le_self_sq (α 0 - β 0)
    have h1 := Int.natAbs_le_self_sq (α 1 - β 1)
    simp only [F₁, g₁, add_apply]
    push_cast at h0 h1 ⊢
    nlinarith [sq_nonneg (α 0 - β 0 : ℤ), sq_nonneg (α 1 - β 1 : ℤ)]

/-- The second family of moments satisfies the hypotheses of `half_sum_sq_le_ofMoments`. -/
private theorem half_sum_sq_le_ofMoments_F₂ (p : MvPolynomial (Fin 2) ℝ) :
    (∑ α ∈ p.support, (16 ^ g₂ α * p.coeff α) ^ 2) / 2 ≤
      ofMoments (fun γ ↦ (16 : ℝ) ^ F₂ γ) (p ^ 2) := by
  refine half_sum_sq_le_ofMoments (fun α ↦ ?_) (fun α β ↦ ?_) p
  · simp only [F₂, g₂, add_apply]
    push_cast
    ring
  · have h0 := Int.natAbs_le_self_sq (α 0 - β 0)
    have h1 := Int.natAbs_le_self_sq (α 1 - β 1)
    simp only [F₂, g₂, add_apply]
    push_cast at h0 h1 ⊢
    nlinarith [sq_nonneg (α 0 - β 0 - (α 1 - β 1) : ℤ), sq_nonneg (α 0 - β 0 : ℤ),
      sq_nonneg (α 1 - β 1 : ℤ)]

/-- Two different exponents with sum `(2, 2)` have a large weight product in one of the families. -/
private theorem four_le_weight_mul {α β : Fin 2 →₀ ℕ} (h : α + β = δ) (hne : α ≠ β) :
    (4 : ℝ) ≤ 16 ^ g₁ α * 16 ^ g₁ β ∨ (4 : ℝ) ≤ 16 ^ g₂ α * 16 ^ g₂ β := by
  have h0 : α 0 + β 0 = 2 := by simpa [δ] using DFunLike.congr_fun h 0
  have h1 : α 1 + β 1 = 2 := by simpa [δ] using DFunLike.congr_fun h 1
  have hg : 1 ≤ g₁ α + g₁ β ∨ 1 ≤ g₂ α + g₂ β := by
    have hne' : ¬(α 0 = 1 ∧ α 1 = 1) := fun _ ↦ hne <| by
      ext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
    obtain ⟨hb0, hb1⟩ : β 0 = 2 - α 0 ∧ β 1 = 2 - α 1 := by omega
    have ha0 : α 0 ≤ 2 := by omega
    have ha1 : α 1 ≤ 2 := by omega
    rw [g₁, g₁, g₂, g₂, hb0, hb1]
    generalize α 0 = a at *
    generalize α 1 = b at *
    interval_cases a <;> interval_cases b <;> revert hne' <;> decide
  have h16 {n : ℤ} (hn : 1 ≤ n) : (4 : ℝ) ≤ 16 ^ n :=
    le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 16) hn)
  simp only [← zpow_add₀ (by norm_num : (16 : ℝ) ≠ 0)]
  exact hg.imp h16 h16

/-- The coefficient of `x^2 y^2` in `p ^ 2` is at least minus a quarter of the sum of the
diagonal forms of the two families of moments. -/
private theorem neg_sum_sq_le_coeff_sq (p : MvPolynomial (Fin 2) ℝ) :
    -((∑ α ∈ p.support, (16 ^ g₁ α * p.coeff α) ^ 2) +
      ∑ α ∈ p.support, (16 ^ g₂ α * p.coeff α) ^ 2) / 4 ≤ (p ^ 2).coeff δ := by
  classical
  set W : (Fin 2 →₀ ℕ) → ℝ :=
    fun α ↦ ((16 ^ g₁ α * p.coeff α) ^ 2 + (16 ^ g₂ α * p.coeff α) ^ 2) / 4 with hW
  have hterm : ∀ x ∈ antidiagonal δ, -(W x.1 + W x.2) / 2 ≤ p.coeff x.1 * p.coeff x.2 := by
    intro x hx
    by_cases h : x.1 = x.2
    · rw [h, ← sq]
      have : 0 ≤ W x.2 := by positivity
      linarith [sq_nonneg (p.coeff x.2)]
    · exact neg_weighted_sq_le_mul (four_le_weight_mul (mem_antidiagonal.1 hx) h) _ _
  -- Either coordinate determines a point of the antidiagonal, and `W` vanishes off the support.
  have hle {f : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ)}
      (hf : Set.InjOn f (antidiagonal δ : Set ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)))) :
      ∑ x ∈ antidiagonal δ, W (f x) ≤ ∑ α ∈ p.support, W α := by
    rw [← sum_image (f := W) hf, ← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun α hα ↦ mem_support_iff.2 fun h ↦ ?_)
      fun α _ _ ↦ by positivity
    exact (mem_filter.1 hα).2 (by simp [hW, h])
  have hadd {x y} (hx : x ∈ (antidiagonal δ : Set ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ))))
      (hy : y ∈ (antidiagonal δ : Set ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)))) :
      x.1 + x.2 = y.1 + y.2 :=
    (mem_antidiagonal.1 (mem_coe.1 hx)).trans (mem_antidiagonal.1 (mem_coe.1 hy)).symm
  have hfst := hle (f := Prod.fst) fun x hx y hy h ↦
    Prod.ext h (add_left_cancel (h ▸ hadd hx hy : x.1 + x.2 = x.1 + y.2))
  have hsnd := hle (f := Prod.snd) fun x hx y hy h ↦
    Prod.ext (add_right_cancel (h ▸ hadd hx hy : x.1 + x.2 = y.1 + x.2)) h
  have hsum := sum_le_sum hterm
  rw [← sum_div, sum_neg_distrib, sum_add_distrib] at hsum
  rw [sq, coeff_mul]
  have hWsum : ∑ α ∈ p.support, W α = ((∑ α ∈ p.support, (16 ^ g₁ α * p.coeff α) ^ 2) +
      ∑ α ∈ p.support, (16 ^ g₂ α * p.coeff α) ^ 2) / 4 := by
    rw [hW, ← sum_div, sum_add_distrib]
  linarith

/-- `L₂` is positive on nonzero squares. -/
private theorem L₂_sq_pos {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) : 0 < L₂ (p ^ 2) := by
  have hpos : 0 < ∑ α ∈ p.support, (16 ^ g₁ α * p.coeff α) ^ 2 :=
    sum_pos (fun α hα ↦ by have := mem_support_iff.1 hα; positivity) (support_nonempty.2 hp)
  have hnn : 0 ≤ ∑ α ∈ p.support, (16 ^ g₂ α * p.coeff α) ^ 2 := by positivity
  simp only [L₂, LinearMap.add_apply, lcoeff_apply]
  linarith [half_sum_sq_le_ofMoments_F₁ p, half_sum_sq_le_ofMoments_F₂ p, neg_sum_sq_le_coeff_sq p]

/-- `L₂` is negative at the Motzkin polynomial. -/
private theorem L₂_motzkin_neg : L₂ (motzkin ℝ) < 0 := by
  have hδ : (motzkin ℝ).coeff δ = -3 := coeff_motzkin_two_two ℝ
  simp only [L₂, LinearMap.add_apply, lcoeff_apply, hδ]
  rw [motzkin_eq_monomial_add]
  simp only [map_add, ofMoments_monomial, F₁, F₂]
  norm_num

/-! ### Any number of variables -/

/-- In any number of variables, finite or infinite, some moment functional is positive on every
nonzero square. -/
theorem exists_isMomentFunctional_pos_sq (ι : Type*) :
    ∃ L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ, IsMomentFunctional Set.univ L ∧ ∀ p, p ≠ 0 → 0 < L (p ^ 2) := by
  -- Integrate against the uniform distribution on the cube `[0, 1] ^ ι`.
  let μ : Measure (ι → unitInterval) := Measure.infinitePi fun _ ↦ volume
  have hcont (p : MvPolynomial ι ℝ) :
      Continuous fun x : ι → unitInterval ↦ eval (fun i ↦ (x i : ℝ)) p :=
    p.continuous_eval.comp (by fun_prop)
  have hemb : Measurable fun (x : ι → unitInterval) i ↦ (x i : ℝ) := by fun_prop
  have hmeas (p : MvPolynomial ι ℝ) : Measurable fun x : ι → ℝ ↦ eval x p := measurable_eval p
  have hint (p : MvPolynomial ι ℝ) : Integrable (fun x ↦ eval (fun i ↦ (x i : ℝ)) p) μ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont p).continuousOn
    exact .of_bound ((hmeas p).comp hemb).aestronglyMeasurable C (ae_of_all _ fun x ↦ hC x trivial)
  let L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
    { toFun p := ∫ x, eval (fun i ↦ (x i : ℝ)) p ∂μ
      map_add' p q := by simp only [map_add, integral_add (hint p) (hint q)]
      map_smul' c p := by simp only [smul_eval, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  have hL (p) : L p = ∫ x, eval (fun i ↦ (x i : ℝ)) p ∂μ := rfl
  refine ⟨L, isMomentFunctional_iff.2 ⟨μ.map fun x i ↦ (x i : ℝ), by simp, fun p ↦ ⟨?_, ?_⟩⟩,
    fun p hp ↦ ?_⟩
  · exact (integrable_map_measure (hmeas p).aestronglyMeasurable hemb.aemeasurable).2 (hint p)
  · rw [hL, integral_map hemb.aemeasurable (hmeas p).aestronglyMeasurable]
  · obtain ⟨x, hx⟩ : ∃ x : ι → unitInterval, eval (fun i ↦ (x i : ℝ)) p ≠ 0 := by
      by_contra! h
      refine hp (MvPolynomial.funext_set (fun _ ↦ Set.Icc (0 : ℝ) 1)
        (fun _ ↦ Set.Icc_infinite one_pos) fun y hy ↦ ?_)
      rw [map_zero]
      exact h fun i ↦ ⟨y i, hy i trivial⟩
    rw [hL]
    refine integral_pos_of_integrable_nonneg_ne_zero (x := x) (hcont _) (hint _) (fun y ↦ ?_) ?_
    · simpa only [Pi.zero_apply, map_pow] using sq_nonneg _
    · simpa only [map_pow] using pow_ne_zero 2 hx

/-- For two distinct variables `f 0` and `f 1`, some linear functional on the real polynomials is
positive on every nonzero square and negative at the Motzkin polynomial in these variables. In
particular, that polynomial is not a sum of squares. -/
theorem exists_pos_sq_map_rename_motzkin_neg {ι : Type*} {f : Fin 2 → ι}
    (hf : Function.Injective f) :
    ∃ L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ,
      (∀ p, p ≠ 0 → 0 < L (p ^ 2)) ∧ L (rename f (motzkin ℝ)) < 0 := by
  classical
  obtain ⟨N, -, hN⟩ := exists_isMomentFunctional_pos_sq ↥(Set.range f)ᶜ
  -- Split the variables into the two in the range of `f` and the others.
  let e : Fin 2 ⊕ ↥(Set.range f)ᶜ ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  let E : MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial ↥(Set.range f)ᶜ ℝ ≃ₐ[ℝ] MvPolynomial ι ℝ :=
    (tensorEquivSum ℝ _ _ ℝ).trans (renameEquiv ℝ e)
  have hE (p : MvPolynomial (Fin 2) ℝ) : E (p ⊗ₜ 1) = rename f p := by
    have h : E.toAlgHom.comp Algebra.TensorProduct.includeLeft = rename f := by
      ext i
      simp [E, e]
    exact DFunLike.congr_fun h p
  refine ⟨LinearMap.mul' ℝ ℝ ∘ₗ TensorProduct.map L₂ N ∘ₗ E.symm.toLinearMap, fun p hp ↦ ?_, ?_⟩
  · simpa using LinearMap.mul'_map_sq_pos (fun _ ↦ L₂_sq_pos) hN (E.symm.map_ne_zero_iff.2 hp)
  · rw [← hE]
    simpa using mul_neg_of_neg_of_pos L₂_motzkin_neg (by simpa using hN 1 one_ne_zero)

/-- **Positivity on squares does not give a representing measure** (Schmüdgen, Proposition 13.5, in
two variables): in two or more variables, possibly infinitely many, some linear functional on the
real polynomials is positive on every nonzero square and is not a moment functional. -/
theorem exists_pos_sq_not_isMomentFunctional {ι : Type*} [Nontrivial ι] :
    ∃ L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ, (∀ p, p ≠ 0 → 0 < L (p ^ 2)) ∧
      ¬ IsMomentFunctional Set.univ L := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨L, hL, hneg⟩ := exists_pos_sq_map_rename_motzkin_neg (f := ![i, j])
    (by simpa [Function.Injective, Fin.forall_fin_two] using ⟨hij, hij.symm⟩)
  refine ⟨L, hL, fun h ↦ hneg.not_ge (h.nonneg fun x _ ↦ ?_)⟩
  rw [eval_rename]
  exact eval_motzkin_nonneg _

end TauCeti
