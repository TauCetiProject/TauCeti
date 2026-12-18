/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.Analysis.Complex.FiniteOrder
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.PhragmenLindelof.ProductEdge
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Quotient
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.Basic
import TauCeti.NumberTheory.LFunctions.Continued.Dirichlet
import TauCeti.NumberTheory.LFunctions.Continued.Growth
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.FunctionalEquation

/-!
# Rademacher's convexity bound for `ζ` and Dirichlet `L`-functions

For `0 < η ≤ 1/2` and `s = σ + it` in the strip `-η ≤ σ ≤ 1 + η`, Rademacher's explicit
convexity bounds read
$$|L(s, \chi)| \le \Bigl(\frac{q\,|1 + s|}{2\pi}\Bigr)^{(1 + \eta - \sigma)/2} \zeta(1 + \eta)$$
for a primitive Dirichlet character `χ` of conductor `q > 1`, and
$$|\zeta(s)| \le 3 \Bigl|\frac{1 + s}{1 - s}\Bigr|
  \Bigl(\frac{|1 + s|}{2\pi}\Bigr)^{(1 + \eta - \sigma)/2} \zeta(1 + \eta)$$
for `s ≠ 1`. Unlike the convexity bounds with an unspecified constant, every constant is
explicit; these are the pointwise bounds for `ζ` and `L(s, χ)` inside the critical strip that the
explicit zero counts and zero-free regions start from. The bound for `ζ` is attained at `η = 1/2`
and `s = -1/2`, where both sides are `ζ(3/2)/(4π)`.

Both are proved in the same way. On the right edge `σ = 1 + η` the Dirichlet series is dominated
termwise by that of `ζ` (`DirichletCharacter.norm_LFunction_le_riemannZeta_re`). On the left edge
`σ = -η` the functional equation reflects `s` to `1 - s`, which lies on the right edge, and the
gamma quotient it introduces is at most `(|1 + s|/(2π))^(1/2 + η)` by Rademacher's gamma
quotient bound `TauCeti.norm_Gammaℝ_one_sub_add_div_Gammaℝ_add_le`. The explicit
Phragmén–Lindelöf principle with products of powers on the edges,
`TauCeti.PhragmenLindelof.norm_le_prod_rpow_interp`, then interpolates the exponent linearly
across the strip (`TauCeti.norm_le_rademacher_of_edges`, stated for a conductor `Q` and a degree
`n`, the form in which an `L`-function of degree `n` and conductor `Q` meets it). For `ζ` the
interpolation is applied to `((s - 1)/(s + 1)) ζ(s)`, which removes the pole at `1`; the factor
`(s - 1)/(s + 1)` has modulus at most `1` on the right edge and at most `(1 + η)/(1 - η) ≤ 3` on
the left edge, which is where the constant `3` comes from.

## Main results

* `TauCeti.norm_le_rademacher_of_edges`: the interpolation step, for a function of finite order on
  the strip with Rademacher's edge bounds.
* `DirichletCharacter.norm_gammaFactor_inv_one_sub_div_gammaFactor_le`: the gamma quotient of the
  functional equation of a Dirichlet `L`-function, on `-1/2 ≤ σ ≤ 1/2`.
* `DirichletCharacter.IsPrimitive.norm_LFunction_le_rademacher`: Rademacher's bound for `L(s, χ)`.
* `TauCeti.norm_riemannZeta_le_rademacher`: Rademacher's bound for `ζ(s)`.

## References

* H. Rademacher, *On the Phragmén–Lindelöf theorem and some applications*, Math. Z. 72
  (1959), 192–204, doi:10.1007/BF01162949, Theorems 3 and 4.
* M. A. Bennett, G. Martin, K. O'Bryant and A. Rechnitzer, *Explicit bounds for primes in
  arithmetic progressions*, Illinois J. Math. 62 (2018), Lemma 5.6 (the statement for `L(s, χ)`).
* A. Fiori, *A Note on the Phragmen-Lindelof Theorem*, 2025, arXiv:2502.13282, Theorem 1 (the
  interpolation principle).
-/

public section

open Complex Filter Set
open scoped Real

namespace TauCeti

/-! ### The interpolation step -/

/-- The factors of Rademacher's interpolation: the constants `B` and `Q`, and `(1 + z)/(2π)`. -/
private noncomputable def rademacherFactor (B Q : ℝ) : Fin 3 → ℂ → ℂ :=
  ![fun _ ↦ (B : ℂ), fun _ ↦ (Q : ℂ), fun z ↦ (1 + z) / (2 * π)]

/-- The exponents of Rademacher's factors: `1`, `e` and `n e`. -/
private noncomputable def rademacherExponent (n : ℕ) (e : ℝ) : Fin 3 → ℝ :=
  ![1, e, n * e]

/-- On the closed half-plane `Re z ≥ -η`, `‖1 + z‖ ≥ Re (1 + z) ≥ 1 - η`. -/
private theorem one_sub_le_norm_one_add {η : ℝ} {z : ℂ} (hz : -η ≤ z.re) : 1 - η ≤ ‖1 + z‖ :=
  (by simp only [add_re, one_re]; linarith : 1 - η ≤ (1 + z).re).trans (re_le_norm _)

private theorem norm_rademacherFactor_zero {B Q : ℝ} (hB : 0 < B) (z : ℂ) :
    ‖rademacherFactor B Q 0 z‖ = B := by
  simp [rademacherFactor, abs_of_pos hB]

private theorem norm_rademacherFactor_one {B Q : ℝ} (hQ : 0 < Q) (z : ℂ) :
    ‖rademacherFactor B Q 1 z‖ = Q := by
  simp [rademacherFactor, abs_of_pos hQ]

private theorem norm_rademacherFactor_two (B Q : ℝ) (z : ℂ) :
    ‖rademacherFactor B Q 2 z‖ = ‖1 + z‖ / (2 * π) := by
  simp only [rademacherFactor, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [norm_div, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

/-- The product of the factors raised to the exponents is `B (Q (‖1 + z‖/(2π)) ^ n) ^ e`. -/
private theorem prod_norm_rademacherFactor_rpow {B Q : ℝ} (hB : 0 < B) (hQ : 0 < Q) (n : ℕ)
    (z : ℂ) (e : ℝ) : ∏ i, ‖rademacherFactor B Q i z‖ ^ rademacherExponent n e i =
      B * (Q * (‖1 + z‖ / (2 * π)) ^ n) ^ e := by
  rw [Fin.prod_univ_three, norm_rademacherFactor_zero hB, norm_rademacherFactor_one hQ,
    norm_rademacherFactor_two]
  simp only [rademacherExponent, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.rpow_one]
  rw [Real.mul_rpow hQ.le (by positivity), ← Real.rpow_natCast_mul (by positivity), mul_assoc]

/-- The exponents are nonnegative for `e ≥ 0`. -/
private theorem rademacherExponent_nonneg (n : ℕ) {e : ℝ} (he : 0 ≤ e) (i : Fin 3) :
    0 ≤ rademacherExponent n e i := by
  fin_cases i
  · exact zero_le_one
  · exact he
  · exact mul_nonneg (Nat.cast_nonneg n) he

/-- The exponents increase with `e`. -/
private theorem rademacherExponent_mono (n : ℕ) {e e' : ℝ} (he : e ≤ e') (i : Fin 3) :
    rademacherExponent n e i ≤ rademacherExponent n e' i := by
  fin_cases i
  · exact le_rfl
  · exact he
  · exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)

/-- Interpolating the exponents for `1/2 + η` on the left edge `-η` and `0` on the right edge
`1 + η` gives the exponents for `(1 + η - σ)/2` at `σ`. -/
private theorem rademacherExponent_interp (n : ℕ) {η : ℝ} (hη : -1 / 2 < η) (σ : ℝ) (i : Fin 3) :
    (rademacherExponent n (1 / 2 + η) i * (1 + η - σ) + rademacherExponent n 0 i * (σ - -η)) /
      (1 + η - -η) = rademacherExponent n ((1 + η - σ) / 2) i := by
  rw [div_eq_iff (by linarith)]
  fin_cases i <;> simp [rademacherExponent] <;> ring

/-- Each factor is nonzero on the closed strip `-η ≤ Re z`, `η < 1`. -/
private theorem rademacherFactor_ne_zero {B Q η : ℝ} (hB : 0 < B) (hQ : 0 < Q) (hη : η < 1)
    (i : Fin 3) {z : ℂ} (hz : -η ≤ z.re) : rademacherFactor B Q i z ≠ 0 := by
  refine norm_ne_zero_iff.1 ?_
  fin_cases i
  · exact (norm_rademacherFactor_zero hB z).trans_ne hB.ne'
  · exact (norm_rademacherFactor_one hQ z).trans_ne hQ.ne'
  · exact (norm_rademacherFactor_two B Q z).trans_ne
      (div_pos (by linarith [one_sub_le_norm_one_add hz]) (by positivity)).ne'

/-- Each factor has a bounded reciprocal on the strip `-η < Re z < 1 + η`, `η < 1`. -/
private theorem exists_norm_inv_rademacherFactor_le {B Q η : ℝ} (hB : 0 < B) (hQ : 0 < Q)
    (hη : η < 1) (i : Fin 3) :
    ∃ M : ℝ, ∀ z ∈ re ⁻¹' Ioo (-η) (1 + η), ‖(rademacherFactor B Q i z)⁻¹‖ ≤ M := by
  fin_cases i
  · exact ⟨B⁻¹, fun z _ ↦ (by rw [norm_inv, norm_rademacherFactor_zero hB] :
      ‖(rademacherFactor B Q 0 z)⁻¹‖ ≤ B⁻¹)⟩
  · exact ⟨Q⁻¹, fun z _ ↦ (by rw [norm_inv, norm_rademacherFactor_one hQ] :
      ‖(rademacherFactor B Q 1 z)⁻¹‖ ≤ Q⁻¹)⟩
  · refine ⟨2 * π / (1 - η), fun z hz ↦
      (?_ : ‖(rademacherFactor B Q 2 z)⁻¹‖ ≤ 2 * π / (1 - η))⟩
    rw [norm_inv, norm_rademacherFactor_two, inv_div]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith)
      (one_sub_le_norm_one_add hz.1.le)

/-- On the strip `-η ≤ Re z ≤ 1 + η`, `η ≤ 1`, the norm of each factor increases with `Re z`. -/
private theorem monotoneOn_norm_rademacherFactor {B Q η : ℝ} (hη : η ≤ 1) (i : Fin 3) (t : ℝ) :
    MonotoneOn (fun σ : ℝ ↦ ‖rademacherFactor B Q i (σ + t * I)‖) (Icc (-η) (1 + η)) := by
  intro σ₁ hσ₁ σ₂ _ hσ
  fin_cases i
  · exact (congrArg _ rfl : ‖rademacherFactor B Q 0 (σ₁ + t * I)‖ = _).le
  · exact (congrArg _ rfl : ‖rademacherFactor B Q 1 (σ₁ + t * I)‖ = _).le
  · refine ((norm_rademacherFactor_two B Q _).trans_le ?_).trans_eq
      (norm_rademacherFactor_two B Q _).symm
    gcongr
    -- At a fixed imaginary part `‖1 + z‖` increases with `Re z ≥ -1`.
    refine norm_le_norm_of_im_eq_of_abs_re_le _ (by simp) ?_
    simp only [add_re, one_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    exact abs_le_abs (by linarith) (by linarith [hσ₁.1])

/-- **Rademacher's interpolation across the strip `-η ≤ Re s ≤ 1 + η`.** Let `f` be holomorphic
on the open strip, continuous on its closure and of finite order. If `‖f‖ ≤ B` on the right edge
`Re z = 1 + η` and `‖f z‖ ≤ B (Q (‖1 + z‖/(2π)) ^ n) ^ (1/2 + η)` on the left edge `Re z = -η`,
then in the whole strip
`‖f s‖ ≤ B (Q (‖1 + s‖/(2π)) ^ n) ^ ((1 + η - Re s)/2)`.
This is the shape of the edge bounds of an `L`-function of degree `n` and conductor `Q`, whose
functional equation reflects the left edge onto the right one. -/
theorem norm_le_rademacher_of_edges {f : ℂ → ℂ} {η B Q : ℝ} {n : ℕ} (hη₀ : -1 / 2 < η)
    (hη₁ : η < 1) (hB : 0 < B) (hQ : 0 < Q) (hf : DiffContOnCl ℂ f (re ⁻¹' Ioo (-η) (1 + η)))
    (hfin : IsFiniteOrder f)
    (hleft : ∀ z : ℂ, z.re = -η → ‖f z‖ ≤ B * (Q * (‖1 + z‖ / (2 * π)) ^ n) ^ (1 / 2 + η))
    (hright : ∀ z : ℂ, z.re = 1 + η → ‖f z‖ ≤ B) {s : ℂ} (hs₀ : -η ≤ s.re)
    (hs₁ : s.re ≤ 1 + η) :
    ‖f s‖ ≤ B * (Q * (‖1 + s‖ / (2 * π)) ^ n) ^ ((1 + η - s.re) / 2) := by
  have hab : -η < 1 + η := by linarith
  -- The explicit Phragmén–Lindelöf principle with the factors `B`, `Q` and `(1 + z)/(2π)`, with
  -- exponents `1`, `1/2 + η` and `n (1/2 + η)` on the left edge and `1`, `0`, `0` on the right.
  have key := PhragmenLindelof.norm_le_prod_rpow_interp (s := Finset.univ)
    (G := rademacherFactor B Q) (α := rademacherExponent n (1 / 2 + η))
    (β := rademacherExponent n 0) hab hf
    (by
      obtain ⟨A, hA⟩ := isFiniteOrder_def.mp hfin
      exact PhragmenLindelof.exists_isBigO_exp_exp_of_isBigO_exp_rpow hab (A := A + 1) (B := 1)
        (by simpa only [one_mul] using (hA.isBigO (lt_add_one A)).mono inf_le_left))
    (fun i _ ↦ by
      fin_cases i
      · exact diffContOnCl_const
      · exact diffContOnCl_const
      · exact (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (1 + z) / (2 * π)).diffContOnCl)
    (fun i _ _ hz ↦ rademacherFactor_ne_zero hB hQ hη₁ i hz.1)
    (fun i _ _ ↦ by
      obtain ⟨M, hM⟩ := exists_norm_inv_rademacherFactor_le hB hQ hη₁ i
      exact ⟨0, div_pos Real.pi_pos (by linarith), 0, Asymptotics.IsBigO.of_bound M
        (eventually_inf_principal.2 (Eventually.of_forall fun z hz ↦ by simpa using hM z hz))⟩)
    (fun i _ h ↦ absurd h (not_or.2 ⟨not_lt.2 (rademacherExponent_nonneg n (by linarith) i),
      not_lt.2 (rademacherExponent_nonneg n le_rfl i)⟩))
    (fun i _ _ t ↦ monotoneOn_norm_rademacherFactor hη₁.le i t)
    (fun i _ h ↦ absurd h (not_lt.2 (rademacherExponent_mono n (by linarith) i)))
    (fun t ↦ (hleft _ (by simp)).trans_eq (prod_norm_rademacherFactor_rpow hB hQ n _ _).symm)
    (fun t ↦ (hright _ (by simp)).trans_eq
      (by rw [prod_norm_rademacherFactor_rpow hB hQ n, Real.rpow_zero, mul_one])) hs₀ hs₁
  simp only [rademacherExponent_interp n hη₀, prod_norm_rademacherFactor_rpow hB hQ] at key
  exact key

end TauCeti

namespace DirichletCharacter

open TauCeti

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- **Rademacher's gamma quotient bound for a Dirichlet character.** For `-1/2 ≤ Re s ≤ 1/2`,
the gamma quotient of the functional equation of `L(s, χ)` satisfies
`‖γ_{χ⁻¹}(1 - s) / γ_χ(s)‖ ≤ (‖1 + s‖/(2π)) ^ (1/2 - Re s)`. -/
theorem norm_gammaFactor_inv_one_sub_div_gammaFactor_le (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hσ₀ : -1 / 2 ≤ s.re) (hσ₁ : s.re ≤ 1 / 2) :
    ‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ ≤ (‖1 + s‖ / (2 * π)) ^ (1 / 2 - s.re) := by
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def, ((even_inv_iff χ).2 he).gammaFactor_def]
    simpa using norm_Gammaℝ_one_sub_add_div_Gammaℝ_add_le (a := 0) le_rfl zero_le_one hσ₀ hσ₁
  · have ho' : χ⁻¹.Odd := by
      have h : χ (-1) = -1 := ho
      rw [Odd, MulChar.inv_apply_eq_inv', h, inv_neg, inv_one]
    rw [ho.gammaFactor_def, ho'.gammaFactor_def]
    simpa using norm_Gammaℝ_one_sub_add_div_Gammaℝ_add_le (a := 1) zero_le_one le_rfl hσ₀ hσ₁

/-- On the left edge `Re s = -η`, `0 < η ≤ 1/2`, of Rademacher's strip, a primitive nonprincipal
`L`-function satisfies `‖L(s, χ)‖ ≤ (q ‖1 + s‖/(2π)) ^ (1/2 + η) ζ(1 + η)`: the functional equation
reflects `s` to `1 - s` on the right edge. -/
private theorem norm_LFunction_le_of_re_eq_neg {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2) {s : ℂ} (hs : s.re = -η) :
    ‖χ.LFunction s‖ ≤ ((q : ℝ) * ‖1 + s‖ / (2 * π)) ^ (1 / 2 + η) * ‖riemannZeta (1 + η)‖ := by
  have hre : (1 - s).re = 1 + η := by simp [hs]
  have hL := χ⁻¹.norm_LFunction_le_riemannZeta_re (s := 1 - s) (by rw [hre]; linarith)
  rw [hre] at hL
  have hΓ := χ.norm_gammaFactor_inv_one_sub_div_gammaFactor_le (s := s) (by linarith)
    (by linarith)
  rw [hs, sub_neg_eq_add] at hΓ
  have hq : ‖(q : ℂ) ^ ((1 : ℂ) / 2 - s)‖ = (q : ℝ) ^ (1 / 2 + η) := by
    rw [norm_natCast_cpow_of_pos (NeZero.pos q)]
    congr 1
    simp [hs]
  rw [hχ.LFunction_eq_rootNumber_mul_cpow_mul hne (by linarith), norm_mul, norm_mul, norm_mul,
    norm_rootNumber hχ, one_mul, hq, mul_div_assoc,
    Real.mul_rpow (Nat.cast_nonneg q) (by positivity)]
  calc (q : ℝ) ^ (1 / 2 + η) * ‖χ⁻¹.gammaFactor (1 - s) / χ.gammaFactor s‖ *
        ‖χ⁻¹.LFunction (1 - s)‖
      ≤ (q : ℝ) ^ (1 / 2 + η) * (‖1 + s‖ / (2 * π)) ^ (1 / 2 + η) * ‖riemannZeta (1 + η)‖ := by
        gcongr
        exact hL.trans (by push_cast; exact re_le_norm _)
    _ = _ := by ring

/-- **Rademacher's convexity bound for Dirichlet `L`-functions.** For a primitive Dirichlet
character `χ` of conductor `q > 1`, `0 < η ≤ 1/2` and `-η ≤ Re s ≤ 1 + η`,
`‖L(s, χ)‖ ≤ (q ‖1 + s‖/(2π)) ^ ((1 + η - Re s)/2) ζ(1 + η)`. -/
theorem IsPrimitive.norm_LFunction_le_rademacher {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 1 < q) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2) {s : ℂ}
    (hσ₀ : -η ≤ s.re) (hσ₁ : s.re ≤ 1 + η) :
    ‖χ.LFunction s‖ ≤
      ((q : ℝ) * ‖1 + s‖ / (2 * π)) ^ ((1 + η - s.re) / 2) * ‖riemannZeta (1 + η)‖ := by
  have hne : χ ≠ 1 := fun h ↦ hq.ne' (hχ.eq_one_iff.mp h)
  have hζ : 0 < ‖riemannZeta (1 + η)‖ :=
    norm_pos_iff.2 (riemannZeta_ne_zero_of_one_lt_re (by simp; linarith))
  have h := norm_le_rademacher_of_edges (f := χ.LFunction) (n := 1) (by linarith) (by linarith) hζ
    (Nat.cast_pos.2 (NeZero.pos q)) (χ.differentiable_LFunction hne).diffContOnCl
    (by
      simpa only [LFunctions.dirichletData_continuedL] using
        (LFunctions.dirichletData_orderLE_continuedL χ hχ).isFiniteOrder)
    (fun z hz ↦ (norm_LFunction_le_of_re_eq_neg hχ hne hη₀ hη₁ hz).trans_eq (by
      rw [pow_one, mul_div_assoc, mul_comm]))
    (fun z hz ↦ (χ.norm_LFunction_le_riemannZeta_re (by rw [hz]; linarith)).trans
      (by rw [hz]; push_cast; exact re_le_norm _)) hσ₀ hσ₁
  rwa [pow_one, ← mul_div_assoc, mul_comm] at h

end DirichletCharacter

namespace TauCeti

open LFunctions Polynomial

/-! ### The Riemann zeta function -/

/-- On the left edge `Re s = -η`, `0 < η ≤ 1/2`, of Rademacher's strip,
`‖ζ(s)‖ ≤ (‖1 + s‖/(2π)) ^ (1/2 + η) ζ(1 + η)`: the functional equation reflects `s` to `1 - s`
on the right edge. -/
private theorem norm_riemannZeta_le_of_re_eq_neg {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2) {s : ℂ}
    (hs : s.re = -η) :
    ‖riemannZeta s‖ ≤ (‖1 + s‖ / (2 * π)) ^ (1 / 2 + η) * ‖riemannZeta (1 + η)‖ := by
  have hre : (1 - s).re = 1 + η := by simp [hs]
  have hs₀ : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have hΓ₀ : Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hre]; linarith)
  have hζ := norm_riemannZeta_le (s := 1 - s) (by rw [hre]; linarith)
  rw [hre] at hζ
  have hΓ := norm_Gammaℝ_one_sub_add_div_Gammaℝ_add_le (s := s) (a := 0) le_rfl zero_le_one
    (by linarith) (by linarith)
  simp only [ofReal_zero, add_zero, hs, sub_neg_eq_add] at hΓ
  rw [riemannZeta_eq_riemannZeta_one_sub_mul_Gammaℝ_div hs₀ hΓ₀, norm_mul, mul_comm]
  gcongr
  exact hζ.trans (by push_cast; exact re_le_norm _)

/-- `((z - 1)/(z + 1)) ζ(z)`, continued across the pole of `ζ` at `1`: the function to which
Rademacher's interpolation is applied for `ζ`. -/
private noncomputable def zetaRatio (z : ℂ) : ℂ :=
  riemannZetaData.poleClearedContinuedL (X - C 1) z / (1 + z)

/-- On `Re z > -1`, `‖1 + z‖ > 0`. -/
private theorem norm_one_add_pos {z : ℂ} (hz : -1 < z.re) : 0 < ‖1 + z‖ :=
  (by simp only [add_re, one_re]; linarith : 0 < (1 + z).re).trans_le (re_le_norm _)

private theorem norm_zetaRatio {z : ℂ} (hz : z ≠ 1) :
    ‖zetaRatio z‖ = ‖z - 1‖ / ‖1 + z‖ * ‖riemannZeta z‖ := by
  rw [zetaRatio, riemannZetaData_poleClearedContinuedL_X_sub_one_apply_of_ne_one hz, norm_div,
    norm_mul]
  ring

private theorem diffContOnCl_zetaRatio {η : ℝ} (hη : η < 1) :
    DiffContOnCl ℂ zetaRatio (re ⁻¹' Ioo (-η) (1 + η)) := by
  refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
  rw [closure_preimage_re] at hz
  have hz' := (closure_minimal Ioo_subset_Icc_self isClosed_Icc hz).1
  exact ((AnalyticLFunctionData.differentiable_poleClearedContinuedL
    riemannZetaData_continuedL_cleared_by_X_sub_one z).div (by fun_prop)
      (norm_pos_iff.1 (norm_one_add_pos (by linarith)))).differentiableWithinAt

/-- Dividing the entire function `(z - 1) ζ(z)` of order one by `1 + z` keeps the order finite. -/
private theorem isFiniteOrder_zetaRatio : IsFiniteOrder zetaRatio :=
  riemannZetaData_orderLE_poleClearedContinuedL.isFiniteOrder.of_isBigO
    (Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 2] with z hz
      have h1 : 1 ≤ ‖1 + z‖ := by
        have := norm_sub_norm_le z (-1)
        rw [sub_neg_eq_add, add_comm, norm_neg, norm_one] at this
        linarith
      rw [zetaRatio, norm_div, one_mul]
      exact div_le_self (norm_nonneg _) h1))

/-- On the right edge `Re z = 1 + η`, `‖z - 1‖ ≤ ‖1 + z‖`, so `‖zetaRatio z‖ ≤ ζ(1 + η)`. -/
private theorem norm_zetaRatio_le_of_re_eq_one_add {η : ℝ} (hη : 0 < η) {z : ℂ}
    (hz : z.re = 1 + η) : ‖zetaRatio z‖ ≤ ‖riemannZeta (1 + η)‖ := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz; linarith
  have hle : ‖z - 1‖ ≤ ‖1 + z‖ := norm_le_norm_of_im_eq_of_abs_re_le _ (by simp)
    (by simp only [sub_re, add_re, one_re]; exact abs_le_abs (by linarith) (by linarith))
  rw [norm_zetaRatio hz1]
  calc ‖z - 1‖ / ‖1 + z‖ * ‖riemannZeta z‖ ≤ 1 * ‖riemannZeta z‖ := by
        gcongr
        exact div_le_one_of_le₀ hle (norm_nonneg _)
    _ ≤ ‖riemannZeta (1 + η)‖ := by
        rw [one_mul]
        refine (norm_riemannZeta_le (by rw [hz]; linarith)).trans ?_
        rw [hz]
        push_cast
        exact re_le_norm _

/-- On the left edge `Re z = -η`, `0 < η ≤ 1/2`, `‖z - 1‖ ≤ 3 ‖1 + z‖`, so
`‖zetaRatio z‖ ≤ 3 (‖1 + z‖/(2π)) ^ (1/2 + η) ζ(1 + η)`. -/
private theorem norm_zetaRatio_le_of_re_eq_neg {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2) {z : ℂ}
    (hz : z.re = -η) :
    ‖zetaRatio z‖ ≤ 3 * (‖1 + z‖ / (2 * π)) ^ (1 / 2 + η) * ‖riemannZeta (1 + η)‖ := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hz; linarith
  have h1z := norm_one_add_pos (z := z) (by linarith)
  have hle : ‖z - 1‖ ≤ 3 * ‖1 + z‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Complex.sq_norm,
      Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, add_re, add_im, sub_zero, zero_add, hz]
    nlinarith [sq_nonneg z.im]
  rw [norm_zetaRatio hz1, mul_assoc]
  gcongr
  · exact (div_le_iff₀ h1z).2 (by linarith)
  · exact norm_riemannZeta_le_of_re_eq_neg hη₀ hη₁ hz

/-- **Rademacher's convexity bound for the Riemann zeta function.** For `0 < η ≤ 1/2` and
`s ≠ 1` with `-η ≤ Re s ≤ 1 + η`,
`‖ζ(s)‖ ≤ 3 ‖(1 + s)/(1 - s)‖ (‖1 + s‖/(2π)) ^ ((1 + η - Re s)/2) ζ(1 + η)`.
At `η = 1/2` and `s = -1/2` both sides are `ζ(3/2)/(4π)`, so the constant `3` cannot be
lowered. -/
theorem norm_riemannZeta_le_rademacher {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1 / 2) {s : ℂ}
    (hσ₀ : -η ≤ s.re) (hσ₁ : s.re ≤ 1 + η) (hs : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 3 * ‖(1 + s) / (1 - s)‖ * (‖1 + s‖ / (2 * π)) ^ ((1 + η - s.re) / 2) *
      ‖riemannZeta (1 + η)‖ := by
  have hζ : 0 < ‖riemannZeta (1 + η)‖ :=
    norm_pos_iff.2 (riemannZeta_ne_zero_of_one_lt_re (by simp; linarith))
  have h := norm_le_rademacher_of_edges (f := zetaRatio) (B := 3 * ‖riemannZeta (1 + η)‖)
    (Q := 1) (n := 1) (by linarith) (by linarith) (by positivity) one_pos
    (diffContOnCl_zetaRatio (by linarith)) isFiniteOrder_zetaRatio
    (fun z hz ↦ (norm_zetaRatio_le_of_re_eq_neg hη₀ hη₁ hz).trans_eq
      (by rw [one_mul, pow_one]; ring))
    (fun z hz ↦ (norm_zetaRatio_le_of_re_eq_one_add hη₀ hz).trans
      (le_mul_of_one_le_left hζ.le (by norm_num))) hσ₀ hσ₁
  -- Undo the factor `(s - 1)/(s + 1)`.
  have hs1 : 0 < ‖s - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hs)
  have h1s := norm_one_add_pos (z := s) (by linarith)
  have hζs : ‖riemannZeta s‖ = ‖(1 + s) / (1 - s)‖ * ‖zetaRatio s‖ := by
    rw [norm_zetaRatio hs, norm_div, norm_sub_rev 1 s]
    field_simp
  rw [one_mul, pow_one] at h
  rw [hζs]
  calc ‖(1 + s) / (1 - s)‖ * ‖zetaRatio s‖
      ≤ ‖(1 + s) / (1 - s)‖ *
          (3 * ‖riemannZeta (1 + η)‖ * (‖1 + s‖ / (2 * π)) ^ ((1 + η - s.re) / 2)) := by gcongr
    _ = _ := by ring

end TauCeti
