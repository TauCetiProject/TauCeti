/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.LinearAlgebra.Matrix.Trace.CrossTrace
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Algebra.BigOperators.Ring.List
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Complex.Schwarz
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.PrincipalMinor.SecondOrder
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.NonsingularInverse

/-!
# Compressions of products of matrix exponentials

Let `Q` be an orthogonal projection and `A₁, …, Aₘ` square matrices over an `RCLike` field `𝕜`
(in particular `ℝ` or `ℂ`). The determinant of the compression of `M = exp A₁ ⋯ exp Aₘ` to the
range of `Q` is `det (1 + Q (M - 1))`. This file expands it to second order:
`det (1 + Q (M - 1)) = exp (tr (Q ∑ Aᵢ) + Σ′ + R)`, where
`Σ′ = ∑_{i < j} tr (Q Aᵢ (1 - Q) Aⱼ) + ½ ∑ᵢ tr (Q Aᵢ (1 - Q) Aᵢ)` is
`Matrix.crossTrace Q [A₁, …, Aₘ]` (defined, with its algebraic API, in
`TauCeti.LinearAlgebra.Matrix.Trace.CrossTrace`), with two bounds for the remainder `R` in terms
of Frobenius norms, neither depending on the size of the matrices:

* `‖R‖ ≤ 8 s ³` when `s = ∑ ‖Aᵢ‖ ≤ 1 / 3` (over any `RCLike` field `𝕜`): the remainder vanishes
  to third order;
* `‖R‖ ≤ 59 s c ²` over `ℂ` when moreover `s ≤ 3 / 20` and `c = ∑ ‖[Q, Aᵢ]‖`: the remainder also
  vanishes to second order in the parts of the `Aᵢ` that cross `Q`. In particular, for three
  complex matrices of norm at most `δ ≤ 1 / 20` whose commutators with `Q` have norm at most `ζ`,
  `‖R‖ ≤ 10 ⁴ δ ζ ²`.

When every `Aᵢ` commutes with `Q` the formula is exact with `R = 0` and `Σ′ = 0`.

The first bound folds `IsStarProjection.isMinorExpansion_exp` across the list using
`TauCeti.IsMinorExpansion.mul`, applies `TauCeti.IsMinorExpansion.exists_det_one_add_mul_eq_exp`,
and rewrites the second-order trace exponent as `crossTrace Q L`. For the second bound, write
`Aᵢ = Dᵢ + Cᵢ` with `Dᵢ` commuting with `Q` and `Cᵢ` crossing it, and replace `Cᵢ` by `w Cᵢ` for a
complex parameter `w`. The remainder is a holomorphic function of `w`. It vanishes at `w = 0`, where
everything commutes with `Q`, and is even in `w`, by conjugation with the reflection `2 Q - 1`,
which leaves the cross term, the compressed determinant `det (1 + Q (M - 1))`
(`Matrix.det_one_add_mul_conj_sub_one`) and the trace `tr (Q X)` (`Matrix.trace_mul_conj`)
unchanged. On the disc where `‖w‖ ∑ ‖Cᵢ‖ ≤ (11 / 9) s` the first bound applies, and Schwarz's lemma
for even functions (`Complex.norm_le_mul_div_sq_of_even`) evaluates the remainder at `w = 1`.

## Main results

* `Matrix.differentiableAt_crossTrace`, `Matrix.differentiable_crossTrace`: the cross term of a
  list of differentiable matrix-valued maps is differentiable (at a point or globally).
* `Matrix.det_one_add_mul_list_prod_map_exp_sub_one_of_forall_commute`: the exact formula
  `det (1 + Q (∏ exp Aᵢ - 1)) = exp (tr (Q ∑ Aᵢ))` when the `Aᵢ` commute with an idempotent `Q`.
* `Matrix.exists_det_one_add_mul_list_prod_map_exp_sub_one_eq_exp_of_sum_norm_le`: the second-order
  expansion with `‖R‖ ≤ 8 s ³`.
* `Matrix.exists_det_one_add_mul_list_prod_map_exp_sub_one_eq_exp_of_sum_norm_lie_le`: the
  second-order expansion with `‖R‖ ≤ 59 s c ²`.
* `Matrix.exists_det_one_add_mul_exp_mul_exp_mul_exp_sub_one_eq_exp`: the case of three matrices,
  with `‖R‖ ≤ 10 ⁴ δ ζ ²`.

## References

* P. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math. 226
  (2021), coherent states and the asymptotics of matrix coefficients near the identity.
* [grh-lean](https://github.com/lsernau/grh-lean), Apache 2.0, the method of the proof
  (`src/New/Appendix/DiscreteSeries/MinorSecondOrder.lean`).
-/

public section

open NormedSpace Metric
open scoped Matrix Matrix.Norms.Frobenius

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Differentiability of the cross term -/

section Differentiable

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The cross term of a list of matrix-valued maps differentiable at `x` is differentiable at `x`
(matrices carry the Frobenius norm). -/
@[fun_prop]
theorem differentiableAt_crossTrace (Q : Matrix n n 𝕜) {f : ι → E → Matrix n n 𝕜} {L : List ι}
    {x : E} (hf : ∀ i ∈ L, DifferentiableAt 𝕜 (f i) x) :
    DifferentiableAt 𝕜 (fun y ↦ crossTrace Q (L.map fun i ↦ f i y)) x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hL : ∀ i ∈ L, DifferentiableAt 𝕜 (f i) x := fun i hi ↦ hf i (List.mem_cons_of_mem a hi)
    have ha := hf a List.mem_cons_self
    have ih' := ih hL
    simp only [List.map_cons, crossTrace_cons, div_eq_mul_inv]
    fun_prop

/-- The cross term of a list of differentiable matrix-valued maps is differentiable (matrices carry
the Frobenius norm). -/
@[fun_prop]
theorem differentiable_crossTrace (Q : Matrix n n 𝕜) {f : ι → E → Matrix n n 𝕜} {L : List ι}
    (hf : ∀ i ∈ L, Differentiable 𝕜 (f i)) :
    Differentiable 𝕜 fun x ↦ crossTrace Q (L.map fun i ↦ f i x) :=
  fun x ↦ differentiableAt_crossTrace Q fun i hi ↦ hf i hi x

end Differentiable

/-! ### Matrices commuting with the projection -/

/-- If every matrix of `L` commutes with the idempotent `Q`, the compression of
`∏ A ∈ L, exp A` to the range of `Q` has determinant exactly `exp (tr (Q ∑ A ∈ L, A))`. -/
theorem det_one_add_mul_list_prod_map_exp_sub_one_of_forall_commute {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix n n 𝕜) (hQ : IsIdempotentElem Q) {L : List (Matrix n n 𝕜)}
    (hL : ∀ A ∈ L, Commute Q A) :
    (1 + Q * ((L.map exp).prod - 1)).det = exp (Q * L.sum).trace := by
  induction L with
  | nil => simp
  | cons A L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hA : Commute Q A := hL A List.mem_cons_self
    have hexp : Q * exp A + 1 - Q = exp (Q * A) := by
      -- `IsIdempotentElem.exp_mul` needs a normed `ℚ`-algebra. The `ℚ`-algebra structure of
      -- this one agrees by definition with that of the matrices, which `exp` uses.
      let _ : NormedAlgebra ℚ (Matrix n n 𝕜) := NormedAlgebra.restrictScalars ℚ 𝕜 _
      exact (hQ.exp_mul hA).symm
    have e (M : Matrix n n 𝕜) : 1 + Q * (M - 1) = Q * M + 1 - Q := by noncomm_ring
    rw [e, ← IsIdempotentElem.mul_add_one_sub_mul_mul_add_one_sub hQ hA.exp_right, hexp,
      det_mul, ← e, ih fun B hB ↦ hL B (List.mem_cons_of_mem _ hB), Matrix.det_exp,
      Matrix.mul_add, trace_add, exp_add]

/-! ### The expansion to third order -/

section ThirdOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The second-order term `∑ᵢ Aᵢ² / 2 + ∑_{i < j} Aᵢ Aⱼ` of the product `∏ exp Aᵢ`. -/
private noncomputable def secondOrderPart : List (Matrix n n 𝕜) → Matrix n n 𝕜
  | [] => 0
  | A :: L => (2 : 𝕜)⁻¹ • (A * A) + secondOrderPart L + A * L.sum

/-- Folding `IsStarProjection.isMinorExpansion_exp` with `TauCeti.IsMinorExpansion.mul` over a list
of total Frobenius norm at most `1 / 3` gives a minor expansion of `∏ exp Aᵢ - 1`. -/
private theorem isMinorExpansion_list_prod_map_exp {Q : Matrix n n 𝕜} (hQ : IsStarProjection Q)
    {L : List (Matrix n n 𝕜)} (hL : (L.map (‖·‖)).sum ≤ 1 / 3) :
    TauCeti.IsMinorExpansion Q ((L.map exp).prod - 1) L.sum (secondOrderPart L)
      (L.map (‖·‖)).sum := by
  induction L with
  | nil =>
    refine ⟨by simp, by simp, by simp [secondOrderPart]⟩
  | cons A L ih =>
    simp only [List.map_cons, List.sum_cons] at hL ⊢
    have hA_nonneg : 0 ≤ ‖A‖ := norm_nonneg A
    have hL_nonneg : 0 ≤ (L.map (‖·‖)).sum := List.sum_nonneg (by simp)
    have hA_le : ‖A‖ ≤ 1 / 3 := by linarith
    have hL_le : (L.map (‖·‖)).sum ≤ 1 / 3 := by linarith
    have hexp := hQ.isMinorExpansion_exp (A := A) le_rfl (by linarith)
    simpa only [List.prod_cons, List.sum_cons, secondOrderPart] using
      hexp.mul (ih hL_le) hQ hA_le hL_le

/-- The quadratic trace combination `tr (Q * secondOrderPart L) - tr ((Q * ∑ L)²) / 2` equals
`crossTrace Q L`. -/
private theorem trace_secondOrderPart_sub_eq_crossTrace (Q : Matrix n n 𝕜)
    (L : List (Matrix n n 𝕜)) :
    (Q * secondOrderPart L).trace - (Q * L.sum * (Q * L.sum)).trace / 2 = crossTrace Q L := by
  induction L with
  | nil => simp [secondOrderPart]
  | cons A L ih =>
    simp only [secondOrderPart, List.sum_cons, crossTrace_cons, ← ih]
    set S := L.sum
    have hc : (Q * S * (Q * A)).trace = (Q * A * (Q * S)).trace := trace_mul_comm _ _
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, trace_add, trace_sub, trace_smul, smul_eq_mul, Matrix.mul_assoc] at hc ⊢
    linear_combination (-1 / 2 : 𝕜) * hc

/-- **The compression of a product of exponentials to second order.** For an orthogonal
projection `Q` and a list `L = [A₁, …, Aₘ]` of matrices over an `RCLike` field `𝕜` with
`s = ∑ ‖Aᵢ‖ ≤ 1 / 3` (Frobenius norms),
`det (1 + Q (exp A₁ ⋯ exp Aₘ - 1)) = exp (tr (Q ∑ Aᵢ) + crossTrace Q L + r)` with
`‖r‖ ≤ 8 s ³`, whatever the size of the matrices. -/
theorem exists_det_one_add_mul_list_prod_map_exp_sub_one_eq_exp_of_sum_norm_le (Q : Matrix n n 𝕜)
    (hQ : IsStarProjection Q) {L : List (Matrix n n 𝕜)} (hL : (L.map (‖·‖)).sum ≤ 1 / 3) :
    ∃ r : 𝕜, (1 + Q * ((L.map exp).prod - 1)).det =
        exp ((Q * L.sum).trace + crossTrace Q L + r) ∧
      ‖r‖ ≤ 8 * (L.map (‖·‖)).sum ^ 3 := by
  obtain ⟨r, hdet, hr⟩ :=
    (isMinorExpansion_list_prod_map_exp hQ hL).exists_det_one_add_mul_eq_exp hQ hL
  refine ⟨r, ?_, hr⟩
  rw [hdet, trace_secondOrderPart_sub_eq_crossTrace]

end ThirdOrder

/-! ### The reflection `2 Q - 1` -/

section Reflection

variable {Q U : Matrix n n ℂ}

private theorem commute_half_add (hU : U * U = 1) (hQ : Q = (2⁻¹ : ℂ) • (U + 1))
    (A : Matrix n n ℂ) : Commute Q ((2⁻¹ : ℂ) • (A + U * A * U)) := by
  have hUD : Commute U ((2⁻¹ : ℂ) • (A + U * A * U)) := by
    rw [commute_iff_eq]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    have e1 : U * (U * A * U) = A * U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    have e2 : U * A * U * U = U * A := by rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [e1, e2, add_comm]
  rw [hQ]
  exact (hUD.add_left (Commute.one_left _)).smul_left _

private theorem norm_conj_eq (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖U * A * U‖ = ‖A‖ := by
  rw [UnitaryGroup.frobenius_norm_mul_right ⟨U, hU⟩, UnitaryGroup.frobenius_norm_mul_left ⟨U, hU⟩]

private theorem norm_half_add_le (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖(2⁻¹ : ℂ) • (A + U * A * U)‖ ≤ ‖A‖ := by
  rw [norm_smul, norm_inv, Complex.norm_two]
  linarith [norm_add_le A (U * A * U), norm_conj_eq hU A]

private theorem norm_half_sub_le (hU : U ∈ unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖(2⁻¹ : ℂ) • (A - U * A * U)‖ ≤ ‖A‖ := by
  rw [norm_smul, norm_inv, Complex.norm_two]
  linarith [norm_sub_le A (U * A * U), norm_conj_eq hU A]

end Reflection

/-! ### The expansion to second order in the crossing parts -/

section SecondOrder

variable {Q : Matrix n n ℂ}

/-- The path `w ↦ D + w • C` through the part `D` of `A` that commutes with `Q`, along the part
`C` that crosses `Q`; it passes through `A` at `w = 1`. -/
private noncomputable def reflPath (Q A : Matrix n n ℂ) (w : ℂ) : Matrix n n ℂ :=
  (2⁻¹ : ℂ) • (A + (2 * Q - 1) * A * (2 * Q - 1)) +
    w • (2⁻¹ : ℂ) • (A - (2 * Q - 1) * A * (2 * Q - 1))

/-- The determinant along the path, divided by the exponential of its second-order expansion. -/
private noncomputable def remFactor (Q : Matrix n n ℂ) (L : List (Matrix n n ℂ)) (w : ℂ) : ℂ :=
  (1 + Q * (((L.map fun A ↦ reflPath Q A w).map exp).prod - 1)).det *
    Complex.exp (-((Q * (L.map fun A ↦ reflPath Q A w).sum).trace +
      crossTrace Q (L.map fun A ↦ reflPath Q A w)))

private theorem reflPath_one (Q A : Matrix n n ℂ) : reflPath Q A 1 = A := by
  rw [reflPath, one_smul, ← smul_add]
  module

/-- Conjugation by the reflection `2 Q - 1` fixes the part of `A` that commutes with `Q` and negates
the part that crosses `Q`, so it carries the path at `w` to the path at `-w`. -/
private theorem reflPath_neg (hQ : IsIdempotentElem Q) (A : Matrix n n ℂ) (w : ℂ) :
    reflPath Q A (-w) = (2 * Q - 1) * reflPath Q A w * (2 * Q - 1) := by
  have hU := hQ.two_mul_sub_one_mul_self
  simp only [reflPath]
  generalize 2 * Q - 1 = U at hU ⊢
  have e : U * (U * A * U) * U = A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc, hU,
      Matrix.mul_one]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, e]
  module

private theorem norm_reflPath_le (hQ : IsStarProjection Q) (A : Matrix n n ℂ) (w : ℂ) :
    ‖reflPath Q A w‖ ≤ ‖A‖ + ‖w‖ * ‖⁅Q, A⁆‖ := by
  rw [reflPath]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_half_add_le hQ.two_mul_sub_one_mem_unitary A
  · rw [norm_smul, hQ.frobenius_norm_half_smul_sub_conj_eq_norm_lie]

private theorem differentiable_remFactor (Q : Matrix n n ℂ) (L : List (Matrix n n ℂ)) :
    Differentiable ℂ (remFactor Q L) := by
  have hp (A : Matrix n n ℂ) : Differentiable ℂ (reflPath Q A) := by
    unfold reflPath
    fun_prop
  have he (A : Matrix n n ℂ) : Differentiable ℂ fun w ↦ exp (reflPath Q A w) := fun w ↦
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp w (hp A w)
  have hprod : Differentiable ℂ fun w ↦ (L.map fun A ↦ exp (reflPath Q A w)).prod := fun w ↦
    (HasFDerivAt.list_prod' fun A _ ↦ (he A w).hasFDerivAt).differentiableAt
  have htr : Differentiable ℂ fun w ↦ (Q * (L.map fun A ↦ reflPath Q A w).sum).trace :=
    ((differentiable_const Q).mul
      (TauCeti.differentiable_list_sum L fun A _ ↦ hp A)).matrix_trace
  unfold remFactor
  simp only [List.map_map, Function.comp_def]
  exact ((differentiable_const _).add ((differentiable_const _).mul
    (hprod.sub (differentiable_const _)))).matrix_det.mul
    (((htr.add (differentiable_crossTrace Q fun A _ ↦ hp A)).neg).cexp)

/-- `remFactor` is even, by conjugation with the reflection `2 Q - 1`. -/
private theorem remFactor_neg (hQ : IsIdempotentElem Q) (L : List (Matrix n n ℂ)) (w : ℂ) :
    remFactor Q L (-w) = remFactor Q L w := by
  have hneg (A : Matrix n n ℂ) := reflPath_neg hQ A w
  set U := 2 * Q - 1
  have hU : U * U = 1 := hQ.two_mul_sub_one_mul_self
  have hQU : Commute Q U :=
    ((Commute.ofNat_right Q 2).mul_right (Commute.refl Q)).sub_right (Commute.one_right Q)
  have hunit : IsUnit U := ⟨⟨U, U, hU, hU⟩, rfl⟩
  have hinv : U⁻¹ = U := Matrix.inv_eq_left_inv hU
  have hL : (L.map fun A ↦ reflPath Q A (-w)) =
      (L.map fun A ↦ reflPath Q A w).map fun B ↦ U * B * U⁻¹ := by
    simp only [hinv, hneg, List.map_map, Function.comp_def]
  have hc := crossTrace_map_conj hunit hQU (L.map fun A ↦ reflPath Q A w)
  rw [remFactor, remFactor, hL, list_prod_map_exp_conj hunit, List.sum_map_mul_mul, hc,
    det_one_add_mul_conj_sub_one hunit hQU, trace_mul_conj hunit hQU]

/-- At `w = 0` every matrix of the path commutes with `Q`, and `remFactor` is `1`. -/
private theorem remFactor_zero (hQ : IsIdempotentElem Q) (L : List (Matrix n n ℂ)) :
    remFactor Q L 0 = 1 := by
  have hQ2 : Q = (2⁻¹ : ℂ) • (2 * Q - 1 + 1) := by
    rw [sub_add_cancel, two_mul, ← two_smul ℂ Q, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  have hc : ∀ B ∈ L.map fun A ↦ reflPath Q A 0, Commute Q B := by
    simp only [List.mem_map]
    rintro _ ⟨A, -, rfl⟩
    rw [reflPath, zero_smul, add_zero]
    exact commute_half_add hQ.two_mul_sub_one_mul_self hQ2 A
  rw [remFactor, det_one_add_mul_list_prod_map_exp_sub_one_of_forall_commute Q hQ hc,
    ← Complex.exp_eq_exp_ℂ,
    crossTrace_eq_zero_of_forall_commute Q hQ hc, add_zero, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero]

/-- Where `‖w‖ ∑ ‖[Q, Aᵢ]‖ ≤ (11 / 9) s`, the third-order expansion bounds the logarithm of
`remFactor`. -/
private theorem exists_remFactor_eq_exp (hQ : IsStarProjection Q) {L : List (Matrix n n ℂ)}
    {s : ℝ} (hLs : (L.map (‖·‖)).sum ≤ s) (hs : s ≤ 3 / 20) {w : ℂ}
    (hw : ‖w‖ * (L.map fun A ↦ ‖⁅Q, A⁆‖).sum ≤ 11 / 9 * s) :
    ∃ r : ℂ, remFactor Q L w = Complex.exp r ∧ ‖r‖ ≤ 8 * (20 / 9 * s) ^ 3 := by
  have hnorm : ((L.map fun A ↦ reflPath Q A w).map (‖·‖)).sum ≤ 20 / 9 * s := by
    calc _ ≤ (L.map fun A ↦ ‖A‖ + ‖w‖ * ‖⁅Q, A⁆‖).sum := by
          rw [List.map_map]
          exact List.sum_le_sum fun A _ ↦ norm_reflPath_le hQ A w
      _ = (L.map (‖·‖)).sum + ‖w‖ * (L.map fun A ↦ ‖⁅Q, A⁆‖).sum := by
          rw [List.sum_map_add, List.sum_map_mul_left]
      _ ≤ _ := by linarith
  obtain ⟨r, hr, hrb⟩ := exists_det_one_add_mul_list_prod_map_exp_sub_one_eq_exp_of_sum_norm_le Q hQ
    (hnorm.trans (by linarith))
  refine ⟨r, ?_, hrb.trans ?_⟩
  · rw [remFactor, hr, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
    ring_nf
  · have : 0 ≤ ((L.map fun A ↦ reflPath Q A w).map (‖·‖)).sum := List.sum_nonneg (by simp)
    gcongr

/-- The second-order expansion when some `Aᵢ` does not commute with `Q`, by Schwarz's lemma for
the logarithm of `remFactor` on the disc of radius `11 s / (9 c)`. -/
private theorem exists_det_one_add_mul_list_prod_map_exp_sub_one_eq_exp_of_pos
    (hQ : IsStarProjection Q) {L : List (Matrix n n ℂ)} {s : ℝ} (hLs : (L.map (‖·‖)).sum ≤ s)
    (hs : s ≤ 3 / 20) (hc : 0 < (L.map fun A ↦ ‖⁅Q, A⁆‖).sum) :
    ∃ R : ℂ, (1 + Q * ((L.map exp).prod - 1)).det =
        Complex.exp ((Q * L.sum).trace + crossTrace Q L + R) ∧
      ‖R‖ ≤ 64000 / 1089 * s * (L.map fun A ↦ ‖⁅Q, A⁆‖).sum ^ 2 := by
  set c := (L.map fun A ↦ ‖⁅Q, A⁆‖).sum
  have hcs : c ≤ s := (List.sum_le_sum fun A _ ↦
    (hQ.frobenius_norm_half_smul_sub_conj_eq_norm_lie A).symm.trans_le
    (norm_half_sub_le hQ.two_mul_sub_one_mem_unitary A)).trans hLs
  have hs0 : 0 < s := hc.trans_le hcs
  set ρ := 11 * s / (9 * c)
  have hρ : 1 < ρ := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hK : 8 * (20 / 9 * s) ^ 3 ≤ 8 / 27 := by
    have : (20 / 9 * s) ^ 3 ≤ (1 / 3) ^ 3 := by gcongr; linarith
    linarith
  -- on the disc of radius `ρ`, `remFactor` is `exp r` with `r` small, and its logarithm is `r`
  have hball (w : ℂ) (hw : w ∈ ball (0 : ℂ) ρ) :
      ‖Complex.log (remFactor Q L w)‖ ≤ 8 * (20 / 9 * s) ^ 3 ∧
        remFactor Q L w ∈ Complex.slitPlane := by
    have hw' : ‖w‖ * c ≤ 11 / 9 * s := by
      rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hw
      linarith
    obtain ⟨r, hr, hrK⟩ := exists_remFactor_eq_exp hQ hLs hs hw'
    have him : |r.im| ≤ 8 / 27 := (Complex.abs_im_le_norm r).trans (hrK.trans hK)
    rw [hr, Complex.log_exp (by linarith [abs_le.mp him, Real.two_le_pi])
      (by linarith [abs_le.mp him, Real.two_le_pi])]
    refine ⟨hrK, ?_⟩
    have h1 := Complex.norm_exp_sub_one_le (x := r) (by linarith)
    simpa using Complex.mem_slitPlane_of_norm_lt_one (z := Complex.exp r - 1) (by linarith)
  have hd : DifferentiableOn ℂ (fun w ↦ Complex.log (remFactor Q L w)) (ball 0 ρ) :=
    fun w hw ↦ ((differentiable_remFactor Q L w).clog (hball w hw).2).differentiableWithinAt
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hρ
  have hS := Complex.norm_le_mul_div_sq_of_even hd
    (fun w ↦ by simp only [remFactor_neg hQ.isIdempotentElem])
    (by simp [remFactor_zero hQ.isIdempotentElem]) (fun w hw ↦ (hball w hw).1) h1
  refine ⟨Complex.log (remFactor Q L 1), ?_, ?_⟩
  · have hne : remFactor Q L 1 ≠ 0 := Complex.slitPlane_ne_zero (hball 1 h1).2
    rw [add_comm _ (Complex.log _), Complex.exp_add, Complex.exp_log hne, remFactor]
    simp only [reflPath_one, List.map_id']
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · refine hS.trans_eq ?_
    simp only [ρ, norm_one]
    field_simp
    ring

/-- **The compression of a product of exponentials, to second order in the crossing parts.** For
an orthogonal projection `Q` and a list `L = [A₁, …, Aₘ]` of complex matrices with
`∑ ‖Aᵢ‖ ≤ s ≤ 3 / 20` and `∑ ‖[Q, Aᵢ]‖ ≤ c` (Frobenius norms),
`det (1 + Q (exp A₁ ⋯ exp Aₘ - 1)) = exp (tr (Q ∑ Aᵢ) + crossTrace Q L + R)` with
`‖R‖ ≤ 59 s c ²`, whatever the size of the matrices. -/
theorem exists_det_one_add_mul_list_prod_map_exp_sub_one_eq_exp_of_sum_norm_lie_le
    (Q : Matrix n n ℂ) (hQ : IsStarProjection Q) {L : List (Matrix n n ℂ)} {s c : ℝ}
    (hLs : (L.map (‖·‖)).sum ≤ s) (hs : s ≤ 3 / 20) (hLc : (L.map fun A ↦ ‖⁅Q, A⁆‖).sum ≤ c) :
    ∃ R : ℂ, (1 + Q * ((L.map exp).prod - 1)).det =
        Complex.exp ((Q * L.sum).trace + crossTrace Q L + R) ∧ ‖R‖ ≤ 59 * s * c ^ 2 := by
  have hs0 : 0 ≤ s := (List.sum_nonneg (by simp)).trans hLs
  have hc0 : 0 ≤ (L.map fun A ↦ ‖⁅Q, A⁆‖).sum := List.sum_nonneg (by simp)
  rcases hc0.eq_or_lt with h | h
  · -- every commutator vanishes, and the formula is exact
    have hcomm : ∀ A ∈ L, Commute Q A := fun A hA ↦ by
      have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun A ↦ ‖⁅Q, A⁆‖) hA)
      rw [← h, norm_le_zero_iff, Ring.lie_def, sub_eq_zero] at this
      exact this
    refine ⟨0, ?_, by simp only [norm_zero]; positivity⟩
    rw [det_one_add_mul_list_prod_map_exp_sub_one_of_forall_commute Q hQ.isIdempotentElem hcomm,
      ← Complex.exp_eq_exp_ℂ,
      crossTrace_eq_zero_of_forall_commute Q hQ.isIdempotentElem hcomm, add_zero, add_zero]
  · obtain ⟨R, hR, hRb⟩ :=
      exists_det_one_add_mul_list_prod_map_exp_sub_one_eq_exp_of_pos hQ hLs hs h
    refine ⟨R, hR, hRb.trans ?_⟩
    have : (L.map fun A ↦ ‖⁅Q, A⁆‖).sum ^ 2 ≤ c ^ 2 := by gcongr
    nlinarith

/-- **The compression of a product of three exponentials.** Let `Q` be an orthogonal projection,
`δ ≤ 1 / 20`, and `A₁, A₂, A₃` complex matrices with `‖Aᵢ‖ ≤ δ` and `‖[Q, Aᵢ]‖ ≤ ζ` (Frobenius
norms). Then `det (1 + Q (exp A₁ exp A₂ exp A₃ - 1)) =
exp (∑ᵢ tr (Q Aᵢ) + Σ′_{i ≤ j} tr (Q Aᵢ (1 - Q) Aⱼ) + R)`, where `Σ′` halves the terms with
`i = j`, and `‖R‖ ≤ 10 ⁴ δ ζ ²`. -/
theorem exists_det_one_add_mul_exp_mul_exp_mul_exp_sub_one_eq_exp (Q : Matrix n n ℂ)
    (hQ : IsStarProjection Q) {A₁ A₂ A₃ : Matrix n n ℂ} {δ ζ : ℝ} (hδ : δ ≤ 1 / 20)
    (h₁ : ‖A₁‖ ≤ δ) (h₂ : ‖A₂‖ ≤ δ) (h₃ : ‖A₃‖ ≤ δ) (h₁' : ‖⁅Q, A₁⁆‖ ≤ ζ)
    (h₂' : ‖⁅Q, A₂⁆‖ ≤ ζ) (h₃' : ‖⁅Q, A₃⁆‖ ≤ ζ) :
    ∃ R : ℂ, (1 + Q * (exp A₁ * exp A₂ * exp A₃ - 1)).det =
        Complex.exp ((Q * A₁).trace + (Q * A₂).trace + (Q * A₃).trace +
          ((Q * A₁ * (1 - Q) * A₁).trace / 2 + (Q * A₂ * (1 - Q) * A₂).trace / 2 +
            (Q * A₃ * (1 - Q) * A₃).trace / 2 + (Q * A₁ * (1 - Q) * A₂).trace +
            (Q * A₁ * (1 - Q) * A₃).trace + (Q * A₂ * (1 - Q) * A₃).trace) + R) ∧
      ‖R‖ ≤ 10 ^ 4 * δ * ζ ^ 2 := by
  obtain ⟨R, hR, hRb⟩ :=
    exists_det_one_add_mul_list_prod_map_exp_sub_one_eq_exp_of_sum_norm_lie_le Q hQ
    (L := [A₁, A₂, A₃]) (s := 3 * δ) (c := 3 * ζ) (by simp; linarith) (by linarith)
    (by simp; linarith)
  refine ⟨R, ?_, ?_⟩
  · convert hR using 2
    · simp [mul_assoc]
    · simp only [crossTrace_cons, crossTrace_nil, List.sum_cons, List.sum_nil, add_zero,
        Matrix.mul_add, trace_add, Matrix.mul_zero, trace_zero]
      ring
  · have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h₁
    refine hRb.trans ?_
    nlinarith [sq_nonneg ζ]

end SecondOrder

end Matrix
