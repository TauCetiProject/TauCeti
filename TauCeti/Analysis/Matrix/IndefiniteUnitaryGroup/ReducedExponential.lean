/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
public import TauCeti.LinearAlgebra.Matrix.Minor
public import TauCeti.LinearAlgebra.Matrix.Triangular.BlockStrictPart
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Star.Projection.Conjugate
import TauCeti.Analysis.Matrix.Exponential.Compression
import TauCeti.Analysis.Matrix.Frobenius.Commutator
import TauCeti.Analysis.Matrix.Trace.Projection
import TauCeti.Analysis.Matrix.Triangular.BlockStrictPart
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign
import TauCeti.LinearAlgebra.Matrix.Minor.Compression
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.CoordinateProjection

/-!
# The reduced exponential for a signed unitary group

In the exponential product used to study principal minors near the identity, remove the
strictly triangular parts of a Lie algebra element within each sign block. Write
`G(t) = exp(tA) exp(tZ) exp(tB)`, where `A` and `B` are the negatives of these parts.
For a coordinate projection `P` onto an initial segment, this file proves that the trace
expression for the quadratic coefficient of `log det(1 + P(G(t) - 1))` is a quarter of the
squared Frobenius norm of `[P, Z]`. The linear coefficient `tr(P(A + Z + B)) = tr(PZ)` follows
from `Matrix.trace_diagonal_mul_sub_blockStrictUpperPart_sub` in `BlockStrictPart`.

These two coefficients give the principal minors of the unitary conjugates of the reduced
exponential `ĝ = exp A exp Z exp B` near the identity. Let `Z` lie in the Lie algebra of the
unitary group `U(ε)` of the signs `ε`, with Frobenius norm at most `δ ≤ 1 / 20`, let `k` be a
unitary matrix that is block diagonal for `ε`, and let `s` be an initial segment of the
numbering `o` used to form `A` and `B`, with coordinate projection `P`. Then
`det_s (kᴴ ĝ k) = exp (tr (P Z) + ‖[P, Z]‖² / 4 + R)` with `‖R‖ ≤ 10⁵ δ (‖[P, Z]‖² + ‖[P, k]‖²)`
(`Matrix.exists_principalMinor_conjTranspose_mul_reducedExp_mul_eq_exp`). The minor is the
determinant of the compression of `ĝ` to the range of `Q = k P kᴴ`, which
`Matrix.exists_det_one_add_mul_exp_mul_exp_mul_exp_sub_one_eq_exp` expands to second order; the
first and second order terms at `Q` differ from those at `P` by at most a multiple of
`δ ‖Q - P‖ (‖[P, Z]‖ + ‖Q - P‖)`, and `‖Q - P‖ = ‖[P, k]‖`. Flensted-Jensen's integral for the
coefficients of the discrete series of `U(ε)` is a mean over such `k` of quotients of products of
these minors.

## Main results

* `Matrix.reducedExp`: the reduced exponential, with `Matrix.det_reducedExp`.
* `Matrix.trace_blockStrictUpperPart_cross_sum_eq_frobenius_norm_lie_sq_div_four`: the quadratic
  coefficient at an initial segment.
* `Matrix.exists_principalMinor_conjTranspose_mul_reducedExp_mul_eq_exp`: the principal minors
  of the block diagonal unitary conjugates of the reduced exponential, to second order.

## References

* P. Nelson, A. Venkatesh, *The orbit method and analysis of automorphic forms*, Acta Math. 226
  (2021), for coherent states and the asymptotics of matrix coefficients near the identity.
* The reduced exponential, the trace identity and the expansion of the conjugated minors
  correspond to `New.DiscreteSeries.reducedExp`, `New.DiscreteSeries.crossTraceSum_coordProj_eq`
  and `New.DiscreteSeries.exists_principalMinor_conj_reducedExp_eq_cexp` in
  [lsernau/grh-lean][short-proof] (Apache 2.0, Copyright 2026 Anthropic, PBC),
  `New/Appendix/DiscreteSeries/OneMinor.lean`.

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section

open scoped ComplexConjugate Matrix.Norms.Frobenius
open Finset NormedSpace

namespace Matrix

variable {ι α β 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [LT α] [DecidableLT α]
  [DecidableEq β] [RCLike 𝕜]

/-- The reduced exponential removes the strict upper and lower parts within each block by
multiplying the exponential by their inverse exponentials on the left and right, respectively. -/
noncomputable def reducedExp (Z : Matrix ι ι 𝕜) (ε : ι → β) (o : ι → α) : Matrix ι ι 𝕜 :=
  exp (-Z.blockStrictUpperPart ε o) * exp Z *
    exp (-Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o))

/-- The reduced exponential as a product of three exponentials. -/
theorem reducedExp_def (Z : Matrix ι ι 𝕜) (ε : ι → β) (o : ι → α) :
    Z.reducedExp ε o = exp (-Z.blockStrictUpperPart ε o) * exp Z *
      exp (-Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o)) :=
  (rfl)

/-- The reduced exponential sends the zero matrix to the identity matrix. -/
@[simp]
theorem reducedExp_zero (ε : ι → β) (o : ι → α) :
    (0 : Matrix ι ι 𝕜).reducedExp ε o = 1 := by
  simp [reducedExp_def]

/-- The determinant of the reduced exponential depends only on the trace of the original matrix. -/
@[simp]
theorem det_reducedExp [Std.Irrefl ((· < ·) : α → α → Prop)]
    (Z : Matrix ι ι 𝕜) (ε : ι → β) (o : ι → α) :
    (Z.reducedExp ε o).det = exp Z.trace := by
  simp [reducedExp_def, det_mul, det_exp]

section Asymm

variable [Std.Asymm ((· < ·) : α → α → Prop)]

/-- A pair `(i, j)` across an initial-segment cut contributes `Complex.normSq (Z j i) / 2`
to the weighted crossing trace. -/
private theorem reducedExp_cross_term_apply {ε : ι → ℤˣ} {o : ι → α} {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : ℂ)) + diagonal (fun i ↦ (ε i : ℂ)) * Z = 0)
    {i j : ι} (hij : o i < o j) :
    let A := -Z.blockStrictUpperPart ε o
    let B := -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o)
    (A i j * A j i + Z i j * Z j i + B i j * B j i) / 2 +
      A i j * Z j i + A i j * B j i + Z i j * B j i = (Complex.normSq (Z j i) : ℂ) / 2 := by
  have h := Z.apply_eq_ite_of_conjTranspose_mul_diagonal_add_eq_zero hZ i j
  have hn : conj (Z j i) * Z j i = (Complex.normSq (Z j i) : ℂ) :=
    (mul_comm _ _).trans (Complex.mul_conj _)
  dsimp only
  by_cases he : ε i = ε j
  · rw [← hn]
    simp [he, hij, asymm hij, h]; ring
  · simp [he, Ne.symm he, h, hn]

/-- The weighted sum of crossing traces at the projection `P` onto an initial segment is
`‖[P, Z]‖²/4` in the Frobenius norm for a signed unitary Lie algebra element `Z`.
Here `A` and `B` are the negative strict upper and lower parts within the sign blocks, and
`q X Y = tr(P X (1 - P) Y)`. The squared terms `q A A`, `q Z Z`, and `q B B` have weight `1/2`.
This sum is `tr(P Q₂) - tr((P Q₁)²)/2`, the coefficient of `t²` in
`log det(1 + P(exp(tA) exp(tZ) exp(tB) - 1))`, where `Q₁ = A + Z + B` and
`Q₂ = (A² + Z² + B²)/2 + AZ + AB + ZB`. -/
theorem trace_blockStrictUpperPart_cross_sum_eq_frobenius_norm_lie_sq_div_four
    {ε : ι → ℤˣ} {o : ι → α} (Z : Matrix ι ι ℂ)
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : ℂ)) + diagonal (fun i ↦ (ε i : ℂ)) * Z = 0)
    (s : Finset ι)
    (hs : ∀ i ∈ s, ∀ j ∉ s, o i < o j) :
    let P := diagonal (fun i ↦ if i ∈ s then 1 else 0 : ι → ℂ)
    let A := -Z.blockStrictUpperPart ε o
    let B := -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o)
    let q := fun (X Y : Matrix ι ι ℂ) ↦ (P * X * (1 - P) * Y).trace
    (q A A + q Z Z + q B B) / 2 + q A Z + q A B + q Z B = ((‖⁅P, Z⁆‖ ^ 2 / 4 : ℝ) : ℂ) := by
  dsimp only
  simp only [trace_diagonal_mul_mul_one_sub_diagonal_mul, ← sum_add_distrib]
  simp only [Finset.sum_div, ← sum_add_distrib]
  have hsymm (i j : ι) : ‖Z i j‖ = ‖Z j i‖ := by
    rw [Z.apply_eq_ite_of_conjTranspose_mul_diagonal_add_eq_zero hZ i j]
    split_ifs <;> simp
  rw [Z.frobenius_norm_lie_diagonal_ite_sq_eq_two_mul_sum s (fun i _ j _ ↦ hsymm i j)]
  simp only [Complex.sq_norm, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_ofNat, mul_sum, Finset.sum_div]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  rw [reducedExp_cross_term_apply hZ (hs i hi j (mem_compl.mp hj))]
  ring

end Asymm

/-- Let `Q` be idempotent and block diagonal for `ε`, let `o` be injective, let `P` be a diagonal
star projection, and let `A` and `B` be the negatives of the strictly upper and strictly lower parts
of `Z` inside the blocks. Then `tr (Q A) + tr (Q Z) + tr (Q B)` differs from `tr (P Z)` by at most
`‖Z‖ ‖Q - P‖²`. -/
private theorem norm_trace_mul_reducedExp_exponents_sub_le [Std.Asymm ((· < ·) : α → α → Prop)]
    [Std.Trichotomous ((· < ·) : α → α → Prop)] {ε : ι → β} {o : ι → α} (ho : o.Injective)
    (Z : Matrix ι ι 𝕜) {d : ι → 𝕜} (hP : IsStarProjection (diagonal d)) {Q : Matrix ι ι 𝕜}
    (hQ : IsIdempotentElem Q) (hQε : compactPart ε Q = Q) :
    ‖(Q * -Z.blockStrictUpperPart ε o).trace + (Q * Z).trace +
        (Q * -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o)).trace - (diagonal d * Z).trace‖ ≤
      ‖Z‖ * ‖Q - diagonal d‖ ^ 2 := by
  set D : Matrix ι ι 𝕜 := diagonal Z.diag with hD_def
  have htrace (X : Matrix ι ι 𝕜) : (Q * X).trace = ∑ i, ∑ j, Q i j * X j i := by
    simp only [trace, diag_apply, Matrix.mul_apply]
  have hfirst : (Q * -Z.blockStrictUpperPart ε o).trace + (Q * Z).trace +
      (Q * -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o)).trace = (Q * D).trace := by
    simp only [htrace, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hε : ε i = ε j
    · rcases trichotomous_of (· < ·) (o i) (o j) with h | h | h
      · have hji : j ≠ i := fun hji ↦ by subst hji; exact asymm h h
        simp [hD_def, hε, h, asymm h, diagonal_apply_ne Z.diag hji]
      · obtain rfl := ho h
        simp [hD_def]
      · have hji : j ≠ i := fun hji ↦ by subst hji; exact asymm h h
        simp [hD_def, hε, h, asymm h, diagonal_apply_ne Z.diag hji]
    · have hQij : Q i j = 0 := by
        rw [← hQε, compactPart_apply, ite_eq_right_iff.2 fun h ↦ absurd h hε]
      simp [hQij]
  have hPD : (diagonal d * D).trace = (diagonal d * Z).trace := by
    simp [hD_def, trace, diagonal_mul]
  have hD : ‖D‖ ≤ ‖Z‖ := frobenius_norm_le_of_norm_le fun i j ↦ by
    rcases eq_or_ne i j with rfl | h
    · simp [hD_def]
    · simp [hD_def, diagonal_apply_ne _ h]
  rw [hfirst, ← hPD, ← trace_sub, ← Matrix.sub_mul]
  refine (norm_trace_sub_mul_le_of_commute _ Q D hP hQ ?_).trans (by gcongr)
  simp only [hD_def, Commute, SemiconjBy, diagonal_mul_diagonal, mul_comm]

/-- The second-order term of `Matrix.exists_det_one_add_mul_exp_mul_exp_mul_exp_sub_one_eq_exp`
for three matrices `A`, `Z`, `B` of norm at most `δ` moves by at most
`18 δ ‖Q - P‖ (x + δ ‖Q - P‖)` when the star projection `Q` replaces `P`, if the commutators of the
three matrices with `P` have norm at most `x`. -/
private theorem norm_cross_sum_sub_le {P Q A Z B : Matrix ι ι 𝕜} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) {δ x : ℝ} (hA : ‖A‖ ≤ δ) (hZ : ‖Z‖ ≤ δ) (hB : ‖B‖ ≤ δ)
    (hPA : ‖⁅P, A⁆‖ ≤ x) (hPZ : ‖⁅P, Z⁆‖ ≤ x) (hPB : ‖⁅P, B⁆‖ ≤ x) :
    let q := fun (R X Y : Matrix ι ι 𝕜) ↦ (R * X * (1 - R) * Y).trace
    ‖(q Q A A / 2 + q Q Z Z / 2 + q Q B B / 2 + q Q A Z + q Q A B + q Q Z B) -
        ((q P A A + q P Z Z + q P B B) / 2 + q P A Z + q P A B + q P Z B)‖ ≤
      18 * δ * ‖Q - P‖ * (x + δ * ‖Q - P‖) := by
  intro q
  have hmove {X Y : Matrix ι ι 𝕜} (hX : ‖X‖ ≤ δ) (hY : ‖Y‖ ≤ δ) (hPX : ‖⁅P, X⁆‖ ≤ x)
      (hPY : ‖⁅P, Y⁆‖ ≤ x) : ‖q Q X Y - q P X Y‖ ≤ 4 * δ * ‖Q - P‖ * (x + δ * ‖Q - P‖) :=
    norm_trace_mul_mul_one_sub_mul_sub_le_of_le P Q X Y hP hQ hX hY hPX hPY
  have h : (q Q A A / 2 + q Q Z Z / 2 + q Q B B / 2 + q Q A Z + q Q A B + q Q Z B) -
      ((q P A A + q P Z Z + q P B B) / 2 + q P A Z + q P A B + q P Z B) =
      ((q Q A A - q P A A) + (q Q Z Z - q P Z Z) + (q Q B B - q P B B)) / 2 +
        (q Q A Z - q P A Z) + (q Q A B - q P A B) + (q Q Z B - q P Z B) := by ring
  rw [h]
  grw [norm_add_le, norm_add_le, norm_add_le, norm_div, norm_add_le, norm_add_le, RCLike.norm_two,
    hmove hA hA hPA hPA, hmove hZ hZ hPZ hPZ, hmove hB hB hPB hPB, hmove hA hZ hPA hPZ,
    hmove hA hB hPA hPB, hmove hZ hB hPZ hPB]
  linarith

/-- For a unitary `k` that is block diagonal for `ε` and the coordinate projection `P` onto `s`,
the conjugate `k P kᴴ` is a star projection, block diagonal for `ε`, at Frobenius distance
`‖[P, k]‖` from `P`. -/
private theorem isStarProjection_conj_diagonal {ε : ι → β} {k : Matrix ι ι 𝕜}
    (hk : k ∈ unitaryGroup ι 𝕜) (hkε : compactPart ε k = k) (s : Finset ι) :
    let P : Matrix ι ι 𝕜 := diagonal (fun i ↦ if i ∈ s then 1 else 0)
    IsStarProjection P ∧ IsStarProjection (k * P * kᴴ) ∧ compactPart ε (k * P * kᴴ) = k * P * kᴴ ∧
      ‖k * P * kᴴ - P‖ = ‖⁅P, k⁆‖ := by
  intro P
  have hkk : kᴴ * k = 1 := mem_unitaryGroup_iff'.1 hk
  have hP : IsStarProjection P := by
    simpa [P, Set.indicator_apply] using
      isStarProjection_diagonal_indicator_one (R := 𝕜) (s : Set ι)
  refine ⟨hP, hP.conjugate (by rw [star_eq_conjTranspose, hkk, mul_one]),
    ?_, UnitaryGroup.frobenius_norm_conj_sub_eq_norm_lie ⟨k, hk⟩ P⟩
  rw [Matrix.mul_assoc, compactPart_mul_of_compactPart_eq_left hkε,
    compactPart_mul_of_compactPart_eq_right (by rw [← conjTranspose_compactPart, hkε]),
    compactPart_diagonal]

/-- The three error terms of
`Matrix.exists_principalMinor_conjTranspose_mul_reducedExp_mul_eq_exp`, for `δ ≤ 1 / 20`, are at
most `10⁵ δ (x² + κ²)`. -/
private theorem mul_sq_add_mul_add_mul_sq_le {δ x κ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 20)
    (hx : 0 ≤ x) (hκ : 0 ≤ κ) :
    δ * κ ^ 2 + 18 * δ * κ * (x + δ * κ) + 10 ^ 4 * δ * (x + 2 * δ * κ) ^ 2 ≤
      10 ^ 5 * δ * (x ^ 2 + κ ^ 2) := by
  -- `2 δ κ ≤ κ / 10` absorbs the products of `δ κ` with `x` and `κ`
  have h1 : δ * κ ≤ κ / 20 := by nlinarith
  have hc : 2 * δ * κ ≤ κ / 10 := by linarith
  have h2 : (x + 2 * δ * κ) ^ 2 ≤ 2 * x ^ 2 + κ ^ 2 / 50 := by
    have hc0 : 0 ≤ 2 * δ * κ := by positivity
    nlinarith [sq_nonneg (x - 2 * δ * κ), mul_le_mul hc hc hc0 (by positivity)]
  nlinarith [mul_nonneg hδ0 (sq_nonneg (x - κ)), mul_nonneg hδ0 (mul_nonneg hx hκ),
    mul_le_mul_of_nonneg_left h2 hδ0, mul_nonneg (mul_nonneg hδ0 hκ) hκ]

/-- **The principal minors of the conjugates of the reduced exponential.** Let `o` be an injective
numbering of the indices, `s` a set of indices on which `o` is smaller than off `s`, and `P` the
coordinate projection onto `s`. Let `Z` lie in the Lie algebra of the unitary group of the signs
`ε`, with Frobenius norm `‖Z‖ ≤ δ ≤ 1 / 20`, and let `k` be unitary and block diagonal for `ε`.
Then the principal minor on `s` of `kᴴ ĝ k`, for the reduced exponential `ĝ = exp A exp Z exp B`
(`Matrix.reducedExp`), where `A` and `B` are the negatives of the strictly upper and strictly lower
parts of `Z` for the order `o` inside the blocks of `ε`, is
`exp (tr (P Z) + ‖[P, Z]‖² / 4 + R)` with `‖R‖ ≤ 10⁵ δ (‖[P, Z]‖² + ‖[P, k]‖²)`, in Frobenius
norms. -/
theorem exists_principalMinor_conjTranspose_mul_reducedExp_mul_eq_exp
    [Std.Asymm ((· < ·) : α → α → Prop)] [Std.Trichotomous ((· < ·) : α → α → Prop)]
    {ε : ι → ℤˣ} {o : ι → α} (ho : o.Injective) {s : Finset ι}
    (hs : ∀ i ∈ s, ∀ j ∉ s, o i < o j) {Z : Matrix ι ι ℂ}
    (hZ : Zᴴ * diagonal (fun i ↦ (ε i : ℂ)) + diagonal (fun i ↦ (ε i : ℂ)) * Z = 0)
    {δ : ℝ} (hδ : δ ≤ 1 / 20) (hZδ : ‖Z‖ ≤ δ) {k : Matrix ι ι ℂ} (hk : k ∈ unitaryGroup ι ℂ)
    (hkε : compactPart ε k = k) :
    ∃ R : ℂ, (kᴴ * Z.reducedExp ε o * k).principalMinor s =
        Complex.exp ((diagonal (fun i ↦ if i ∈ s then 1 else 0) * Z).trace +
          ((‖⁅diagonal (fun i ↦ if i ∈ s then (1 : ℂ) else 0), Z⁆‖ ^ 2 / 4 : ℝ) : ℂ) + R) ∧
      ‖R‖ ≤ 10 ^ 5 * δ * (‖⁅diagonal (fun i ↦ if i ∈ s then (1 : ℂ) else 0), Z⁆‖ ^ 2 +
        ‖⁅diagonal (fun i ↦ if i ∈ s then (1 : ℂ) else 0), k⁆‖ ^ 2) := by
  obtain ⟨hP, hQ, hQε, hQP⟩ := isStarProjection_conj_diagonal hk hkε s
  have hkk : kᴴ * k = 1 := mem_unitaryGroup_iff'.1 hk
  set P : Matrix ι ι ℂ := diagonal (fun i ↦ if i ∈ s then 1 else 0) with hP_def
  set A : Matrix ι ι ℂ := -Z.blockStrictUpperPart ε o with hA_def
  set B : Matrix ι ι ℂ := -Z.blockStrictUpperPart ε (OrderDual.toDual ∘ o) with hB_def
  set Q : Matrix ι ι ℂ := k * P * kᴴ with hQ_def
  set x : ℝ := ‖⁅P, Z⁆‖
  set κ : ℝ := ‖⁅P, k⁆‖
  -- the strictly triangular parts inside the blocks are entrywise dominated by `Z`
  have hmask {C : Matrix ι ι ℂ} (h : ∀ i j, ‖C i j‖ ≤ ‖Z i j‖) : ‖C‖ ≤ δ ∧ ‖⁅P, C⁆‖ ≤ x :=
    ⟨(frobenius_norm_le_of_norm_le h).trans hZδ, frobenius_norm_lie_diagonal_le_of_norm_le _ h⟩
  obtain ⟨hA, hPA⟩ := hmask (C := A) fun i j ↦ by
    rw [hA_def, Matrix.neg_apply, norm_neg]
    exact norm_blockStrictUpperPart_apply_le Z ε o i j
  obtain ⟨hB, hPB⟩ := hmask (C := B) fun i j ↦ by
    rw [hB_def, Matrix.neg_apply, norm_neg]
    exact norm_blockStrictUpperPart_apply_le Z ε _ i j
  have hlieQ {X : Matrix ι ι ℂ} (hX : ‖X‖ ≤ δ) (hPX : ‖⁅P, X⁆‖ ≤ x) :
      ‖⁅Q, X⁆‖ ≤ x + 2 * δ * κ := by
    have h : ⁅Q, X⁆ = ⁅P, X⁆ + ⁅Q - P, X⁆ := by simp only [Ring.lie_def]; noncomm_ring
    grw [h, norm_add_le, hPX, frobenius_norm_lie_le, hQP, hX]
    linarith
  obtain ⟨R, hdet, hR⟩ := exists_det_one_add_mul_exp_mul_exp_mul_exp_sub_one_eq_exp Q hQ hδ hA hZδ
    hB (hlieQ hA hPA) (hlieQ hZδ le_rfl) (hlieQ hB hPB)
  have hfirst := norm_trace_mul_reducedExp_exponents_sub_le ho Z hP hQ.isIdempotentElem hQε
  have hsecond := norm_cross_sum_sub_le hP hQ hA hZδ hB hPA le_rfl hPB
  have hP2 := trace_blockStrictUpperPart_cross_sum_eq_frobenius_norm_lie_sq_div_four Z hZ s hs
  simp only [← hP_def, ← hA_def, ← hB_def, hQP] at hfirst hsecond hP2
  rw [hP2] at hsecond
  refine ⟨((Q * A).trace + (Q * Z).trace + (Q * B).trace - (P * Z).trace) +
    (((Q * A * (1 - Q) * A).trace / 2 + (Q * Z * (1 - Q) * Z).trace / 2 +
      (Q * B * (1 - Q) * B).trace / 2 + (Q * A * (1 - Q) * Z).trace +
      (Q * A * (1 - Q) * B).trace + (Q * Z * (1 - Q) * B).trace) - ((x ^ 2 / 4 : ℝ) : ℂ)) + R,
    ?_, ?_⟩
  · rw [principalMinor_mul_mul_eq_det_of_mul_eq_one hkk, ← hP_def, ← hQ_def, reducedExp_def,
      ← hA_def, ← hB_def, hdet, ← hP2]
    exact congrArg Complex.exp (by ring)
  · have hδ0 : 0 ≤ δ := (norm_nonneg Z).trans hZδ
    calc _ ≤ ‖Z‖ * κ ^ 2 + 18 * δ * κ * (x + δ * κ) + 10 ^ 4 * δ * (x + 2 * δ * κ) ^ 2 :=
          norm_add₃_le.trans (by gcongr)
      _ ≤ δ * κ ^ 2 + 18 * δ * κ * (x + δ * κ) + 10 ^ 4 * δ * (x + 2 * δ * κ) ^ 2 := by gcongr
      _ ≤ _ := mul_sq_add_mul_add_mul_sq_le hδ0 hδ (norm_nonneg _) (norm_nonneg _)

end Matrix
