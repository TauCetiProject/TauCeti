/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Roth.ApproximationClass
public import TauCeti.NumberTheory.Height.Independent
import TauCeti.Algebra.Order.Antidiag.Finsupp.Equiv
import TauCeti.Algebra.Order.Ring.MulGrowth
import TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Auxiliary.NumberField
import TauCeti.NumberTheory.DiophantineApproximation.Roth.IndexEstimate
import TauCeti.NumberTheory.DiophantineApproximation.Roth.KeyInequality.NumberField
import TauCeti.NumberTheory.DiophantineApproximation.Roth.Parameters

/-!
# Roth's theorem over a number field

Let `K` be a number field and `F` a finite extension of `K`, let `Sinf` and `Sfin` be finite sets
of infinite and of finite places of `K`, and at each such place `v` let `w v` be an absolute value
of `F` lying over `v` and `α v ∈ F` a target. **Roth's theorem over `K`** (Roth, Ridout, Lang;
Bombieri–Gubler, Theorem 6.4.1) says that for `κ > 2` only finitely many `β ∈ K` satisfy

```text
(∏ v ∈ Sinf, min 1 (w v (β - α v)) ^ mult v) * ∏ v ∈ Sfin, min 1 (w v (β - α v)) ≤ H(β) ^ (-κ),
```

with `H = mulHeight₁` the relative height (`NumberField.finite_setOf_prod_min_one_le`). This is
the book's statement raised to the power `[K : ℚ]`.

It is the case of constant targets of a statement about chains of solutions. Fix `ε > 0`, a side
`1 / N` of the approximation classes, a number `m ≥ 1` of variables and a ratio `M`, related to
`κ`, to the number `|S|` of places and to `[F : K]` by

* `1 + ε < (1 / 2 - 7 ε / 2) (1 - ε) (1 - |S| / N) κ`,
* `[F : K] |S| exp (-6 m ε²) ≤ 1 / 2`, and
* `σ M ≥ 2` for `σ = (5 ε / 4) ^ 2 ^ (m - 1)`.

Then there is `L` such that no `(L, M)`-independent sequence of solutions lies in one approximation
class of side `1 / N` (`NumberField.exists_forall_not_isHeightIndependent`). Since every infinite
set of solutions contains such a sequence, by the pigeonhole principle on the finitely many
classes and Northcott's theorem, this proves Roth's theorem.

The proof of the chain statement assembles the steps of Roth's method over `K`. For the first `m`
terms `β 0, …, β (m - 1)` of the sequence, with logarithmic heights `h j`, the partial degrees are
`d j = ⌊D / h j⌋₊` for `D` a large multiple of `h (m - 1)`.

* The auxiliary polynomial over `K` (`TauCeti.exists_ne_zero_le_weightedIndex_logHeight_le`) gives
  `P ≠ 0` of index at least `(1 / 2 - ε) m` at the point `(α v, …, α v)` of `F ^ m` for every place
  `v`, whose height is at most a constant times `∑ j, d j`; the tail bound
  `TauCeti.simplexVolume_le_exp_neg` and the second condition make room for the `|S|` points.
* Roth's lemma (`TauCeti.weightedIndex_le_of_logHeight_le`) bounds the index of `P` at
  `(β 0, …, β (m - 1))` by `5 m ε / 2`, since the heights grow by the factor `M`.
* In one class `c` every local factor of `β j` at `v` is at most `H(β j) ^ (-κ c v / N)`, and
  `∑ v, c v / N > 1 - |S| / N` (Bombieri–Gubler (6.9) and (6.10)). The key inequality
  (`NumberField.mul_mul_sum_le_logHeight_add_of_weightedIndex_le`) then reads
  `(1 / 2 - 7 ε / 2) (1 - ε) (1 - |S| / N) κ m ≤ m + C / L` for a constant `C` independent of the
  sequence, which the first condition contradicts once `L ≥ C / ε`.

## Main results

* `NumberField.exists_forall_not_isHeightIndependent`: no chain of solutions in one approximation
  class grows quickly.
* `NumberField.finite_setOf_prod_min_one_le`: Roth's theorem over a number field.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press
  (2006), Theorem 6.4.1 and its proof, 6.4.2–6.4.10.
* K. F. Roth, *Rational approximations to algebraic numbers*, Mathematika 2 (1955), 1–20.
* D. Ridout, *The p-adic generalization of the Thue–Siegel–Roth theorem*, Mathematika 5 (1958),
  40–48.
* L. Pottmeyer, [*Diophantine Approximation*](https://esaga.uni-due.de/f/lukas.pottmeyer/DioApp.pdf)
  (2022), §3.5, for the choice of the parameters `σ = (5 ε / 4) ^ 2 ^ (m - 1)` and
  `d j = ⌊D / h j⌋₊`.
-/

public section

open Finset Real Height Module MvPolynomial TauCeti

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
  {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ}

/-- **The auxiliary polynomial of Roth's theorem over `K`.** For `m ≥ 1` variables, `ε < 1 / 2` and
`[F : K] |S| exp (-6 m ε²) ≤ 1 / 2`, once every partial degree `d j` is large enough there is a
nonzero `P` with `degreeOf j P ≤ d j`, index at least `(1 / 2 - ε) m` at the point `(α v, …, α v)`
for every place `v` of `Sinf` and `Sfin`, and `h(P) ≤ (2 ∑ v, h(α v) + [K : ℚ] log 2 + 1) ∑ j, d j`,
with `h(α v)` relative to `F`. -/
private theorem exists_auxiliary (α : AbsoluteValue K ℝ → F) {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε < 1 / 2)
    (hmε : finrank K F * (#Sinf + #Sfin) * exp (-(6 * m * ε ^ 2)) ≤ 1 / 2) :
    ∃ D₀ : ℕ, ∀ d : Fin m → ℕ, (∀ j, D₀ ≤ d j) →
      ∃ P : MvPolynomial (Fin m) K, P ≠ 0 ∧ (∀ j, P.degreeOf j ≤ d j) ∧
        (∀ a : Sinf ⊕ Sfin, ENNReal.ofReal ((1 / 2 - ε) * m) ≤
          weightedIndex d (fun _ ↦ α (sPlaceAbsValue Sinf Sfin a)) (P.map (algebraMap K F))) ∧
        P.logHeight ≤ (2 * ∑ a : Sinf ⊕ Sfin, logHeight₁ (α (sPlaceAbsValue Sinf Sfin a)) +
          finrank ℚ K * log 2 + 1) * ∑ j, (d j : ℝ) := by
  set V := simplexVolume m ((1 / 2 - ε) * m)
  have hr : (1 : ℝ) ≤ finrank K F := Nat.one_le_cast.2 finrank_pos
  have hrV : (finrank K F : ℝ) * Fintype.card (Sinf ⊕ Sfin) * V ≤ 1 / 2 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Nat.cast_add]
    exact (mul_le_mul_of_nonneg_left (simplexVolume_le_exp_neg m hε₀) (by positivity)).trans hmε
  have ht : 0 < (1 / 2 - ε) * m := mul_pos (by linarith) (by exact_mod_cast hm)
  have hV : (finrank K F : ℝ) * ∑ _a : Sinf ⊕ Sfin, V < 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
    linarith
  obtain ⟨D₀, hD₀⟩ := exists_ne_zero_le_weightedIndex_logHeight_le (K := K)
    (fun a (_ : Fin m) ↦ α (sPlaceAbsValue Sinf Sfin a)) (fun _ ↦ ht) hV one_pos
  refine ⟨D₀, fun d hd ↦ ?_⟩
  obtain ⟨P, hP0, hPd, hPi, hPh⟩ := hD₀ d hd
  exact ⟨P, hP0, hPd, hPi, hPh.trans (div_mul_sum_sum_le hr (simplexVolume_nonneg _ _)
    (simplexVolume_le_one _ _) hrV (by positivity) _ (fun _ ↦ zero_le_logHeight₁ _) d)⟩

omit [NumberField F] in
/-- In one approximation class `c` of side `1 / N`, a solution `β` of Roth's inequality with
exponent `κ` has every local approximation factor at a place `a` at most `H(β) ^ (-(κ c a / N))`. -/
private theorem approxFactor_le_mulHeight₁_rpow (α : AbsoluteValue K ℝ → F) (N : ℕ) {κ : ℝ}
    {β : K} (hβ : ∏ a, approxFactor Sinf Sfin w α β a ≤ mulHeight₁ β ^ (-κ)) (a : Sinf ⊕ Sfin) :
    approxFactor Sinf Sfin w α β a ≤
      mulHeight₁ β ^ (-(κ * approxClass Sinf Sfin w α N β a / N)) := by
  refine (approxFactor_le_rpow_approxClass_div w α N β a).trans ?_
  rw [mul_div_assoc, ← neg_mul, rpow_mul (mulHeight₁_pos β).le]
  exact rpow_le_rpow (prod_nonneg fun b _ ↦ approxFactor_nonneg w α β b) hβ (by positivity)

/-- For an `(L, M)`-independent sequence `β` with `0 < L` and `2 ≤ M`, the partial degrees
`⌊D / h(β j)⌋₊` of its first `m` terms sum to at most `2 D / L`. -/
private theorem sum_floor_div_logHeight₁_le {m : ℕ} {L M D : ℝ} (hL : 0 < L) (hM : 2 ≤ M)
    (hD : 0 ≤ D) {β : ℕ → K} (hβ : IsHeightIndependent L M β) :
    ∑ j : Fin m, (⌊D / logHeight₁ (β j)⌋₊ : ℝ) ≤ 2 * D / L :=
  (Fin.sum_univ_eq_sum_range (fun k ↦ (⌊D / logHeight₁ (β k)⌋₊ : ℝ)) m).trans_le
    (sum_range_floor_div_le_two_mul_div hD hL hM hβ.le_logHeight₁_zero
      fun j _ ↦ hβ.mul_logHeight₁_le j)

/-- **Roth's lemma along a chain.** Let `β` be `(L, M)`-independent, with `σ M ≥ 2` for
`σ = (5 ε / 4) ^ 2 ^ (m - 1)`, and let `h j = h(β j) ≤ ε D` for `j < m`. If `P ≠ 0` has partial
degrees at most `d j = ⌊D / h j⌋₊` and height at most `C ∑ j, d j`, and
`L ≥ 2 σ⁻¹ (2 C + 4 m [K : ℚ])`, then the index of `P` at `(β 0, …, β (m - 1))` with the weights
`d` is at most `5 m ε / 2`. -/
private theorem weightedIndex_le_of_isHeightIndependent {m : ℕ} [NeZero m] {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε ≤ 1 / 5) {M L C : ℝ} (hM : 2 ≤ (5 * ε / 4) ^ 2 ^ (m - 1) * M)
    (hL : 2 * ((5 * ε / 4) ^ 2 ^ (m - 1))⁻¹ * (2 * C + 4 * m * finrank ℚ K) ≤ L) (hC : 0 ≤ C)
    {β : ℕ → K} (hβ : IsHeightIndependent L M β) {D : ℝ}
    (hD : ∀ i : Fin m, logHeight₁ (β i) ≤ ε * D) {P : MvPolynomial (Fin m) K} (hP : P ≠ 0)
    (hPd : ∀ j : Fin m, P.degreeOf j ≤ ⌊D / logHeight₁ (β j)⌋₊)
    (hPh : P.logHeight ≤ C * ∑ j : Fin m, (⌊D / logHeight₁ (β j)⌋₊ : ℝ)) :
    weightedIndex (fun j : Fin m ↦ ⌊D / logHeight₁ (β j)⌋₊) (fun j ↦ β j) P ≤
      ENNReal.ofReal (5 * m * ε / 2) := by
  set σ := (5 * ε / 4) ^ 2 ^ (m - 1)
  set h : ℕ → ℝ := fun k ↦ logHeight₁ (β k)
  have hσ₀ : 0 < σ := by positivity
  have hσ : σ ≤ 5 * ε / 4 :=
    pow_le_of_le_one (by positivity) (by linarith) (pow_ne_zero _ two_ne_zero)
  have hM₂ : 2 ≤ M := by nlinarith
  have hdK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hm : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (Nat.pos_of_neZero m)
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  obtain ⟨hpos, -⟩ := forall_pos_and_monotone_of_mul_le (by linarith) hL₀ hβ.le_logHeight₁_zero
    hβ.mul_logHeight₁_le
  have hD₀ : 0 < D := pos_of_mul_pos_right ((hpos ((0 : Fin m) : ℕ)).trans_le (hD 0)) hε₀.le
  have hfl (i : Fin m) := floor_div_bounds hε (hpos i) hD₀ (hD i)
  have hsum := sum_floor_div_logHeight₁_le (m := m) hL₀ hM₂ hD₀.le hβ
  have hd₀ : (⌊D / h 0⌋₊ : ℝ) ≤ D / L :=
    (Nat.floor_le (div_nonneg hD₀.le (hpos 0).le)).trans
      (div_le_div_of_nonneg_left hD₀.le hL₀ hβ.le_logHeight₁_zero)
  have hR := weightedIndex_le_of_logHeight_le (K := K) hP (fun i ↦ (hfl i).2.1) hPd hσ₀
    (by linarith) (fun i j hij ↦ by
      simp only [hij]
      exact (floor_div_lt_mul_floor_div hσ₀ hM (hpos i) (hβ.mul_logHeight₁_le i)
        (by linarith [(hfl i).1])).le)
    (fun i ↦ β i) (fun i ↦ ?_)
  · rwa [two_mul_mul_rpow_inv_two_pow hε₀.le, Fintype.card_fin] at hR
  -- `σ⁻¹ (h(P) + 4 m d 0 [K : ℚ]) ≤ σ⁻¹ (2 C + 4 m [K : ℚ]) D / L ≤ D / 2 ≤ d i h i`.
  have hd0 : (⌊D / h ((0 : Fin m) : ℕ)⌋₊ : ℝ) ≤ D / L := by simpa using hd₀
  calc σ⁻¹ * (P.logHeight + 4 * m * ⌊D / h ((0 : Fin m) : ℕ)⌋₊ * finrank ℚ K)
      ≤ σ⁻¹ * (C * (2 * D / L) + 4 * m * (D / L) * finrank ℚ K) := by
        gcongr
        exact hPh.trans (mul_le_mul_of_nonneg_left hsum hC)
    _ = σ⁻¹ * (2 * C + 4 * m * finrank ℚ K) * (D / L) := by ring
    _ ≤ L / 2 * (D / L) := by gcongr; linarith
    _ = (1 / 2) * D := by field_simp
    _ ≤ (1 - ε) * D := by gcongr; linarith
    _ ≤ _ := (hfl i).2.2.2

/-- **The key inequality along a chain in one approximation class.** Let `β` be a sequence of
solutions of Roth's inequality with exponent `κ > 0` in one approximation class of side `1 / N`,
with `H(β 0) > 1`. Let `P` have partial degrees at most `d j`, index at least `(1 / 2 - ε) m` at the
point `(α v, …, α v)` for every place `v`, and index at most `5 m ε / 2` at
`(β 0, …, β (m - 1))`. If `0 ≤ D ≤ d j h(β j)` for `j < m`, then
`(1 / 2 - 7 ε / 2) m D (1 - |S| / N) κ` is at most
`h(P) + [K : ℚ] log 2 ∑ j, d j + ∑ j, d j h(β j) + 2 C ∑ j, d j + 2 [K : ℚ] ∑ j, log (d j + 1)`,
where `C = ∑ v, mult v log (2 max (w v (α v), 1))`. -/
private theorem mul_mul_le_of_approxClass_eq
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (α : AbsoluteValue K ℝ → F) {κ ε : ℝ} (hκ : 0 < κ) (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / 7) {N : ℕ}
    (hN : 0 < N) {β : ℕ → K}
    (hβ : ∀ j, ∏ a, approxFactor Sinf Sfin w α (β j) a ≤ mulHeight₁ (β j) ^ (-κ))
    (hcl : ∀ j, approxClass Sinf Sfin w α N (β j) = approxClass Sinf Sfin w α N (β 0))
    (hH : 1 < mulHeight₁ (β 0)) {m : ℕ} {d : Fin m → ℕ} {P : MvPolynomial (Fin m) K}
    (hPd : ∀ j, P.degreeOf j ≤ d j)
    (hPi : ∀ a : Sinf ⊕ Sfin, ENNReal.ofReal ((1 / 2 - ε) * m) ≤
      weightedIndex d (fun _ ↦ α (sPlaceAbsValue Sinf Sfin a)) (P.map (algebraMap K F)))
    (hindex : weightedIndex d (fun j ↦ β j) P ≤ ENNReal.ofReal (5 * m * ε / 2)) {D : ℝ}
    (hD : 0 ≤ D) (hDβ : ∀ j : Fin m, D ≤ d j * logHeight₁ (β j)) :
    (1 / 2 - 7 * ε / 2) * m * D * ((1 - (#Sinf + #Sfin : ℝ) / N) * κ) ≤
      P.logHeight + finrank ℚ K * (∑ j, (d j : ℝ)) * log 2 + ∑ j, d j * logHeight₁ (β j) +
        2 * ((∑ a, (sPlaceWeight Sinf Sfin a : ℝ) *
          log (2 * max (w (sPlaceAbsValue Sinf Sfin a) (α (sPlaceAbsValue Sinf Sfin a))) 1)) *
            ∑ j, (d j : ℝ)) +
        2 * finrank ℚ K * ∑ j, log ((d j : ℝ) + 1) := by
  set c := approxClass Sinf Sfin w α N (β 0)
  -- (6.9): every local factor of `β j` at `a` is at most `H(β j) ^ (-(κ c a / N))`.
  have hθ (j : Fin m) (a : Sinf ⊕ Sfin) :
      approxFactor Sinf Sfin w α (β j) a ≤ mulHeight₁ (β j) ^ (-(κ * c a / N)) := by
    rw [← hcl j]
    exact approxFactor_le_mulHeight₁_rpow α N (hβ j) a
  -- (6.10): the exponents add up to more than `(1 - |S| / N) κ`.
  have hsum := one_sub_card_div_lt_sum_approxClass_div w α hN
    ((hβ 0).trans_lt (rpow_lt_one_of_one_lt_of_neg hH (neg_neg_of_pos hκ)))
  have hθsum : (1 - (#Sinf + #Sfin : ℝ) / N) * κ ≤ ∑ a, κ * c a / N := by
    simp_rw [mul_div_assoc, ← mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsum.le hκ.le
  have hkey := mul_mul_sum_le_logHeight_add_of_weightedIndex_le w hwInf hwFin (fun _ ↦ α) hPd hPi
    (s := (5 * m * ε / 2).toNNReal) hindex (θ := fun a ↦ κ * c a / N) (fun a ↦ by positivity)
    hθ hD hDβ
  rw [Real.coe_toNNReal _ (by positivity), Nat.cast_sum, ← sum_mul, mul_comm (∑ j, (d j : ℝ))]
    at hkey
  refine le_trans (le_of_eq (by ring)) (le_trans (mul_le_mul_of_nonneg_left hθsum ?_) hkey)
  exact mul_nonneg (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hD

/-- **No chain of solutions in one approximation class** (Bombieri–Gubler, Theorem 6.4.1, Steps
0–V of the proof). Let `w v` lie over `v` at every place of `Sinf` and `Sfin`, and let `|S|` be
the number of these places. Let `0 < κ`, `0 < ε ≤ 1 / 7`, `0 < N` and `0 < m` satisfy
`1 + ε < (1 / 2 - 7 ε / 2) (1 - ε) (1 - |S| / N) κ` and `[F : K] |S| exp (-6 m ε²) ≤ 1 / 2`, and
let `σ M ≥ 2` for `σ = (5 ε / 4) ^ 2 ^ (m - 1)`. Then there is `L` such that no
`(L, M)`-independent sequence of solutions `β j ∈ K` of Roth's inequality
`∏ v, min 1 (w v (β j - α v)) ^ weight ≤ H(β j) ^ (-κ)` lies in one approximation class of side
`1 / N`. -/
theorem exists_forall_not_isHeightIndependent
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (α : AbsoluteValue K ℝ → F) {κ ε : ℝ} (hκ : 0 < κ) (hε₀ : 0 < ε) (hε : ε ≤ 1 / 7) {N : ℕ}
    (hN : 0 < N)
    (hκε : 1 + ε < (1 / 2 - 7 * ε / 2) * (1 - ε) * ((1 - (#Sinf + #Sfin : ℝ) / N) * κ))
    {m : ℕ} (hm : 0 < m) (hmε : finrank K F * (#Sinf + #Sfin) * exp (-(6 * m * ε ^ 2)) ≤ 1 / 2)
    {M : ℝ} (hM : 2 ≤ (5 * ε / 4) ^ 2 ^ (m - 1) * M) :
    ∃ L : ℝ, ∀ β : ℕ → K,
      (∀ j, ∏ a, approxFactor Sinf Sfin w α (β j) a ≤ mulHeight₁ (β j) ^ (-κ)) →
      (∀ j, approxClass Sinf Sfin w α N (β j) = approxClass Sinf Sfin w α N (β 0)) →
      ¬IsHeightIndependent L M β := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨D₀, hD₀⟩ := exists_auxiliary (Sinf := Sinf) (Sfin := Sfin) α hm hε₀.le (by linarith) hmε
  set C₁ := 2 * ∑ a : Sinf ⊕ Sfin, logHeight₁ (α (sPlaceAbsValue Sinf Sfin a)) +
    finrank ℚ K * log 2 + 1
  set Cw := ∑ a : Sinf ⊕ Sfin, (sPlaceWeight Sinf Sfin a : ℝ) *
    log (2 * max (w (sPlaceAbsValue Sinf Sfin a) (α (sPlaceAbsValue Sinf Sfin a))) 1)
  have hdK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hC₁ : 0 ≤ C₁ := by positivity
  have hCw : 0 ≤ Cw := sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by
    nlinarith [le_max_right (w (sPlaceAbsValue Sinf Sfin a) (α (sPlaceAbsValue Sinf Sfin a))) 1]))
  -- `L` is large enough for Roth's lemma and makes the error terms of the key inequality small.
  set C₂ := C₁ + finrank ℚ K * log 2 + 2 * Cw + 2 * finrank ℚ K
  refine ⟨max (2 * ((5 * ε / 4) ^ 2 ^ (m - 1))⁻¹ * (2 * C₁ + 4 * m * finrank ℚ K)) (2 * C₂ / ε),
    fun β hβ hcl hind ↦ ?_⟩
  set L := max (2 * ((5 * ε / 4) ^ 2 ^ (m - 1))⁻¹ * (2 * C₁ + 4 * m * finrank ℚ K)) (2 * C₂ / ε)
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hM₂ : 2 ≤ M := by
    have hσ₁ : (5 * ε / 4) ^ 2 ^ (m - 1) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have hM₀ : 0 < M := pos_of_mul_pos_right (two_pos.trans_le hM) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hσ₁ hM₀.le]
  obtain ⟨hpos, hmono⟩ := forall_pos_and_monotone_of_mul_le (by linarith) hL₀
    hind.le_logHeight₁_zero hind.mul_logHeight₁_le
  -- The partial degrees `d j = ⌊D / h(β j)⌋₊` and the auxiliary polynomial.
  obtain ⟨D, hD₀', hD⟩ := exists_pos_forall_le_mul_and_le_floor_div hpos hmono hε₀ D₀ m
  have hfl (i : Fin m) := floor_div_bounds (by linarith) (hpos i) hD₀' (hD i i.isLt).1
  obtain ⟨P, hP0, hPd, hPi, hPh⟩ := hD₀ _ fun j ↦ (hD j j.isLt).2
  have hkey := mul_mul_le_of_approxClass_eq hwInf hwFin α hκ hε₀.le hε hN hβ hcl
    ((log_pos_iff (mulHeight₁_pos _).le).1 (by simpa [← logHeight₁_eq_log_mulHeight₁] using hpos 0))
    hPd hPi (weightedIndex_le_of_isHeightIndependent hε₀ (by linarith) hM (le_max_left _ _) hC₁
      hind (fun i ↦ (hD i i.isLt).1) hP0 hPd hPh)
    (by nlinarith) fun j ↦ (hfl j).2.2.2
  -- The error terms are at most `ε D`, against a main term above `(1 + ε) m D`.
  set sd := ∑ j : Fin m, (⌊D / logHeight₁ (β j)⌋₊ : ℝ)
  have hsd : C₂ * sd ≤ ε * D := by
    calc C₂ * sd ≤ C₂ * (2 * D / L) := mul_le_mul_of_nonneg_left
          (sum_floor_div_logHeight₁_le hL₀ hM₂ hD₀'.le hind) (by positivity)
      _ = 2 * C₂ / ε * (ε * D) / L := by field_simp
      _ ≤ L * (ε * D) / L := by gcongr; exact le_max_right _ _
      _ = ε * D := by field_simp
  have hdh : ∑ j : Fin m, (⌊D / logHeight₁ (β j)⌋₊ : ℝ) * logHeight₁ (β j) ≤ m * D := by
    simpa using sum_le_sum (s := univ) fun j _ ↦ (hfl j).2.2.1
  have hlog : ∑ j : Fin m, log ((⌊D / logHeight₁ (β j)⌋₊ : ℝ) + 1) ≤ sd :=
    sum_le_sum fun j _ ↦ (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hm₁ : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hmain := mul_lt_mul_of_pos_right hκε (by positivity : (0 : ℝ) < m * D)
  nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ K),
    mul_le_mul_of_nonneg_left hm₁ (by positivity : (0 : ℝ) ≤ ε * D)]

/-- **Roth's theorem over a number field** (Roth 1955; Ridout 1958; Lang; Bombieri–Gubler,
Theorem 6.4.1). Let `F` be a finite extension of the number field `K`, let `Sinf` and `Sfin` be
finite sets of infinite and of finite places of `K`, and at each such place `v` let `w v` be an
absolute value of `F` lying over `v` and `α v ∈ F`. For `κ > 2`, only finitely many `β ∈ K`
satisfy
`(∏ v ∈ Sinf, min 1 (w v (β - α v)) ^ mult v) * ∏ v ∈ Sfin, min 1 (w v (β - α v)) ≤ H(β) ^ (-κ)`,
with `H` the height relative to `K`. -/
theorem finite_setOf_prod_min_one_le (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val) (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (α : AbsoluteValue K ℝ → F) {κ : ℝ} (hκ : 2 < κ) :
    {β : K | (∏ v ∈ Sinf, min 1 (w v.val (algebraMap K F β - α v.val)) ^ v.mult) *
        ∏ v ∈ Sfin, min 1 (w v.val (algebraMap K F β - α v.val)) ≤ mulHeight₁ β ^ (-κ)}.Finite := by
  simp_rw [← prod_approxFactor]
  set X := {β : K | ∏ a, approxFactor Sinf Sfin w α β a ≤ mulHeight₁ β ^ (-κ)}
  -- The parameters: `ε` and `N` from `κ > 2`, then `m` and `M`.
  set s : ℝ := #Sinf + #Sfin
  set ε := (κ - 2) / (20 * κ) with hε_def
  have hκ₀ : 0 < κ := by linarith
  have hε₀ : 0 < ε := div_pos (by linarith) (by positivity)
  have hεκ : 20 * κ * ε = κ - 2 := by rw [hε_def]; field_simp
  set N := ⌈s / ε⌉₊ + 1
  have hN : 0 < N := Nat.succ_pos _
  have hsN : s / N ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have := Nat.le_ceil (s / ε)
    rw [div_le_iff₀ hε₀] at this
    push_cast [N]
    nlinarith
  set m := ⌈finrank K F * s / (3 * ε ^ 2)⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hmε : finrank K F * s * exp (-(6 * m * ε ^ 2)) ≤ 1 / 2 := by
    have h₁ : finrank K F * s / (3 * ε ^ 2) ≤ m := by
      push_cast [m]
      linarith [Nat.le_ceil (finrank K F * s / (3 * ε ^ 2))]
    rw [div_le_iff₀ (by positivity)] at h₁
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    nlinarith [add_one_le_exp (6 * m * ε ^ 2)]
  have hκε : 1 + ε < (1 / 2 - 7 * ε / 2) * (1 - ε) * ((1 - s / N) * κ) := by
    have h₁ : 1 - ε ≤ 1 - s / N := by linarith
    have hε₁ : ε ≤ 1 / 20 := by
      rw [hε_def, div_le_iff₀ (by positivity)]
      linarith
    have h₂ : 0 ≤ (1 / 2 - 7 * ε / 2) * (1 - ε) := by nlinarith
    calc 1 + ε < (1 / 2 - 7 * ε / 2) * (1 - ε) * ((1 - ε) * κ) := by nlinarith [hεκ]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hκ₀.le) h₂
  obtain ⟨L, hL⟩ := exists_forall_not_isHeightIndependent hwInf hwFin α hκ₀ hε₀ (by
    rw [hε_def, div_le_iff₀ (by positivity)]; linarith) hN hκε hm hmε
    (M := 2 / (5 * ε / 4) ^ 2 ^ (m - 1)) (by rw [mul_div_cancel₀ _ (by positivity)])
  -- An infinite set of solutions has an infinite approximation class, which contains an
  -- `(L, M)`-independent sequence.
  by_contra hX
  obtain ⟨c, hc⟩ : ∃ c, {β ∈ X | approxClass Sinf Sfin w α N β = c}.Infinite := by
    by_contra! h
    refine hX (((finite_setOf_sum_le (Sinf ⊕ Sfin) N).biUnion fun c _ ↦ h c).subset fun β hβ ↦ ?_)
    refine Set.mem_biUnion (x := approxClass Sinf Sfin w α N β) ?_ ⟨hβ, rfl⟩
    rw [Set.mem_ofPred_eq, approxClass_def]
    exact sum_profileClass_le N (approxFactor_nonneg w α β) (approxFactor_le_one w α β)
  obtain ⟨β, hβ, hind⟩ := hc.exists_isHeightIndependent L _
  exact hL β (fun j ↦ (hβ j).1) (fun j ↦ (hβ j).2.trans (hβ 0).2.symm) hind

end NumberField
