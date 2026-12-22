/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Normed.Field.NormalizedTrace.Bound

/-!
# Normalized trace bounds along cofinal towers

Normalized traces compose along algebraic field towers. A product of one-step
bounds therefore bounds the normalized trace on each stage. A cofinal family
of intermediate fields then gives the same bound on the whole extension.

In multiplicative norm bounds written as powers of a fixed base at most one,
the exponents add. Summable losses yield a uniform estimate on the normalized
trace, with a geometric-series specialization.

## References

* J. Tate, *p-divisible groups* (1967), §3.1.
* O. Brinon and B. Conrad, *CMI Summer School Notes on p-adic Hodge Theory*,
  Lemmas 14.1.3–14.1.4, pp. 237–238.
* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, Proposition 1.104.
-/

open scoped BigOperators

public section

namespace TauCeti

variable (K L : Type*) [NormedField K] [NormedField L] [NormedAlgebra K L]
  [CharZero K] [Algebra.IsAlgebraic K L]

/-- A bound for the normalized trace on a family of intermediate fields covering an algebraic
extension is a bound for the normalized trace on the whole extension. -/
theorem norm_normalizedTrace_le_of_intermediateField_cover {ι : Type*}
    (E : ι → IntermediateField K L) (hcover : ∀ x : L, ∃ i, x ∈ E i)
    (C : ℝ) (hbound : ∀ i (x : E i), ‖Algebra.normalizedTrace K (E i) x‖ ≤ C * ‖x‖)
    (x : L) : ‖Algebra.normalizedTrace K L x‖ ≤ C * ‖x‖ := by
  obtain ⟨i, hi⟩ := hcover x
  have hh := hbound i ⟨x, hi⟩
  rw [← Algebra.normalizedTrace_intermediateField K L] at hh
  simpa only [AddSubgroupClass.coe_norm] using hh

/-- One-step bounds for normalized traces through a family of intermediate fields starting at
the base multiply to give the bound through any finite number of steps. -/
theorem norm_normalizedTrace_le_prod_of_step (E : ℕ → IntermediateField K L)
    (h0 : E 0 = ⊥) (C : ℕ → ℝ)
    (hstep : ∀ n (x : L), x ∈ E (n + 1) →
      ‖Algebra.normalizedTrace (E n) L x‖ ≤ C n * ‖x‖) :
    ∀ n (x : L), x ∈ E n →
      ‖Algebra.normalizedTrace K L x‖ ≤ (∏ i ∈ Finset.range n, C i) * ‖x‖ := by
  have hC (n : ℕ) : 0 ≤ C n :=
    zero_le_one.trans (Algebra.one_le_of_norm_normalizedTrace_one_le (E n) L
      (hstep n 1 (E (n + 1)).one_mem))
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [h0] at hx
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hx
    simp
  | succ n ih =>
    intro x hx
    let y := Algebra.normalizedTrace (E n) L x
    have hy := ih (y : L) y.property
    rw [Algebra.normalizedTrace_intermediateField K L y] at hy
    rw [← Algebra.normalizedTrace_trans_apply K (E n) L x]
    calc
      ‖Algebra.normalizedTrace K (E n) y‖ ≤ (∏ i ∈ Finset.range n, C i) * ‖y‖ := by
        simpa only [AddSubgroupClass.coe_norm] using hy
      _ ≤ (∏ i ∈ Finset.range n, C i) * (C n * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hstep n x hx) (Finset.prod_nonneg fun i _ ↦ hC i)
      _ = (∏ i ∈ Finset.range (n + 1), C i) * ‖x‖ := by
        rw [Finset.prod_range_succ, mul_assoc]

/-- If the intermediate fields cover the algebraic extension and the partial products
of the step bounds are bounded, the normalized trace on the whole extension is bounded. -/
theorem norm_normalizedTrace_le_of_bounded_step_products (E : ℕ → IntermediateField K L)
    (h0 : E 0 = ⊥) (hcover : ∀ x : L, ∃ n, x ∈ E n)
    (C : ℕ → ℝ) (B : ℝ)
    (hB : ∀ n, (∏ i ∈ Finset.range n, C i) ≤ B)
    (hstep : ∀ n (x : L), x ∈ E (n + 1) →
      ‖Algebra.normalizedTrace (E n) L x‖ ≤ C n * ‖x‖)
    (x : L) : ‖Algebra.normalizedTrace K L x‖ ≤ B * ‖x‖ := by
  obtain ⟨n, hn⟩ := hcover x
  exact (norm_normalizedTrace_le_prod_of_step K L E h0 C hstep n x hn).trans
    (mul_le_mul_of_nonneg_right (hB n) (norm_nonneg x))

/-- If the partial sums of the losses in the one-step bounds `q ^ (-δ n)` are bounded above
by `B`, then the normalized trace on the whole extension is bounded by `q ^ (-B)`. -/
theorem norm_normalizedTrace_le_of_bounded_step_loss_sums (E : ℕ → IntermediateField K L)
    (h0 : E 0 = ⊥) (hcover : ∀ x : L, ∃ n, x ∈ E n)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (δ : ℕ → ℝ) (B : ℝ)
    (hB : ∀ n, (∑ i ∈ Finset.range n, δ i) ≤ B)
    (hstep : ∀ n (x : L), x ∈ E (n + 1) →
      ‖Algebra.normalizedTrace (E n) L x‖ ≤ q ^ (-δ n) * ‖x‖)
    (x : L) : ‖Algebra.normalizedTrace K L x‖ ≤ q ^ (-B) * ‖x‖ := by
  apply norm_normalizedTrace_le_of_bounded_step_products K L E h0 hcover
    (fun n ↦ q ^ (-δ n)) _ _ hstep x
  intro n
  rw [← Real.rpow_sum_of_pos hq, Finset.sum_neg_distrib]
  exact Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith [hB n])

/-- The normalized trace bound obtained by summing nonnegative step losses on a cofinal
tower. The step estimate is stated intrinsically on the successive subextension. -/
theorem norm_normalizedTrace_le_of_summable_step_losses (E : ℕ → IntermediateField K L)
    (hmono : Monotone E) (h0 : E 0 = ⊥) (hcover : ∀ x : L, ∃ n, x ∈ E n)
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (δ : ℕ → ℝ)
    (hδ : Summable δ) (hδ0 : ∀ n, 0 ≤ δ n)
    (hstep : ∀ n (x : IntermediateField.extendScalars (hmono (Nat.le_succ n))),
      ‖Algebra.normalizedTrace (E n) (IntermediateField.extendScalars (hmono (Nat.le_succ n))) x‖ ≤
        q ^ (-δ n) * ‖x‖)
    (x : L) : ‖Algebra.normalizedTrace K L x‖ ≤ q ^ (-(∑' n, δ n)) * ‖x‖ := by
  apply norm_normalizedTrace_le_of_bounded_step_loss_sums K L E h0 hcover hq hq1 δ
    (∑' n, δ n) (fun n ↦ hδ.sum_le_tsum _ (fun i _ ↦ hδ0 i)) _ x
  intro n y hy
  let z : IntermediateField.extendScalars (hmono (Nat.le_succ n)) :=
    ⟨y, (IntermediateField.mem_extendScalars (hmono (Nat.le_succ n))).mpr hy⟩
  have hh := hstep n z
  rw [← Algebra.normalizedTrace_intermediateField (E n) L z] at hh
  simpa only [AddSubgroupClass.coe_norm] using hh

/-- Geometrically decreasing losses give a uniform bound on the normalized trace, with
exponent equal to the negative sum of the geometric series. -/
theorem norm_normalizedTrace_le_of_geometric_step_losses (E : ℕ → IntermediateField K L)
    (hmono : Monotone E) (h0 : E 0 = ⊥) (hcover : ∀ x : L, ∃ n, x ∈ E n)
    {q r C : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hstep : ∀ n (x : IntermediateField.extendScalars (hmono (Nat.le_succ n))),
      ‖Algebra.normalizedTrace (E n) (IntermediateField.extendScalars (hmono (Nat.le_succ n))) x‖ ≤
        q ^ (-(C * r ^ n)) * ‖x‖)
    (x : L) : ‖Algebra.normalizedTrace K L x‖ ≤ q ^ (-(C / (1 - r))) * ‖x‖ := by
  have hsum : Summable (fun n : ℕ ↦ C * r ^ n) := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have htotal : (∑' n : ℕ, C * r ^ n) = C / (1 - r) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  rw [← htotal]
  exact norm_normalizedTrace_le_of_summable_step_losses K L E hmono h0 hcover hq hq1
    (fun n ↦ C * r ^ n) hsum (fun n ↦ mul_nonneg hC (pow_nonneg hr0 n)) hstep x

end TauCeti
