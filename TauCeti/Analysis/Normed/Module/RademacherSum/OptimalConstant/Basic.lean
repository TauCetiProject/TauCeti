/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive
import TauCeti.Probability.Distributions.Rademacher.Moment
import Mathlib.Analysis.Normed.Module.Shrink
import Mathlib.Topology.Order.Monotone

/-!
# Optimal universal Rademacher moment constants

`bestSignConstant q p` is the least nonnegative multiplier comparing the `q`-th moment
of every finite real Rademacher sum with its `p`-th moment. It is defined using
finite-dimensional real spaces in the smallest universe. Passing to the span of a finite
family shows that these tests give the same estimate in every real seminormed space, in any
universe.

For positive exponents the infimum is attained and is bounded above by `kahaneConst p q`, and for
`1 < p ≤ q` by the hypercontractive constant `√((q - 1) / (p - 1))`.
A single nonzero coefficient gives the lower bound one. Consequently the optimal constant
is exactly one when `q ≤ p`. The finite-dimensional characterization permits sharp upper
bounds and examples approaching a sharp lower bound to be combined without choosing an
ambient Banach space. Two equal coefficients give the additional lower bound
`2 ^ (1 / p - 1 / q) ≤ bestSignConstant q p`, the extremal test for sharp low-exponent
comparisons. Conversely, logarithmic convexity of the moments bounds every constant with
`0 < p ≤ s < r` and `p ≤ q ≤ r` by a power of `bestSignConstant r s`; for `s = 1` and `r = 2`
this is `bestSignConstant q p ≤ bestSignConstant 2 1 ^ (2 * (1 / p - 1 / q))`. By the theorem of
Latała and Oleszkiewicz, `bestSignConstant 2 1 = √2`, so the low-exponent constants for
`0 < p ≤ 1` and `p ≤ q ≤ 2` are exactly `2 ^ (1 / p - 1 / q)`. This is
`TauCeti.bestSignConstant_eq_two_rpow`, proved with the sharp first-to-second comparison.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.2 and Notes to §6.2, pp. 18–26 and 48–49.
* R. Latała and K. Oleszkiewicz, *On the best constant in the Khinchin–Kahane inequality*,
  Studia Math. 109 (1994), 101–104.
-/

public noncomputable section

open scoped NNReal

namespace TauCeti

/-- The least universal multiplier from the `p`-th to the `q`-th Rademacher moment.
The output exponent is the first argument. Finite-dimensional real spaces suffice to test
all finite families. Its interpretation as an attained least constant requires `p, q > 0`. -/
def bestSignConstant (q p : ℝ) : ℝ≥0 :=
  sInf {C : ℝ≥0 | ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) (x : Fin n → E),
    rademacherMoment q x ≤ C * rademacherMoment p x}

/-- The finite-dimensional tests defining the optimal universal sign constant. -/
theorem bestSignConstant_def (q p : ℝ) :
    bestSignConstant q p =
      sInf {C : ℝ≥0 | ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] (n : ℕ) (x : Fin n → E),
        rademacherMoment q x ≤ C * rademacherMoment p x} := (rfl)

private theorem signConstant_tests_nonempty {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    {C : ℝ≥0 | ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (n : ℕ) (x : Fin n → E),
      rademacherMoment q x ≤ C * rademacherMoment p x}.Nonempty :=
  ⟨kahaneConst p q, fun _ _ _ _ _ x ↦ rademacherMoment_le_kahaneConst_mul hp hq x⟩

private theorem signConstant_tests_closed (p q : ℝ) :
    IsClosed {C : ℝ≥0 | ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (n : ℕ) (x : Fin n → E),
      rademacherMoment q x ≤ C * rademacherMoment p x} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun E ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_iInter fun n ↦ isClosed_iInter fun x ↦ ?_
  exact isClosed_le continuous_const
    ((NNReal.continuous_coe : Continuous fun C : ℝ≥0 ↦ (C : ℝ)).mul continuous_const)

private theorem signConstant_attained
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (x : Fin n → E) :
    rademacherMoment q x ≤ bestSignConstant q p * rademacherMoment p x := by
  exact (signConstant_tests_closed p q).csInf_mem
    (signConstant_tests_nonempty hp hq) (OrderBot.bddBelow _) E n x

/-- The same optimal constant controls finite sums in every real seminormed space, regardless
of completeness, dimension, or universe. -/
theorem rademacherMoment_le_bestSignConstant_mul
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : ι → E) :
    rademacherMoment q x ≤ bestSignConstant q p * rademacherMoment p x := by
  let π := SeparationQuotient.mkCLM ℝ E
  let z (i : ι) := π (x i)
  have hquot (r : ℝ) (hr : 0 < r) : rademacherMoment r x = rademacherMoment r z := by
    apply le_antisymm
    · simpa only [one_mul] using rademacherMoment_le_mul_map hr π
        (K := 1) (fun v ↦ by simp [π]) x
    · simpa only [one_mul] using rademacherMoment_map_le hr π
        (M := 1) (fun v ↦ by simp [π]) x
  let V := Submodule.span ℝ (Set.range z)
  let : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range z)
  let : Small.{0} V := small_of_injective (Module.finBasis ℝ V).repr.injective
  let e : Shrink.{0} V ≃ₗ[ℝ] V := Shrink.linearEquiv ℝ V
  let y (i : ι) : Shrink.{0} V := e.symm ⟨z i, Submodule.subset_span (Set.mem_range_self i)⟩
  let f : Shrink.{0} V →ₗ[ℝ] SeparationQuotient E := V.subtype.comp e.toLinearMap
  have hnorm (v : Shrink.{0} V) : ‖f v‖ = ‖v‖ := by
    -- Shrink and the submodule carry the norms induced by these exact coercions.
    rfl
  have hfy : (fun i ↦ f (y i)) = z := by
    funext i
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hmoment (r : ℝ) (hr : 0 < r) : rademacherMoment r z = rademacherMoment r y := by
    apply le_antisymm
    · simpa only [one_mul, hfy] using rademacherMoment_map_le hr f
        (M := 1) (fun v ↦ by simp [hnorm]) y
    · simpa only [one_mul, hfy] using rademacherMoment_le_mul_map hr f
        (K := 1) (fun v ↦ by simp [hnorm]) y
  have h := signConstant_attained hp hq
    (Shrink.{0} V) (Fintype.card ι) (y ∘ (Fintype.equivFin ι).symm)
  rw [rademacherMoment_comp_equiv, rademacherMoment_comp_equiv] at h
  rwa [hquot p hp, hquot q hq, hmoment p hp, hmoment q hq]

/-- A nonnegative number bounds the optimal sign constant exactly when it bounds all
finite-dimensional real tests. For positive exponents, equality with the infimum is allowed. -/
theorem bestSignConstant_le_iff {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {C : ℝ≥0} :
    bestSignConstant q p ≤ C ↔
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] (n : ℕ) (x : Fin n → E),
        rademacherMoment q x ≤ C * rademacherMoment p x := by
  constructor
  · intro hC E _ _ _ n x
    exact (rademacherMoment_le_bestSignConstant_mul hp hq x).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (rademacherMoment_nonneg p x))
  · intro hC
    exact csInf_le (OrderBot.bddBelow _) hC

/-- The optimal universal Rademacher constant is at most the explicit Kahane constant. -/
theorem bestSignConstant_le_kahaneConst {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    bestSignConstant q p ≤ kahaneConst p q :=
  (bestSignConstant_le_iff hp hq).2
    (fun _ _ _ _ _ x ↦ rademacherMoment_le_kahaneConst_mul hp hq x)

/-- For `1 < p ≤ q` the optimal universal sign constant is at most the hypercontractive constant
`√((q - 1) / (p - 1))`. -/
theorem bestSignConstant_le_sqrt {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    (bestSignConstant q p : ℝ) ≤ √((q - 1) / (p - 1)) := by
  have h := (bestSignConstant_le_iff (zero_lt_one.trans hp) (by linarith)
    (C := Real.toNNReal √((q - 1) / (p - 1)))).2 fun _ _ _ _ _ x ↦ by
      simpa [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using rademacherMoment_le_sqrt_mul hp hpq x
  exact (NNReal.coe_le_coe.2 h).trans_eq (Real.coe_toNNReal _ (Real.sqrt_nonneg _))

/-- A single nonzero coefficient forces every optimal universal moment constant to be at
least one. -/
theorem one_le_bestSignConstant {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    1 ≤ bestSignConstant q p := by
  have h := rademacherMoment_le_bestSignConstant_mul hp hq
    (fun _ : Fin 1 ↦ (1 : ℝ))
  simpa [rademacherMoment_unique hp.ne', rademacherMoment_unique hq.ne'] using h

/-- The two-equal-coefficient lower bound for the optimal universal sign constant.
Two equal coefficients of positive norm attain this ratio at every pair of positive exponents. -/
theorem two_rpow_one_div_sub_one_div_le_bestSignConstant {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (2 : ℝ) ^ (1 / p - 1 / q) ≤ bestSignConstant q p :=
  two_rpow_one_div_sub_one_div_le_of_rademacherMoment_le_mul (E := ℝ) hp.ne' hq.ne'
    (fun x ↦ rademacherMoment_le_bestSignConstant_mul hp hq (fun _ : Fin 2 ↦ x))

/-- When the output exponent is no larger than the input exponent, the optimal universal
sign constant is one. -/
@[simp] theorem bestSignConstant_of_le {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    bestSignConstant q p = 1 := by
  apply le_antisymm
  · apply (bestSignConstant_le_iff (hq.trans_le hqp) hq).2
    intro E _ _ _ n x
    simpa using rademacherMoment_mono_exponent hq hqp x
  · exact one_le_bestSignConstant (hq.trans_le hqp) hq

/-- **Extrapolation of optimal sign constants.** For `0 < p ≤ s < r` and `p ≤ q ≤ r`, the optimal
universal constant from the `p`-th to the `q`-th Rademacher moment is at most
`bestSignConstant r s ^ ((1 / p - 1 / q) / (1 / s - 1 / r))`. -/
theorem bestSignConstant_le_bestSignConstant_rpow {p q s r : ℝ} (hp : 0 < p) (hps : p ≤ s)
    (hsr : s < r) (hpq : p ≤ q) (hqr : q ≤ r) :
    (bestSignConstant q p : ℝ) ≤
      (bestSignConstant r s : ℝ) ^ ((1 / p - 1 / q) / (1 / s - 1 / r)) := by
  have hs : 0 < s := hp.trans_le hps
  rw [← NNReal.coe_rpow, NNReal.coe_le_coe, bestSignConstant_le_iff hp (hp.trans_le hpq)]
  intro E _ _ _ n x
  rw [NNReal.coe_rpow]
  exact rademacherMoment_le_rpow_mul_of_rademacherMoment_le_mul hp hps hsr hpq hqr
    (rademacherMoment_le_bestSignConstant_mul hs (hs.trans hsr) x)

end TauCeti
