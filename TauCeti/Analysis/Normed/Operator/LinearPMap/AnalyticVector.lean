/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.LinearAlgebra.LinearPMap.Iterate
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum

/-!
# Analytic vectors of a partially defined linear map

A vector `x` of a seminormed space is an *analytic vector* of a partially defined linear map `A`
when it lies in the domain of every iterate `Aⁿ` and the series `∑ rⁿ / n! ‖Aⁿ x‖` converges for
some `r > 0`. Both conditions refer to the actual iterated domains of `A`, so an analytic vector of
an extension of `A` need not be one of `A`.

The analytic vectors form a submodule `LinearPMap.analyticVectors A`, contained in the domain of
`A` and invariant under `A`. It contains every eigenvector. The convergence condition is equivalent
to a factorial bound `‖Aⁿ x‖ ≤ C Rⁿ n!`.

## Main declarations

* `LinearPMap.IsAnalyticVector`: analytic vectors.
* `LinearPMap.isAnalyticVector_iff_exists_seq`: analyticity in terms of the orbit of the vector.
* `LinearPMap.isAnalyticVector_iff_exists_norm_le`: analyticity as a factorial bound.
* `LinearPMap.analyticVectors`: the submodule of analytic vectors.
* `LinearPMap.IsAnalyticVector.apply`: `A` maps analytic vectors to analytic vectors.
* `LinearPMap.isAnalyticVector_of_apply_eq_smul`: eigenvectors are analytic.
* `LinearPMap.IsAnalyticVector.domRestrict`: analytic vectors in an invariant submodule are
  analytic for the restriction to it.
* `Summable.pow_div_factorial_mul_comp_add`: shifting the coefficients of a convergent exponential
  series keeps convergence at every smaller radius.

## References

* E. Nelson, *Analytic vectors*, Annals of Mathematics 70 (1959), 572–615.
* M. Flato, J. Simon, H. Snellman, D. Sternheimer, *Simple facts about analytic vectors and
  integrability*, Annales scientifiques de l'École Normale Supérieure (4) 5 (1972), 423–434.
-/

public section

noncomputable section

open scoped Nat

/-- One term of the binomial expansion of `(s + d) ^ (m + k)`, divided by factorials. -/
private theorem pow_div_factorial_le {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (m k : ℕ) :
    s ^ m / m ! ≤ k ! / d ^ k * ((s + d) ^ (m + k) / (m + k)!) := by
  have hterm : s ^ m * d ^ k * ((m + k).choose m : ℝ) ≤ (s + d) ^ (m + k) := by
    have h := Finset.single_le_sum
      (f := fun i ↦ s ^ i * d ^ (m + k - i) * ((m + k).choose i : ℝ))
      (s := Finset.range (m + k + 1)) (fun i _ ↦ by positivity)
      (Finset.mem_range.2 (by lia : m < m + k + 1))
    rw [add_pow]
    simpa only [Nat.add_sub_cancel_left] using h
  have hchoose : ((m + k).choose m : ℝ) * m ! * k ! = (m + k)! := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m k
  have hC : ((m + k).choose m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right m k)).ne'
  have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hd' : d ^ k ≠ 0 := pow_ne_zero _ hd.ne'
  calc s ^ m / m !
      = k ! / d ^ k * (s ^ m * d ^ k * ((m + k).choose m : ℝ) / (m + k)!) := by
        rw [← hchoose]
        field_simp
    _ ≤ k ! / d ^ k * ((s + d) ^ (m + k) / (m + k)!) := by gcongr

/-- If `∑ rⁿ / n! aₙ` converges, then `∑ sⁿ / n! aₙ₊ₖ` converges for `|s| < r` and every `k`. -/
theorem Summable.pow_div_factorial_mul_comp_add {a : ℕ → ℝ} {r s : ℝ}
    (h : Summable fun n ↦ r ^ n / n ! * a n) (hsr : |s| < r) (k : ℕ) :
    Summable fun n ↦ s ^ n / n ! * a (n + k) := by
  have hr : 0 ≤ r := (abs_nonneg s).trans hsr.le
  refine Summable.of_norm_bounded
    (((summable_nat_add_iff k).2 h.abs).mul_left (k ! / (r - |s|) ^ k)) fun n ↦ ?_
  have hle := pow_div_factorial_le (abs_nonneg s) (sub_pos.2 hsr) n k
  rw [show |s| + (r - |s|) = r by ring] at hle
  have hcoeff : 0 ≤ r ^ (n + k) / (n + k)! := by positivity
  calc ‖s ^ n / n ! * a (n + k)‖
      = |s| ^ n / n ! * |a (n + k)| := by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    _ ≤ k ! / (r - |s|) ^ k * (r ^ (n + k) / (n + k)!) * |a (n + k)| :=
        mul_le_mul_of_nonneg_right hle (abs_nonneg _)
    _ = k ! / (r - |s|) ^ k * |r ^ (n + k) / (n + k)! * a (n + k)| := by
        rw [abs_mul, abs_of_nonneg hcoeff, mul_assoc]

namespace LinearPMap

variable {𝕜 E : Type*} [SeminormedAddCommGroup E]

section Ring

variable [Ring 𝕜] [Module 𝕜 E] {A B : E →ₗ.[𝕜] E} {x y : E}

/-- A vector `x` is an *analytic vector* of a partially defined linear map `A` when `x` lies in the
domain of every iterate `Aⁿ` and `∑ rⁿ / n! ‖Aⁿ x‖` converges for some `r > 0`. -/
def IsAnalyticVector (A : E →ₗ.[𝕜] E) (x : E) : Prop :=
  ∃ hx : ∀ n, x ∈ (A.iterate n).domain, ∃ r : ℝ, 0 < r ∧
    Summable fun n : ℕ ↦ r ^ n / n ! * ‖A.iterate n ⟨x, hx n⟩‖

/-- The definition of analytic vectors, unfolded. -/
theorem isAnalyticVector_iff :
    A.IsAnalyticVector x ↔ ∃ hx : ∀ n, x ∈ (A.iterate n).domain, ∃ r : ℝ, 0 < r ∧
      Summable fun n : ℕ ↦ r ^ n / n ! * ‖A.iterate n ⟨x, hx n⟩‖ :=
  Iff.rfl

/-- A vector is analytic for `A` exactly when it starts a sequence `v`, each term of which is the
image under `A` of the preceding one, with `∑ rⁿ / n! ‖v n‖` convergent for some `r > 0`. -/
theorem isAnalyticVector_iff_exists_seq :
    A.IsAnalyticVector x ↔ ∃ v : ℕ → E, v 0 = x ∧ (∀ n, (v n, v (n + 1)) ∈ A.graph) ∧
      ∃ r : ℝ, 0 < r ∧ Summable fun n : ℕ ↦ r ^ n / n ! * ‖v n‖ := by
  constructor
  · rintro ⟨hx, r, hr, hs⟩
    refine ⟨fun n ↦ A.iterate n ⟨x, hx n⟩, ?_,
      fun n ↦ iterate_apply_mem_graph (hx n) (hx (n + 1)), r, hr, hs⟩
    exact (mem_graph_iterate_zero_iff.1 ((A.iterate 0).mem_graph ⟨x, hx 0⟩)).symm
  · rintro ⟨v, rfl, hv, r, hr, hs⟩
    have hmem (n : ℕ) := mem_graph_iterate_of_forall_mem_graph hv n
    have hdom (n : ℕ) : v 0 ∈ (A.iterate n).domain := mem_domain_of_mem_graph (hmem n)
    have heq (n : ℕ) : v n = A.iterate n ⟨v 0, hdom n⟩ := (image_iff (hdom n)).2 (hmem n)
    refine ⟨hdom, r, hr, ?_⟩
    have hfun : (fun n : ℕ ↦ r ^ n / n ! * ‖A.iterate n ⟨v 0, hdom n⟩‖) =
        fun n : ℕ ↦ r ^ n / n ! * ‖v n‖ := funext fun n ↦ by rw [← heq n]
    rwa [hfun]

/-- An analytic vector lies in every iterated domain. -/
theorem IsAnalyticVector.mem_domainPow (h : A.IsAnalyticVector x) (n : ℕ) :
    x ∈ A.domainPow n := by
  obtain ⟨hx, -⟩ := h
  rw [← domain_iterate]
  exact hx n

/-- An analytic vector lies in the domain. -/
theorem IsAnalyticVector.mem_domain (h : A.IsAnalyticVector x) : x ∈ A.domain := by
  rw [← domainPow_one]
  exact h.mem_domainPow 1

/-- **Factorial bounds.** A vector is analytic for `A` exactly when it lies in the domain of every
iterate and `‖Aⁿ x‖ ≤ C Rⁿ n!` for some constants `C` and `R`. -/
theorem isAnalyticVector_iff_exists_norm_le :
    A.IsAnalyticVector x ↔ ∃ hx : ∀ n, x ∈ (A.iterate n).domain, ∃ C R : ℝ, ∀ n : ℕ,
      ‖A.iterate n ⟨x, hx n⟩‖ ≤ C * R ^ n * n ! := by
  constructor
  · rintro ⟨hx, r, hr, hs⟩
    refine ⟨hx, ∑' n : ℕ, r ^ n / n ! * ‖A.iterate n ⟨x, hx n⟩‖, r⁻¹, fun n ↦ ?_⟩
    have hle := hs.le_tsum n fun m _ ↦ by positivity
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have hone : r ^ n / n ! * (r⁻¹ ^ n * n !) = 1 := by
      rw [inv_pow]
      field_simp
    calc ‖A.iterate n ⟨x, hx n⟩‖
        = r ^ n / n ! * ‖A.iterate n ⟨x, hx n⟩‖ * (r⁻¹ ^ n * n !) := by
          rw [mul_right_comm, hone, one_mul]
      _ ≤ (∑' m : ℕ, r ^ m / m ! * ‖A.iterate m ⟨x, hx m⟩‖) * (r⁻¹ ^ n * n !) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = _ := by rw [mul_assoc]
  · rintro ⟨hx, C, R, hCR⟩
    have hR : 0 < |R| + 1 := by positivity
    refine ⟨hx, (|R| + 1)⁻¹, inv_pos.2 hR, ?_⟩
    -- The terms are dominated by a geometric series with ratio `|R| / (|R| + 1) < 1`.
    have hratio : (|R| + 1)⁻¹ * |R| < 1 := by
      rw [inv_mul_lt_iff₀ hR, mul_one]
      exact lt_add_one _
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hratio).mul_left |C|)
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have hbound : ‖A.iterate n ⟨x, hx n⟩‖ ≤ |C| * |R| ^ n * n ! := by
      refine (hCR n).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
      rw [← abs_pow, ← abs_mul]
      exact le_abs_self _
    calc (|R| + 1)⁻¹ ^ n / n ! * ‖A.iterate n ⟨x, hx n⟩‖
        ≤ (|R| + 1)⁻¹ ^ n / n ! * (|C| * |R| ^ n * n !) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (|R| + 1)⁻¹ ^ n * (|C| * |R| ^ n) * ((n ! : ℝ) / n !) := by ring
      _ = |C| * ((|R| + 1)⁻¹ * |R|) ^ n := by rw [div_self hfac, mul_pow]; ring

/-- Zero is an analytic vector. -/
theorem isAnalyticVector_zero (A : E →ₗ.[𝕜] E) : A.IsAnalyticVector 0 :=
  isAnalyticVector_iff_exists_seq.2 ⟨fun _ ↦ 0, rfl, fun _ ↦ A.graph.zero_mem, 1, one_pos, by
    simpa only [norm_zero, mul_zero] using summable_zero⟩

/-- Sums of analytic vectors are analytic. -/
theorem IsAnalyticVector.add (hx : A.IsAnalyticVector x) (hy : A.IsAnalyticVector y) :
    A.IsAnalyticVector (x + y) := by
  obtain ⟨v, rfl, hv, r, hr, hvs⟩ := isAnalyticVector_iff_exists_seq.1 hx
  obtain ⟨w, rfl, hw, s, hs, hws⟩ := isAnalyticVector_iff_exists_seq.1 hy
  refine isAnalyticVector_iff_exists_seq.2 ⟨fun n ↦ v n + w n, rfl,
    fun n ↦ A.graph.add_mem (hv n) (hw n), min r s, lt_min hr hs, ?_⟩
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hvs.add hws)
  calc min r s ^ n / n ! * ‖v n + w n‖
      ≤ min r s ^ n / n ! * (‖v n‖ + ‖w n‖) := by
        gcongr
        exact norm_add_le _ _
    _ = min r s ^ n / n ! * ‖v n‖ + min r s ^ n / n ! * ‖w n‖ := mul_add _ _ _
    _ ≤ r ^ n / n ! * ‖v n‖ + s ^ n / n ! * ‖w n‖ := by
        gcongr
        · exact min_le_left _ _
        · exact min_le_right _ _

/-- `A` maps an analytic vector to an analytic vector. -/
theorem IsAnalyticVector.apply {x : A.domain} (h : A.IsAnalyticVector x) :
    A.IsAnalyticVector (A x) := by
  obtain ⟨v, hvx, hv, r, hr, hvs⟩ := isAnalyticVector_iff_exists_seq.1 h
  refine isAnalyticVector_iff_exists_seq.2 ⟨fun n ↦ v (n + 1), ?_, fun n ↦ hv (n + 1), r / 2,
    half_pos hr, hvs.pow_div_factorial_mul_comp_add
      ((abs_of_pos (half_pos hr)).trans_lt (half_lt_self hr)) 1⟩
  exact A.mem_graph_snd_inj (hv 0) (A.mem_graph x) hvx

/-- An analytic vector of `A` is an analytic vector of every extension of `A`. -/
theorem IsAnalyticVector.of_le (h : A.IsAnalyticVector x) (hAB : A ≤ B) :
    B.IsAnalyticVector x := by
  obtain ⟨v, hvx, hv, hvs⟩ := isAnalyticVector_iff_exists_seq.1 h
  exact isAnalyticVector_iff_exists_seq.2 ⟨v, hvx, fun n ↦ le_graph_of_le hAB (hv n), hvs⟩

/-- An analytic vector of `A` lying in an invariant submodule `D` is an analytic vector of the
restriction of `A` to `D`. -/
theorem IsAnalyticVector.domRestrict {D : Submodule 𝕜 E} (h : A.IsAnalyticVector x)
    (hD : A.IsInvariant D) (hx : x ∈ D) : (A.domRestrict D).IsAnalyticVector x := by
  obtain ⟨v, rfl, hv, hvs⟩ := isAnalyticVector_iff_exists_seq.1 h
  have hdom (n : ℕ) : v n ∈ A.domain := mem_domain_of_mem_graph (hv n)
  have heq (n : ℕ) : v (n + 1) = A ⟨v n, hdom n⟩ := (image_iff (hdom n)).2 (hv n)
  have hmem (n : ℕ) : v n ∈ D := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [heq n]
      exact hD.apply_mem ⟨v n, hdom n⟩ ih
  refine isAnalyticVector_iff_exists_seq.2 ⟨v, rfl, fun n ↦ ?_, hvs⟩
  refine (mem_graph_iff _).2 ⟨⟨v n, hmem n, hdom n⟩, rfl, ?_⟩
  exact (domRestrict_apply (x := ⟨v n, hmem n, hdom n⟩) (y := ⟨v n, hdom n⟩) rfl).trans
    (heq n).symm

end Ring

section SeminormedRing

variable [SeminormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {A : E →ₗ.[𝕜] E} {x : E}

/-- Scalar multiples of analytic vectors are analytic. -/
theorem IsAnalyticVector.const_smul (h : A.IsAnalyticVector x) (c : 𝕜) :
    A.IsAnalyticVector (c • x) := by
  obtain ⟨v, rfl, hv, r, hr, hvs⟩ := isAnalyticVector_iff_exists_seq.1 h
  refine isAnalyticVector_iff_exists_seq.2 ⟨fun n ↦ c • v n, rfl,
    fun n ↦ A.graph.smul_mem c (hv n), r, hr, ?_⟩
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hvs.mul_left ‖c‖)
  calc r ^ n / n ! * ‖c • v n‖ ≤ r ^ n / n ! * (‖c‖ * ‖v n‖) :=
        mul_le_mul_of_nonneg_left (norm_smul_le _ _) (by positivity)
    _ = ‖c‖ * (r ^ n / n ! * ‖v n‖) := by ring

/-- An eigenvector is an analytic vector. -/
theorem isAnalyticVector_of_apply_eq_smul {x : A.domain} {c : 𝕜} (h : A x = c • (x : E)) :
    A.IsAnalyticVector x := by
  refine isAnalyticVector_iff_exists_seq.2 ⟨fun n ↦ c ^ n • (x : E), ?_, fun n ↦ ?_, 1, one_pos, ?_⟩
  · simp only [pow_zero, one_smul]
  · refine A.mem_graph_iff.2 ⟨c ^ n • x, rfl, ?_⟩
    simp only [LinearPMap.map_smul, h, smul_smul, pow_succ]
  · have hnorm (n : ℕ) : ‖c ^ n • (x : E)‖ ≤ ‖c‖ ^ n * ‖(x : E)‖ := by
      induction n with
      | zero => simp only [pow_zero, one_smul, one_mul, le_refl]
      | succ n ih =>
        rw [pow_succ', mul_smul, pow_succ', mul_assoc]
        exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial ‖c‖).mul_right ‖(x : E)‖)
    calc (1 : ℝ) ^ n / n ! * ‖c ^ n • (x : E)‖
        ≤ (1 : ℝ) ^ n / n ! * (‖c‖ ^ n * ‖(x : E)‖) :=
          mul_le_mul_of_nonneg_left (hnorm n) (by positivity)
      _ = ‖c‖ ^ n / n ! * ‖(x : E)‖ := by rw [one_pow]; ring

variable (A) in
/-- The submodule of analytic vectors of a partially defined linear map. -/
def analyticVectors : Submodule 𝕜 E where
  carrier := {x | A.IsAnalyticVector x}
  zero_mem' := A.isAnalyticVector_zero
  add_mem' := IsAnalyticVector.add
  smul_mem' c _ h := h.const_smul c

/-- Membership in the submodule of analytic vectors. -/
@[simp]
theorem mem_analyticVectors : x ∈ A.analyticVectors ↔ A.IsAnalyticVector x :=
  Iff.rfl

variable (A) in
/-- Analytic vectors lie in the domain. -/
theorem analyticVectors_le_domain : A.analyticVectors ≤ A.domain :=
  fun _ hx ↦ (mem_analyticVectors.1 hx).mem_domain

variable (A) in
/-- The submodule of analytic vectors is invariant. -/
theorem isInvariant_analyticVectors : A.IsInvariant A.analyticVectors :=
  isInvariant_iff.2 fun _ hx ↦ mem_analyticVectors.2 (mem_analyticVectors.1 hx).apply

end SeminormedRing

end LinearPMap
