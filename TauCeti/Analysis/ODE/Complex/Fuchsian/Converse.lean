/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# Regular singularities of equations in partial fractions

Consider the coefficients
`f(z) = ∑ c ∈ S, A c / (z - c)` and
`g(z) = ∑ c ∈ S, (B c / (z - c)² + C c / (z - c))`.
At every finite pole `c`, the functions `(z - c) f(z)` and `(z - c)² g(z)` extend
analytically with values `A c` and `B c`. Thus the indicial polynomial is
`X(X - 1) + A c * X + B c`.

If `∑ c ∈ S, C c = 0`, infinity is also at worst a regular singular point.
In the coordinate `t = 1/z`, the equation has coefficients
`2/t - f(1/t)/t²` and `g(1/t)/t⁴`. Their regularizations extend analytically
at zero with values `2 - ∑ c ∈ S, A c` and `∑ c ∈ S, (B c + c * C c)`.
In particular, its indicial polynomial is
`X(X + 1) - (∑ c ∈ S, A c) * X + ∑ c ∈ S, (B c + c * C c)`.
These analytic extensions prove the converse of Fuchs' partial-fraction theorem;
some of the possible singularities can be removable.

The extensions and their values are provided by
`TauCeti.exists_analyticAt_fuchsian_regularization` at finite points and
`TauCeti.exists_analyticAt_fuchsian_regularization_infty` at infinity.

## References

* Y. Haraoka, *Linear Differential Equations in the Complex Domain*, Springer, 2020,
  Theorems 4.3 and 7.1.
* K. Iwasaki, H. Kimura, S. Shimomura and M. Yoshida, *From Gauss to Painlevé*,
  Vieweg, 1991, Chapter 1, Propositions 4.2–4.3.
-/

open Filter
open scoped Topology

public section

namespace TauCeti

/-- At a finite pole, the scaled coefficients of an equation in partial fractions have
analytic extensions. Their values give the coefficients of the indicial polynomial
`X(X - 1) + A c * X + B c`. No condition on the sum of the simple-pole coefficients
of `g` is needed at finite points. -/
theorem exists_analyticAt_fuchsian_regularization (S : Finset ℂ) (A B C : ℂ → ℂ)
    {c : ℂ} (hc : c ∈ S) :
    ∃ F G : ℂ → ℂ, AnalyticAt ℂ F c ∧ AnalyticAt ℂ G c ∧ F c = A c ∧ G c = B c ∧
      (fun z ↦ (z - c) * ∑ d ∈ S, A d / (z - d)) =ᶠ[𝓝[≠] c] F ∧
      (fun z ↦ (z - c) ^ 2 * ∑ d ∈ S, (B d / (z - d) ^ 2 + C d / (z - d)))
        =ᶠ[𝓝[≠] c] G := by
  classical
  let F : ℂ → ℂ := fun z ↦ A c + (z - c) * ∑ d ∈ S.erase c, A d / (z - d)
  let G : ℂ → ℂ := fun z ↦ B c + (z - c) * C c +
    (z - c) ^ 2 * ∑ d ∈ S.erase c, (B d / (z - d) ^ 2 + C d / (z - d))
  have hA : AnalyticAt ℂ (fun z ↦ ∑ d ∈ S.erase c, A d / (z - d)) c := by
    refine (S.erase c).analyticAt_fun_sum fun d hd ↦ ?_
    have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - d) c := by fun_prop
    exact analyticAt_const.div hsub
      (sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm)
  have hBC : AnalyticAt ℂ
      (fun z ↦ ∑ d ∈ S.erase c, (B d / (z - d) ^ 2 + C d / (z - d))) c := by
    refine (S.erase c).analyticAt_fun_sum fun d hd ↦ ?_
    have hcd := sub_ne_zero.mpr (Finset.ne_of_mem_erase hd).symm
    have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - d) c := by fun_prop
    exact (analyticAt_const.div (hsub.pow 2)
      (pow_ne_zero 2 hcd)).add (analyticAt_const.div
        hsub hcd)
  have hsub : AnalyticAt ℂ (fun z : ℂ ↦ z - c) c := by fun_prop
  refine ⟨F, G, analyticAt_const.add (hsub.mul hA),
    (analyticAt_const.add (hsub.mul analyticAt_const)).add
      ((hsub.pow 2).mul hBC), by simp [F], by simp [G], ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [← Finset.add_sum_erase S _ hc, mul_add,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [← Finset.add_sum_erase S _ hc, mul_add, mul_add,
      mul_div_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hz))]
    dsimp only [G]
    field_simp

/-- The regularized coefficients after `z = 1/t` extend analytically at zero if the
simple-pole coefficients of `g` sum to zero. Their values determine the exponents at
infinity, in the convention that solutions behave like `z ^ (-ρ)`. -/
theorem exists_analyticAt_fuchsian_regularization_infty (S : Finset ℂ) (A B C : ℂ → ℂ)
    (hC : ∑ c ∈ S, C c = 0) :
    ∃ F G : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ AnalyticAt ℂ G 0 ∧
      F 0 = 2 - ∑ c ∈ S, A c ∧ G 0 = ∑ c ∈ S, (B c + c * C c) ∧
      (fun t ↦ t * (2 / t - (∑ c ∈ S, A c / (t⁻¹ - c)) / t ^ 2))
        =ᶠ[𝓝[≠] 0] F ∧
      (fun t ↦ t ^ 2 * ((∑ c ∈ S, (B c / (t⁻¹ - c) ^ 2 + C c / (t⁻¹ - c))) / t ^ 4))
        =ᶠ[𝓝[≠] 0] G := by
  classical
  let F : ℂ → ℂ := fun t ↦ 2 - ∑ c ∈ S, A c / (1 - c * t)
  let G : ℂ → ℂ := fun t ↦ ∑ c ∈ S,
    (B c / (1 - c * t) ^ 2 + c * C c / (1 - c * t))
  have hden (c : ℂ) : AnalyticAt ℂ (fun t ↦ 1 - c * t) 0 :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hF : AnalyticAt ℂ F 0 := analyticAt_const.sub
    (S.analyticAt_fun_sum fun c _ ↦ analyticAt_const.div (hden c) (by simp))
  have hG : AnalyticAt ℂ G 0 := S.analyticAt_fun_sum fun c _ ↦
    (analyticAt_const.div ((hden c).pow 2) (by simp)).add
      (analyticAt_const.div (hden c) (by simp))
  have hne : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ c ∈ S, 1 - c * t ≠ 0 := by
    apply (eventually_all_finset S).mpr
    intro c _
    exact ((hden c).continuousAt.eventually_ne (by simp)).filter_mono nhdsWithin_le_nhds
  refine ⟨F, G, hF, hG, by simp [F], by simp [G], ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    have hinv (c : ℂ) : t⁻¹ - c = (1 - c * t) / t := by
      field_simp
    have hterm (c : ℂ) :
        t * (A c / (t⁻¹ - c) / t ^ 2) = A c / (1 - c * t) := by
      rw [hinv c]
      field_simp
    simp only [F, mul_sub, Finset.sum_div, Finset.mul_sum]
    rw [mul_div_cancel₀ _ ht0]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ hterm c
  · filter_upwards [self_mem_nhdsWithin, hne] with t ht htS
    have ht0 : t ≠ 0 := ht
    have hinv (c : ℂ) : t⁻¹ - c = (1 - c * t) / t := by
      field_simp
    have hterm (c) (hc : c ∈ S) :
        t ^ 2 * ((B c / (t⁻¹ - c) ^ 2 + C c / (t⁻¹ - c)) / t ^ 4) =
          B c / (1 - c * t) ^ 2 + c * C c / (1 - c * t) + C c / t := by
      have htc : 1 - t * c ≠ 0 := by simpa only [mul_comm] using htS c hc
      rw [hinv c]
      field_simp [ht0, htc]
      ring
    simp only [G, Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_div, hC,
      zero_div, add_zero]

end TauCeti
