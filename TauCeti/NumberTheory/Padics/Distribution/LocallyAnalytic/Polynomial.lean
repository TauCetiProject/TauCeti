/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic.Derivative

import TauCeti.NumberTheory.Padics.Basic

/-!
# Locally polynomial functions of bounded degree

A locally analytic function on `ℤ_p` is *locally polynomial of degree at most `N`* when, for some
level `h`, its restriction to every disc `a + pʰℤ_p` is a polynomial of degree at most `N`. Here
`N` is a natural number or `∞`. These functions form the submodule
`TauCeti.LocallyAnalytic.locallyPolynomial p E S N` of `LA(ℤ_p, E)`, the increasing union over the
levels of the coefficient submodules `TauCeti.AnalyticStage.polynomialSubmodule S k`, `k ≤ N`. It
is spanned by the coordinate functions, equal to `((x - a) / pʰ)ᵏ • e` on a disc `a + pʰℤ_p` and to
`0` elsewhere, with `k ≤ N`.

Locally polynomial functions approximate locally analytic ones by Taylor expansion. Re-expanding
`c ∈ LA_h(E)` on the smaller discs of level `l` and dropping the terms of degree greater than `k`
costs `O(p ^ (-(l - h) (k + 1)))` in the norm of `LA_l(E)`, which is negligible against `p ^ (r l)`
as soon as `r < k + 1`
(`TauCeti.AnalyticStage.tendsto_rpow_mul_norm_transitionLE_sub_polynomialTruncation`). This
comparison is what makes a distribution of order `r < k + 1` computable from its values on the
locally polynomial functions of degree at most `k`.

The derivative of order `n > N` kills the locally polynomial functions of degree at most `N`
(`TauCeti.LocallyAnalytic.iterate_derivative_apply_eq_zero`), which is why the condition
`r < k + 1` cannot be relaxed.

## Main definitions

* `TauCeti.LocallyAnalytic.locallyPolynomial p E S N`: the locally polynomial functions of degree
  at most `N`, for `N : ℕ∞`.

## Main results

* `TauCeti.LocallyAnalytic.locallyPolynomial_eq_span`: they are spanned by the coordinate
  functions of degree at most `N`.
* `TauCeti.LocallyAnalytic.map_eval_locallyPolynomial`: for `N = k` finite, their evaluations are
  the functions polynomial of degree at most `k` on the discs of some level.
* `TauCeti.AnalyticStage.rpow_mul_norm_transitionLE_sub_polynomialTruncation_le`,
  `TauCeti.AnalyticStage.tendsto_rpow_mul_norm_transitionLE_sub_polynomialTruncation`: the Taylor
  remainder of order `k + 1` against the weights `p ^ (r l)`.
* `TauCeti.LocallyAnalytic.iterate_derivative_apply_eq_zero`: derivatives of order greater than the
  degree vanish.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.5 and §II.3.
-/

public section

open Filter Topology

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E]
  [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E] [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

namespace AnalyticStage

variable {h : ℕ}

/-- **The Taylor remainder against a weight of order `r`.** Re-expanding `c ∈ LA_h(E)` to level
`l` and truncating after degree `k` leaves a remainder whose norm, multiplied by `p ^ (r l)`, is at
most `p ^ (r h) (p ^ (r - (k + 1))) ^ (l - h) ‖c‖`. -/
theorem rpow_mul_norm_transitionLE_sub_polynomialTruncation_le (r : ℝ) {l : ℕ} (hhl : h ≤ l)
    (k : ℕ) (c : AnalyticStage p h E) :
    (p : ℝ) ^ (r * l) * ‖transitionLE S hhl c - polynomialTruncation S k (transitionLE S hhl c)‖ ≤
      (p : ℝ) ^ (r * h) * ((p : ℝ) ^ (r - (k + 1))) ^ (l - h) * ‖c‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hhl
  have hp0 : (0 : ℝ) < p := natCast_p_pos
  refine (mul_le_mul_of_nonneg_left (norm_transitionLE_sub_polynomialTruncation_le S hhl k c)
    (by positivity)).trans_eq ?_
  rw [← mul_assoc, Nat.add_sub_cancel_left, PadicInt.norm_p, ← Real.rpow_neg_one,
    ← Real.rpow_mul_natCast hp0.le, ← Real.rpow_mul_natCast hp0.le, ← Real.rpow_add hp0,
    ← Real.rpow_add hp0]
  push_cast
  ring_nf

/-- **The Taylor remainder is negligible against orders `r < k + 1`.** As the level `l = m + h`
grows, the remainder of `c ∈ LA_h(E)` after degree `k` on the discs of level `l` is
`o(p ^ (-r l))`. -/
theorem tendsto_rpow_mul_norm_transitionLE_sub_polynomialTruncation {r : ℝ} {k : ℕ}
    (hr : r < k + 1) (c : AnalyticStage p h E) :
    Tendsto (fun m : ℕ ↦ (p : ℝ) ^ (r * (m + h : ℕ)) *
      ‖transitionLE S (Nat.le_add_left h m) c -
        polynomialTruncation S k (transitionLE S (Nat.le_add_left h m) c)‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun m ↦ by positivity) (fun m ↦
    rpow_mul_norm_transitionLE_sub_polynomialTruncation_le S r (Nat.le_add_left h m) k c) ?_
  simp only [Nat.add_sub_cancel]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_natCast_p (p := p)) (sub_neg.mpr hr))).const_mul
      ((p : ℝ) ^ (r * h))).mul_const ‖c‖

end AnalyticStage

namespace LocallyAnalytic

open AnalyticStage

variable (p E) in
/-- The **locally polynomial functions of degree at most `N`** on `ℤ_p`, for `N` a natural number
or `∞`: the locally analytic functions given, at some level `h`, by a polynomial of degree at most
`N` on every disc `a + pʰℤ_p`. -/
def locallyPolynomial (N : ℕ∞) : Submodule S (LocallyAnalytic p S E) where
  carrier := {f | ∃ h k : ℕ, (k : ℕ∞) ≤ N ∧
    ∃ c ∈ polynomialSubmodule (p := p) (h := h) (E := E) S k, ofStage S h c = f}
  add_mem' := by
    rintro _ _ ⟨h, k, hk, c, hc, rfl⟩ ⟨h', k', hk', c', hc', rfl⟩
    refine ⟨max h h', max k k', max_rec' (fun j : ℕ ↦ (j : ℕ∞) ≤ N) hk hk',
      transitionLE S (le_max_left h h') c + transitionLE S (le_max_right h h') c',
      add_mem ?_ ?_, by simp⟩
    · exact polynomialSubmodule_mono S (le_max_left k k')
        (transitionLE_mem_polynomialSubmodule S _ hc)
    · exact polynomialSubmodule_mono S (le_max_right k k')
        (transitionLE_mem_polynomialSubmodule S _ hc')
  zero_mem' := ⟨0, 0, zero_le, 0, zero_mem _, map_zero _⟩
  smul_mem' := by
    rintro s _ ⟨h, k, hk, c, hc, rfl⟩
    exact ⟨h, k, hk, s • c, Submodule.smul_mem _ s hc, map_smul _ s c⟩

variable {S} {N : ℕ∞}

/-- A locally analytic function is locally polynomial of degree at most `N` exactly when it is
the class of a coefficient vector of some level whose degree is finite and at most `N`. -/
theorem mem_locallyPolynomial_iff {f : LocallyAnalytic p S E} :
    f ∈ locallyPolynomial p E S N ↔ ∃ h k : ℕ, (k : ℕ∞) ≤ N ∧
      ∃ c ∈ polynomialSubmodule (p := p) (h := h) (E := E) S k, ofStage S h c = f :=
  Iff.rfl

/-- The class of a polynomial coefficient vector of degree at most `k ≤ N` is locally polynomial of
degree at most `N`. -/
theorem ofStage_mem_locallyPolynomial {h k : ℕ} (hk : (k : ℕ∞) ≤ N) {c : AnalyticStage p h E}
    (hc : c ∈ polynomialSubmodule S k) : ofStage S h c ∈ locallyPolynomial p E S N :=
  ⟨h, k, hk, c, hc, rfl⟩

/-- The coordinate function equal to `((x - a) / pʰ)ᵏ • e` on the disc `a + pʰℤ_p` and to `0`
elsewhere is locally polynomial of degree at most `N`, for `k ≤ N`. -/
theorem ofStage_single_mem_locallyPolynomial {h k : ℕ} (hk : (k : ℕ∞) ≤ N) (a : ZMod (p ^ h))
    (e : E) :
    ofStage S h (ZeroAtInftyContinuousMap.single (a, k) e) ∈ locallyPolynomial p E S N :=
  ofStage_mem_locallyPolynomial hk (single_mem_polynomialSubmodule S a le_rfl e)

variable (p E S) in
/-- The locally polynomial functions of degree at most `N` increase with `N`. -/
theorem locallyPolynomial_mono : Monotone (locallyPolynomial p E S) :=
  fun _ _ hN _ ⟨h, k, hk, c, hc, hf⟩ ↦ ⟨h, k, hk.trans hN, c, hc, hf⟩

variable (p E S N) in
/-- The locally polynomial functions of degree at most `N` are spanned by the coordinate functions
of degree at most `N`, equal to `((x - a) / pʰ)ᵏ • e` on a disc `a + pʰℤ_p` and to `0`
elsewhere. -/
theorem locallyPolynomial_eq_span :
    locallyPolynomial p E S N = Submodule.span S {f | ∃ (h : ℕ) (a : ZMod (p ^ h)) (k : ℕ) (e : E),
      (k : ℕ∞) ≤ N ∧ ofStage S h (ZeroAtInftyContinuousMap.single (a, k) e) = f} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨h, k, hk, c, hc, rfl⟩
    rw [← (polynomialTruncation_eq_self_iff S c).mpr hc, polynomialTruncation_eq_sum, map_sum]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.subset_span ⟨h, i.1, i.2, c i, ?_, rfl⟩
    have hik : i.2 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hi).2)
    exact (Nat.cast_le.mpr hik).trans hk
  · rintro _ ⟨h, a, k, e, hk, rfl⟩
    exact ofStage_single_mem_locallyPolynomial hk a e

variable (p E S) in
/-- The continuous functions defined by the locally polynomial functions of degree at most `k` are
those which are polynomial of degree at most `k` on the discs of some level. -/
theorem map_eval_locallyPolynomial (k : ℕ) :
    (locallyPolynomial p E S k).map (eval S) =
      ⨆ h, locallyPolynomialSubmodule (p := p) (h := h) (E := E) S k := by
  refine le_antisymm ?_ (iSup_le fun h ↦ ?_)
  · rintro _ ⟨_, ⟨h, l, hl, c, hc, rfl⟩, rfl⟩
    rw [eval_ofStage]
    exact Submodule.mem_iSup_of_mem h ((mem_locallyPolynomialSubmodule S _).mpr
      ⟨c, polynomialSubmodule_mono S (Nat.cast_le.mp hl) hc, rfl⟩)
  · intro f hf
    obtain ⟨c, hc, rfl⟩ := (mem_locallyPolynomialSubmodule S f).mp hf
    exact ⟨ofStage S h c, ofStage_mem_locallyPolynomial le_rfl hc, eval_ofStage S h c⟩

section Derivative

variable {𝕜 : Type*} [Field 𝕜] [NeZero (p : 𝕜)] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]
  [SMulCommClass ℤ_[p] 𝕜 E]

/-- The `n`-th derivative vanishes on a stage vector with no coefficients of degree at
least `n`. -/
private theorem iterate_derivative_ofStage_eq_zero {h n : ℕ} {c : AnalyticStage p h E}
    (hc : ∀ a j, n ≤ j → c (a, j) = 0) : (derivative 𝕜)^[n] (ofStage 𝕜 h c) = 0 := by
  induction n generalizing c with
  | zero =>
    have hc0 : c = 0 := by
      ext ⟨a, j⟩
      simp [hc]
    simp [hc0]
  | succ n ih =>
    rw [Function.iterate_succ_apply, derivative_ofStage]
    refine ih fun a j hj ↦ ?_
    simp [hc a (j + 1) (Nat.succ_le_succ hj)]

/-- **Derivatives of order greater than the degree vanish.** If `f` is locally polynomial of degree
at most `N < n`, then `f⁽ⁿ⁾ = 0`. -/
theorem iterate_derivative_apply_eq_zero {n : ℕ} (hn : N < n) {f : LocallyAnalytic p 𝕜 E}
    (hf : f ∈ locallyPolynomial p E 𝕜 N) : (derivative 𝕜)^[n] f = 0 := by
  obtain ⟨h, k, hk, c, hc, rfl⟩ := hf
  have hkn : k < n := Nat.cast_lt.mp (hk.trans_lt hn)
  exact iterate_derivative_ofStage_eq_zero fun a j hj ↦
    (mem_polynomialSubmodule 𝕜 c).mp hc a j (hkn.trans_le hj)

end Derivative

end LocallyAnalytic

end TauCeti
