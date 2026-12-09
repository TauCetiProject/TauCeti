/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.Convex.BddAbove

/-!
# Strong stability preservation of Shu–Osher forms for convex functionals

Let `V` be a real vector space, `Φ : V → ℝ` a convex functional (a norm, a seminorm such as the
total variation, or any other convex function) and `F : ℝ → V → V` a time-dependent vector field
whose forward Euler steps do not increase `Φ` under a step restriction:
`Φ (v + τ • F t v) ≤ Φ v` whenever `0 ≤ t`, `0 ≤ τ` and `α * τ ≤ 1`. No sign is imposed on `α`;
for `α ≤ 0` the restriction is void.

An explicit Shu–Osher form has the stages
`v i = ∑ j < i, (p i j • v j + (τ * q i j) • F (t + c j * τ) (v j))` with nonnegative
coefficients, `∑ j < i, p i j = 1` and `α * τ * q i j ≤ p i j`. Then `Φ (v i) ≤ Φ (v 0)` for every
stage (`TauCeti.shuOsher_explicit_le`). A term with `p i j > 0` is `p i j` times a forward Euler
step from `v j` with the admissible step `τ * q i j / p i j`, and Jensen's inequality bounds `Φ`
at the convex combination of these steps. A term with `p i j = 0 < τ * q i j` can occur only for
`α ≤ 0`; then `Φ` does not increase along the field `F (t + c j * τ) (v j)` from `v j` for any
step, hence, `Φ` being convex and finite, from any point
(`TauCeti.map_add_smul_le_of_forwardEuler_of_nonpos`), and adding such a term does not increase
`Φ`.

## Main results

* `TauCeti.map_add_smul_le_of_forwardEuler_of_nonpos`: for `α ≤ 0`, `Φ` does not increase along
  the field at any state, from any point.
* `TauCeti.shuOsher_explicit_le`: strong stability preservation of explicit Shu–Osher forms for
  a convex functional and a time-dependent field.

## References

* Stage conventions and the induction over stages follow B. Braams, lean-NASC
  (<https://github.com/bjbraams/lean-NASC>), file `NASC/FiniteDifferences/Stability.lean`,
  theorem `NASC.shuOsher_nonneg` (positivity), and its local adaptation
  `TauCeti.shuOsher_explicit_nonneg` in `TauCeti.NumericalAnalysis.TimeStepping.Positivity`.
* S. Gottlieb, C.-W. Shu and E. Tadmor, *Strong stability-preserving high-order time
  discretization methods*, SIAM Review 43 (2001), 89–112: Section 2.2, (2.9) and Lemma 2.1,
  p. 92, for a norm and an autonomous field.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002: (10.17)–(10.18), p. 195, for two stages and the total variation.
-/

public section

open Set

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If forward Euler steps of the field `F` do not increase the convex functional `Φ` under the
restriction `α * τ ≤ 1` with `α ≤ 0` (that is, for every step `τ ≥ 0`), then `Φ` does not increase
along `F t w` from any point `x`: `Φ (x + σ • F t w) ≤ Φ x` for `σ ≥ 0`. -/
theorem map_add_smul_le_of_forwardEuler_of_nonpos (F : ℝ → V → V) {Φ : V → ℝ}
    (hΦ : ConvexOn ℝ univ Φ) {α : ℝ} (hα : α ≤ 0)
    (hF : ∀ t v τ, 0 ≤ t → 0 ≤ τ → α * τ ≤ 1 → Φ (v + τ • F t v) ≤ Φ v)
    {t : ℝ} (ht : 0 ≤ t) (w x : V) {σ : ℝ} (hσ : 0 ≤ σ) : Φ (x + σ • F t w) ≤ Φ x :=
  hΦ.map_add_smul_le_of_forall_le (x := w)
    (fun ρ hρ ↦ hF t w ρ ht hρ ((mul_nonpos_of_nonpos_of_nonneg hα hρ).trans zero_le_one)) x hσ

/-- A Shu–Osher term `a • w + b • F t w` with `0 ≤ b` and `α * b ≤ a` is `a • u + e`, where
`Φ u ≤ Φ w` and adding `e` to any point does not increase `Φ`: for `a > 0`, `u` is the forward
Euler step from `w` with step `b / a` and `e = 0`; for `a ≤ 0`, `u = w` and `e = b • F t w`,
which is zero or (when `α ≤ 0`) a nonnegative multiple of the field. -/
private theorem exists_smul_add_eq_of_forwardEuler (F : ℝ → V → V) {Φ : V → ℝ}
    (hΦ : ConvexOn ℝ univ Φ) {α : ℝ}
    (hF : ∀ t v τ, 0 ≤ t → 0 ≤ τ → α * τ ≤ 1 → Φ (v + τ • F t v) ≤ Φ v)
    {t : ℝ} (ht : 0 ≤ t) (w : V) {a b : ℝ} (hb : 0 ≤ b) (hab : α * b ≤ a) :
    ∃ u e : V, a • w + b • F t w = a • u + e ∧ Φ u ≤ Φ w ∧ ∀ x, Φ (x + e) ≤ Φ x := by
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨w, b • F t w, rfl, le_rfl, fun x ↦ ?_⟩
    rcases hb.eq_or_lt with rfl | hb'
    · rw [zero_smul, add_zero]
    · exact map_add_smul_le_of_forwardEuler_of_nonpos F hΦ
        (nonpos_of_mul_nonpos_left (hab.trans ha) hb') hF ht w x hb
  · refine ⟨w + (b / a) • F t w, 0, ?_, ?_, fun x ↦ by rw [add_zero]⟩
    · rw [smul_add, smul_smul, mul_div_cancel₀ _ ha.ne', add_zero]
    · exact hF t w (b / a) ht (div_nonneg hb ha.le) (by rwa [mul_div_assoc', div_le_one ha])

/-- **Strong stability preservation of explicit Shu–Osher forms.** Let `Φ` be a convex functional
on a real vector space and `F` a time-dependent field whose forward Euler steps do not increase
`Φ` for `0 ≤ t`, `0 ≤ τ` and `α * τ ≤ 1`. Then the stages of an explicit Shu–Osher form
`v i = ∑ j < i, (p i j • v j + (τ * q i j) • F (t + c j * τ) (v j))` with nonnegative stage
offsets `c j`, nonnegative coefficients, `∑ j < i, p i j = 1` and `α * τ * q i j ≤ p i j` satisfy
`Φ (v i) ≤ Φ (v 0)`. For `α ≤ 0` this admits terms with `p i j = 0 < q i j`. -/
theorem shuOsher_explicit_le {s : ℕ} (F : ℝ → V → V) (Φ : V → ℝ) (hΦ : ConvexOn ℝ univ Φ)
    {α : ℝ} (hF : ∀ t v τ, 0 ≤ t → 0 ≤ τ → α * τ ≤ 1 → Φ (v + τ • F t v) ≤ Φ v)
    (p q : Fin (s + 1) → Fin (s + 1) → ℝ) (c : Fin (s + 1) → ℝ) {t τ : ℝ} (ht : 0 ≤ t)
    (hτ : 0 ≤ τ) (hc : ∀ j, 0 ≤ c j)
    (hpq : ∀ i j, j < i → 0 ≤ p i j ∧ 0 ≤ q i j ∧ α * τ * q i j ≤ p i j)
    (hsum : ∀ i : Fin (s + 1), i ≠ 0 → ∑ j ∈ Finset.univ.filter (· < i), p i j = 1)
    (v : Fin (s + 1) → V)
    (hstage : ∀ i : Fin (s + 1), i ≠ 0 →
      v i = ∑ j ∈ Finset.univ.filter (· < i), (p i j • v j + (τ * q i j) • F (t + c j * τ) (v j))) :
    ∀ i, Φ (v i) ≤ Φ (v 0) := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases eq_or_ne i 0 with rfl | hi
    · exact le_rfl
    -- Write each term as `p i j • u j + e j`, with `Φ (u j) ≤ Φ (v j)` and `e j` a direction of
    -- non-increase of `Φ`.
    have key : ∀ j ∈ Finset.univ.filter (· < i), ∃ u e : V,
        p i j • v j + (τ * q i j) • F (t + c j * τ) (v j) = p i j • u + e ∧ Φ u ≤ Φ (v j) ∧
          ∀ x, Φ (x + e) ≤ Φ x := fun j hj ↦ by
      obtain ⟨-, hq, hle⟩ := hpq i j (Finset.mem_filter.mp hj).2
      exact exists_smul_add_eq_of_forwardEuler F hΦ hF (add_nonneg ht (mul_nonneg (hc j) hτ))
        (v j) (mul_nonneg hτ hq) (by rwa [← mul_assoc])
    choose! u e hue hu he using key
    rw [hstage i hi, Finset.sum_congr rfl hue, Finset.sum_add_distrib]
    calc Φ (∑ j ∈ Finset.univ.filter (· < i), p i j • u j + ∑ j ∈ Finset.univ.filter (· < i), e j)
        ≤ Φ (∑ j ∈ Finset.univ.filter (· < i), p i j • u j) :=
          Finset.sum_induction e (fun d ↦ ∀ x, Φ (x + d) ≤ Φ x)
            (fun a b ha hb x ↦ by
              rw [← add_assoc]
              exact (hb (x + a)).trans (ha x))
            (fun x ↦ by rw [add_zero]) he _
      _ ≤ ∑ j ∈ Finset.univ.filter (· < i), p i j • Φ (u j) :=
          hΦ.map_sum_le (fun j hj ↦ (hpq i j (Finset.mem_filter.mp hj).2).1) (hsum i hi)
            fun _ _ ↦ mem_univ _
      _ ≤ ∑ j ∈ Finset.univ.filter (· < i), p i j • Φ (v 0) :=
          Finset.sum_le_sum fun j hj ↦ smul_le_smul_of_nonneg_left
            ((hu j hj).trans (ih j (Finset.mem_filter.mp hj).2))
            (hpq i j (Finset.mem_filter.mp hj).2).1
      _ = Φ (v 0) := by rw [← Finset.sum_smul, hsum i hi, one_smul]

end TauCeti
