/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.SumsOfSquares
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.PureSubform
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Round

/-!
# Pfister forms and sums of squares

Let `K` be a field, and suppose that every `n`-fold Pfister form over `K` represents every sum of
two squares. Then every `n`-fold Pfister form over `K` represents every sum of squares, by induction
on the number of squares.

For the step, let `φ` be an `n`-fold Pfister form with `φ v = c`. The first weight of `φ` is `1`, so
`c = y ^ 2 + q` with `q` a value of the pure subform. If `2 = 0` in `K`, then
`1 + c = (1 + y) ^ 2 + q` is a value of `φ`. Let `2 ≠ 0`, and put `e = 1 + c` and `d = 1 + y ^ 2`,
so that `e = d + q`. If `q`, `e` or `d` is `0`, then `e` is `d`, `0` or `q`, and `φ` represents each
of these. If all three are nonzero, the pure subform lemma gives `φ ≅ ⟨⟨-q, t⟩⟩`, and the forms
`⟨⟨e, -q, t⟩⟩` and `⟨⟨d, e q, t⟩⟩` are isometric because `-e + q = -d`. The second is isotropic
because `⟨⟨e q, t⟩⟩` represents the sum of two squares `d`, so the first is isotropic, and `φ`
represents `e`.

## Main results

* `TauCeti.represents_presentedForm_pfisterForm_one_add_of_forall`: the step from `c` to `1 + c`.
* `TauCeti.represents_presentedForm_pfisterForm_of_forall_of_isSumSq`: from sums of two squares to
  all sums of squares.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer, 1998, proof of
  Theorem 6.4.17 (pp. 120–121), with the convention `⟨⟨a⟩⟩ = ⟨1, a⟩`. Here `⟨⟨a⟩⟩ = ⟨1, -a⟩`. There
  `K` has transcendence degree `n` over a real closed field, which is used only for sums of two
  squares; here that case is the hypothesis, and `K` may have any characteristic.
-/

public section

open QuadraticMap

namespace TauCeti

variable {K : Type*} [Field K] {n : ℕ}

/-- Suppose that every `n`-fold Pfister form over the field `K` represents every sum of two squares.
If an `n`-fold Pfister form over `K` represents `c`, then it represents `1 + c`. -/
theorem represents_presentedForm_pfisterForm_one_add_of_forall
    (h : ∀ (a : Fin n → Kˣ) (x y : K),
      (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents (x ^ 2 + y ^ 2)) (a : Fin n → Kˣ) {c : K}
    (hc : (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents c) :
    (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents (1 + c) := by
  obtain ⟨v, hv⟩ : ∃ v : Fin (2 ^ n) → K, presentedForm ⟨2 ^ n, pfisterForm a⟩ v = c :=
    Set.mem_range.mp ((represents_iff _ _).mp hc)
  by_cases h2 : (2 : K) = 0
  · refine (represents_iff _ _).mpr ⟨Function.update v 0 (1 + v 0), ?_⟩
    rw [presentedForm_pfisterForm_apply_eq_sq_add, Function.update_self, Function.update_idem, ← hv,
      presentedForm_pfisterForm_apply_eq_sq_add a v]
    linear_combination v 0 * h2
  let := invertibleOfNonzero h2
  -- `v'` is the component of `v` in the pure subform.
  obtain ⟨v', hv0, hq⟩ : ∃ v' : Fin (2 ^ n) → K, v' 0 = 0 ∧
      v 0 ^ 2 + presentedForm ⟨2 ^ n, pfisterForm a⟩ v' = c :=
    ⟨Function.update v 0 0, Function.update_self 0 0 v,
      (presentedForm_pfisterForm_apply_eq_sq_add a v).symm.trans hv⟩
  have h1 (a : Fin n → Kˣ) : (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents (1 + v 0 ^ 2) := by
    simpa only [one_pow] using h a 1 (v 0)
  by_cases hq0 : presentedForm ⟨2 ^ n, pfisterForm a⟩ v' = 0
  · simpa only [← hq, hq0, add_zero] using h1 a
  cases n with
  | zero =>
    have : Subsingleton (Fin (2 ^ 0)) := (finCongr (pow_zero 2)).subsingleton
    have hv' : v' = 0 := funext fun i ↦ by rw [Subsingleton.elim i 0, hv0, Pi.zero_apply]
    exact absurd (by rw [hv', QuadraticMap.map_zero]) hq0
  | succ n =>
    by_cases he : 1 + c = 0
    · simpa only [he] using represents_zero _
    by_cases hd : 1 + v 0 ^ 2 = 0
    · exact (represents_iff _ _).mpr ⟨v', by linear_combination hq - hd⟩
    -- The first slot of the form can be taken to be `-q`. Change it together with `e = 1 + c`.
    obtain ⟨t, ht⟩ := exists_pfisterFormClass_eq_cons_neg_of_apply_eq a hv0
      (Units.val_mk0 hq0).symm
    have hcls := pfisterFormClass_cons_neg_cons_neg_of_mul_sq_add_mul_sq_eq (x := -Units.mk0 _ he)
      (z := Units.mk0 _ hq0) (e := -Units.mk0 _ hd) 1 1
      (by simp only [Units.val_neg, Units.val_mk0]; linear_combination hq) t
    rw [neg_neg, neg_neg, ← pfisterFormClass_cons_congr ht] at hcls
    rw [← Units.val_mk0 he, ← not_anisotropic_pfisterFormClass_cons_iff, hcls,
      not_anisotropic_pfisterFormClass_cons_iff, Units.val_mk0]
    exact h1 _

/-- **Pfister's induction on the number of squares.** If every `n`-fold Pfister form over a field
represents every sum of two squares, then every `n`-fold Pfister form over it represents every sum
of squares. -/
theorem represents_presentedForm_pfisterForm_of_forall_of_isSumSq
    (h : ∀ (a : Fin n → Kˣ) (x y : K),
      (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents (x ^ 2 + y ^ 2)) (a : Fin n → Kˣ) {b : K}
    (hb : IsSumSq b) : (presentedForm ⟨2 ^ n, pfisterForm a⟩).Represents b := by
  induction hb with
  | zero => exact represents_zero _
  | @sq_add x s _ ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simpa using ih
    have h1 := (represents_presentedForm_pfisterForm_one_add_of_forall h a
      (ih.smul_mul_self x⁻¹)).smul_mul_self x
    have hcancel : x * x * (1 + x⁻¹ * x⁻¹ * s) = x * x + s := by field_simp
    rwa [smul_eq_mul, smul_eq_mul, hcancel] at h1

end TauCeti
