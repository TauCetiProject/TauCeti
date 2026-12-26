/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.PrincipalBranch
import TauCeti.Analysis.SpecialFunctions.Appell.Contiguous
import TauCeti.Analysis.SpecialFunctions.Gamma.Recurrence

/-!
# Contiguous relations for the principal branch of Appell's `F₁`

The relations `Complex.regularizedAppellF1_shift_a`, `Complex.regularizedAppellF1_shift_c` and
`Complex.regularizedAppellF1_shift_c_sub_a` raise `a`, `c` and `c - a`, respectively, in every
term on the right. We restrict the bidisc identities `Complex.regularizedAppellF1Series_shift_a`,
`Complex.regularizedAppellF1Series_shift_c` and `Complex.regularizedAppellF1Series_shift_c_sub_a`
to `Complex.appellSimplex` and extend them to `Complex.appellDomain1` by uniqueness of analytic
continuation. This adapts the three-term argument of `Appell.F1.Continuation` to the chosen
principal branches. All three relations hold for all parameters and all `x, y`, since every term
vanishes off the domain.

Multiplying by `Γ(c)` gives the classical relations `Complex.appellF1_shift_a` and
`Complex.appellF1_shift_c` for all parameters and `Complex.appellF1_shift_c_sub_a` for `c ≠ 0`.
Their proofs adapt the Gamma recurrence arguments of `Complex.appellF1Series_shift_a` and
`Complex.appellF1Series_shift_c_sub_a`.

## References

* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of
  *Encyclopedia of Special Functions: The Askey–Bateman Project*, Vol. II, 2020,
  Remark 3.8.3 (contiguous relations).
-/

public section

namespace Complex

attribute [local fun_prop] analyticOnNhd_fst analyticOnNhd_snd

/-- A three-term identity for the regularized series on `appellSimplex` with coefficients
`u`, `v * x` and `w * y` holds for the principal branch at every `(x, y)`. -/
private theorem regularizedAppellF1_eq_of_three_terms
    {a b b' c a₀ c₀ c₁ : ℂ} (u v w : ℂ)
    (hs : ∀ {x y : ℂ}, (x, y) ∈ appellSimplex →
      regularizedAppellF1Series a b b' c x y =
        u * regularizedAppellF1Series a₀ b b' c₀ x y +
          v * x * regularizedAppellF1Series (a + 1) (b + 1) b' c₁ x y +
          w * y * regularizedAppellF1Series (a + 1) b (b' + 1) c₁ x y) :
    ∀ p : ℂ × ℂ, regularizedAppellF1 a b b' c p.1 p.2 =
      u * regularizedAppellF1 a₀ b b' c₀ p.1 p.2 +
        v * p.1 * regularizedAppellF1 (a + 1) (b + 1) b' c₁ p.1 p.2 +
        w * p.2 * regularizedAppellF1 (a + 1) b (b' + 1) c₁ p.1 p.2 := by
  refine IsAppellContinuation.regularizedAppellF1_eq_of_eq_zero ⟨?_, ?_⟩ ?_
  · have hf (i j k l : ℂ) := (isAppellContinuation_regularizedAppellF1 i j k l).analyticOnNhd
    fun_prop
  · intro p hp
    simpa only [regularizedAppellF1_eq_series _ _ _ _ (appellSimplex_subset_appellBidisc hp)]
      using (hs hp).symm
  · intro p h
    simp [regularizedAppellF1_of_notMem_appellDomain1 h]

/-- The contiguous relation raising `a` in each term of the principal branch of `𝐅₁`.
Off `appellDomain1` both sides vanish. -/
theorem regularizedAppellF1_shift_a (a b b' c x y : ℂ) :
    regularizedAppellF1 a b b' c x y =
      regularizedAppellF1 (a + 1) b b' c x y -
        b * x * regularizedAppellF1 (a + 1) (b + 1) b' (c + 1) x y -
        b' * y * regularizedAppellF1 (a + 1) b (b' + 1) (c + 1) x y := by
  have shift := regularizedAppellF1_eq_of_three_terms (a := a) (b := b) (b' := b') (c := c)
    (a₀ := a + 1) (c₀ := c) (c₁ := c + 1) 1 (-b) (-b')
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at shift
  exact shift (fun h => regularizedAppellF1Series_shift_a a b b' c
    (appellSimplex_subset_appellBidisc h)) (x, y)

/-- The contiguous relation raising `a` for the classical principal branch `F₁`.
At `c = 0` both sides vanish with the totalized division and Gamma function. -/
theorem appellF1_shift_a (a b b' c x y : ℂ) :
    appellF1 a b b' c x y =
      appellF1 (a + 1) b b' c x y -
        b * x / c * appellF1 (a + 1) (b + 1) b' (c + 1) x y -
        b' * y / c * appellF1 (a + 1) b (b' + 1) (c + 1) x y := by
  simp only [appellF1_def]
  rw [regularizedAppellF1_shift_a, ← Gamma_add_one_div_self c]
  ring

/-- The contiguous relation raising `c - a` in each term of the principal branch of `𝐅₁`.
Off `appellDomain1` both sides vanish. -/
theorem regularizedAppellF1_shift_c_sub_a (a b b' c x y : ℂ) :
    regularizedAppellF1 a b b' c x y =
      c * regularizedAppellF1 a b b' (c + 1) x y +
        a * b * x * regularizedAppellF1 (a + 1) (b + 1) b' (c + 2) x y +
        a * b' * y * regularizedAppellF1 (a + 1) b (b' + 1) (c + 2) x y := by
  exact regularizedAppellF1_eq_of_three_terms c (a * b) (a * b')
    (fun h => regularizedAppellF1Series_shift_c_sub_a a b b' c
      (appellSimplex_subset_appellBidisc h)) (x, y)

/-- For `c ≠ 0`, a contiguous relation raising `c - a` in every term of the classical
principal branch `F₁`. -/
theorem appellF1_shift_c_sub_a (a b b' : ℂ) {c : ℂ} (hc : c ≠ 0) (x y : ℂ) :
    appellF1 a b b' c x y =
      appellF1 a b b' (c + 1) x y +
        a * b * x / (c * (c + 1)) * appellF1 (a + 1) (b + 1) b' (c + 2) x y +
        a * b' * y / (c * (c + 1)) * appellF1 (a + 1) b (b' + 1) (c + 2) x y := by
  simp only [appellF1_def]
  rw [regularizedAppellF1_shift_c_sub_a, ← Gamma_add_one_div_self c,
    ← Gamma_add_one_div_self (c + 1), add_assoc c 1 1, one_add_one_eq_two]
  field_simp

/-- The contiguous relation raising `c` in each term of the principal branch of `𝐅₁`:
`𝐅₁(a; b, b'; c; x, y) = (c - a) 𝐅₁(a; b, b'; c + 1; x, y) + a 𝐅₁(a + 1; b, b'; c + 1; x, y)`.
Off `appellDomain1` both sides vanish. -/
theorem regularizedAppellF1_shift_c (a b b' c x y : ℂ) :
    regularizedAppellF1 a b b' c x y =
      (c - a) * regularizedAppellF1 a b b' (c + 1) x y +
        a * regularizedAppellF1 (a + 1) b b' (c + 1) x y := by
  refine IsAppellContinuation.regularizedAppellF1_eq_of_eq_zero
    (f := fun p ↦ (c - a) * regularizedAppellF1 a b b' (c + 1) p.1 p.2 +
      a * regularizedAppellF1 (a + 1) b b' (c + 1) p.1 p.2) ⟨?_, fun p hp ↦ ?_⟩
    (fun p hp ↦ by simp [regularizedAppellF1_of_notMem_appellDomain1 hp]) (x, y)
  · have hf (i j k l : ℂ) := (isAppellContinuation_regularizedAppellF1 i j k l).analyticOnNhd
    exact (analyticOnNhd_const.mul (hf _ _ _ _)).add (analyticOnNhd_const.mul (hf _ _ _ _))
  · have hb := appellSimplex_subset_appellBidisc hp
    simp only [regularizedAppellF1_eq_series _ _ _ _ hb]
    exact (regularizedAppellF1Series_shift_c a b b' c hb).symm

/-- The contiguous relation raising `c` for the classical principal branch `F₁`:
`F₁(a; b, b'; c; x, y) = (c - a)/c F₁(a; b, b'; c + 1; x, y) + a/c F₁(a + 1; b, b'; c + 1; x, y)`.
At `c = 0` both sides vanish with the totalized division and Gamma function. -/
theorem appellF1_shift_c (a b b' c x y : ℂ) :
    appellF1 a b b' c x y =
      (c - a) / c * appellF1 a b b' (c + 1) x y + a / c * appellF1 (a + 1) b b' (c + 1) x y := by
  simp only [appellF1_def]
  rw [regularizedAppellF1_shift_c, ← Gamma_add_one_div_self c]
  ring

end Complex
