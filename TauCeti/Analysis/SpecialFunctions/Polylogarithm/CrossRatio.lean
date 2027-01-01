/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.FiveTerm
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio.Scalar

/-!
# The Bloch–Wigner function at cross-ratios

Write `r(a, b, c, d) = OnePoint.crossRatioSphere a b c d` for the cross-ratio of four points of
the Riemann sphere `OnePoint ℂ`, normalized by `r(∞, 0, 1, z) = z`, and `D` for the Bloch–Wigner
function `TauCeti.Polylog.blochWigner`. This file proves that Zagier's function of four points
`(a, b, c, d) ↦ D(r(a, b, c, d))` is alternating and satisfies the projective five-term relation:
for every five points `s₀, …, s₄` of `OnePoint ℂ`, writing `rⱼ` for the cross-ratio of the four
points other than `sⱼ`, taken in their order,

`D(r₀) - D(r₁) + D(r₂) - D(r₃) + D(r₄) = 0`.

This is the form of the five-term relation that is invariant under Möbius transformations, the
one used to evaluate `D` on configurations of points of the projective line; its case
`(∞, 0, 1, x, y)` is the alternating form `TauCeti.Polylog.blochWigner_fiveTerm`.

None of the statements needs the points to be distinct. The totalised cross-ratio of a quadruple
with a repeated point is `0` or `1`, where `D` vanishes, and permuting the four points changes
`D(r(a, b, c, d))` by the sign of the permutation for every quadruple. So in the five-term sum of
a five-tuple with `sᵢ = sⱼ`, the three terms containing both points vanish and the two others
cancel.

## Main results

* `TauCeti.Polylog.blochWigner_crossRatioSphere_perm`: `D(r(a, b, c, d))` is alternating,
  `D(r(s_{σ 0}, s_{σ 1}, s_{σ 2}, s_{σ 3})) = sign σ · D(r(s₀, s₁, s₂, s₃))` for every permutation
  `σ`; the six transpositions are `TauCeti.Polylog.blochWigner_crossRatioSphere_swap_first_second`
  and its companions.
* `TauCeti.Polylog.blochWigner_crossRatioSphere_fiveTerm`: the projective five-term relation on
  the Riemann sphere.
* `TauCeti.Polylog.blochWigner_crossRatio_fiveTerm`: its restriction to five points of `ℂ`, with
  the finite cross-ratio `TauCeti.crossRatio`.
* `TauCeti.Polylog.blochWigner_one_sub_crossRatioSphere_fiveTerm_cyclic`: the cyclic form
  `∑_{i ∈ ℤ/5} D([sᵢ, sᵢ₊₁, sᵢ₊₂, sᵢ₊₃]) = 0` in the Goncharov–Rudenko bracket
  `[a, b, c, d] = 1 - r(a, b, c, d)`.

## Implementation notes

For pairwise distinct points the five-term relation is proved by moving the five points to
`(∞, 0, 1, x, y)` with an element of `GL (Fin 2) ℂ`
(`OnePoint.exists_gl_smul_eq_infty_zero_one_coe_coe`), which preserves the cross-ratios
(`OnePoint.crossRatioSphere_gl_smul`), and evaluating the five cross-ratios there.

## References

* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §4.1, (35)–(38), p. 60.
* Don Zagier, *The dilogarithm function*, in Frontiers in Number Theory, Physics, and
  Geometry II (2007), Part I, §3, (5)–(6), p. 11.
* Alexander Goncharov and Daniil Rudenko, *Motivic correlators, cluster varieties and Zagier's
  conjecture on `ζ_F(4)`*, arXiv:1803.08585, §1.1, (3)–(4) and footnote 1, p. 4.
-/

public section

open Function OnePoint
open scoped OnePoint

namespace TauCeti.Polylog

/-! ### Transpositions and repeated points -/

/-- Exchanging the first two points negates `D(r(a, b, c, d))`, for all `a, b, c, d`. -/
theorem blochWigner_crossRatioSphere_swap_first_second (a b c d : OnePoint ℂ) :
    blochWigner (crossRatioSphere b a c d) = -blochWigner (crossRatioSphere a b c d) := by
  rw [crossRatioSphere_swap_first_second, blochWigner_inv]

/-- Exchanging the last two points negates `D(r(a, b, c, d))`, for all `a, b, c, d`. -/
theorem blochWigner_crossRatioSphere_swap_third_fourth (a b c d : OnePoint ℂ) :
    blochWigner (crossRatioSphere a b d c) = -blochWigner (crossRatioSphere a b c d) := by
  rw [crossRatioSphere_swap_third_fourth, blochWigner_inv]

/-- `D` vanishes at the cross-ratio of a quadruple whose first two points coincide. -/
@[simp]
theorem blochWigner_crossRatioSphere_self_first_second (a c d : OnePoint ℂ) :
    blochWigner (crossRatioSphere a a c d) = 0 := by
  linarith [blochWigner_crossRatioSphere_swap_first_second a a c d]

/-- `D` vanishes at the cross-ratio of a quadruple whose last two points coincide. -/
@[simp]
theorem blochWigner_crossRatioSphere_self_third_fourth (a b c : OnePoint ℂ) :
    blochWigner (crossRatioSphere a b c c) = 0 := by
  linarith [blochWigner_crossRatioSphere_swap_third_fourth a b c c]

/-- Exchanging the middle two points negates `D(r(a, b, c, d))`, for all `a, b, c, d`. -/
theorem blochWigner_crossRatioSphere_swap_second_third (a b c d : OnePoint ℂ) :
    blochWigner (crossRatioSphere a c b d) = -blochWigner (crossRatioSphere a b c d) := by
  -- On degenerate quadruples both cross-ratios are totalised to `0`.
  by_cases had : a = d
  · subst had; simp
  by_cases hbc : b = c
  · subst hbc; simp
  by_cases hab : a = ∞ ∧ b = ∞
  · obtain ⟨rfl, rfl⟩ := hab; simp
  by_cases hac : a = ∞ ∧ c = ∞
  · obtain ⟨rfl, rfl⟩ := hac; simp
  by_cases hbd : b = ∞ ∧ d = ∞
  · obtain ⟨rfl, rfl⟩ := hbd; simp
  by_cases hcd : c = ∞ ∧ d = ∞
  · obtain ⟨rfl, rfl⟩ := hcd; simp
  rw [crossRatioSphere_swap_second_third had hbc hab hac hbd hcd, blochWigner_one_sub]

/-- Exchanging the first and fourth points negates `D(r(a, b, c, d))`, for all `a, b, c, d`. -/
theorem blochWigner_crossRatioSphere_swap_first_fourth (a b c d : OnePoint ℂ) :
    blochWigner (crossRatioSphere d b c a) = -blochWigner (crossRatioSphere a b c d) := by
  rw [← crossRatioSphere_reverse, blochWigner_crossRatioSphere_swap_second_third,
    crossRatioSphere_reverse]

/-- Exchanging the first and third points negates `D(r(a, b, c, d))`, for all `a, b, c, d`. -/
theorem blochWigner_crossRatioSphere_swap_first_third (a b c d : OnePoint ℂ) :
    blochWigner (crossRatioSphere c b a d) = -blochWigner (crossRatioSphere a b c d) := by
  by_cases had : a = d
  · subst had; simp
  by_cases hbc : b = c
  · subst hbc; simp
  rw [crossRatioSphere_swap_first_third had hbc, blochWigner_div_sub_one]

/-- Exchanging the second and fourth points negates `D(r(a, b, c, d))`, for all `a, b, c, d`. -/
theorem blochWigner_crossRatioSphere_swap_second_fourth (a b c d : OnePoint ℂ) :
    blochWigner (crossRatioSphere a d c b) = -blochWigner (crossRatioSphere a b c d) := by
  rw [← crossRatioSphere_swap_within_pairs, blochWigner_crossRatioSphere_swap_first_third,
    crossRatioSphere_swap_within_pairs]

/-- Composing a quadruple with a transposition negates `D` at its cross-ratio. -/
private theorem blochWigner_crossRatioSphere_comp_swap (s : Fin 4 → OnePoint ℂ) {i j : Fin 4}
    (hij : i ≠ j) :
    blochWigner (crossRatioSphere (s (Equiv.swap i j 0)) (s (Equiv.swap i j 1))
        (s (Equiv.swap i j 2)) (s (Equiv.swap i j 3))) =
      -blochWigner (crossRatioSphere (s 0) (s 1) (s 2) (s 3)) := by
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
    simp only [Equiv.swap_apply_def, Fin.isValue] <;>
    first
    | exact blochWigner_crossRatioSphere_swap_first_second _ _ _ _
    | exact blochWigner_crossRatioSphere_swap_first_third _ _ _ _
    | exact blochWigner_crossRatioSphere_swap_first_fourth _ _ _ _
    | exact blochWigner_crossRatioSphere_swap_second_third _ _ _ _
    | exact blochWigner_crossRatioSphere_swap_second_fourth _ _ _ _
    | exact blochWigner_crossRatioSphere_swap_third_fourth _ _ _ _

/-- **`D(r(a, b, c, d))` is alternating.** Permuting four points of the Riemann sphere multiplies
`D` at their cross-ratio by the sign of the permutation. No distinctness is needed: at a
quadruple with a repeated point both sides vanish. -/
theorem blochWigner_crossRatioSphere_perm (s : Fin 4 → OnePoint ℂ) (σ : Equiv.Perm (Fin 4)) :
    blochWigner (crossRatioSphere (s (σ 0)) (s (σ 1)) (s (σ 2)) (s (σ 3))) =
      Equiv.Perm.sign σ * blochWigner (crossRatioSphere (s 0) (s 1) (s 2) (s 3)) := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap f x y hxy ih =>
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    simpa [mul_comm, ih] using blochWigner_crossRatioSphere_comp_swap (s ∘ f) hxy

/-! ### The projective five-term relation -/

/-- The five-term relation for five pairwise distinct points: move them to `(∞, 0, 1, x, y)`. -/
private theorem blochWigner_crossRatioSphere_fiveTerm_of_injective {s : Fin 5 → OnePoint ℂ}
    (hs : Injective s) :
    blochWigner (crossRatioSphere (s 1) (s 2) (s 3) (s 4)) -
      blochWigner (crossRatioSphere (s 0) (s 2) (s 3) (s 4)) +
      blochWigner (crossRatioSphere (s 0) (s 1) (s 3) (s 4)) -
      blochWigner (crossRatioSphere (s 0) (s 1) (s 2) (s 4)) +
      blochWigner (crossRatioSphere (s 0) (s 1) (s 2) (s 3)) = 0 := by
  obtain ⟨g, x, y, hx₀, -, hy₀, -, -, hg⟩ := exists_gl_smul_eq_infty_zero_one_coe_coe hs
  have hgs (k : Fin 5) :
      g • s k = ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), x, y] k := by
    rw [← hg, Pi.smul_apply]
  -- Each cross-ratio is unchanged by `g`.
  have hcr {i j k l : Fin 5} (hij : i ≠ j) (hkl : k ≠ l) :
      crossRatioSphere (s i) (s j) (s k) (s l) =
        crossRatioSphere (g • s i) (g • s j) (g • s k) (g • s l) :=
    (crossRatioSphere_gl_smul g (hs.ne hij) (hs.ne hkl)).symm
  rw [hcr (by decide) (by decide), hcr (by decide) (by decide), hcr (by decide) (by decide),
    hcr (by decide) (by decide), hcr (by decide) (by decide)]
  simp only [hgs, Matrix.cons_val, crossRatioSphere_zero_one_coe_coe hx₀ hy₀,
    crossRatioSphere_infty_one_coe_coe, crossRatioSphere_infty_zero_coe_coe, div_one,
    blochWigner_inv]
  linarith [blochWigner_fiveTerm hx₀ hy₀]

/-- **The projective five-term relation for the Bloch–Wigner function.** For every five points
`s₀, …, s₄` of the Riemann sphere, the alternating sum of `D` at the cross-ratios of the five
quadruples obtained by omitting one point vanishes: `D(r₀) - D(r₁) + D(r₂) - D(r₃) + D(r₄) = 0`,
where `rⱼ` is the cross-ratio of the points other than `sⱼ`, in their order. At
`(∞, 0, 1, x, y)` this is `TauCeti.Polylog.blochWigner_fiveTerm`. No distinctness is needed: if
`sᵢ = sⱼ`, the three quadruples containing both points contribute `0` and the other two cancel. -/
theorem blochWigner_crossRatioSphere_fiveTerm (s : Fin 5 → OnePoint ℂ) :
    blochWigner (crossRatioSphere (s 1) (s 2) (s 3) (s 4)) -
      blochWigner (crossRatioSphere (s 0) (s 2) (s 3) (s 4)) +
      blochWigner (crossRatioSphere (s 0) (s 1) (s 3) (s 4)) -
      blochWigner (crossRatioSphere (s 0) (s 1) (s 2) (s 4)) +
      blochWigner (crossRatioSphere (s 0) (s 1) (s 2) (s 3)) = 0 := by
  by_cases hs : Injective s
  · exact blochWigner_crossRatioSphere_fiveTerm_of_injective hs
  obtain ⟨i, j, hij, hne⟩ := not_injective_iff.mp hs
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hne.symm (hne.symm.lt_of_le (not_lt.mp hlt))
  -- Replace `s j` by `s i`: the three quadruples containing both vanish, and the two others are
  -- related by a cyclic permutation of the points strictly between positions `i` and `j`. This
  -- closes the four adjacent cases `j = i + 1`, where the two others coincide.
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceLT, Fin.isValue] at hij hlt <;>
    rw [← hij] <;>
    simp only [Fin.isValue, blochWigner_crossRatioSphere_self_first_second,
      blochWigner_crossRatioSphere_self_third_fourth, crossRatioSphere_self_first_third,
      crossRatioSphere_self_first_fourth, crossRatioSphere_self_second_third,
      crossRatioSphere_self_second_fourth, Complex.zero_im, blochWigner_eq_zero_of_im_eq_zero,
      sub_self, sub_zero, zero_sub, add_zero, zero_add, neg_add_cancel]
  · -- `s 2 = s 0`
    linarith [blochWigner_crossRatioSphere_swap_first_second (s 0) (s 1) (s 3) (s 4)]
  · -- `s 3 = s 0`
    linarith [blochWigner_crossRatioSphere_swap_first_third (s 0) (s 2) (s 1) (s 4),
      blochWigner_crossRatioSphere_swap_second_third (s 0) (s 1) (s 2) (s 4)]
  · -- `s 4 = s 0`
    linarith [blochWigner_crossRatioSphere_swap_first_fourth (s 0) (s 2) (s 3) (s 1),
      blochWigner_crossRatioSphere_swap_second_third (s 0) (s 3) (s 2) (s 1),
      blochWigner_crossRatioSphere_swap_second_fourth (s 0) (s 1) (s 2) (s 3)]
  · -- `s 3 = s 1`
    linarith [blochWigner_crossRatioSphere_swap_second_third (s 0) (s 1) (s 2) (s 4)]
  · -- `s 4 = s 1`
    linarith [blochWigner_crossRatioSphere_swap_second_fourth (s 0) (s 1) (s 2) (s 3),
      blochWigner_crossRatioSphere_swap_second_third (s 0) (s 3) (s 2) (s 1)]
  · -- `s 4 = s 2`
    linarith [blochWigner_crossRatioSphere_swap_third_fourth (s 0) (s 1) (s 2) (s 3)]

/-- **The five-term relation for the Bloch–Wigner function at finite cross-ratios.** For every
five complex numbers `s₀, …, s₄`, `D(r₀) - D(r₁) + D(r₂) - D(r₃) + D(r₄) = 0`, where `rⱼ` is the
finite cross-ratio `TauCeti.crossRatio`, `r(a, b, c, d) = (a - c)(b - d) / ((a - d)(b - c))`, of
the points other than `sⱼ`, in their order. -/
theorem blochWigner_crossRatio_fiveTerm (s : Fin 5 → ℂ) :
    blochWigner (TauCeti.crossRatio (s 1) (s 2) (s 3) (s 4)) -
      blochWigner (TauCeti.crossRatio (s 0) (s 2) (s 3) (s 4)) +
      blochWigner (TauCeti.crossRatio (s 0) (s 1) (s 3) (s 4)) -
      blochWigner (TauCeti.crossRatio (s 0) (s 1) (s 2) (s 4)) +
      blochWigner (TauCeti.crossRatio (s 0) (s 1) (s 2) (s 3)) = 0 := by
  simpa using blochWigner_crossRatioSphere_fiveTerm fun i ↦ (s i : OnePoint ℂ)

/-- **The cyclic five-term relation for the Bloch–Wigner function**, in the Goncharov–Rudenko
bracket `[a, b, c, d] = 1 - r(a, b, c, d)`, normalized by `[∞, 1, 0, x] = x`: for every five points
of the Riemann sphere, `∑_{i ∈ ℤ/5} D([sᵢ, sᵢ₊₁, sᵢ₊₂, sᵢ₊₃]) = 0`. -/
theorem blochWigner_one_sub_crossRatioSphere_fiveTerm_cyclic (s : Fin 5 → OnePoint ℂ) :
    ∑ i : Fin 5, blochWigner (1 - crossRatioSphere (s i) (s (i + 1)) (s (i + 2)) (s (i + 3))) =
      0 := by
  -- Moving the last point of a quadruple to the front negates `D` at its cross-ratio.
  have hrot (a b c d : OnePoint ℂ) :
      blochWigner (crossRatioSphere b c d a) = -blochWigner (crossRatioSphere a b c d) := by
    rw [← crossRatioSphere_reverse, blochWigner_crossRatioSphere_swap_second_fourth]
  simp only [Fin.sum_univ_five, blochWigner_one_sub, Fin.reduceAdd]
  rw [hrot (s 0) (s 2) (s 3) (s 4), crossRatioSphere_swap_pairs (s 0) (s 1) (s 3) (s 4),
    crossRatioSphere_swap_pairs (s 1) (s 2) (s 4) (s 0), hrot (s 0) (s 1) (s 2) (s 4)]
  linarith [blochWigner_crossRatioSphere_fiveTerm s]

end TauCeti.Polylog
