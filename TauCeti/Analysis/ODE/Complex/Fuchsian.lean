/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.BigOperators.Field
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.Analysis.Contour.PolarPart.PartialFraction
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Normed.Field.AtInfinity

/-!
# Fuchsian equations of the second order: Fuchs' theorem and the Fuchs relation

Consider the equation `w'' + f(z) w' + g(z) w = 0` with coefficients holomorphic off a finite set
`A ⊆ ℂ`. It is *Fuchsian* when every point of `A` is a regular singular point, that is `f` has at
most a simple pole and `g` at most a double pole there, and `∞` is an ordinary or a regular
singular point, that is `z f(z)` and `z² g(z)` are bounded for large `|z|`.

**Fuchs' theorem** (`TauCeti.fuchsian_partial_fractions`) says that the coefficients of such an
equation are rational of a rigid form: there are `A₁`, `B₁`, `C₁` with `∑_{c ∈ A} C₁(c) = 0` and,
for `z ∉ A`,

`f(z) = ∑_{c ∈ A} A₁(c) / (z - c)`,  `g(z) = ∑_{c ∈ A} (B₁(c) / (z - c)² + C₁(c) / (z - c))`.

The behaviour at `∞` enters only through `f(z) → 0` and `z g(z) → 0`, which the boundedness of
`z f(z)` and `z² g(z)` implies. The proof subtracts the principal parts and applies Liouville's
theorem to the remainder (`TauCeti.Contour.exists_eqOn_sum_sum_div_sub_pow`); the coefficient of
`1/z` in the expansion of `g` at `∞` is `∑ C₁(c)`, so `z g(z) → 0` forces it to vanish.

In this form the exponents at `c ∈ A` are the roots of `X² + (A₁(c) - 1) X + B₁(c)`, and those at
`∞`, in the convention that solutions behave like `z^{-ρ}`, are the roots of
`X² + (1 - ∑ A₁) X + ∑ (B₁(c) + c C₁(c))`. **The Fuchs relation** (`TauCeti.fuchs_relation`) says
that all these exponents sum to `#A - 1`, the number of singular points (with `∞`) minus `2`. It
is Vieta's formula: the exponents at `c` sum to `1 - A₁(c)` and those at `∞` to `∑ A₁ - 1`. For
Heun's equation, with `A = {0, 1, a}`, this is the relation `α + β + 1 = γ + δ + ε`.

## Main results

* `TauCeti.fuchsian_partial_fractions`: Fuchs' theorem in partial fractions.
* `MeromorphicAt.exists_fuchsian_exponents`: local exponents at a regular singular point.
* `TauCeti.fuchs_relation`: the exponents of a Fuchsian equation sum to `#A - 1`.
* `TauCeti.fuchsian_coeffs_eq_sum_div_sub`: finitely many finite singular points with given limits
  of the coefficients there and at `∞` determine the coefficients, and the limits satisfy Fuchs's
  relation `∑ lim (z - c) f(z) = lim z f(z)`.

## References

* Y. Haraoka, *Linear Differential Equations in the Complex Domain*, Lecture Notes in Mathematics
  2271, Springer, 2020, Theorem 4.3 and Theorem 7.1.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, Theorem 3.1.
* K. Iwasaki, H. Kimura, S. Shimomura, M. Yoshida, *From Gauss to Painlevé*, Vieweg, 1991,
  Chapter 1, Propositions 4.2 and 4.3.
* *NIST Digital Library of Mathematical Functions*, equations 31.14.1–31.14.2.
-/

public section

open Bornology Filter Topology

namespace TauCeti

/-- Suppose `f` and `g` are meromorphic at `c` with orders at least `-1` and `-2`, respectively.
Then `w'' + f w' + g w = 0` has local exponents `r`, `s` at `c` such that
`(z - c) f(z) → 1 - r - s` and `(z - c)² g(z) → r s` as `z → c` with `z ≠ c`. -/
theorem _root_.MeromorphicAt.exists_fuchsian_exponents {c : ℂ} {f g : ℂ → ℂ}
    (hfm : MeromorphicAt f c) (hgm : MeromorphicAt g c)
    (hfo : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c)
    (hgo : ((-2 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g c) :
    ∃ r s : ℂ, Tendsto (fun z => (z - c) * f z) (𝓝[≠] c) (𝓝 (1 - r - s)) ∧
      Tendsto (fun z => (z - c) ^ 2 * g z) (𝓝[≠] c) (𝓝 (r * s)) := by
  have hF := Contour.tendsto_sub_mul_nhds_residue hfm hfo
  have hm : MeromorphicAt ((· - c) ^ 2) c :=
    ((analyticAt_id.sub analyticAt_const).pow 2).meromorphicAt
  obtain ⟨G, hG⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hm.mul hgm) (by
    rw [meromorphicOrderAt_mul hm hgm, meromorphicOrderAt_pow_id_sub_const]
    exact le_trans (by decide : (0 : WithTop ℤ) ≤ (↑(2 : ℕ) + ↑(-2 : ℤ)))
      (add_le_add_right hgo _))
  obtain ⟨r, s, hsum, hprod⟩ := exists_add_eq_and_mul_eq_of_isSquare_discrim
    (s := 1 - Contour.residue f c) (p := G) (IsAlgClosed.isSquare _)
  refine ⟨r, s, ?_, ?_⟩
  · rwa [sub_sub, hsum, sub_sub_cancel]
  · rw [hprod]
    exact hG

/-- **Fuchs' theorem in partial fractions.** Let `f` and `g` be holomorphic off a finite set `A`,
meromorphic at each `c ∈ A` with order at least `-1`, respectively `-2`, and let `f(z) → 0` and
`z g(z) → 0` as `z → ∞` (as happens when `z f(z)` and `z² g(z)` are bounded for large `|z|`, so
that `∞` is an ordinary or a regular singular point of `w'' + f w' + g w = 0`). Then there are
`A₁`, `B₁`, `C₁` with `∑_{c ∈ A} C₁(c) = 0` such that for all `z ∉ A`,
`f(z) = ∑_{c ∈ A} A₁(c) / (z - c)` and `g(z) = ∑_{c ∈ A} (B₁(c) / (z - c)² + C₁(c) / (z - c))`. -/
theorem fuchsian_partial_fractions {A : Finset ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (↑A)ᶜ) (hg : DifferentiableOn ℂ g (↑A)ᶜ)
    (hfm : ∀ c ∈ A, MeromorphicAt f c) (hgm : ∀ c ∈ A, MeromorphicAt g c)
    (hfo : ∀ c ∈ A, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f c)
    (hgo : ∀ c ∈ A, ((-2 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g c)
    (hf₀ : Tendsto f (cobounded ℂ) (𝓝 0)) (hg₀ : Tendsto (fun z ↦ z * g z) (cobounded ℂ) (𝓝 0)) :
    ∃ A₁ B₁ C₁ : ℂ → ℂ, ∑ c ∈ A, C₁ c = 0 ∧ ∀ z ∉ A,
      f z = ∑ c ∈ A, A₁ c / (z - c) ∧
        g z = ∑ c ∈ A, (B₁ c / (z - c) ^ 2 + C₁ c / (z - c)) := by
  have hg₀' : Tendsto g (cobounded ℂ) (𝓝 0) := by
    have h := hg₀.mul (tendsto_inv₀_cobounded (α := ℂ))
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_cobounded 0] with z hz
    field_simp
  obtain ⟨b, hb⟩ := Contour.exists_eqOn_sum_sum_div_sub_pow (N := 2) hg hgm hgo hg₀'
  have hgA : ∀ z ∉ A, g z = ∑ c ∈ A, (b c 1 / (z - c) ^ 2 + b c 0 / (z - c)) := fun z hz ↦ by
    rw [hb (Finset.mem_coe.not.2 hz)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
    ring
  refine ⟨Contour.residue f, fun c ↦ b c 1, fun c ↦ b c 0, ?_, fun z hz ↦
    ⟨Contour.eqOn_sum_residue_div_sub hf hfm hfo hf₀ (Finset.mem_coe.not.2 hz), hgA z hz⟩⟩
  -- The double poles do not contribute to the limit of `z g(z)`, which is therefore `∑ C₁(c)`.
  have hsq (c B : ℂ) : Tendsto (fun z : ℂ ↦ z * (B / (z - c) ^ 2)) (cobounded ℂ) (𝓝 0) := by
    have hi : Tendsto (fun z : ℂ ↦ (z - c)⁻¹) (cobounded ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_sub_const_cobounded c)
    have h := (tendsto_const_nhds (x := (1 : ℂ))).add (hi.const_mul c) |>.mul (hi.const_mul B)
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_cobounded c] with z hz
    field_simp [sub_ne_zero.2 hz]
    ring
  have h := (tendsto_finsetSum A fun c _ ↦ hsq c (b c 1)).add
    (tendsto_mul_sum_div_sub_cobounded (S := A) id fun c ↦ b c 0)
  rw [Finset.sum_const_zero, zero_add] at h
  refine tendsto_nhds_unique (h.congr' ?_) hg₀
  filter_upwards [isBounded_def.mp A.finite_toSet.isBounded] with z hz
  simp only [hgA z hz, Finset.sum_add_distrib, mul_add, Finset.mul_sum, id]

/-- If `(z - s)² g(z) → L` as `z → s` and `φ(z) = (z - s)² g(z) q(z) + (z - s) r(z)` with `q` and
`r` continuous at `s`, then `φ(z) → L q(s)`. -/
private theorem tendsto_of_tendsto_sub_sq_mul {g q r φ : ℂ → ℂ} {s L M : ℂ}
    (hg : Tendsto (fun z => (z - s) ^ 2 * g z) (𝓝[≠] s) (𝓝 L)) (hq : ContinuousAt q s)
    (hr : ContinuousAt r s) (hφ : ∀ z, φ z = (z - s) ^ 2 * g z * q z + (z - s) * r z)
    (hM : L * q s = M) : Tendsto φ (𝓝[≠] s) (𝓝 M) := by
  have hlin : Tendsto (fun z : ℂ => z - s) (𝓝[≠] s) (𝓝 0) := by
    simpa using ((continuous_sub_right s).tendsto s).mono_left nhdsWithin_le_nhds
  have h := (hg.mul (hq.tendsto.mono_left nhdsWithin_le_nhds)).add
    (hlin.mul (hr.tendsto.mono_left nhdsWithin_le_nhds))
  rw [zero_mul, add_zero, hM] at h
  exact h.congr fun z => (hφ z).symm

/-- **The coefficients of `w'' + f w' + g w = 0` from their limits.** Let `f`, `g` be holomorphic
off the distinct points `a i`, with `(z - a i) f(z) → F i` and `(z - a i)² g(z) → G i` as
`z → a i`, and with `z f(z) → L` and `z^n g(z) → K` at infinity, where `n` is the number of
points. Then `∑ i, F i = L` (Fuchs's relation), and off the points `f` is the partial-fraction sum
`∑ i, F i / (z - a i)` and `∏ i, (z - a i)` times `g` is
`K + ∑ i, (∏_{j ≠ i} (a i - a j)) G i / (z - a i)`. -/
theorem fuchsian_coeffs_eq_sum_div_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℂ}
    (ha : Function.Injective a) {f g : ℂ → ℂ} {F G : ι → ℂ} {L K : ℂ}
    (hf : DifferentiableOn ℂ f (Set.range a)ᶜ) (hg : DifferentiableOn ℂ g (Set.range a)ᶜ)
    (hF : ∀ i, Tendsto (fun z => (z - a i) * f z) (𝓝[≠] a i) (𝓝 (F i)))
    (hG : ∀ i, Tendsto (fun z => (z - a i) ^ 2 * g z) (𝓝[≠] a i) (𝓝 (G i)))
    (hL : Tendsto (fun z => z * f z) (cobounded ℂ) (𝓝 L))
    (hK : Tendsto (fun z => z ^ Fintype.card ι * g z) (cobounded ℂ) (𝓝 K)) :
    ∑ i, F i = L ∧ ∀ z ∉ Set.range a, f z = ∑ i, F i / (z - a i) ∧
      (∏ i, (z - a i)) * g z =
        K + ∑ i, (∏ j ∈ Finset.univ.erase i, (a i - a j)) * G i / (z - a i) := by
  have hf' := Contour.eqOn_sum_div_sub_of_tendsto_of_injective ha hf hF
    (tendsto_zero_of_tendsto_mul_cobounded le_rfl hL)
  -- `g` times the product of the `z - a i`, less its limit at infinity, has simple poles.
  have hh := Contour.eqOn_sum_div_sub_of_tendsto_of_injective ha
    (f := fun z => (∏ i, (z - a i)) * g z - K)
    (c := fun i => (∏ j ∈ Finset.univ.erase i, (a i - a j)) * G i)
    (((by fun_prop : Differentiable ℂ fun z => ∏ i, (z - a i)).differentiableOn.mul hg).sub_const K)
    (fun i => tendsto_of_tendsto_sub_sq_mul (hG i)
      (q := fun z => ∏ j ∈ Finset.univ.erase i, (z - a j)) (r := fun _ => -K)
      (by fun_prop) (by fun_prop)
      (fun z => by rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring) (mul_comm _ _))
    (by
      have h := (hK.mul (by simpa [Finset.prod_image fun _ _ _ _ h => ha h] using
        Finset.tendsto_prod_one_sub_mul_inv_pow (Finset.univ.image a) 1)).sub_const K
      rw [mul_one, sub_self] at h
      refine h.congr' ?_
      filter_upwards [eventually_ne_cobounded 0] with z hz
      have hp := Finset.prod_sub_pow_eq_pow_sum_mul_prod_one_sub_mul_inv_pow Finset.univ a
        (fun _ => 1) hz
      simp only [pow_one, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hp
      rw [hp]
      ring)
  refine ⟨tendsto_nhds_unique (Contour.tendsto_mul_cobounded_of_eqOn_sum_div_sub hf') hL,
    fun z hz => ⟨hf' hz, ?_⟩⟩
  have h := hh hz
  dsimp only at h
  linear_combination h

/-- **The Fuchs relation.** For a Fuchsian equation in the partial-fraction form of
`TauCeti.fuchsian_partial_fractions`, let the exponents `ρ(c)`, `ρ'(c)` at `c ∈ A` be the roots of
`X² + (A₁(c) - 1) X + B₁(c)` and the exponents `σ`, `σ'` at `∞` the roots of
`X² + (1 - ∑ A₁) X + ∑ (B₁(c) + c C₁(c))`. Then the exponents sum to `#A - 1`, the number of
singular points (with `∞`) minus `2`. This is Vieta's formula, and holds in any commutative ring. -/
theorem fuchs_relation {K : Type*} [CommRing K] (A : Finset K) (A₁ B₁ C₁ ρ ρ' : K → K)
    (σ σ' : K) (hρ : ∀ c ∈ A, ∀ X, (X - ρ c) * (X - ρ' c) = X ^ 2 + (A₁ c - 1) * X + B₁ c)
    (hσ : ∀ X, (X - σ) * (X - σ') =
      X ^ 2 + (1 - ∑ c ∈ A, A₁ c) * X + ∑ c ∈ A, (B₁ c + c * C₁ c)) :
    ∑ c ∈ A, (ρ c + ρ' c) + (σ + σ') = A.card - 1 := by
  -- Comparing the factorizations at `X = 0` and `X = 1` gives the sums of the roots.
  have h (c) (hc : c ∈ A) : ρ c + ρ' c = 1 - A₁ c := by linear_combination hρ c hc 0 - hρ c hc 1
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one]
  linear_combination hσ 0 - hσ 1

end TauCeti
