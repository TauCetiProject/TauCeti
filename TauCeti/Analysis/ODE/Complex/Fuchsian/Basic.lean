/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
import TauCeti.Analysis.Contour.PolarPart.PartialFraction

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
* `TauCeti.fuchs_relation`: the exponents of a Fuchsian equation sum to `#A - 1`.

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
