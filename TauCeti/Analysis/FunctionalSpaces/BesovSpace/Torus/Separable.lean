/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Little
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Duality
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Lacunary
import TauCeti.Analysis.InnerProductSpace.Euclidean.IntegerPoints

/-!
# Separability of the periodic Besov spaces

The trigonometric monomials `eₙ`, `n ∈ ℤᵈ`, are countably many, so the complex linear
combinations of them, the trigonometric polynomials, form a separable subset of every periodic
Besov space `B^s_{p,q}(𝕋ᵈ)`. Hence every space in which the trigonometric polynomials are dense is
separable:

* the periodic little Besov space `b^s_{p,∞}(𝕋ᵈ)`, for every `1 ≤ p ≤ ∞`
  (`TauCeti.UnitAddTorus.BesovSpace.instSeparableSpaceLittleBesov`), in particular the periodic
  little Hölder–Zygmund space `c^s(𝕋ᵈ) = b^s_{∞,∞}(𝕋ᵈ)`;
* `B^s_{p,q}(𝕋ᵈ)` for `q < ∞` and every `1 ≤ p ≤ ∞`
  (`TauCeti.UnitAddTorus.BesovSpace.separableSpace`).

On `ℝᵈ` the second statement needs `p < ∞` as well (`TauCeti.BesovSpace.separableSpace`); on the
torus every block is a trigonometric polynomial, so `p = ∞` is allowed.

In positive dimension the space `B^s_{p,∞}(𝕋ᵈ)` itself is not separable, for every bump function,
every `s` and every `1 ≤ p ≤ ∞` (`TauCeti.UnitAddTorus.BesovSpace.not_separableSpace`); in
particular the periodic Hölder–Zygmund space `𝒞^s(𝕋ᵈ) = B^s_{∞,∞}(𝕋ᵈ)` is not. So
`B^s_{p,q}(𝕋ᵈ)` is separable exactly when `q < ∞`
(`TauCeti.UnitAddTorus.BesovSpace.separableSpace_iff`). This is why `c^s(𝕋ᵈ)`, and not
`𝒞^s(𝕋ᵈ)`, serves as a separable carrier, as on `ℝᵈ` (`TauCeti.BesovSpace.not_separableSpace`).

## The argument

The non-separability uses lacunary series. If `1 ≤ φ.rIn` and `φ.rOut ≤ 2`, the `j`-th block of a
formal Fourier series supported on the frequencies `2^j eᵢ` along a coordinate axis is the single
monomial at `2^j eᵢ` (`TauCeti.UnitAddTorus.norm_littlewoodPaleyBlockLp_eq_norm_apply`). For a set
`A ⊆ ℕ` let `V_A = ∑_{j ∈ A} 2^{-js} e_{2^j eᵢ}`: all its weighted blocks are at most `1`, so
`V_A ∈ B^s_{p,∞}(𝕋ᵈ)`, and for `A ≠ B` some weighted block of `V_A - V_B` equals `1`, so
`‖V_A - V_B‖ ≥ 1`. The sets `A ⊆ ℕ` are uncountably many, and in a separable space every family of
disjoint open balls is countable. A change of bump function
(`TauCeti.UnitAddTorus.BesovSpace.bumpEquiv`) removes the restriction on `φ`.

## References

* H. Triebel, *Theory of Function Spaces*, Birkhäuser, 1983, Section 2.3.3 (density and
  separability of the Besov spaces) and Chapter 9 (periodic spaces).
* H.-J. Schmeisser and H. Triebel, *Topics in Fourier Analysis and Function Spaces*, Wiley, 1987,
  Chapter 3 (periodic distributions and the periodic Besov spaces).
-/

public section

noncomputable section

open Metric TopologicalSpace
open scoped ENNReal

namespace TauCeti.UnitAddTorus.BesovSpace

variable {d : Type*} [Fintype d]

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Separability -/

/-- The trigonometric polynomials, the span of the countably many monomials `eₙ`, form a
separable subset of `B^s_{p,q}(𝕋ᵈ)`. -/
private theorem isSeparable_span_range_monomial [Fact (1 ≤ q)] :
    IsSeparable (Submodule.span ℂ (Set.range (monomial φ s p q)) : Set (BesovSpace φ s p q)) :=
  (Set.countable_range _).isSeparable.span

/-- **The periodic little Besov space `b^s_{p,∞}(𝕋ᵈ)` is separable**, for every `1 ≤ p ≤ ∞`; in
particular so is the periodic little Hölder–Zygmund space `c^s(𝕋ᵈ) = b^s_{∞,∞}(𝕋ᵈ)`. -/
instance instSeparableSpaceLittleBesov : SeparableSpace (littleBesov φ s p) := by
  have h : IsSeparable (littleBesov φ s p : Set (BesovSpace φ s p ∞)) := by
    rw [coe_littleBesov]
    refine (isSeparable_span_range_monomial.mono ?_).closure
    intro u (hu : (Function.support u.coeff).Finite)
    rw [SetLike.mem_coe, eq_sum_monomial_of_support_subset (t := hu.toFinset) hu.coe_toFinset.ge]
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  exact h.separableSpace

/-- **The periodic Besov space `B^s_{p,q}(𝕋ᵈ)` is separable** for `q < ∞` and every
`1 ≤ p ≤ ∞`: the trigonometric polynomials are dense in it. -/
theorem separableSpace [Fact (1 ≤ q)] (hq : q ≠ ∞) : SeparableSpace (BesovSpace φ s p q) := by
  have h := (isSeparable_span_range_monomial (φ := φ) (s := s) (p := p) (q := q)).closure
  rw [← Submodule.topologicalClosure_coe, span_monomial_closure_eq_top hq, Submodule.top_coe] at h
  exact isSeparable_univ_iff.1 h

/-! ### Non-separability of `B^s_{p,∞}(𝕋ᵈ)` -/

/-- **A uniformly separated family indexed by the subsets of `ℕ`.** In positive dimension, if
`1 ≤ φ.rIn` and `φ.rOut ≤ 2`, the lacunary series `V_A = ∑_{j ∈ A} 2^{-js} e_{2^j eᵢ}`, `A ⊆ ℕ`,
lie in `B^s_{p,∞}(𝕋ᵈ)` at mutual distance at least one. -/
private theorem exists_pairwise_one_le_dist [Nonempty d] (hIn : 1 ≤ φ.rIn) (hOut : φ.rOut ≤ 2)
    (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ V : Set ℕ → BesovSpace φ s p ∞, Pairwise fun A B ↦ 1 ≤ dist (V A) (V B) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty d›
  set ν : ℕ → d → ℤ := fun j ↦ Pi.single i (2 ^ j)
  have hν (j : ℕ) : ‖latticePoint (ν j)‖ = 2 ^ j := by
    simp [ν, PiLp.norm_single]
  set a : ℕ → ℂ := fun j ↦ (((2 : ℝ) ^ (-(s * j)) : ℝ) : ℂ)
  have ha (j : ℕ) : (2 : ℝ) ^ (s * j) * ‖a j‖ = 1 := by
    rw [Complex.norm_of_nonneg (by positivity), Real.rpow_neg zero_le_two,
      mul_inv_cancel₀ (by positivity)]
  -- The weighted coefficients of `V_A` are `1` on `A` and `0` off `A`.
  have hmem (A : Set ℕ) : MemBesov φ s p ∞ (Function.extend ν (A.indicator a) 0) := by
    refine (memBesov_extend_iff hIn hOut hν).2 (memℓp_infty ⟨1, ?_⟩)
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ∈ A <;> simp [hj, ha j]
  let V (A : Set ℕ) : BesovSpace φ s p ∞ := ⟨Function.extend ν (A.indicator a) 0, hmem A⟩
  have hsupp (A : Set ℕ) : Function.support (V A).coeff ⊆ Set.range ν :=
    Function.support_extend_zero_subset.trans (Set.image_subset_range _ _)
  have hcoeff (A : Set ℕ) (j : ℕ) : (V A).coeff (ν j) = A.indicator a j :=
    (injective_of_norm_latticePoint_eq_two_pow hν).extend_apply _ _ _
  -- Two different sets differ at some `m`, and there the weighted block of `V_A - V_B` is `1`.
  have hsep {A B : Set ℕ} {m : ℕ} (hA : m ∈ A) (hB : m ∉ B) : 1 ≤ dist (V A) (V B) := by
    have hsub : Function.support ((V A).coeff - (V B).coeff) ⊆ Set.range ν :=
      (Function.support_sub _ _).trans (Set.union_subset (hsupp A) (hsupp B))
    have h := rpow_mul_norm_littlewoodPaleyBlockLp_le (V A - V B) m
    rw [coeff_sub, norm_littlewoodPaleyBlockLp_eq_norm_apply hIn hOut hν hsub, Pi.sub_apply, hcoeff,
      hcoeff, Set.indicator_of_mem hA, Set.indicator_of_notMem hB, sub_zero,
      ha] at h
    rwa [dist_eq_norm]
  refine ⟨V, fun A B hAB ↦ ?_⟩
  obtain ⟨m, hm⟩ := not_forall.1 (Set.ext_iff.not.1 hAB)
  by_cases hA : m ∈ A
  · exact hsep hA fun hB ↦ hm (iff_of_true hA hB)
  · rw [dist_comm]
    exact hsep (by tauto) hA

/-- **The periodic Besov space `B^s_{p,∞}(𝕋ᵈ)` is not separable** in positive dimension, for every
bump function `φ`, every `s` and every `1 ≤ p ≤ ∞`; in particular the periodic Hölder–Zygmund
space `𝒞^s(𝕋ᵈ) = B^s_{∞,∞}(𝕋ᵈ)` is not separable, whereas its little space `c^s(𝕋ᵈ)` is
(`TauCeti.UnitAddTorus.BesovSpace.instSeparableSpaceLittleBesov`). -/
theorem not_separableSpace [Nonempty d] (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) (s : ℝ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : ¬ SeparableSpace (BesovSpace φ s p ∞) := by
  intro hsep
  -- Change to a bump function with `1 ≤ φ.rIn` and `φ.rOut ≤ 2`.
  let φ₀ : ContDiffBump (0 : EuclideanSpace ℝ d) := ⟨1, 2, one_pos, one_lt_two⟩
  have : SeparableSpace (BesovSpace φ₀ s p ∞) :=
    (bumpEquiv φ φ₀ s p ∞).surjective.denseRange.separableSpace (bumpEquiv φ φ₀ s p ∞).continuous
  obtain ⟨V, hV⟩ := exists_pairwise_one_le_dist (φ := φ₀) le_rfl le_rfl s p
  -- In a separable space, disjoint open balls are countably many; the subsets of `ℕ` are not.
  have hdisj : Pairwise fun A B ↦ Disjoint (ball (V A) (1 / 2)) (ball (V B) (1 / 2)) :=
    fun A B hAB ↦ ball_disjoint_ball (by linarith [hV hAB])
  have : Countable (Set ℕ) :=
    hdisj.countable_of_isOpen_disjoint (fun _ ↦ isOpen_ball)
      fun A ↦ ⟨V A, mem_ball_self (by norm_num)⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-- **Separability of the periodic Besov spaces.** In positive dimension, for every bump function
`φ`, every `s` and every `1 ≤ p ≤ ∞`, the periodic Besov space `B^s_{p,q}(𝕋ᵈ)` is separable
exactly when `q < ∞`. -/
theorem separableSpace_iff [Nonempty d] [Fact (1 ≤ q)] :
    SeparableSpace (BesovSpace φ s p q) ↔ q ≠ ∞ := by
  refine ⟨?_, separableSpace⟩
  rintro h rfl
  exact not_separableSpace φ s p h

end TauCeti.UnitAddTorus.BesovSpace
