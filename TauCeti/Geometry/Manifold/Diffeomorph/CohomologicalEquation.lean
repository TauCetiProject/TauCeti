/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import TauCeti.Geometry.Diffeomorphism.Group
import TauCeti.GroupTheory.Perm.Basic

/-!
# The cohomological equation of a diffeomorphism with a translation coordinate

Let `Φ` be a `C^n` self-diffeomorphism of a manifold `M` that admits a **translation
coordinate**: a `C^n` function `τ : M → ℝ` with `τ (Φ x) = τ x + 1`. Then the integer powers of
`Φ` act freely and properly on `M` in the direction of `τ`, and every `C^n` function `f` on `M`,
with values in a real normed space, is a **coboundary**: there is a `C^n` function `g` with

`g ∘ Φ - g = f`

(`Diffeomorph.exists_contMDiff_comp_sub_eq`).

The solution is an explicit locally finite sum. Let `u = χ ∘ τ`, where `χ` is the smooth transition
`Real.smoothTransition`, which vanishes on `(-∞, 0]` and is one on `[1, ∞)`. Then

`g x = ∑ₖ (u (Φᵏ x) - [k ≥ 0]) • f (Φᵏ x)`,

the sum over all integers `k`. Its `k`-th term vanishes unless `|k| < |τ x| + 1`, so the sum is
locally finite, and shifting the index by one changes the indicator `[k ≥ 0]` into `[k ≥ 1]`, which
leaves only the term `f x` in `g (Φ x) - g x`. This is how a primitive `α` on the total space of an
infinite cyclic covering is made invariant under the deck group: if the defect is exact,
`Φ^* α - α = df`, then solving `g ∘ Φ - g = f` makes `α - dg` an invariant primitive. This applies
to the Hopf manifolds `(E ∖ {0}) / ⟨c⟩` with `τ v = log ‖v‖ / log ‖c‖`.

## Main results

* `Diffeomorph.exists_contMDiff_comp_sub_eq`: for a `C^n` diffeomorphism `Φ` with a `C^n`
  translation coordinate, every `C^n` function `f` is `g ∘ Φ - g` for a `C^n` function `g`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, Springer, 1982, §5
  (sums over locally finite families and the cohomology of quotients by discrete groups).
-/

public section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Diffeomorph

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}

/-- A translation coordinate of `Φ` is translated by `k` under the `k`-th power of `Φ`. -/
theorem apply_zpow_apply_eq_add_of_apply_eq_add (Φ : M ≃ₘ^n⟮I, I⟯ M) {τ : M → ℝ}
    (hτ : ∀ x, τ (Φ x) = τ x + 1) (k : ℤ) (x : M) : τ ((Φ ^ k) x) = τ x + k := by
  -- `τ` semiconjugates `Φ` to the translation by one, hence `Φ ^ k` to the translation by `k`.
  have h : Function.Semiconj τ (toPerm Φ) (Equiv.addRight (1 : ℝ)) := fun x ↦ by
    simpa using hτ x
  have hk := h.perm_zpow_right k x
  rw [← map_zpow, toPerm_apply] at hk
  simpa using hk

/-- The `k`-th term of the explicit solution of the cohomological equation: the term
`(u (Φᵏ x) - [k ≥ 0]) • f (Φᵏ x)`, with `u = χ ∘ τ` for the smooth transition `χ`. -/
private noncomputable def coboundaryTerm (Φ : M ≃ₘ^n⟮I, I⟯ M) (τ : M → ℝ) (f : M → F) (k : ℤ)
    (x : M) : F :=
  (Real.smoothTransition (τ ((Φ ^ k) x)) - if 0 ≤ k then 1 else 0) • f ((Φ ^ k) x)

/-- The `k`-th term vanishes unless `|k| < |τ x| + 1`. -/
private theorem abs_lt_of_coboundaryTerm_ne_zero (Φ : M ≃ₘ^n⟮I, I⟯ M) {τ : M → ℝ}
    (hτ : ∀ x, τ (Φ x) = τ x + 1) {f : M → F} {k : ℤ} {x : M}
    (h : coboundaryTerm Φ τ f k x ≠ 0) : |(k : ℝ)| < |τ x| + 1 := by
  have hc := left_ne_zero_of_smul h
  rw [apply_zpow_apply_eq_add_of_apply_eq_add Φ hτ] at hc
  split_ifs at hc with hk
  · -- For `k ≥ 0` the transition is not yet one, so `τ x + k < 1`.
    have hlt : τ x + k < 1 := by
      by_contra hle
      exact hc (by rw [Real.smoothTransition.one_of_one_le (not_lt.mp hle), sub_self])
    rw [abs_of_nonneg (by exact_mod_cast hk : (0 : ℝ) ≤ k)]
    linarith [neg_abs_le (τ x)]
  · -- For `k < 0` the transition has started, so `0 < τ x + k`.
    have hlt : 0 < τ x + k := by
      by_contra hle
      exact hc (by rw [Real.smoothTransition.zero_of_nonpos (not_lt.mp hle), sub_zero])
    have hk' : (k : ℝ) < 0 := Int.cast_lt_zero.mpr (not_le.mp hk)
    rw [abs_of_neg hk']
    linarith [le_abs_self (τ x)]

/-- The terms of the explicit solution form a locally finite family. -/
private theorem locallyFinite_support_coboundaryTerm (Φ : M ≃ₘ^n⟮I, I⟯ M) {τ : M → ℝ}
    (hτc : Continuous τ) (hτ : ∀ x, τ (Φ x) = τ x + 1) (f : M → F) :
    LocallyFinite fun k ↦ support (coboundaryTerm Φ τ f k) := by
  intro x₀
  refine ⟨{y | |τ y| < |τ x₀| + 1}, (isOpen_lt (continuous_abs.comp hτc) continuous_const).mem_nhds
    (by simp), ?_⟩
  -- Every index whose term is nonzero somewhere near `x₀` satisfies `|k| < |τ x₀| + 2`.
  refine (Set.finite_Ioo (-⌈|τ x₀| + 2⌉) ⌈|τ x₀| + 2⌉).subset fun k ⟨y, hky, hy⟩ ↦ ?_
  have hk : |(k : ℝ)| < |τ x₀| + 2 := by
    have hk₁ := abs_lt_of_coboundaryTerm_ne_zero Φ hτ hky
    have hy' : |τ y| < |τ x₀| + 1 := hy
    linarith
  have hk' : |k| < ⌈|τ x₀| + 2⌉ := by
    rw [← Int.cast_lt (R := ℝ), Int.cast_abs]
    exact hk.trans_le (Int.le_ceil _)
  exact abs_lt.mp hk'

/-- The terms of the explicit solution are `C^n`. -/
private theorem contMDiff_coboundaryTerm (Φ : M ≃ₘ^n⟮I, I⟯ M) {τ : M → ℝ}
    (hτs : ContMDiff I 𝓘(ℝ) n τ) {f : M → F} (hf : ContMDiff I 𝓘(ℝ, F) n f) (k : ℤ) :
    ContMDiff I 𝓘(ℝ, F) n (coboundaryTerm Φ τ f k) := by
  have hΦ : ContMDiff I I n (Φ ^ k) := (Φ ^ k).contMDiff
  have hu : ContMDiff I 𝓘(ℝ) n fun x ↦
      Real.smoothTransition (τ ((Φ ^ k) x)) - if 0 ≤ k then 1 else 0 :=
    ((Real.smoothTransition.contDiff (n := n)).sub contDiff_const).contMDiff.comp (hτs.comp hΦ)
  exact contDiff_smul.contMDiff.comp (hu.prodMk_space (hf.comp hΦ))

/-- Shifting the base point by `Φ` shifts the index of the terms by one. -/
private theorem coboundaryTerm_apply (Φ : M ≃ₘ^n⟮I, I⟯ M) (τ : M → ℝ) (f : M → F) (k : ℤ)
    (x : M) : coboundaryTerm Φ τ f k (Φ x) =
      (Real.smoothTransition (τ ((Φ ^ (k + 1)) x)) - if 0 ≤ k then 1 else 0) •
        f ((Φ ^ (k + 1)) x) := by
  rw [coboundaryTerm, zpow_add_one, mul_apply]

/-- **The cohomological equation of a diffeomorphism with a translation coordinate.** Let `Φ` be a
`C^n` self-diffeomorphism of `M` and `τ : M → ℝ` a `C^n` function with `τ (Φ x) = τ x + 1`. Then
every `C^n` function `f` on `M` is a coboundary: `g ∘ Φ - g = f` for some `C^n` function `g`. -/
theorem exists_contMDiff_comp_sub_eq (Φ : M ≃ₘ^n⟮I, I⟯ M) {τ : M → ℝ}
    (hτs : ContMDiff I 𝓘(ℝ) n τ) (hτ : ∀ x, τ (Φ x) = τ x + 1) {f : M → F}
    (hf : ContMDiff I 𝓘(ℝ, F) n f) :
    ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) n g ∧ g ∘ Φ - g = f := by
  have hτc : Continuous τ := hτs.continuous
  have hlf := locallyFinite_support_coboundaryTerm Φ hτc hτ f
  refine ⟨fun x ↦ ∑ᶠ k, coboundaryTerm Φ τ f k x,
    contMDiff_finsum (contMDiff_coboundaryTerm Φ hτs hf) hlf, funext fun x ↦ ?_⟩
  have hfin : ∀ y, (support fun k ↦ coboundaryTerm Φ τ f k y).Finite := fun y ↦
    hlf.point_finite y
  -- Reindex the sum at `Φ x` by `k ↦ k + 1`.
  have hshift : ∑ᶠ k, coboundaryTerm Φ τ f k (Φ x) =
      ∑ᶠ k : ℤ, (Real.smoothTransition (τ ((Φ ^ k) x)) - if 1 ≤ k then 1 else 0) •
        f ((Φ ^ k) x) := by
    conv_rhs => rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ))]
    refine finsum_congr fun k ↦ ?_
    have hk : 1 ≤ k + 1 ↔ 0 ≤ k := by omega
    simp only [Equiv.coe_addRight, coboundaryTerm_apply, hk]
  -- The difference of the two sums is the single term `f x` at `k = 0`.
  have hdiff : ∀ k : ℤ,
      (Real.smoothTransition (τ ((Φ ^ k) x)) - if 1 ≤ k then 1 else 0) • f ((Φ ^ k) x) -
        coboundaryTerm Φ τ f k x = if k = 0 then f x else 0 := by
    intro k
    rw [coboundaryTerm, ← sub_smul]
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · simp [hk.ne, not_le.mpr hk, not_le.mpr (hk.trans zero_lt_one)]
    · simp
    · have hk₁ : 1 ≤ k := hk
      simp [hk.ne', hk.le, hk₁]
  have hfin' : (support fun k : ℤ ↦ (Real.smoothTransition (τ ((Φ ^ k) x)) -
      if 1 ≤ k then 1 else 0) • f ((Φ ^ k) x)).Finite := by
    refine ((hfin (Φ x)).image (· + 1)).subset fun k hk ↦ ⟨k - 1, ?_, by simp⟩
    have hk₁ : 0 ≤ k - 1 ↔ 1 ≤ k := by omega
    simpa [coboundaryTerm_apply, hk₁] using hk
  rw [Pi.sub_apply, comp_apply, hshift, ← finsum_sub_distrib hfin' (hfin x)]
  simp_rw [hdiff]
  rw [finsum_eq_single _ 0 fun k hk ↦ by simp [hk]]
  simp

end Diffeomorph
