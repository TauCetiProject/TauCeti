/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import TauCeti.Combinatorics.Additive.GowersNorm.BoxNorm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.Additive.GowersNorm.CauchySchwarz
import TauCeti.Combinatorics.Additive.GowersNorm.Seminorm
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Box norms control the cut norm

Let `X 0, …, X (k - 1)` carry probability measures `μ i`, with product `P = Measure.pi μ`, and let
`F : (∀ i, X i) → ℂ` lie in `L^(2 ^ k)(P)`. The box norm of `F` bounds its correlation with every
product `∏ j, u j` of `1`-bounded functions, each of which ignores one coordinate:

`‖∫ F * ∏ j, u j dP‖ ≤ boxNorm μ F` when `u j x` does not depend on `x j`.

For `k = 2` these are the products `u 0 (x 1) * u 1 (x 0)`. The supremum of the left-hand side is
then at least the cut norm of the kernel `F`, that is, the supremum of `‖∫ x in s ×ˢ t, F x‖` over
measurable rectangles, and it is comparable to the cut norm up to an absolute constant.

The bound is the Gowers–Cauchy–Schwarz inequality for the family with `F` at the vertex `0`,
`conj (u j)` at the vertex whose only `true` coordinate is `j`, and `1` at the other vertices.

For `k ≥ 2` the indicator of a measurable box `∏ i, s i` is such a product, so the box norm bounds
every integral `∫ x in ∏ i, s i, F x`. As the boxes generate the product σ-algebra, box norms of
dimension at least two are definite. In dimension one they are not, since there the box norm of `F`
is `‖∫ F dP‖` (`TauCeti.MeasureTheory.boxNorm_eq_norm_integral`).

## Main results

* `TauCeti.MeasureTheory.norm_integral_mul_prod_le_boxNorm`: **the box norm controls the cut norm**;
* `TauCeti.MeasureTheory.norm_integral_le_boxNorm`: `‖∫ F dP‖ ≤ boxNorm μ F`;
* `TauCeti.MeasureTheory.norm_setIntegral_pi_le_boxNorm`: for `k ≥ 2`, the integral of `F` over a
  measurable box is at most `boxNorm μ F` in norm;
* `TauCeti.MeasureTheory.boxNorm_eq_zero_iff`: for `k ≥ 2`, the box norm of `F` vanishes if and only
  if `F` vanishes almost everywhere.

## References

* W. T. Gowers, *Hypergraph regularity and the multidimensional Szemerédi theorem*, Ann. of Math.
  166 (2007) 897–946.
* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B, (B.7).
-/

public section

open MeasureTheory Finset ComplexConjugate TauCeti.DiscreteCube
open scoped ENNReal

namespace TauCeti.MeasureTheory

variable {k : ℕ} {X : Fin k → Type*}

/-- The family of the cut-norm bound: `F` at the vertex `0`, `conj (u j)` at the vertex
`Pi.single j true`, and `1` at the other vertices. -/
private noncomputable def cutFamily (F : (∀ i, X i) → ℂ) (u : Fin k → (∀ i, X i) → ℂ)
    (ω : Fin k → Bool) (x : ∀ i, X i) : ℂ :=
  (if ω = 0 then F x else 1) * ∏ j, if ω = Pi.single j true then conj (u j x) else 1

private theorem cutFamily_zero (F : (∀ i, X i) → ℂ) (u : Fin k → (∀ i, X i) → ℂ) :
    cutFamily F u 0 = F := by
  ext x
  have h (j : Fin k) : (0 : Fin k → Bool) ≠ Pi.single j true :=
    (Pi.single_ne_zero_iff.2 (by simp [Bool.zero_eq_false])).symm
  simp [cutFamily, h]

private theorem cutFamily_of_ne_zero (F : (∀ i, X i) → ℂ) (u : Fin k → (∀ i, X i) → ℂ)
    {ω : Fin k → Bool} (hω : ω ≠ 0) :
    cutFamily F u ω = fun x ↦ ∏ j, if ω = Pi.single j true then conj (u j x) else 1 := by
  ext x
  simp [cutFamily, hω]

/-- When `u j` ignores the coordinate `j`, the product over the cube of `cutFamily F u` at the box
spanned by `x⁰, x¹` depends only on `x⁰`: the vertex `Pi.single j true` of the box differs from `x⁰`
in the coordinate `j` alone. -/
private theorem prod_conjPow_cutFamily (F : (∀ i, X i) → ℂ) {u : Fin k → (∀ i, X i) → ℂ}
    (hu : ∀ j, DependsOn (u j) {j}ᶜ) (x₀ x₁ : ∀ i, X i) :
    ∏ ω, conjPow ω (cutFamily F u ω (select ω x₀ x₁)) = F x₀ * ∏ j, u j x₀ := by
  simp only [cutFamily, map_mul, map_prod, prod_mul_distrib]
  rw [prod_comm]
  congr 1
  · rw [Fintype.prod_eq_single 0 fun ω hω ↦ by simp [hω]]
    simp
  · refine prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.prod_eq_single (Pi.single j true) fun ω hω ↦ by simp [hω]]
    have hone : hammingNorm (Pi.single j true : Fin k → Bool) = 1 :=
      hammingNorm_eq_one_iff_exists_eq_single.2 ⟨j, true, by simp [Bool.zero_eq_false], rfl⟩
    have hodd : Odd (hammingNorm (Pi.single j true : Fin k → Bool)) := hone ▸ odd_one
    rw [ite_eq_left rfl, conjPow_apply_of_odd hodd, Complex.conj_conj]
    refine hu j fun i hi ↦ ?_
    simp [select_apply, Pi.single_eq_of_ne (by simpa using hi : i ≠ j), Bool.zero_eq_false]

variable [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))

/-- Away from the vertex `0`, the functions of `cutFamily F u` are almost everywhere `1`-bounded
when the `u j` are. -/
private theorem ae_norm_cutFamily_le_one (F : (∀ i, X i) → ℂ) {u : Fin k → (∀ i, X i) → ℂ}
    (hu : ∀ j, ∀ᵐ x ∂Measure.pi μ, ‖u j x‖ ≤ 1) {ω : Fin k → Bool} (hω : ω ≠ 0) :
    ∀ᵐ x ∂Measure.pi μ, ‖cutFamily F u ω x‖ ≤ 1 := by
  filter_upwards [ae_all_iff.2 hu] with x hx
  rw [cutFamily_of_ne_zero F u hω, norm_prod]
  refine prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  split_ifs <;> simp [hx j]

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- **The box norm controls the cut norm.** In positive dimension, for `F` in `L^(2 ^ k)` and
almost everywhere `1`-bounded functions `u j` such that `u j x` does not depend on the coordinate
`x j`, the norm of `∫ F * ∏ j, u j` is at most the box norm of `F`. -/
theorem norm_integral_mul_prod_le_boxNorm (hk : k ≠ 0) {F : (∀ i, X i) → ℂ}
    (hF : MemLp F (2 ^ k) (Measure.pi μ)) {u : Fin k → (∀ i, X i) → ℂ}
    (hu : ∀ j, AEStronglyMeasurable (u j) (Measure.pi μ))
    (hu_le : ∀ j, ∀ᵐ x ∂Measure.pi μ, ‖u j x‖ ≤ 1) (hu_dep : ∀ j, DependsOn (u j) {j}ᶜ) :
    ‖∫ x, F x * ∏ j, u j x ∂Measure.pi μ‖ ≤ boxNorm μ F := by
  have hmem (ω : Fin k → Bool) : MemLp (cutFamily F u ω) (2 ^ k) (Measure.pi μ) := by
    rcases eq_or_ne ω 0 with rfl | hω
    · rwa [cutFamily_zero]
    refine .of_bound ?_ 1 (ae_norm_cutFamily_le_one μ F hu_le hω)
    rw [cutFamily_of_ne_zero F u hω]
    refine Finset.aestronglyMeasurable_fun_prod _ fun j _ ↦ ?_
    split_ifs
    exacts [Complex.continuous_conj.comp_aestronglyMeasurable (hu j), aestronglyMeasurable_const]
  have hinner : boxInner μ (cutFamily F u) = ∫ x, F x * ∏ j, u j x ∂Measure.pi μ := by
    simp only [boxInner_def, prod_conjPow_cutFamily F hu_dep]
    simpa using integral_fun_fst (μ := Measure.pi μ) (ν := Measure.pi μ)
      fun x ↦ F x * ∏ j, u j x
  rw [← hinner]
  refine (norm_boxInner_le μ hk _ hmem).trans ?_
  rw [← mul_prod_erase univ _ (mem_univ 0), cutFamily_zero]
  refine mul_le_of_le_one_right (boxNorm_nonneg μ hk F) <|
    prod_le_one₀ (fun ω _ ↦ boxNorm_nonneg μ hk _) fun ω hω ↦ ?_
  exact boxNorm_le_of_ae_norm_le μ (ae_norm_cutFamily_le_one μ F hu_le (ne_of_mem_erase hω))

/-- In positive dimension, the norm of the integral of a function in `L^(2 ^ k)` is at most its box
norm. In dimension one the two are equal (`TauCeti.MeasureTheory.boxNorm_eq_norm_integral`). -/
theorem norm_integral_le_boxNorm (hk : k ≠ 0) {F : (∀ i, X i) → ℂ}
    (hF : MemLp F (2 ^ k) (Measure.pi μ)) : ‖∫ x, F x ∂Measure.pi μ‖ ≤ boxNorm μ F := by
  simpa using norm_integral_mul_prod_le_boxNorm μ hk hF (u := fun _ _ ↦ 1)
    (fun _ ↦ aestronglyMeasurable_const) (by simp) fun _ _ _ _ ↦ rfl

/-- **Integrals over boxes.** In dimension at least two, the norm of the integral of a function in
`L^(2 ^ k)` over a measurable box is at most its box norm. In dimension one this fails: a function
of integral zero has box norm zero. -/
theorem norm_setIntegral_pi_le_boxNorm (hk : 2 ≤ k) {F : (∀ i, X i) → ℂ}
    (hF : MemLp F (2 ^ k) (Measure.pi μ)) {s : ∀ i, Set (X i)} (hs : ∀ i, MeasurableSet (s i)) :
    ‖∫ x in Set.univ.pi s, F x ∂Measure.pi μ‖ ≤ boxNorm μ F := by
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
  have hmeas (j : Fin k) : MeasurableSet (({j}ᶜ : Set (Fin k)).pi s) :=
    .pi (Set.to_countable _) fun i _ ↦ hs i
  -- Every coordinate is constrained by the box that leaves out some other coordinate `j`.
  have hinter : ⋂ j ∈ (univ : Finset (Fin k)), ({j}ᶜ : Set (Fin k)).pi s = Set.univ.pi s := by
    ext x
    simp only [mem_univ, Set.iInter_true, Set.mem_iInter, Set.mem_pi, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_univ, true_implies]
    refine ⟨fun h i ↦ ?_, fun h _ i _ ↦ h i⟩
    obtain ⟨j, hj⟩ := exists_ne i
    exact h j i hj.symm
  have hprod (x : ∀ i, X i) : (Set.univ.pi s).indicator F x =
      F x * ∏ j, (({j}ᶜ : Set (Fin k)).pi s).indicator (fun _ ↦ 1) x := by
    rw [prod_indicator_const_apply, hinter]
    by_cases hx : x ∈ Set.univ.pi s <;> simp [hx]
  rw [← integral_indicator (.univ_pi hs), integral_congr_ae (ae_of_all _ hprod)]
  refine norm_integral_mul_prod_le_boxNorm μ (by lia) hF
    (fun j ↦ aestronglyMeasurable_const.indicator (hmeas j))
    (fun j ↦ ae_of_all _ fun x ↦ (norm_indicator_le_norm_self _ x).trans (by simp)) ?_
  exact fun j x y hxy ↦ Set.indicator_const_eq_indicator_const <|
    forall₂_congr fun i hi ↦ by rw [hxy i hi]

/-- **Box norms of dimension at least two are definite**: the box norm of a function in
`L^(2 ^ k)` vanishes if and only if the function vanishes almost everywhere. -/
theorem boxNorm_eq_zero_iff (hk : 2 ≤ k) {F : (∀ i, X i) → ℂ}
    (hF : MemLp F (2 ^ k) (Measure.pi μ)) : boxNorm μ F = 0 ↔ F =ᵐ[Measure.pi μ] 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [boxNorm_congr_ae μ h, boxNorm_zero]⟩
  have hint : Integrable F (Measure.pi μ) := hF.integrable (one_le_pow₀ one_le_two)
  refine ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
    (fun _ : Unit ↦ Set.univ) (fun _ ↦ ⟨fun _ ↦ Set.univ, fun _ _ ↦ .univ, Set.pi_univ _⟩)
    (Set.iUnion_const _) (fun _ ↦ hint.integrableOn) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact norm_le_zero_iff.1 <|
    h ▸ norm_setIntegral_pi_le_boxNorm μ hk hF fun i ↦ hs i (Set.mem_univ i)

end TauCeti.MeasureTheory
