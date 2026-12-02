/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.UnitEquation.SmallSolutions.SUnit

import TauCeti.NumberTheory.UnitEquation.Degenerate
import TauCeti.NumberTheory.UnitEquation.FiniteRankReduction
import TauCeti.NumberTheory.UnitEquation.PerturbedConstants

/-!
# Subspace covers for the small-height regime of perturbed unit equations

Suppose every hyperplane of the form `∑ bᵢ wᵢ = 1` with nonzero coefficients has at most
`q₀ = exp ((4 n) ^ (3 n))` nondegenerate solutions of scalar-sum height strictly below `1 / q₀`.
Then the perturbed solutions `y = x z`, with `x` in a group of rank at most `r` and
`h_aff(x) ≤ 4 n log n`, are covered by at most `2 ^ n + q₀ (16 n³ q₀) ^ r` proper linear subspaces.
Each nondegenerate solution contributes its line through the origin, and the degenerate solutions
lie in subsum hyperplanes.

The number-field statement uses the count from
`TauCeti.NumberField.SUnit.encard_isNondegenerateSolution_le_of_absoluteLogHeightAff_le`.
The algebraic-field statement uses
`TauCeti.exists_subspaceCover_of_forall_numberField` to allow any subgroup of rank at most `r`.
The uniform bound for the small points of each hyperplane is an input to both statements.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables
  which lie in a multiplicative group*, Annals of Mathematics 155 (2002), Proposition 11.1 and
  Corollary 11.3.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]

/-- Given the degree-uniform small-point bound for hyperplanes, the small-height perturbed
solutions in rank at most `r` over a number field lie in at most `2 ^ n + q₀ (16 n³ q₀) ^ r`
proper subspaces, where `q₀ = exp ((4 n) ^ (3 n))`. -/
theorem exists_finset_submodule_of_small_height {n r : ℕ} (hn : 2 ≤ n)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    {Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {a : Fin n → K} (ha : ∀ i, a i ≠ 0)
    (hsmall : ∀ b : Fin n → K, (∀ i, b i ≠ 0) →
      {w | IsNondegenerateSolution b w ∧
        scalarSumHeight w < (Real.exp ((4 * n : ℝ) ^ (3 * n)))⁻¹}.encard ≤
        ⌊Real.exp ((4 * n : ℝ) ^ (3 * n))⌋₊) :
    ∃ T : Finset (Submodule K (Fin n → K)),
      (T.card : ℝ) ≤ 2 ^ n + Real.exp ((4 * n : ℝ) ^ (3 * n)) *
        (16 * n ^ 3 * Real.exp ((4 * n : ℝ) ^ (3 * n))) ^ r ∧
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x ∈ Γ, ∀ z : Fin n → K,
        absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K)) ≤ 4 * n * Real.log n →
        absoluteLogHeightAff z ≤ (n : ℝ)⁻¹ * Real.exp (-((5 * n : ℝ) ^ (3 * n))) *
          (1 + absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K))) →
        ∑ i, a i * (((x i : Kˣ) : K) * z i) = 1 →
        ∃ V ∈ T, (fun i ↦ ((x i : Kˣ) : K) * z i) ∈ V := by
  classical
  let q := Real.exp ((4 * n : ℝ) ^ (3 * n))
  have hq : 1 ≤ q := Real.one_le_exp (by positivity)
  let A : Set (Fin n → K) := {y | IsNondegenerateSolution a y ∧ ∃ x ∈ Γ, ∃ z : Fin n → K,
    absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K)) ≤ 4 * n * Real.log n ∧
    scalarSumHeight z < 1 / (2 * q) ∧ y = (fun i ↦ ((x i : Kˣ) : K)) * z}
  have hA : A.encard ≤ ↑(⌊(16 * n ^ 3 * q) ^ r⌋₊ * ⌊q⌋₊ : ℕ) := by
    rw [Nat.cast_mul]
    refine (encard_isNondegenerateSolution_le_of_absoluteLogHeightAff_le S hr hq a).trans ?_
    refine mul_le_mul' le_rfl (iSup₂_le fun b _ ↦ ?_)
    simpa only [one_div] using
      hsmall (a * fun i ↦ ((b i : Kˣ) : K)) (fun i ↦ mul_ne_zero (ha i) (b i : Kˣ).ne_zero)
  have hAf := Set.finite_of_encard_le_coe hA
  let line (y : Fin n → K) := Submodule.span K ({y} : Set (Fin n → K))
  obtain ⟨D, hDcard, hDproper, hDcover⟩ := exists_finset_submodule_of_not_isNondegenerateSolution ha
  have hcard : (hAf.toFinset.card : ℝ) ≤ (16 * n ^ 3 * q) ^ r * q := by
    rw [hAf.encard_eq_coe_toFinset_card, Nat.cast_le] at hA
    exact (Nat.cast_le.mpr hA).trans (by
      rw [Nat.cast_mul]
      exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (le_trans zero_le_one hq))
        (Nat.cast_nonneg _) (by positivity))
  refine ⟨D ∪ hAf.toFinset.image line, ?_, ?_, fun x hx z hxheight hz hsum ↦ ?_⟩
  · calc
      _ ≤ (D.card : ℝ) + hAf.toFinset.card := by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      _ ≤ 2 ^ n + (16 * n ^ 3 * q) ^ r * q := by
        refine add_le_add ?_ hcard
        simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
          (Nat.cast_le.mpr hDcard : (D.card : ℝ) ≤ ↑(2 ^ Fintype.card (Fin n) : ℕ))
      _ = _ := by rw [mul_comm ((16 * n ^ 3 * q) ^ r) q]
  · intro V hV
    rcases Finset.mem_union.mp hV with hVD | hVL
    · exact hDproper V hVD
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hVL
    exact (span_lt_top_of_ncard_lt_finrank (Set.finite_singleton y)
      (by simpa using Nat.lt_of_succ_le hn)).ne
  · by_cases hy : IsNondegenerateSolution a (fun i ↦ ((x i : Kˣ) : K) * z i)
    · have hz' := scalarSumHeight_lt_of_absoluteLogHeightAff_le
        (fun i ↦ Algebra.IsAlgebraic.isAlgebraic (z i)) hxheight hz
      have hyA : (fun i ↦ ((x i : Kˣ) : K) * z i) ∈ A :=
        ⟨hy, x, hx, z, hxheight, by simpa only [one_div] using hz', rfl⟩
      exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hAf.mem_toFinset.mpr hyA)),
        Submodule.subset_span (Set.mem_singleton _)⟩
    · obtain ⟨V, hV, hyV⟩ := hDcover _ hsum hy
      exact ⟨V, Finset.mem_union_left _ hV, hyV⟩

end TauCeti.NumberField.SUnit

namespace TauCeti

variable {L : Type*} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L]

/-- Given the small-point bound for hyperplanes over an algebraic extension of `ℚ`, at most
`2 ^ n + q₀ (16 n³ q₀) ^ r` proper subspaces cover the small-height perturbed solutions of
`∑ yᵢ = 1` in any subgroup of rank at most `r`, where `q₀ = exp ((4 n) ^ (3 n))`. -/
theorem exists_finset_submodule_of_small_height {n r : ℕ} (hn : 2 ≤ n)
    {Γ : Subgroup (Fin n → Lˣ)} (hr : Module.rank ℤ (Additive Γ) ≤ r)
    (hsmall : ∀ b : Fin n → L, (∀ i, b i ≠ 0) →
      {w | IsNondegenerateSolution b w ∧
        scalarSumHeight w < (Real.exp ((4 * n : ℝ) ^ (3 * n)))⁻¹}.encard ≤
        ⌊Real.exp ((4 * n : ℝ) ^ (3 * n))⌋₊) :
    ∃ T : Finset (Submodule L (Fin n → L)),
      (T.card : ℝ) ≤ 2 ^ n + Real.exp ((4 * n : ℝ) ^ (3 * n)) *
        (16 * n ^ 3 * Real.exp ((4 * n : ℝ) ^ (3 * n))) ^ r ∧
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x ∈ Γ, ∀ z : Fin n → Lˣ,
        absoluteLogHeightAff (fun i ↦ (x i : L)) ≤ 4 * n * Real.log n →
        absoluteLogHeightAff (fun i ↦ (z i : L)) ≤ (n : ℝ)⁻¹ * Real.exp (-((5 * n : ℝ) ^ (3 * n))) *
          (1 + absoluteLogHeightAff (fun i ↦ (x i : L))) →
        ∑ i, (x i : L) * (z i : L) = 1 →
        ∃ V ∈ T, (fun i ↦ (x i : L) * (z i : L)) ∈ V := by
  -- Encode the height cutoff in the perturbation budget using nonnegativity of heights.
  let φ (h : ℝ) := if h ≤ 4 * n * Real.log n then
    (n : ℝ)⁻¹ * Real.exp (-((5 * n : ℝ) ^ (3 * n))) * (1 + h) else -1
  have hcover := exists_subspaceCover_of_forall_numberField (φ := φ) (B := 2 ^ n +
      Real.exp ((4 * n : ℝ) ^ (3 * n)) * (16 * n ^ 3 * Real.exp ((4 * n : ℝ) ^ (3 * n))) ^ r)
    (by
      intro E _ S Δ _ hΔ
      have hE (b : Fin n → E) (hb : ∀ i, b i ≠ 0) :
          {w | IsNondegenerateSolution b w ∧
            scalarSumHeight w < (Real.exp ((4 * n : ℝ) ^ (3 * n)))⁻¹}.encard ≤
            ⌊Real.exp ((4 * n : ℝ) ^ (3 * n))⌋₊ := by
        let f := algebraMap E L
        refine le_trans (Set.encard_le_encard_of_injOn (f := fun w ↦ f ∘ w) ?_ ?_)
          (hsmall (f ∘ b) (fun i ↦ (map_ne_zero f).2 (hb i)))
        · exact fun w hw ↦ ⟨(isNondegenerateSolution_map_iff f.injective).2 hw.1,
            (scalarSumHeight_comp f w).trans_lt hw.2⟩
        · exact (Function.Injective.comp_left f.injective).injOn
      obtain ⟨U, hUcard, hUproper, hUcover⟩ :=
        NumberField.SUnit.exists_finset_submodule_of_small_height hn (S := S) hΔ
          (a := 1) (fun _ ↦ one_ne_zero) hE
      refine ⟨U, hUcard, hUproper, fun x hx z hz hsum ↦ ?_⟩
      have hxheight : absoluteLogHeightAff (fun i ↦ ((x i : Eˣ) : E)) ≤ 4 * n * Real.log n := by
        by_contra! hx
        have hbad := (absoluteLogHeightAff_nonneg _).trans hz
        simp only [φ, ite_eq_right hx.not_ge] at hbad
        linarith
      exact hUcover x hx _ hxheight (by simpa only [φ, ite_eq_left hxheight] using hz)
        (by simpa only [Pi.one_apply, one_mul] using hsum)) Γ hr
  obtain ⟨T, hTcard, hTproper, hTcover⟩ := hcover
  exact ⟨T, hTcard, hTproper, fun x hx z hxheight hz ↦
    hTcover x hx z (by simpa only [φ, ite_eq_left hxheight] using hz)⟩

end TauCeti
