/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.UnitEquation.SmallSolutions.SUnit

import TauCeti.NumberTheory.UnitEquation.Degenerate
import TauCeti.NumberTheory.UnitEquation.PerturbedConstants

/-!
# Subspace covers for the small-height regime of perturbed unit equations

Let `q₀ = exp ((4 n) ^ (3 n))`. For a group of tuples of `S`-units of rank at most `r` over a
number field, the small-height perturbed solutions lie in finitely many proper subspaces.
The cover uses at most `2 ^ n` subsum hyperplanes for the degenerate solutions and at most
`⌊(16 n³ q₀) ^ r⌋` times the largest nondegenerate solution count on a translated hyperplane
for the other solutions. Each translated equation is restricted to scalar-sum height below
`1 / q₀`, so all its counts are bounded by the same finite Northcott sublevel set.

The count comes from
`TauCeti.NumberField.SUnit.encard_isNondegenerateSolution_le_of_absoluteLogHeightAff_le`.
The cover bound retains the actual counts over the number field. Proposition 11.1 of ESS02
would replace the largest count by a bound depending only on `n`.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables
  which lie in a multiplicative group*, Annals of Mathematics 155 (2002), Proposition 11.1 and
  Corollary 11.3.
-/

public section

open Height IsDedekindDomain NumberField

namespace TauCeti.NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]

/-- The small-height perturbed solutions over a number field lie in a finite set of proper
subspaces. For `q₀ = exp ((4 n) ^ (3 n))`, the size is bounded by `2 ^ n` plus
`⌊(16 n³ q₀) ^ r⌋` times the supremum, over `b ∈ Γ`, of the nondegenerate solution counts for
`∑ aᵢ bᵢ wᵢ = 1` with scalar-sum height below `1 / q₀`. -/
theorem exists_finset_submodule_of_small_height {n r : ℕ} (hn : 2 ≤ n)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    {Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) {a : Fin n → K} (ha : ∀ i, a i ≠ 0) :
    let q := Real.exp ((4 * n : ℝ) ^ (3 * n))
    ∃ T : Finset (Submodule K (Fin n → K)),
      (T.card : ℕ∞) ≤ 2 ^ n + ⌊(16 * n ^ 3 * q) ^ r⌋₊ *
        (⨆ b ∈ Γ, {w : Fin n → K |
          IsNondegenerateSolution (a * fun i ↦ ((b i : Kˣ) : K)) w ∧
            scalarSumHeight w < 1 / q}.encard) ∧
      (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x ∈ Γ, ∀ z : Fin n → K,
        absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K)) ≤ 4 * n * Real.log n →
        absoluteLogHeightAff z ≤ (n : ℝ)⁻¹ * Real.exp (-((5 * n : ℝ) ^ (3 * n))) *
          (1 + absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K))) →
        ∑ i, a i * (((x i : Kˣ) : K) * z i) = 1 →
        ∃ V ∈ T, (fun i ↦ ((x i : Kˣ) : K) * z i) ∈ V := by
  classical
  intro q
  have hq : 1 ≤ q := Real.one_le_exp (by positivity)
  let A : Set (Fin n → K) := {y | IsNondegenerateSolution a y ∧ ∃ x ∈ Γ, ∃ z : Fin n → K,
    absoluteLogHeightAff (fun i ↦ ((x i : Kˣ) : K)) ≤ 4 * n * Real.log n ∧
    scalarSumHeight z < 1 / (2 * q) ∧ y = (fun i ↦ ((x i : Kˣ) : K)) * z}
  have hA : A.encard ≤ _ :=
    encard_isNondegenerateSolution_le_of_absoluteLogHeightAff_le S hr hq a
  -- The same finite product of scalar sublevel sets bounds every translated count.
  let W : Set (Fin n → K) := {w | ∀ i, logHeight₁ (w i) ≤ 1 / q * Module.finrank ℚ K}
  have hW : W.Finite := Set.Finite.pi' fun _ ↦ Northcott.finite_le _
  have hAf : A.Finite := by
    apply Set.finite_of_encard_le_coe (k := ⌊(16 * n ^ 3 * q) ^ r⌋₊ * hW.toFinset.card)
    rw [Nat.cast_mul, ← hW.encard_eq_coe_toFinset_card]
    refine hA.trans (mul_le_mul' le_rfl (iSup₂_le fun _ _ ↦ Set.encard_le_encard fun w hw i ↦ ?_))
    have hle := Finset.single_le_sum (f := fun j ↦ logHeight₁ (w j))
      (fun j _ ↦ zero_le_logHeight₁ (w j)) (Finset.mem_univ i)
    have hw' := hw.2
    rw [scalarSumHeight_eq_div, div_lt_iff₀ (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ)))]
      at hw'
    exact hle.trans hw'.le
  let line (y : Fin n → K) := Submodule.span K ({y} : Set (Fin n → K))
  obtain ⟨D, hDcard, hDproper, hDcover⟩ := exists_finset_submodule_of_not_isNondegenerateSolution ha
  refine ⟨D ∪ hAf.toFinset.image line, ?_, ?_, fun x hx z hxheight hz hsum ↦ ?_⟩
  · have hD : (D.card : ℕ∞) ≤ 2 ^ n := by exact_mod_cast (by simpa using hDcard : D.card ≤ 2 ^ n)
    calc
      _ ≤ (D.card : ℕ∞) + hAf.toFinset.card := by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
      _ ≤ _ := add_le_add hD (by simpa only [hAf.encard_eq_coe_toFinset_card] using hA)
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
