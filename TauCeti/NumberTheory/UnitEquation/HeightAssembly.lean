/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.ScalarSum
public import TauCeti.NumberTheory.UnitEquation.FiniteRankReduction
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import TauCeti.NumberTheory.UnitEquation.PerturbedConstants
import TauCeti.NumberTheory.UnitEquation.SmallSolutions.Cover

/-!
# Combining the two height regimes for perturbed unit equations

A uniform count for nondegenerate points of very small scalar-sum height bounds the size of
the small-height subspace cover obtained by translating about the packing centres. A uniform
cover for the large-height regime then suffices for a cover over any algebraic extension of
the rationals. The cutoff belongs to the small-height regime.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie
  in a multiplicative group*, Annals of Mathematics 155 (2002), §6 and §§10–12.
-/

public section

open IsDedekindDomain NumberField Real

namespace TauCeti

variable {n r : ℕ}

/-- Suppose that, over each number field inside the algebraic extension `L/ℚ`, the
nondegenerate solutions of `∑ bᵢwᵢ = 1` of scalar-sum height below `1/q₀` number at
most `q₀ = exp ((4n)^(3n))`, and that the large-height perturbed solutions have the
uniform cover in `hlarge`. Then at most `exp ((5n)^(3n) (r + 1))` proper subspaces
cover all perturbed solutions over `L`. The group over `L` may have infinitely many
generators. -/
theorem exists_subspaceCover_of_height_bounds
    {L : Type*} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] (hn : 2 ≤ n)
    (hsmall : ∀ (E : IntermediateField ℚ L) [NumberField E] (b : Fin n → E), (∀ i, b i ≠ 0) →
      {w : Fin n → E | IsNondegenerateSolution b w ∧
        scalarSumHeight w < 1 / exp ((4 * n : ℝ) ^ (3 * n))}.encard ≤
        ⌊exp ((4 * n : ℝ) ^ (3 * n))⌋₊)
    (hlarge : ∀ (E : IntermediateField ℚ L) [NumberField E] (S : Finset (HeightOneSpectrum (𝓞 E)))
      (Δ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 E))).unit E)),
      Δ.FG → Module.rank ℤ (Additive Δ) ≤ r →
      ∃ T : Finset (Submodule E (Fin n → E)),
        (T.card : ℝ) ≤ 2 ^ (2 * (n + 9) ^ 2) * (8 * n ^ 2 + 2 * n : ℝ) ^ (n + 4 + r) ∧
        (∀ V ∈ T, V ≠ ⊤) ∧
        ∀ x ∈ Δ, ∀ z : Fin n → (S : Set (HeightOneSpectrum (𝓞 E))).unit E,
          let h := absoluteLogHeightAff (fun i ↦ ((x i : Eˣ) : E))
          let y : Fin n → E := fun i ↦ ((x i : Eˣ) : E) * (z i : Eˣ)
          4 * n * log n < h →
          absoluteLogHeightAff (fun i ↦ ((z i : Eˣ) : E)) ≤
            (n : ℝ)⁻¹ * exp (-((5 * n : ℝ) ^ (3 * n))) * (1 + h) →
          ∑ i, y i = 1 → ∃ V ∈ T, y ∈ V)
    (Γ : Subgroup (Fin n → Lˣ)) (hΓ : Module.rank ℤ (Additive Γ) ≤ r) :
    ∃ U : Finset (Submodule L (Fin n → L)),
      (U.card : ℝ) ≤ exp ((5 * n : ℝ) ^ (3 * n) * (r + 1)) ∧
      (∀ V ∈ U, V ≠ ⊤) ∧
      ∀ x ∈ Γ, ∀ z : Fin n → Lˣ,
        let h := absoluteLogHeightAff (fun i ↦ (x i : L))
        let y : Fin n → L := fun i ↦ (x i : L) * (z i : L)
        absoluteLogHeightAff (fun i ↦ (z i : L)) ≤
          (n : ℝ)⁻¹ * exp (-((5 * n : ℝ) ^ (3 * n))) * (1 + h) →
        ∑ i, y i = 1 → ∃ V ∈ U, y ∈ V := by
  classical
  refine exists_subspaceCover_of_forall_numberField
    (φ := fun h ↦ (n : ℝ)⁻¹ * exp (-((5 * n : ℝ) ^ (3 * n))) * (1 + h))
    (fun E _ S Δ hfg hr ↦ ?_) Γ hΓ
  obtain ⟨T, hT, hTproper, hTcover⟩ := hlarge E S Δ hfg hr
  obtain ⟨W, hW, hWproper, hWcover⟩ :=
    NumberField.SUnit.exists_finset_submodule_of_small_height hn hr
      (a := (1 : Fin n → E)) (fun _ ↦ by simp)
  -- The degree-uniform count bounds the supremum over the translated equations.
  let q := exp ((4 * n : ℝ) ^ (3 * n))
  have hq : 0 ≤ q := (exp_pos _).le
  have hcount : (⨆ b ∈ Δ, {w : Fin n → E |
      IsNondegenerateSolution ((1 : Fin n → E) * fun i ↦ ((b i : Eˣ) : E)) w ∧
        scalarSumHeight w < 1 / q}.encard) ≤ (⌊q⌋₊ : ℕ∞) := by
    refine iSup₂_le fun b _ ↦ ?_
    simpa only [one_mul] using hsmall E (fun i ↦ ((b i : Eˣ) : E)) (fun _ ↦ by simp)
  have hW' : (W.card : ℝ) ≤ 2 ^ n + (16 * n ^ 3 * q) ^ r * q := by
    have hWnat : W.card ≤ 2 ^ n + ⌊(16 * n ^ 3 * q) ^ r⌋₊ * ⌊q⌋₊ := by
      apply Nat.cast_le (α := ℕ∞) |>.mp
      push_cast
      exact hW.trans (add_le_add_right (mul_le_mul' le_rfl hcount) _)
    have hWreal : (W.card : ℝ) ≤ 2 ^ n + (⌊(16 * n ^ 3 * q) ^ r⌋₊ : ℝ) * ⌊q⌋₊ := by
      exact_mod_cast hWnat
    have hb : 0 ≤ (16 * (n : ℝ) ^ 3 * q) ^ r := pow_nonneg (mul_nonneg (by positivity) hq) _
    exact hWreal.trans (add_le_add_right
      (mul_le_mul (Nat.floor_le hb) (Nat.floor_le hq) (Nat.cast_nonneg _) hb) _)
  refine ⟨T ∪ W, ?_, ?_, ?_⟩
  · calc
      ((T ∪ W).card : ℝ) ≤ (T.card : ℝ) + W.card := by
        exact_mod_cast Finset.card_union_le T W
      _ ≤ _ := add_le_add hT hW'
      _ ≤ exp ((5 * n : ℝ) ^ (3 * n) * (r + 1)) := by
        have hbound := (two_pow_mul_pow_add_two_pow_add_exp_mul_pow_lt_exp hn r).le
        simpa only [q, add_assoc, mul_comm q ((16 * n ^ 3 * q) ^ r)] using hbound
  · intro V hV
    exact (Finset.mem_union.mp hV).elim (hTproper V) (hWproper V)
  · intro x hx z hz hy
    rcases le_or_gt (absoluteLogHeightAff fun i ↦ ((x i : Eˣ) : E)) (4 * n * log n) with hh | hh
    · obtain ⟨V, hV, hyV⟩ := hWcover x hx (fun i ↦ ((z i : Eˣ) : E)) hh hz
        (by simpa only [Pi.one_apply, one_mul] using hy)
      exact ⟨V, Finset.mem_union_right _ hV, hyV⟩
    · obtain ⟨V, hV, hyV⟩ := hTcover x hx z hh hz hy
      exact ⟨V, Finset.mem_union_left _ hV, hyV⟩

end TauCeti
