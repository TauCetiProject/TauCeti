/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Order

/-!
# Regularity of archimedean Gamma factors at integers

The complex Gamma factor is regular at an integer exactly when that integer is positive.
The real Gamma factor is regular at an integer exactly when it is positive or odd.
The paired regularity tests determine the critical integers contributed by an individual
Hodge block: an off-diagonal pair `(p, q)` contributes `p < m ≤ q`, while a diagonal block
contributes a parity condition on `m - p`, depending on its infinity sign. Both the factor
at `m` and the dual factor at `1 - m` are tested. The statements are analytic prerequisites
for determining critical integers from a Hodge decomposition.

These are statements about analyticity, including at the native total functions' exceptional
zero values: the latter represent poles, rather than regular zeros. No finite L-value or
geometric realization is part of these tests.

## References

* P. Deligne, *Valeurs de fonctions L et périodes d'intégrales* (1979), Definition 1.3 and
  §5.3 (pp. 6 and 18 in the 2018 English translation by E. Ghate and J. Beineke).
-/

public section

namespace Complex

/-- The complex archimedean Gamma factor is analytic at exactly the positive integers. -/
@[simp]
theorem analyticAt_Gammaℂ_intCast_iff (k : ℤ) :
    AnalyticAt ℂ Gammaℂ (k : ℂ) ↔ 0 < k := by
  have hNF := TauCeti.meromorphicNFOn_Gammaℂ (Set.mem_univ (k : ℂ))
  rw [← hNF.meromorphicOrderAt_nonneg_iff_analyticAt]
  have hregular : (0 ≤ meromorphicOrderAt Gammaℂ (k : ℂ)) ↔
      meromorphicOrderAt Gammaℂ (k : ℂ) = 0 :=
    ⟨fun h ↦ le_antisymm (meromorphicOrderAt_Gammaℂ_nonpos _) h, fun h ↦ h ▸ le_rfl⟩
  rw [hregular,
    meromorphicOrderAt_Gammaℂ, meromorphicOrderAt_Gamma_eq_zero_iff, Ne,
    Gamma_eq_zero_iff, not_exists]
  constructor
  · intro h
    by_contra hk
    have hn : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    exact h (-k).toNat (by exact_mod_cast (by omega : k = -((-k).toNat : ℤ)))
  · intro hk n hn
    have : k = -(n : ℤ) := by exact_mod_cast hn
    omega

/-- The real archimedean Gamma factor is analytic at an integer exactly when it is positive
or odd; its poles are the nonpositive even integers. -/
@[simp]
theorem analyticAt_Gammaℝ_intCast_iff (k : ℤ) :
    AnalyticAt ℂ Gammaℝ (k : ℂ) ↔ 0 < k ∨ Odd k := by
  have hNF := TauCeti.meromorphicNFOn_Gammaℝ (Set.mem_univ (k : ℂ))
  rw [← hNF.meromorphicOrderAt_nonneg_iff_analyticAt]
  have hregular : (0 ≤ meromorphicOrderAt Gammaℝ (k : ℂ)) ↔
      meromorphicOrderAt Gammaℝ (k : ℂ) = 0 :=
    ⟨fun h ↦ le_antisymm (meromorphicOrderAt_Gammaℝ_nonpos _) h, fun h ↦ h ▸ le_rfl⟩
  rw [hregular,
    meromorphicOrderAt_Gammaℝ_eq_zero_iff, Ne, Gammaℝ_eq_zero_iff, not_exists]
  constructor
  · intro h
    by_cases hk : 0 < k
    · exact Or.inl hk
    right
    apply Int.not_even_iff_odd.mp
    rintro ⟨t, ht⟩
    have hn : (((-t).toNat : ℕ) : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    exact h (-t).toNat (by exact_mod_cast (by omega : k = -(2 * ((-t).toNat : ℤ))))
  · rintro (hk | hk) n hn
    · have : k = -(2 * (n : ℤ)) := by exact_mod_cast hn
      omega
    · have : k = -(2 * (n : ℤ)) := by exact_mod_cast hn
      rw [Int.odd_iff] at hk
      omega

/-- The two complex Gamma factors of an off-diagonal Hodge pair are regular exactly on
`p < m ≤ q`. The dual pair has lower Hodge index `-q`, hence the shift `1 - m + q`. -/
theorem analyticAt_Gammaℂ_sub_and_add_iff (p q m : ℤ) :
    (AnalyticAt ℂ (fun s : ℂ ↦ Gammaℂ (s - p)) (m : ℂ) ∧
      AnalyticAt ℂ (fun s : ℂ ↦ Gammaℂ (s + q)) (1 - m : ℂ)) ↔ p < m ∧ m ≤ q := by
  have hsub := analyticAt_comp_iff_of_deriv_ne_zero
    (g := Gammaℂ) (x := (m : ℂ)) (f := fun s : ℂ ↦ s - p) (by fun_prop) (by simp)
  have hadd := analyticAt_comp_iff_of_deriv_ne_zero
    (g := Gammaℂ) (x := (1 - m : ℂ)) (f := fun s : ℂ ↦ s + q) (by fun_prop) (by simp)
  simp only [Function.comp_def] at hsub hadd
  rw [hsub, hadd, ← Int.cast_sub, ← Int.cast_one, ← Int.cast_sub, ← Int.cast_add,
    analyticAt_Gammaℂ_intCast_iff, analyticAt_Gammaℂ_intCast_iff]
  omega

/-- For a diagonal Hodge block of type `(p, p)` and parity parameter `ε ∈ {0, 1}`, the
Gamma factor and its reflected dual are regular exactly on the stated parity classes.
For `ε = 0` these are the positive even and negative odd values of `m - p`; for `ε = 1`
they are the positive odd and nonpositive even values. -/
theorem analyticAt_Gammaℝ_add_sub_and_add_iff (p m : ℤ) {ε : ℕ} (hε : ε ≤ 1) :
    (AnalyticAt ℂ (fun s : ℂ ↦ Gammaℝ (s + ε - p)) (m : ℂ) ∧
      AnalyticAt ℂ (fun s : ℂ ↦ Gammaℝ (s + ε + p)) (1 - m : ℂ)) ↔
      (0 < m - p ∧ Even (m - p + ε)) ∨ (m - p ≤ 0 ∧ Odd (m - p + ε)) := by
  have hsub := analyticAt_comp_iff_of_deriv_ne_zero
    (g := Gammaℝ) (x := (m : ℂ)) (f := fun s : ℂ ↦ s + ε - p) (by fun_prop) (by simp)
  have hadd := analyticAt_comp_iff_of_deriv_ne_zero
    (g := Gammaℝ) (x := (1 - m : ℂ)) (f := fun s : ℂ ↦ s + ε + p) (by fun_prop) (by simp)
  simp only [Function.comp_def] at hsub hadd
  rw [hsub, hadd, ← Int.cast_natCast ε, ← Int.cast_add, ← Int.cast_sub,
    ← Int.cast_one, ← Int.cast_sub, ← Int.cast_add, ← Int.cast_add,
    analyticAt_Gammaℝ_intCast_iff, analyticAt_Gammaℝ_intCast_iff]
  simp only [Int.odd_iff, Int.even_iff]
  omega

end Complex
