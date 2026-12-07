/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.AmenableTrace.Basic
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.NormUnitalization
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.TwoNormUnitalization

/-!
# Unital approximants of amenable traces

On a unital C⋆-algebra `A`, the completely positive contractions `φ : A → M_k` in the definitions
of amenable, quasidiagonal and uniform amenable traces may be taken unital, `φ(1) = 1`, as soon as
`τ(1) = 1`. A unital completely positive map into `M_k` is contractive, so one direction is
immediate.

For the other, apply the definition to `F ∪ {1}`; then `tr_k φ(1)` is close to `τ(1) = 1`.

* For amenable and uniform amenable traces, the 2-norm unitalization
  (`CompletelyPositiveMap.exists_unital_normalizedTwoNorm_sub_le`) replaces `φ` by a unital `ψ`
  into the same `M_k`, with 2-norm defects and trace recovery errors changed by `O(δ^{1/2})`, where
  `1 - δ ≤ re tr_k φ(1)`.
* For quasidiagonal traces, the 2-norm unitalization does not control operator-norm defects.
  Instead `φ(1)` is almost a projection, as `‖φ(1) - φ(1)²‖` is the norm defect of `φ` at `(1, 1)`,
  and the norm unitalization
  (`CompletelyPositiveMap.exists_unital_normalizedTrace_sub_le`) compresses `φ` to the corner of
  the spectral projection `χ_{[1/2, ∞)}(φ(1))`, of size `r ≤ k`, and renormalizes it. This keeps
  the norm defects and the trace recovery errors up to `O(η^{1/2})`, `η` being the error of `φ`
  on `F ∪ {1}`.

## Main results

* `PositiveContinuousLinearMap.isAmenableTrace_iff_exists_unital`,
  `PositiveContinuousLinearMap.isQuasidiagonalTrace_iff_exists_unital` and
  `PositiveContinuousLinearMap.isUniformAmenableTrace_iff_exists_unital`: for `τ(1) = 1`, each of
  the three properties holds exactly when its approximants can be taken unital completely
  positive.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*,
  Mem. Amer. Math. Soc. 184 (2006), no. 865; arXiv:math/0304009v2, Lemma 2.7.
-/

public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder

namespace PositiveContinuousLinearMap

open CStarMatrix

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {τ : A →P[ℂ] ℂ}

/-- An error `η ∈ (0, 1/8]` with `η + Cη^{1/2} < ε`, used to choose the error of the given
approximants. -/
private theorem exists_add_mul_sqrt_lt (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 8 ∧ η + C * √η < ε := by
  have hc : Continuous fun η : ℝ ↦ η + C * √η := by fun_prop
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), η + C * √η < ε :=
    (hc.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hε)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), η < 1 / 8 := eventually_lt_nhds (by norm_num)
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  exact ⟨η, h3, h2.le, h1⟩

/-- **Unital approximants of amenable traces.** If `τ(1) = 1`, then `τ` is amenable exactly when
for every finite `F ⊆ A` and `ε > 0` some unital completely positive `φ : A → M_k` satisfies
`‖φ(ab) - φ(a)φ(b)‖₂ < ε` and `|tr_k(φ(a)) - τ(a)| < ε` for all `a, b ∈ F`. -/
theorem isAmenableTrace_iff_exists_unital (hτ : τ 1 = 1) : τ.IsAmenableTrace ↔
    ∀ (F : Finset A) (ε : ℝ), 0 < ε → ∃ (k : ℕ) (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ),
      φ 1 = 1 ∧ (∀ a ∈ F, ∀ b ∈ F, normalizedTwoNorm (φ (a * b) - φ a * φ b) < ε) ∧
      ∀ a ∈ F, ‖normalizedTrace (φ a) - τ a‖ < ε := by
  classical
  refine ⟨fun h F ε hε ↦ ?_, fun h ↦ isAmenableTrace_iff.2 fun F ε hε ↦ ?_⟩
  · have : Nontrivial A := nontrivial_of_ne 1 0 fun h ↦ by simp [h] at hτ
    obtain ⟨M, hM, hFM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ F, ‖a‖ ≤ M :=
      ⟨_, by positivity, fun a ha ↦ Finset.single_le_sum (fun b _ ↦ norm_nonneg b) ha⟩
    obtain ⟨η, hη0, -, hηε⟩ := exists_add_mul_sqrt_lt (6 * M * M + 2 * M) hε
    obtain ⟨k, φ, hφ, hmul, htr⟩ := isAmenableTrace_iff.1 h (insert 1 F) η hη0
    have h1 : ‖normalizedTrace (φ 1) - 1‖ ≤ η := by
      simpa [hτ] using (htr 1 (Finset.mem_insert_self 1 F)).le
    have hre : 1 - η ≤ (normalizedTrace (φ 1)).re := by
      have := (Complex.abs_re_le_norm _).trans h1
      rw [Complex.sub_re, Complex.one_re, abs_le] at this
      linarith
    obtain ⟨ψ, hψ1, -, -, hψtr, hψmul⟩ :=
      CompletelyPositiveMap.exists_unital_normalizedTwoNorm_sub_le φ hφ hre
    refine ⟨k, ψ, hψ1, fun a ha b hb ↦ ?_, fun a ha ↦ ?_⟩
    · have ha' := hFM a ha
      have hb' := hFM b hb
      calc _ ≤ _ := hψmul a b
        _ < η + 6 * M * M * √η :=
          add_lt_add_of_lt_of_le
            (hmul a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)) (by gcongr)
        _ ≤ η + (6 * M * M + 2 * M) * √η := by gcongr; linarith
        _ < ε := hηε
    · have ha' := hFM a ha
      calc _ ≤ ‖normalizedTrace (ψ a) - normalizedTrace (φ a)‖ + ‖normalizedTrace (φ a) - τ a‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 2 * M * √η + η :=
          add_lt_add_of_le_of_lt ((hψtr a).trans (by gcongr))
            (htr a (Finset.mem_insert_of_mem ha))
        _ ≤ η + (6 * M * M + 2 * M) * √η := by
          nlinarith [mul_nonneg (mul_nonneg hM hM) (Real.sqrt_nonneg η)]
        _ < ε := hηε
  · obtain ⟨k, φ, hφ1, hmul, htr⟩ := h F ε hε
    exact ⟨k, φ, (CompletelyPositiveMapClass.norm_map_one_le_one_iff φ).1
      (hφ1 ▸ CStarRing.norm_one_le), hmul, htr⟩

/-- **Unital approximants of uniform amenable traces.** If `τ(1) = 1`, then `τ` is uniform
amenable exactly when for every finite `F ⊆ A` and `ε > 0` some unital completely positive
`φ : A → M_k` satisfies `‖φ(ab) - φ(a)φ(b)‖₂ < ε` for all `a, b ∈ F` and
`|tr_k(φ(a)) - τ(a)| ≤ ε‖a‖` for all `a ∈ A`. -/
theorem isUniformAmenableTrace_iff_exists_unital (hτ : τ 1 = 1) : τ.IsUniformAmenableTrace ↔
    ∀ (F : Finset A) (ε : ℝ), 0 < ε → ∃ (k : ℕ) (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ),
      φ 1 = 1 ∧ (∀ a ∈ F, ∀ b ∈ F, normalizedTwoNorm (φ (a * b) - φ a * φ b) < ε) ∧
      ∀ a, ‖normalizedTrace (φ a) - τ a‖ ≤ ε * ‖a‖ := by
  refine ⟨fun h F ε hε ↦ ?_, fun h ↦ isUniformAmenableTrace_iff.2 fun F ε hε ↦ ?_⟩
  · have : Nontrivial A := nontrivial_of_ne 1 0 fun h ↦ by simp [h] at hτ
    obtain ⟨M, hM, hFM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ F, ‖a‖ ≤ M :=
      ⟨_, by positivity, fun a ha ↦ Finset.single_le_sum (fun b _ ↦ norm_nonneg b) ha⟩
    obtain ⟨η, hη0, -, hηε⟩ := exists_add_mul_sqrt_lt (6 * M * M + 2) hε
    obtain ⟨k, φ, hφ, hmul, htr⟩ := isUniformAmenableTrace_iff.1 h F η hη0
    have h1 : ‖normalizedTrace (φ 1) - 1‖ ≤ η := by
      simpa [hτ, CStarRing.norm_one] using htr 1
    have hre : 1 - η ≤ (normalizedTrace (φ 1)).re := by
      have := (Complex.abs_re_le_norm _).trans h1
      rw [Complex.sub_re, Complex.one_re, abs_le] at this
      linarith
    obtain ⟨ψ, hψ1, -, -, hψtr, hψmul⟩ :=
      CompletelyPositiveMap.exists_unital_normalizedTwoNorm_sub_le φ hφ hre
    refine ⟨k, ψ, hψ1, fun a ha b hb ↦ ?_, fun a ↦ ?_⟩
    · have ha' := hFM a ha
      have hb' := hFM b hb
      calc _ ≤ _ := hψmul a b
        _ < η + 6 * M * M * √η := add_lt_add_of_lt_of_le (hmul a ha b hb) (by gcongr)
        _ ≤ η + (6 * M * M + 2) * √η := by gcongr; linarith
        _ < ε := hηε
    · calc _ ≤ ‖normalizedTrace (ψ a) - normalizedTrace (φ a)‖ + ‖normalizedTrace (φ a) - τ a‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * ‖a‖ * √η + η * ‖a‖ := add_le_add (hψtr a) (htr a)
        _ = (η + 2 * √η) * ‖a‖ := by ring
        _ ≤ ε * ‖a‖ := by
          gcongr
          nlinarith [Real.sqrt_nonneg η, mul_nonneg (mul_nonneg hM hM) (Real.sqrt_nonneg η)]
  · obtain ⟨k, φ, hφ1, hmul, htr⟩ := h F ε hε
    exact ⟨k, φ, (CompletelyPositiveMapClass.norm_map_one_le_one_iff φ).1
      (hφ1 ▸ CStarRing.norm_one_le), hmul, htr⟩

/-- **Unital approximants of quasidiagonal traces.** If `τ(1) = 1`, then `τ` is quasidiagonal
exactly when for every finite `F ⊆ A` and `ε > 0` some unital completely positive `φ : A → M_k`
satisfies `‖φ(ab) - φ(a)φ(b)‖ < ε` and `|tr_k(φ(a)) - τ(a)| < ε` for all `a, b ∈ F`. -/
theorem isQuasidiagonalTrace_iff_exists_unital (hτ : τ 1 = 1) : τ.IsQuasidiagonalTrace ↔
    ∀ (F : Finset A) (ε : ℝ), 0 < ε → ∃ (k : ℕ) (φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ),
      φ 1 = 1 ∧ (∀ a ∈ F, ∀ b ∈ F, ‖φ (a * b) - φ a * φ b‖ < ε) ∧
      ∀ a ∈ F, ‖normalizedTrace (φ a) - τ a‖ < ε := by
  classical
  refine ⟨fun h F ε hε ↦ ?_, fun h ↦ isQuasidiagonalTrace_iff.2 fun F ε hε ↦ ?_⟩
  · obtain ⟨M, hM, hFM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ F, ‖a‖ ≤ M :=
      ⟨_, by positivity, fun a ha ↦ Finset.single_le_sum (fun b _ ↦ norm_nonneg b) ha⟩
    obtain ⟨η, hη0, hη8, hηε⟩ := exists_add_mul_sqrt_lt (17 * M * M + 10 * M) hε
    obtain ⟨k, φ, hφ, hmul, htr⟩ := isQuasidiagonalTrace_iff.1 h (insert 1 F) η hη0
    have h1 : ‖normalizedTrace (φ 1) - 1‖ ≤ η := by
      simpa [hτ] using (htr 1 (Finset.mem_insert_self 1 F)).le
    -- `φ(1)` is almost a projection: `φ(1) - φ(1)²` is the norm defect of `φ` at `(1, 1)`
    have hδ : ‖φ 1 - φ 1 ^ 2‖ ≤ η := by
      simpa [pow_two] using (hmul 1 (Finset.mem_insert_self 1 F) 1 (Finset.mem_insert_self 1 F)).le
    obtain ⟨r, ψ, hψ1, hψtr, hψmul⟩ :=
      CompletelyPositiveMap.exists_unital_normalizedTrace_sub_le hφ hδ hη8 h1
    have hsq : η ≤ √η := Real.le_sqrt_of_sq_le (by nlinarith)
    have hsq3 : √(η + 2 * η) ≤ 2 * √η :=
      Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hη0.le]; linarith⟩
    refine ⟨r, ψ, hψ1, fun a ha b hb ↦ ?_, fun a ha ↦ ?_⟩
    · have ha' := hFM a ha
      have hb' := hFM b hb
      calc _ ≤ _ := hψmul a b
        _ < η + 17 * η * M * M :=
          add_lt_add_of_lt_of_le
            (hmul a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)) (by gcongr)
        _ ≤ η + (17 * M * M + 10 * M) * √η := by
          nlinarith [mul_nonneg hM hM, mul_nonneg hM (Real.sqrt_nonneg η)]
        _ < ε := hηε
    · have ha' := hFM a ha
      calc _ ≤ ‖normalizedTrace (ψ a) - normalizedTrace (φ a)‖ + ‖normalizedTrace (φ a) - τ a‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < (η + 7 * η + √(η + 2 * η)) * M + η :=
          add_lt_add_of_le_of_lt ((hψtr a).trans (by gcongr))
            (htr a (Finset.mem_insert_of_mem ha))
        _ ≤ η + (17 * M * M + 10 * M) * √η := by
          nlinarith [mul_nonneg hM hM, mul_nonneg hM (Real.sqrt_nonneg η)]
        _ < ε := hηε
  · obtain ⟨k, φ, hφ1, hmul, htr⟩ := h F ε hε
    exact ⟨k, φ, (CompletelyPositiveMapClass.norm_map_one_le_one_iff φ).1
      (hφ1 ▸ CStarRing.norm_one_le), hmul, htr⟩

end PositiveContinuousLinearMap
