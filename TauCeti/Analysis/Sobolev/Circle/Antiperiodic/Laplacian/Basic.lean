/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Antiperiodic.Basic
public import TauCeti.Analysis.Sobolev.Circle.Laplacian
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The antiperiodic Fourier spectrum for the Möbius line

On the circle of length `4π`, the subspace antiperiodic under a translation by `2π`
has frequencies `(2j + 1)/2` and their negatives. The Fourier Laplacian on this complex
coefficient model has eigenvalues `(j + 1/2)²` of multiplicity two, beginning at `1/4`.

The Fourier eigenspaces in this file are defined on the scalar double-cover model.
-/

public noncomputable section

open Real Set
open scoped Real

namespace TauCeti.CircleSobolev

local notation "H[" s "]" => CircleSobolev s ℂ

/-- The antiperiodic eigenspace of the Fourier Laplacian at a real eigenvalue `μ`, on the
circle of length `4π` with antiperiod `2π`. -/
def antiperiodicLaplacianEigenspace (μ : ℝ) : Submodule ℂ H[2] :=
  antiperiodic 2 ℂ ⊓ LinearMap.ker
    ((laplacian (4 * π) (by norm_num : (0 : ℝ) + 2 ≤ 2)).toLinearMap -
      (μ : ℂ) • (inclusion (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap)

private theorem fourPi_symbol (n : ℤ) :
    (2 * π * (n : ℝ) / (4 * π)) ^ 2 = ((n : ℝ) / 2) ^ 2 := by
  congr 1
  field_simp [pi_ne_zero]
  ring

private theorem eigenspace_eq_supported (μ : ℝ) :
    antiperiodicLaplacianEigenspace μ =
      supported 2 ℂ {n | Odd n ∧ μ = ((n : ℝ) / 2) ^ 2} := by
  have hc : (fun _ : ℤ ↦ (μ : ℂ)) =O[Filter.cofinite] weight 2 :=
    Asymptotics.IsBigO.of_bound ‖(μ : ℂ)‖ (Filter.Eventually.of_forall fun n ↦ by
      rw [norm_weight]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_weight (by norm_num) n))
  have hp := (isTheta_laplacianSymbol (by positivity : 4 * π ≠ 0)).1.sub hc
  have he : (laplacian (4 * π) (by norm_num : (0 : ℝ) + 2 ≤ 2)).toLinearMap -
      (μ : ℂ) • (inclusion (by norm_num : (0 : ℝ) ≤ 2)).toLinearMap =
      (fourierMultiplier (fun n ↦ laplacianSymbol (4 * π) n - (μ : ℂ)) hp
        (by norm_num : (0 : ℝ) + 2 ≤ 2) : H[2] →L[ℂ] H[0]).toLinearMap := by
    apply LinearMap.ext
    intro a
    apply coeff_injective
    funext n
    simp [laplacianSymbol_def, sub_mul]
  rw [antiperiodicLaplacianEigenspace, he, ker_fourierMultiplier, ← supported_inter]
  congr 1
  ext n
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, sub_eq_zero, laplacianSymbol_def,
    fourPi_symbol, Complex.ofReal_inj]
  exact and_congr_right fun _ ↦ eq_comm

/-- A nonzero Fourier coefficient of an antiperiodic eigenvector has odd index and belongs
to the given eigenvalue. -/
theorem mem_antiperiodicLaplacianEigenspace_iff {μ : ℝ} {a : H[2]} :
    a ∈ antiperiodicLaplacianEigenspace μ ↔
      ∀ n : ℤ, a.coeff n ≠ 0 → Odd n ∧ μ = ((n : ℝ) / 2) ^ 2 := by
  rw [eigenspace_eq_supported, mem_supported]
  simp only [Function.support_subset_iff, Set.mem_ofPred_eq]

private theorem odd_half_sq (n : ℤ) (hn : Odd n) :
    ∃ j : ℕ, ((n : ℝ) / 2) ^ 2 = ((j : ℝ) + 1 / 2) ^ 2 := by
  obtain ⟨j, hj⟩ := hn.natAbs.exists_bit1
  refine ⟨j, ?_⟩
  have h : ((n.natAbs : ℝ) / 2) ^ 2 = ((n : ℝ) / 2) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, div_pow, sq_abs, div_pow]
  rw [← h, hj]
  push_cast
  ring

private theorem odd_index_sq (j : ℕ) :
    (((2 * (j : ℤ) + 1 : ℤ) : ℝ) / 2) ^ 2 = ((j : ℝ) + 1 / 2) ^ 2 := by
  push_cast
  ring

/-- A single odd Fourier mode belongs to the antiperiodic eigenspace at its squared frequency. -/
theorem single_mem_antiperiodicLaplacianEigenspace (n : ℤ) (hn : Odd n) (z : ℂ) :
    single n z ∈ antiperiodicLaplacianEigenspace (((n : ℝ) / 2) ^ 2) := by
  rw [eigenspace_eq_supported]
  exact single_mem_supported (S := {k | Odd k ∧ ((n : ℝ) / 2) ^ 2 = ((k : ℝ) / 2) ^ 2})
    ⟨hn, rfl⟩ z

/-- The antiperiodic Fourier eigenvalues are exactly the squares of the positive
half-integers. -/
theorem exists_ne_zero_mem_antiperiodicLaplacianEigenspace_iff (μ : ℝ) :
    (∃ a : H[2], a ≠ 0 ∧ a ∈ antiperiodicLaplacianEigenspace μ) ↔
      ∃ j : ℕ, μ = ((j : ℝ) + 1 / 2) ^ 2 := by
  constructor
  · rintro ⟨a, ha0, ha⟩
    have hex : ∃ n : ℤ, a.coeff n ≠ 0 := by
      by_contra! h
      exact ha0 (coeff_injective (funext fun n ↦ h n))
    obtain ⟨n, hn⟩ := hex
    obtain ⟨ho, hμ⟩ := mem_antiperiodicLaplacianEigenspace_iff.1 ha n hn
    rw [hμ]
    exact odd_half_sq n ho
  · rintro ⟨j, rfl⟩
    let n : ℤ := 2 * (j : ℤ) + 1
    have ha := single_mem_antiperiodicLaplacianEigenspace n (odd_two_mul_add_one (j : ℤ)) 1
    rw [odd_index_sq j] at ha
    refine ⟨single n 1, fun h ↦ ?_, ha⟩
    have hh := congrArg (fun a : H[2] ↦ a.coeff n) h
    simp only [coeff_single, Pi.single_eq_same, coeff_zero, Pi.zero_apply, one_ne_zero] at hh

private theorem eq_or_eq_neg_of_half_sq_eq (n k : ℤ)
    (h : ((k : ℝ) / 2) ^ 2 = ((n : ℝ) / 2) ^ 2) : k = n ∨ k = -n := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · exact Or.inl (by exact_mod_cast (show (k : ℝ) = n by linarith only [h]))
  · exact Or.inr (by exact_mod_cast (show (k : ℝ) = -(n : ℝ) by linarith only [h]))

/-- The two Fourier coefficients at the opposite odd frequencies give coordinates in
the antiperiodic eigenspace. -/
def antiperiodicLaplacianEigenspaceEquiv (j : ℕ) :
    antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) ≃ₗ[ℂ] ℂ × ℂ := by
  let n : ℤ := 2 * (j : ℤ) + 1
  have hn : n ≠ -n := by dsimp [n]; omega
  let F : antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) →ₗ[ℂ] ℂ × ℂ :=
    ((coeffCLM n).toLinearMap.prod (coeffCLM (-n)).toLinearMap).domRestrict _
  have hsupport (a : antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) {k : ℤ}
      (hk : (a : H[2]).coeff k ≠ 0) : k = n ∨ k = -n := by
    have h := (mem_antiperiodicLaplacianEigenspace_iff.1 a.property k hk).2
    exact eq_or_eq_neg_of_half_sq_eq n k (h.symm.trans (odd_index_sq j).symm)
  have hinj : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    apply coeff_injective
    funext k
    rcases eq_or_ne k n with rfl | hk
    · simpa [F] using congrArg Prod.fst hab
    rcases eq_or_ne k (-n) with rfl | hk'
    · simpa [F] using congrArg Prod.snd hab
    have hz (u : antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) :
        (u : H[2]).coeff k = 0 :=
      not_ne_iff.1 fun hu ↦ (hsupport u hu).elim hk hk'
    rw [hz a, hz b]
  let G (zw : ℂ × ℂ) : antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) := by
    obtain ⟨z, w⟩ := zw
    have hp := single_mem_antiperiodicLaplacianEigenspace n (odd_two_mul_add_one (j : ℤ)) z
    have hm := single_mem_antiperiodicLaplacianEigenspace (-n) (odd_two_mul_add_one (j : ℤ)).neg w
    rw [odd_index_sq j] at hp
    rw [Int.cast_neg, neg_div, even_two.neg_pow, odd_index_sq j] at hm
    exact ⟨single n z + single (-n) w, add_mem hp hm⟩
  have hFG (zw : ℂ × ℂ) : F (G zw) = zw := by
    obtain ⟨z, w⟩ := zw
    simp [F, G, coeff_single, hn, hn.symm]
  exact { F with invFun := G, left_inv := fun a ↦ hinj (hFG (F a)), right_inv := hFG }

/-- The complex eigenspace coordinates are the coefficients at the two opposite frequencies. -/
@[simp]
theorem antiperiodicLaplacianEigenspaceEquiv_apply (j : ℕ)
    (a : antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) :
    antiperiodicLaplacianEigenspaceEquiv j a =
      ((a : H[2]).coeff (2 * (j : ℤ) + 1), (a : H[2]).coeff (-(2 * (j : ℤ) + 1))) := by
  simp [antiperiodicLaplacianEigenspaceEquiv]

/-- The inverse complex coordinates insert the two opposite Fourier modes. -/
@[simp]
theorem antiperiodicLaplacianEigenspaceEquiv_symm_apply (j : ℕ) (z w : ℂ) :
    ((antiperiodicLaplacianEigenspaceEquiv j).symm (z, w) : H[2]) =
      single (2 * (j : ℤ) + 1) z + single (-(2 * (j : ℤ) + 1)) w := by
  simp [antiperiodicLaplacianEigenspaceEquiv]

/-- Every eigenvalue of the antiperiodic complex Fourier model has multiplicity two. -/
theorem finrank_antiperiodicLaplacianEigenspace (j : ℕ) :
    Module.finrank ℂ (antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) = 2 := by
  rw [(antiperiodicLaplacianEigenspaceEquiv j).finrank_eq, Module.finrank_prod]
  simp

/-- The least eigenvalue of the antiperiodic Fourier model is `1/4`. -/
theorem isLeast_antiperiodicLaplacianEigenvalue :
    IsLeast {μ | ∃ a : H[2], a ≠ 0 ∧ a ∈ antiperiodicLaplacianEigenspace μ} (1 / 4) := by
  refine ⟨(exists_ne_zero_mem_antiperiodicLaplacianEigenspace_iff _).2
    ⟨0, by norm_num⟩, ?_⟩
  intro μ h
  obtain ⟨j, rfl⟩ := (exists_ne_zero_mem_antiperiodicLaplacianEigenspace_iff _).1 h
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

end TauCeti.CircleSobolev
