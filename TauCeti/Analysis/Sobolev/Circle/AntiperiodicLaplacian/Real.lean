/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.AntiperiodicLaplacian.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real eigenspaces of the antiperiodic Fourier Laplacian

In the real Fourier eigenspace the two opposite coefficients are conjugate. Either coefficient
therefore gives two real coordinates, and the continuous representative is real-valued.
-/

public noncomputable section

open Real Set
open scoped Real

namespace TauCeti.CircleSobolev

local notation "H[" s "]" => CircleSobolev s ℂ

/-- The antiperiodic Fourier eigenspace with conjugate-symmetric coefficients. -/
def realAntiperiodicLaplacianEigenspace (μ : ℝ) : Submodule ℝ H[2] where
  carrier := {a | a ∈ antiperiodicLaplacianEigenspace μ ∧ ∀ n : ℤ, a.coeff (-n) = star (a.coeff n)}
  add_mem' := fun {a b} ha hb ↦ ⟨add_mem ha.1 hb.1, fun n ↦ by
    simp only [coeff_add, Pi.add_apply, star_add, ha.2 n, hb.2 n]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' := fun r _ ha ↦
    ⟨((antiperiodicLaplacianEigenspace μ).restrictScalars ℝ).smul_mem r ha.1,
      fun n ↦ by simp only [coeff_real_smul, Pi.smul_apply, ha.2 n, star_smul, star_trivial]⟩

private theorem eigenspace_support (j : ℕ) {a : H[2]}
    (ha : a ∈ antiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) {k : ℤ}
    (hk : a.coeff k ≠ 0) : k = 2 * (j : ℤ) + 1 ∨ k = -(2 * (j : ℤ) + 1) := by
  have h := (mem_antiperiodicLaplacianEigenspace_iff.1 ha k hk).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h.symm with h | h
  · left
    exact_mod_cast (show (k : ℝ) = 2 * (j : ℝ) + 1 by linarith only [h])
  · right
    exact_mod_cast (show (k : ℝ) = -(2 * (j : ℝ) + 1) by linarith only [h])

private theorem opposite_single_mem (j : ℕ) (z : ℂ) :
    single (2 * (j : ℤ) + 1) z + single (-(2 * (j : ℤ) + 1)) (star z) ∈
      realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) := by
  let n : ℤ := 2 * (j : ℤ) + 1
  have hodd : Odd n := ⟨j, rfl⟩
  have hne : n ≠ -n := by dsimp [n]; omega
  have hsq : ((n : ℝ) / 2) ^ 2 = ((j : ℝ) + 1 / 2) ^ 2 := by
    dsimp [n]
    push_cast
    ring
  refine ⟨mem_antiperiodicLaplacianEigenspace_iff.2 (fun k hk ↦ ?_), fun k ↦ ?_⟩
  · change (single n z + single (-n) (star z) : H[2]).coeff k ≠ 0 at hk
    rcases eq_or_ne k n with rfl | hk₁
    · exact ⟨hodd, hsq.symm⟩
    rcases eq_or_ne k (-n) with rfl | hk₂
    · exact ⟨hodd.neg, by rw [Int.cast_neg, neg_div, even_two.neg_pow, hsq]⟩
    exact (hk (by simp [coeff_single, hk₁, hk₂])).elim
  · change (single n z + single (-n) (star z) : H[2]).coeff (-k) =
      star ((single n z + single (-n) (star z) : H[2]).coeff k)
    rcases eq_or_ne k n with rfl | hk₁
    · simp [coeff_single, hne, hne.symm]
    rcases eq_or_ne k (-n) with rfl | hk₂
    · simp [coeff_single, hne, hne.symm]
    have hk₃ : -k ≠ n := by omega
    have hk₄ : -k ≠ -n := by omega
    simp [coeff_single, hk₁, hk₂, hk₃, hk₄]

private theorem eq_opposite_single_of_mem (j : ℕ) {a : H[2]}
    (ha : a ∈ realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) :
    a = single (2 * (j : ℤ) + 1) (a.coeff (2 * (j : ℤ) + 1)) +
      single (-(2 * (j : ℤ) + 1)) (star (a.coeff (2 * (j : ℤ) + 1))) := by
  let n : ℤ := 2 * (j : ℤ) + 1
  have hn : n ≠ -n := by dsimp [n]; omega
  apply coeff_injective
  funext k
  change a.coeff k = (single n (a.coeff n) + single (-n) (star (a.coeff n)) : H[2]).coeff k
  have hs : ∀ l : ℤ, a.coeff (-l) = star (a.coeff l) := ha.2
  rcases eq_or_ne k n with rfl | hk₁
  · simp [coeff_single, hn]
  rcases eq_or_ne k (-n) with rfl | hk₂
  · simp [coeff_single, hn.symm, hs n]
  have hz : a.coeff k = 0 := by
    by_contra hk
    exact (eigenspace_support j ha.1 hk).elim hk₁ hk₂
  simp [coeff_single, hk₁, hk₂, hz]

/-- The positive-frequency coefficient gives real-linear coordinates in the real eigenspace. -/
def realAntiperiodicLaplacianEigenspaceEquiv (j : ℕ) :
    realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) ≃ₗ[ℝ] ℂ := by
  let n : ℤ := 2 * (j : ℤ) + 1
  let F : realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) →ₗ[ℝ] ℂ :=
    { toFun := fun a ↦ (a : H[2]).coeff n
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r a ↦ congrFun (coeff_real_smul r (a : H[2])) n }
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    change (a : H[2]).coeff n = (b : H[2]).coeff n at hab
    rw [eq_opposite_single_of_mem j a.property, eq_opposite_single_of_mem j b.property]
    change single n ((a : H[2]).coeff n) + single (-n) (star ((a : H[2]).coeff n)) =
      single n ((b : H[2]).coeff n) + single (-n) (star ((b : H[2]).coeff n))
    rw [hab]
  · intro z
    have hn : n ≠ -n := by dsimp [n]; omega
    refine ⟨⟨single n z + single (-n) (star z), opposite_single_mem j z⟩, ?_⟩
    change (single n z + single (-n) (star z) : H[2]).coeff n = z
    simp [coeff_single, hn]

/-- Each antiperiodic half-integer frequency gives two real eigenmodes. -/
theorem finrank_realAntiperiodicLaplacianEigenspace (j : ℕ) :
    Module.finrank ℝ (realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) = 2 := by
  rw [(realAntiperiodicLaplacianEigenspaceEquiv j).finrank_eq, Complex.finrank_real_complex]

/-- The real antiperiodic Fourier eigenvalues are the squares of the positive half-integers. -/
theorem exists_ne_zero_mem_realAntiperiodicLaplacianEigenspace_iff (μ : ℝ) :
    (∃ a : H[2], a ≠ 0 ∧ a ∈ realAntiperiodicLaplacianEigenspace μ) ↔
      ∃ j : ℕ, μ = ((j : ℝ) + 1 / 2) ^ 2 := by
  constructor
  · rintro ⟨a, ha0, ha⟩
    exact (exists_ne_zero_mem_antiperiodicLaplacianEigenspace_iff μ).1 ⟨a, ha0, ha.1⟩
  · rintro ⟨j, rfl⟩
    let e := realAntiperiodicLaplacianEigenspaceEquiv j
    refine ⟨e.symm 1, fun h ↦ ?_, (e.symm 1).property⟩
    have h0 : e.symm 1 = 0 := Subtype.ext h
    have he := congrArg e h0
    simp at he

/-- The least eigenvalue of the real antiperiodic Fourier model is `1/4`. -/
theorem isLeast_realAntiperiodicLaplacianEigenvalue :
    IsLeast {μ | ∃ a : H[2], a ≠ 0 ∧ a ∈ realAntiperiodicLaplacianEigenspace μ} (1 / 4) := by
  refine ⟨(exists_ne_zero_mem_realAntiperiodicLaplacianEigenspace_iff _).2
    ⟨0, by norm_num⟩, fun μ ⟨a, ha0, ha⟩ ↦
      isLeast_antiperiodicLaplacianEigenvalue.2 ⟨a, ha0, ha.1⟩⟩

local instance : Fact (0 < 4 * π) := ⟨by positivity⟩

/-- The continuous representative of a conjugate-symmetric antiperiodic eigenmode is real. -/
theorem toContinuousMap_im_eq_zero_of_mem_realAntiperiodicLaplacianEigenspace
    (j : ℕ) {a : H[2]}
    (ha : a ∈ realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2))
    (x : AddCircle (4 * π)) :
    (toContinuousMap (4 * π) (by norm_num : (1 / 2 : ℝ) < 2) a x).im = 0 := by
  let n : ℤ := 2 * (j : ℤ) + 1
  let z : ℂ := a.coeff n
  have h : a = single n z + single (-n) (star z) := eq_opposite_single_of_mem j ha
  rw [h, map_add, toContinuousMap_single, toContinuousMap_single]
  change (fourier n x * z + fourier (-n) x * star z).im = 0
  rw [fourier_neg, Complex.star_def, ← map_mul, Complex.add_im, Complex.conj_im, add_neg_cancel]

end TauCeti.CircleSobolev
