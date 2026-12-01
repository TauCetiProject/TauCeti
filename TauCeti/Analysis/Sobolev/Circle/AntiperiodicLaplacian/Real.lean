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
def realAntiperiodicLaplacianEigenspace (μ : ℝ) : Submodule ℝ H[2] :=
  (antiperiodicLaplacianEigenspace μ).restrictScalars ℝ ⊓
    LinearMap.eqLocus
      (LinearMap.pi fun n ↦ (coeffCLM (-n)).toLinearMap.restrictScalars ℝ)
      (LinearMap.pi fun n ↦ Complex.conjLIE.toLinearMap.comp
        ((coeffCLM n).toLinearMap.restrictScalars ℝ))

/-- Membership in the real eigenspace is complex eigenvector membership together with
conjugate symmetry of the Fourier coefficients. -/
theorem mem_realAntiperiodicLaplacianEigenspace_iff {μ : ℝ} {a : H[2]} :
    a ∈ realAntiperiodicLaplacianEigenspace μ ↔
      a ∈ antiperiodicLaplacianEigenspace μ ∧ ∀ n : ℤ, a.coeff (-n) = star (a.coeff n) := by
  simp [realAntiperiodicLaplacianEigenspace, LinearMap.mem_eqLocus, funext_iff]

private theorem eq_opposite_single_of_mem (j : ℕ) {a : H[2]}
    (ha : a ∈ realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) :
    a = single (2 * (j : ℤ) + 1) (a.coeff (2 * (j : ℤ) + 1)) +
      single (-(2 * (j : ℤ) + 1)) (star (a.coeff (2 * (j : ℤ) + 1))) := by
  obtain ⟨hc, hs⟩ := mem_realAntiperiodicLaplacianEigenspace_iff.1 ha
  have h := congrArg Subtype.val
    ((antiperiodicLaplacianEigenspaceEquiv j).symm_apply_apply ⟨a, hc⟩)
  simpa only [antiperiodicLaplacianEigenspaceEquiv_apply,
    antiperiodicLaplacianEigenspaceEquiv_symm_apply, hs] using h.symm

private theorem symm_mem_real (j : ℕ) (z : ℂ) :
    ((antiperiodicLaplacianEigenspaceEquiv j).symm (z, star z) : H[2]) ∈
      realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) := by
  refine mem_realAntiperiodicLaplacianEigenspace_iff.2 ⟨Subtype.prop _, ?_⟩
  intro k
  rw [antiperiodicLaplacianEigenspaceEquiv_symm_apply]
  let n : ℤ := 2 * (j : ℤ) + 1
  have hne : n ≠ -n := by dsimp [n]; omega
  change (single n z + single (-n) (star z) : H[2]).coeff (-k) =
    star ((single n z + single (-n) (star z) : H[2]).coeff k)
  rcases eq_or_ne k n with rfl | hk₁
  · simp [coeff_single, hne, hne.symm]
  rcases eq_or_ne k (-n) with rfl | hk₂
  · simp [coeff_single, hne, hne.symm]
  have hk₃ : -k ≠ n := by omega
  have hk₄ : -k ≠ -n := by omega
  simp [coeff_single, hk₁, hk₂, hk₃, hk₄]

/-- The positive-frequency coefficient gives real-linear coordinates in the real eigenspace. -/
def realAntiperiodicLaplacianEigenspaceEquiv (j : ℕ) :
    realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) ≃ₗ[ℝ] ℂ := by
  let e := (antiperiodicLaplacianEigenspaceEquiv j).restrictScalars ℝ
  let F : realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) →ₗ[ℝ] ℂ :=
    ((coeffCLM (2 * (j : ℤ) + 1)).toLinearMap.restrictScalars ℝ).domRestrict _
  refine { F with
    invFun := fun z ↦ ⟨e.symm (z, star z), symm_mem_real j z⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro a
    apply Subtype.ext
    have ha := (mem_realAntiperiodicLaplacianEigenspace_iff.1 a.property)
    have he : e ⟨a, ha.1⟩ = (F a, star (F a)) := by
      change antiperiodicLaplacianEigenspaceEquiv j ⟨a, ha.1⟩ = _
      rw [antiperiodicLaplacianEigenspaceEquiv_apply]
      have hF : F a = (a : H[2]).coeff (2 * (j : ℤ) + 1) := by simp [F]
      rw [hF, ha.2]
    change (e.symm (F a, star (F a)) : H[2]) = (a : H[2])
    exact congrArg Subtype.val (e.symm_apply_eq.2 he.symm)
  · intro z
    have he := (antiperiodicLaplacianEigenspaceEquiv j).apply_symm_apply (z, star z)
    change coeffCLM (2 * (j : ℤ) + 1)
      ((antiperiodicLaplacianEigenspaceEquiv j).symm (z, star z) : H[2]) = z
    rw [coeffCLM_apply]
    simpa only [antiperiodicLaplacianEigenspaceEquiv_apply] using congrArg Prod.fst he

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
    exact (exists_ne_zero_mem_antiperiodicLaplacianEigenspace_iff μ).1
      ⟨a, ha0, (mem_realAntiperiodicLaplacianEigenspace_iff.1 ha).1⟩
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
      isLeast_antiperiodicLaplacianEigenvalue.2
        ⟨a, ha0, (mem_realAntiperiodicLaplacianEigenspace_iff.1 ha).1⟩⟩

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
  rw [fourier_neg, Complex.star_def, ← map_mul, Complex.add_conj, Complex.ofReal_im]

end TauCeti.CircleSobolev
