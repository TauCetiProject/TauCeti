/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Antiperiodic.Laplacian.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Real eigenspaces of the antiperiodic Fourier Laplacian

In the real Fourier eigenspace the two opposite coefficients are conjugate. Either coefficient
therefore gives two real coordinates, and the continuous representative is
`x ↦ e_n(x) z + e_{-n}(x) star z`, where `z` is the coefficient at the positive frequency `n`
(`TauCeti.CircleSobolev.toContinuousMap_apply_of_mem_realAntiperiodicLaplacianEigenspace`). In
particular it is real-valued.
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

/-- An element of the real eigenspace is the sum of its positive and negative modes, whose
coefficients are conjugate. -/
theorem eq_single_add_single_of_mem_realAntiperiodicLaplacianEigenspace (j : ℕ) {a : H[2]}
    (ha : a ∈ realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) :
    a = single (2 * (j : ℤ) + 1) (a.coeff (2 * (j : ℤ) + 1)) +
      single (-(2 * (j : ℤ) + 1)) (star (a.coeff (2 * (j : ℤ) + 1))) := by
  obtain ⟨hc, hs⟩ := mem_realAntiperiodicLaplacianEigenspace_iff.1 ha
  have h := congrArg Subtype.val
    ((antiperiodicLaplacianEigenspaceEquiv j).symm_apply_apply ⟨a, hc⟩)
  simpa only [antiperiodicLaplacianEigenspaceEquiv_apply,
    antiperiodicLaplacianEigenspaceEquiv_symm_apply, hs] using h.symm

private theorem symm_mem_real (j : ℕ) (z : ℂ) :
    single (2 * (j : ℤ) + 1) z + single (-(2 * (j : ℤ) + 1)) (star z) ∈
      realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) := by
  refine mem_realAntiperiodicLaplacianEigenspace_iff.2
    ⟨single_add_single_mem_antiperiodicLaplacianEigenspace j z (star z), ?_⟩
  intro k
  simp [coeff_single, Pi.single_apply, neg_eq_iff_eq_neg, add_comm]

/-- The positive-frequency coefficient gives real-linear coordinates in the real eigenspace. -/
def realAntiperiodicLaplacianEigenspaceEquiv (j : ℕ) :
    realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2) ≃ₗ[ℝ] ℂ :=
  { ((coeffCLM (2 * (j : ℤ) + 1)).toLinearMap.restrictScalars ℝ).domRestrict _ with
    invFun := fun z ↦ ⟨single (2 * (j : ℤ) + 1) z +
      single (-(2 * (j : ℤ) + 1)) (star z), symm_mem_real j z⟩
    left_inv := by
      intro a
      apply Subtype.ext
      simpa using
        (eq_single_add_single_of_mem_realAntiperiodicLaplacianEigenspace j a.property).symm
    right_inv := by
      intro z
      simp (disch := omega) }

/-- The real eigenspace coordinate is the positive-frequency Fourier coefficient. -/
@[simp]
theorem realAntiperiodicLaplacianEigenspaceEquiv_apply (j : ℕ)
    (a : realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2)) :
    realAntiperiodicLaplacianEigenspaceEquiv j a =
      (a : H[2]).coeff (2 * (j : ℤ) + 1) := by
  simp [realAntiperiodicLaplacianEigenspaceEquiv]

/-- The inverse real coordinate inserts two conjugate Fourier modes at opposite frequencies. -/
@[simp]
theorem realAntiperiodicLaplacianEigenspaceEquiv_symm_apply (j : ℕ) (z : ℂ) :
    ((realAntiperiodicLaplacianEigenspaceEquiv j).symm z : H[2]) =
      single (2 * (j : ℤ) + 1) z + single (-(2 * (j : ℤ) + 1)) (star z) := (rfl)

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
theorem isLeast_setOf_exists_ne_zero_mem_realAntiperiodicLaplacianEigenspace :
    IsLeast {μ | ∃ a : H[2], a ≠ 0 ∧ a ∈ realAntiperiodicLaplacianEigenspace μ} (1 / 4) := by
  refine ⟨(exists_ne_zero_mem_realAntiperiodicLaplacianEigenspace_iff _).2
    ⟨0, by norm_num⟩, fun μ ⟨a, ha0, ha⟩ ↦
      isLeast_setOf_exists_ne_zero_mem_antiperiodicLaplacianEigenspace.2
        ⟨a, ha0, (mem_realAntiperiodicLaplacianEigenspace_iff.1 ha).1⟩⟩

local instance : Fact (0 < 4 * π) := ⟨by positivity⟩

/-- The continuous representative of an element of the real eigenspace is the sum of its two
Fourier modes, with conjugate coefficients. -/
theorem toContinuousMap_apply_of_mem_realAntiperiodicLaplacianEigenspace
    (j : ℕ) {a : H[2]}
    (ha : a ∈ realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2))
    (x : AddCircle (4 * π)) :
    toContinuousMap (4 * π) (by norm_num : (1 / 2 : ℝ) < 2) a x =
      AddCircle.fourier (2 * (j : ℤ) + 1) x * a.coeff (2 * (j : ℤ) + 1) +
        AddCircle.fourier (-(2 * (j : ℤ) + 1)) x * star (a.coeff (2 * (j : ℤ) + 1)) := by
  conv_lhs => rw [eq_single_add_single_of_mem_realAntiperiodicLaplacianEigenspace j ha]
  simp [toContinuousMap_single]

/-- The continuous representative of a conjugate-symmetric antiperiodic eigenmode is real. -/
theorem toContinuousMap_im_eq_zero_of_mem_realAntiperiodicLaplacianEigenspace
    (j : ℕ) {a : H[2]}
    (ha : a ∈ realAntiperiodicLaplacianEigenspace (((j : ℝ) + 1 / 2) ^ 2))
    (x : AddCircle (4 * π)) :
    (toContinuousMap (4 * π) (by norm_num : (1 / 2 : ℝ) < 2) a x).im = 0 := by
  rw [toContinuousMap_apply_of_mem_realAntiperiodicLaplacianEigenspace j ha, AddCircle.fourier_neg,
    Complex.star_def, ← map_mul, Complex.add_conj, Complex.ofReal_im]

end TauCeti.CircleSobolev
