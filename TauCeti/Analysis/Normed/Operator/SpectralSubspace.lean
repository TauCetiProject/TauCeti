/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.Charpoly.SpectralSubspace
import TauCeti.Analysis.Normed.Operator.SpectralPower

/-!
# The contracting and expanding subspaces of an invertible linear map

Let `f` be an invertible endomorphism of a finite-dimensional real normed space `E`. On the
subspace of the characteristic roots of modulus `< 1`
(`LinearMap.spectralSubspace f {z | ‖z‖ < 1}`) the powers of `f` decay geometrically, on the
subspace of the characteristic roots of modulus `> 1` the powers of `f⁻¹` do, and a common constant
and rate serve for both (`LinearMap.exists_norm_pow_apply_le_mul_pow_of_mem_spectralSubspace`).
When no characteristic root has modulus `1`, the two subspaces are complementary
(`LinearMap.isCompl_spectralSubspace_norm_lt_one`). This is the linear theory of a hyperbolic
fixed point.
-/

public section

open Module Polynomial

namespace LinearMap

variable {E : Type*}

section Algebra

variable [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- If no characteristic root of `f` has modulus `1`, the subspaces of the roots of modulus `< 1`
and of the roots of modulus `> 1` are complementary. -/
theorem isCompl_spectralSubspace_norm_lt_one (f : End ℝ E)
    (hf : ∀ z ∈ f.charpoly.aroots ℂ, ‖z‖ ≠ 1) :
    IsCompl (f.spectralSubspace {z | ‖z‖ < 1}) (f.spectralSubspace {z | 1 < ‖z‖}) :=
  f.isCompl_spectralSubspace
    (Set.disjoint_left.2 fun _ h h' ↦ lt_asymm (Set.mem_ofPred.1 h) (Set.mem_ofPred.1 h'))
    (fun z hz ↦ lt_or_gt_of_ne (hf z hz)) fun z _ ↦ by simp

/-- An invertible linear map carries each of its spectral subspaces onto itself. -/
theorem map_spectralSubspace_eq {f g : End ℝ E} (hfg : f * g = 1) (s : Set ℂ) :
    (f.spectralSubspace s).map f = f.spectralSubspace s := by
  have hinj : Function.Injective f := Function.LeftInverse.injective (g := g)
    (LinearMap.congr_fun (mul_eq_one_comm.1 hfg))
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hinj _)).symm
  rintro _ ⟨x, hx, rfl⟩
  exact f.apply_mem_spectralSubspace s hx

end Algebra

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Geometric estimates on the contracting and expanding subspaces.** For an invertible `f` with
inverse `g`, some `C > 0` and `0 < r < 1` satisfy `‖fᵏ v‖ ≤ C rᵏ ‖v‖` on the subspace of the
characteristic roots of modulus `< 1` and `‖gᵏ v‖ ≤ C rᵏ ‖v‖` on that of the roots of modulus
`> 1`. -/
theorem exists_norm_pow_apply_le_mul_pow_of_mem_spectralSubspace {f g : End ℝ E}
    (hfg : f * g = 1) : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧
      (∀ (k : ℕ), ∀ v ∈ f.spectralSubspace {z | ‖z‖ < 1}, ‖(f ^ k) v‖ ≤ C * r ^ k * ‖v‖) ∧
      ∀ (k : ℕ), ∀ v ∈ f.spectralSubspace {z | 1 < ‖z‖}, ‖(g ^ k) v‖ ≤ C * r ^ k * ‖v‖ := by
  classical
  have hgf : g * f = 1 := mul_eq_one_comm.1 hfg
  have hroots {s : Set ℂ} (hconj : ∀ z : ℂ, starRingEnd ℂ z ∈ s ↔ z ∈ s) (z : ℂ)
      (hz : z ∈ (f.restrict fun _ ↦ f.apply_mem_spectralSubspace s).charpoly.aroots ℂ) :
      z ∈ s := by
    rw [f.aroots_charpoly_restrict_spectralSubspace fun z _ ↦ hconj z, Multiset.mem_filter] at hz
    exact hz.2
  obtain ⟨C₁, r₁, hC₁, hr₁, hr₁1, h₁⟩ :=
    exists_norm_pow_apply_le_mul_pow_of_aroots_lt_one _
      (hroots (s := {z | ‖z‖ < 1}) fun z ↦ by simp)
  obtain ⟨e, he, C₂, r₂, -, hr₂, hr₂1, h₂⟩ :=
    exists_equiv_norm_inv_pow_apply_le_mul_pow_of_one_lt_aroots _
      (hroots (s := {z | 1 < ‖z‖}) fun z ↦ by simp)
  -- On the expanding subspace `g` is the inverse of the restriction of `f`.
  have hsymm (w : f.spectralSubspace {z | 1 < ‖z‖}) : g w = e.symm w := by
    have h : f (e.symm w) = w := by
      have := congrArg Subtype.val (LinearMap.congr_fun he (e.symm w))
      rw [LinearEquiv.coe_toLinearMap, e.apply_symm_apply] at this
      exact this.symm
    rw [← h]
    exact LinearMap.congr_fun hgf _
  have hpow (k : ℕ) (w : f.spectralSubspace {z | 1 < ‖z‖}) :
      (g ^ k) w = ((e.symm : End ℝ _) ^ k) w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hsymm]
      -- `e.symm` applied as a linear equivalence is `e.symm` applied as an endomorphism.
      rfl
  refine ⟨max C₁ C₂, max r₁ r₂, lt_max_of_lt_left hC₁, lt_max_of_lt_left hr₁, max_lt hr₁1 hr₂1,
    fun k v hv ↦ ?_, fun k v hv ↦ ?_⟩
  · have h := h₁ k ⟨v, hv⟩
    rw [Module.End.pow_restrict, ← Submodule.norm_coe, LinearMap.coe_restrict_apply] at h
    refine h.trans ?_
    rw [← Submodule.norm_coe]
    gcongr
    exacts [le_max_left _ _, le_max_left _ _]
  · rw [hpow k ⟨v, hv⟩]
    refine (h₂ k ⟨v, hv⟩).trans ?_
    rw [← Submodule.norm_coe]
    gcongr
    exacts [le_max_right _ _, le_max_right _ _]

end LinearMap
