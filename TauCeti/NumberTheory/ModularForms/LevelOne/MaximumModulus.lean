/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.NumberTheory.Modular.OrbitHeight

/-!
# The maximum modulus principle in nonpositive weight on `SL(2, ℤ)`

Let `F` be a holomorphic function on the upper half-plane with values in a complex normed space,
and suppose that its norm transforms like that of a modular form of weight `k`:
`‖F (γ • τ)‖ = ‖c τ + d‖ ^ k * ‖F τ‖` for all `γ ∈ SL(2, ℤ)`. This holds for a vector-valued
modular form whose representation preserves the norm. If `k ≤ 0`, moving a point into the standard
fundamental domain does not decrease `‖F‖`, since a point of the fundamental domain is a highest
point of its orbit. So if `F` tends to zero at `i∞`, then `‖F‖` attains its maximum, and `F = 0`.

## Main results

* `TauCeti.UpperHalfPlane.exists_mem_fd_norm_le`: on the standard fundamental domain `‖F‖` takes
  values at least as large as anywhere else.
* `TauCeti.UpperHalfPlane.eq_zero_of_norm_smul_eq_of_tendsto_atImInfty`: `F = 0` if `F` is
  holomorphic and tends to zero at `i∞`.
-/

public section

open UpperHalfPlane Filter Topology ModularGroup
open scoped MatrixGroups Modular Manifold

namespace TauCeti.UpperHalfPlane

/-- If the norm of `F` transforms like that of a modular form of weight `k ≤ 0` on `SL(2, ℤ)`, then
every value of `‖F‖` is at most a value on the standard fundamental domain.

The statement and proof are adapted from Mathlib's
`SlashInvariantForm.exists_one_half_le_im_and_norm_le`, which treats scalar-valued forms and gives
`1 / 2 ≤ ξ.im` in place of `ξ ∈ 𝒟`. -/
theorem exists_mem_fd_norm_le {E : Type*} [SeminormedAddCommGroup E] {F : ℍ → E} {k : ℤ}
    (hk : k ≤ 0) (hF : ∀ (γ : SL(2, ℤ)) (τ : ℍ), ‖F (γ • τ)‖ = ‖denom γ τ‖ ^ k * ‖F τ‖) (τ : ℍ) :
    ∃ ξ ∈ 𝒟, ‖F τ‖ ≤ ‖F ξ‖ := by
  obtain ⟨γ, hγ⟩ := exists_smul_mem_fd τ
  refine ⟨γ • τ, hγ, ?_⟩
  rw [hF]
  refine le_mul_of_one_le_left (norm_nonneg _) (one_le_zpow_of_nonpos₀
    (norm_pos_iff.2 (denom_ne_zero _ _)) ?_ hk)
  -- The height increases from `τ` to `γ • τ`, so `‖c τ + d‖ ≤ 1`.
  have him : τ.im ≤ (γ • τ).im := by
    rw [← ModularGroup.orbitHeight_eq_im_of_mem_fd hγ, ModularGroup.orbitHeight_smul]
    exact ModularGroup.im_le_orbitHeight τ
  rw [_root_.ModularGroup.im_smul_eq_div_normSq, le_div_iff₀ (normSq_denom_pos _ τ.im_ne_zero),
    mul_le_iff_le_one_right τ.im_pos, Complex.normSq_eq_norm_sq] at him
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 him

/-- **Maximum modulus principle in nonpositive weight.** Let `F` be holomorphic on the upper
half-plane, with values in a complex normed space, and let `‖F‖` transform like the norm of a
modular form of weight `k ≤ 0` on `SL(2, ℤ)`. If `F` tends to zero at `i∞`, then `F = 0`. -/
theorem eq_zero_of_norm_smul_eq_of_tendsto_atImInfty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {F : ℍ → E} {k : ℤ} (hk : k ≤ 0) (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) F)
    (hF : ∀ (γ : SL(2, ℤ)) (τ : ℍ), ‖F (γ • τ)‖ = ‖denom γ τ‖ ^ k * ‖F τ‖)
    (h0 : Tendsto F atImInfty (𝓝 0)) : F = 0 := by
  by_contra hne
  obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.1 hne
  -- Above some height `Y` the norm of `F` is smaller than `‖F τ₀‖`.
  obtain ⟨Y, hY⟩ := (atImInfty_mem _).1
    (h0.norm.eventually_lt_const (by simpa using hτ₀ : ‖(0 : E)‖ < ‖F τ₀‖))
  have hlow {ξ : ℍ} (hξ : ξ ∈ 𝒟) (h : ‖F τ₀‖ ≤ ‖F ξ‖) : ξ ∈ truncatedFundamentalDomain Y :=
    ⟨hξ, le_of_not_ge fun hY' ↦ (hY ξ hY').not_ge h⟩
  -- So `‖F‖` attains its maximum over the upper half-plane on the truncated fundamental domain.
  obtain ⟨ξ₀, hξ₀, h₀⟩ := exists_mem_fd_norm_le hk hF τ₀
  obtain ⟨ξ, -, hξ⟩ := (isCompact_truncatedFundamentalDomain Y).exists_isMaxOn
    ⟨ξ₀, hlow hξ₀ h₀⟩ hhol.continuous.norm.continuousOn
  have hmax (τ : ℍ) : ‖F τ‖ ≤ ‖F ξ‖ := by
    obtain ⟨η, hη, h⟩ := exists_mem_fd_norm_le hk hF τ
    rcases le_total ‖F τ₀‖ ‖F η‖ with h' | h'
    · exact h.trans (hξ (hlow hη h'))
    · exact h.trans (h'.trans (h₀.trans (hξ (hlow hξ₀ h₀))))
  -- By the maximum modulus principle `‖F‖` is constant, which contradicts the limit at `i∞`.
  have hconst (τ : ℍ) : ‖F τ‖ = ‖F ξ‖ := by
    have h := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet
      (mdifferentiable_iff_differentiableOn_comp_ofComplex.1 hhol) ξ.im_pos
      (fun z _ ↦ by simpa using hmax (ofComplex z)) τ.im_pos
    simpa using h
  have hzero : ‖F ξ‖ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun τ ↦ (hconst τ).symm) (by simpa using h0.norm)
  exact hτ₀ (norm_eq_zero.1 ((hconst τ₀).trans hzero))

end TauCeti.UpperHalfPlane
