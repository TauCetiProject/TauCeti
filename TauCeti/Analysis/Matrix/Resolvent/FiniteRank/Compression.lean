/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.L2OpNorm.Compression
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Woodbury

/-!
# Bounds for compressions at an outlier

Let `B k = H k + U Θ Uᴴ` be finite-rank perturbations of Hermitian matrices `H k`, and let `R k` be
the resolvents of `H k` at a real point `ρ` away from the spectra. The linear equations
`Matrix.conjTranspose_mul_mul_add_mul_mul_mul` and
`Matrix.conjTranspose_mul_mul_add_mul_mul_mul_sub` express the compression `Uᴴ X` of a matrix `X`
through `(B k - ρ) X`, with the coefficients `Uᴴ R U` and `Uᴴ R² U`. If these coefficients converge,
the second one to `s' • 1` with `s' ≠ 0`, the equations bound `Uᴴ X` in terms of `X` and
`(B k - ρ) X`, although the matrices `U k` may be unbounded.

These bounds are the common part of the limits of spectral projectors
(`TauCeti.Analysis.Matrix.Resolvent.FiniteRank.SpectralProjector`) and of eigenvectors
(`TauCeti.Analysis.Matrix.Resolvent.FiniteRank.Eigenvectors`) at an outlier.

## Main results

* `TauCeti.eventually_inv_sub_ofReal_smul_one_mul_and_norm_le`: the resolvents at `ρ` are eventually
  Hermitian, inverse to `H k - ρ` and bounded.
* `TauCeti.exists_eventually_norm_mul_le_of_tendsto_conjTranspose_mul_mul_self_mul`: the products
  `R U` are eventually bounded.
* `TauCeti.exists_eventually_norm_conjTranspose_mul_le`,
  `TauCeti.exists_eventually_norm_conjTranspose_mul_le_of_norm_le`: bounds for `Uᴴ X`.

## References

* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {κ : Type*} {l : Filter κ} {m : Type*} [Fintype m]
  [DecidableEq m] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {H : ∀ k, Matrix (ι k) (ι k) 𝕜} {U : ∀ k, Matrix (ι k) m 𝕜}

/-- If the eigenvalues of the Hermitian matrices `H k` eventually have distance at least `δ > 0`
from the real number `ρ`, then the resolvents of `H k` at `ρ` are eventually inverse to `H k - ρ`,
Hermitian, and bounded by `δ⁻¹`. -/
theorem eventually_inv_sub_ofReal_smul_one_mul_and_norm_le (hH : ∀ k, (H k).IsHermitian) {δ ρ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ᶠ k in l, ∀ j, δ ≤ ‖((hH k).eigenvalues j : 𝕜) - (ρ : 𝕜)‖) :
    (∀ᶠ k in l, (H k - (ρ : 𝕜) • 1)⁻¹ * (H k - (ρ : 𝕜) • 1) = 1 ∧
      (H k - (ρ : 𝕜) • 1)⁻¹.IsHermitian) ∧
    ∀ᶠ k in l, ‖(H k - (ρ : 𝕜) • 1)⁻¹‖ ≤ δ⁻¹ :=
  ⟨hgap.mono fun k hk ↦
      ⟨mul_eq_one_comm.1 ((hH k).sub_smul_one_mul_inv_of_forall_le_norm_sub hδ hk),
        (hH k).isHermitian_inv_sub_ofReal_smul_one ρ⟩,
    hgap.mono fun k hk ↦ (hH k).l2_opNorm_inv_sub_smul_one_le_inv hδ hk⟩

variable {R : ∀ k, Matrix (ι k) (ι k) 𝕜}

omit [∀ k, DecidableEq (ι k)] in
/-- If the matrices `R k` are eventually Hermitian and `Uᴴ R² U` converges, then the products `R U`
are eventually bounded, since `(R U)ᴴ (R U) = Uᴴ R² U`. -/
theorem exists_eventually_norm_mul_le_of_tendsto_conjTranspose_mul_mul_self_mul {M₂ : Matrix m m 𝕜}
    (hM₂ : Tendsto (fun k ↦ (U k)ᴴ * (R k * R k) * U k) l (𝓝 M₂))
    (hRh : ∀ᶠ k in l, (R k).IsHermitian) : ∃ w, ∀ᶠ k in l, ‖R k * U k‖ ≤ w :=
  Tendsto.exists_eventually_l2_opNorm_le_of_conjTranspose_mul_self
    (hM₂.congr' (hRh.mono fun k hk ↦ by simp only [conjTranspose_mul, hk.eq, Matrix.mul_assoc]))

variable {s' : ℝ} {ρ : 𝕜} {Θ M : Matrix m m 𝕜}
  (hR : ∀ᶠ k in l, R k * (H k - ρ • 1) = 1 ∧ (R k).IsHermitian)
  (hM : Tendsto (fun k ↦ (U k)ᴴ * R k * U k) l (𝓝 M))
  (hM₂ : Tendsto (fun k ↦ (U k)ᴴ * (R k * R k) * U k) l (𝓝 ((s' : 𝕜) • 1)))

include hR hM hM₂

/-- **Bounds for compressions from the linear equations.** Let `R k` be eventually Hermitian left
inverses of `H k - ρ`, let `Uᴴ R U` converge, and let `Uᴴ R² U` tend to `s' • 1` with `s' ≠ 0`. Put
`D k = (H k + U Θ Uᴴ - ρ) X`. If `(R U)ᴴ D` and `(R U)ᴴ (R D - X)` are eventually bounded, then so
is the compression `Uᴴ X`. The matrices `R k` need not be bounded. -/
theorem exists_eventually_norm_conjTranspose_mul_le (hs' : s' ≠ 0) {c₁ c₂ : ℝ}
    {q : κ → Type*} [∀ k, Fintype (q k)] [∀ k, DecidableEq (q k)] {X : ∀ k, Matrix (ι k) (q k) 𝕜}
    (h₁ : ∀ᶠ k in l, ‖(R k * U k)ᴴ * ((H k + U k * Θ * (U k)ᴴ - ρ • 1) * X k)‖ ≤ c₁)
    (h₂ : ∀ᶠ k in l,
      ‖(R k * U k)ᴴ * (R k * ((H k + U k * Θ * (U k)ᴴ - ρ • 1) * X k) - X k)‖ ≤ c₂) :
    ∃ c, ∀ᶠ k in l, ‖(U k)ᴴ * X k‖ ≤ c := by
  have hs₀ := abs_pos.2 hs'
  have hsub := (hM₂.sub_const ((s' : 𝕜) • 1)).norm
  rw [sub_self, norm_zero] at hsub
  refine ⟨c₁ + (‖M‖ + 1) * (2 * c₂ / |s'|), ?_⟩
  filter_upwards [hR, h₁, h₂, hsub.eventually_le_const (half_pos hs₀),
    hM.norm.eventually_le_const (lt_add_one _)] with k ⟨hRk, hRh⟩ hk₁ hk₂ hk₃ hk₄
  rw [add_sub_right_comm, conjTranspose_mul_mul_add_mul_mul_mul hRk hRh] at hk₁
  rw [add_sub_right_comm, conjTranspose_mul_mul_add_mul_mul_mul_sub hRk hRh] at hk₂
  -- The second equation bounds `Y = Θ Uᴴ X`, and then the first one bounds `Uᴴ X`.
  set Y := Θ * ((U k)ᴴ * X k)
  have hY : ‖Y‖ ≤ 2 * c₂ / |s'| := by
    have h : ‖(s' : 𝕜) • Y‖ ≤ c₂ + |s'| / 2 * ‖Y‖ := by
      calc ‖(s' : 𝕜) • Y‖ = ‖(U k)ᴴ * (R k * R k) * U k * Y -
            ((U k)ᴴ * (R k * R k) * U k - (s' : 𝕜) • 1) * Y‖ := by simp [Matrix.sub_mul]
        _ ≤ _ := norm_sub_le_of_le hk₂ ((l2_opNorm_mul _ _).trans (by gcongr))
    rw [norm_smul, RCLike.norm_ofReal] at h
    rw [le_div_iff₀ hs₀]
    linarith
  calc ‖(U k)ᴴ * X k‖ = ‖(U k)ᴴ * X k + (U k)ᴴ * R k * U k * Y - (U k)ᴴ * R k * U k * Y‖ := by
        rw [add_sub_cancel_right]
    _ ≤ _ := norm_sub_le_of_le hk₁ ((l2_opNorm_mul _ _).trans (by gcongr))

/-- **Bounds for compressions of approximate eigenvectors.** Let `R k` be eventually Hermitian left
inverses of `H k - ρ`, bounded in norm, let `Uᴴ R U` converge, and let `Uᴴ R² U` tend to `s' • 1`
with `s' ≠ 0`. If the matrices `X k` and the products `(H k + U Θ Uᴴ - ρ) X` are eventually bounded,
then so is the compression `Uᴴ X`. -/
theorem exists_eventually_norm_conjTranspose_mul_le_of_norm_le (hs' : s' ≠ 0)
    {q : κ → Type*} [∀ k, Fintype (q k)] [∀ k, DecidableEq (q k)] {X : ∀ k, Matrix (ι k) (q k) 𝕜}
    {r c d : ℝ} (hr : ∀ᶠ k in l, ‖R k‖ ≤ r) (hX : ∀ᶠ k in l, ‖X k‖ ≤ c)
    (hd : ∀ᶠ k in l, ‖(H k + U k * Θ * (U k)ᴴ - ρ • 1) * X k‖ ≤ d) :
    ∃ D, ∀ᶠ k in l, ‖(U k)ᴴ * X k‖ ≤ D := by
  obtain ⟨w, hw⟩ := exists_eventually_norm_mul_le_of_tendsto_conjTranspose_mul_mul_self_mul hM₂
    (hR.mono fun _ h ↦ h.2)
  replace hw := hw.mono fun k hk ↦ (l2_opNorm_conjTranspose _).trans_le hk
  refine exists_eventually_norm_conjTranspose_mul_le hR hM hM₂ hs' (c₁ := w * d)
    (c₂ := w * (r * d + c)) (hw.mp (hd.mono fun k hdk hk ↦ l2_opNorm_mul_le_of_le hk hdk)) ?_
  filter_upwards [hr, hw, hd, hX] with k hrk hk hdk hXk
  exact l2_opNorm_mul_le_of_le hk (norm_sub_le_of_le (l2_opNorm_mul_le_of_le hrk hdk) hXk)

end TauCeti
