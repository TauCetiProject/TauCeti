/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Parabolic Hölder bounds at positive times for the heat flow of Hölder data

Let `g` be an essentially bounded function on a finite-dimensional real inner product space `E`
which is `β`-Hölder with constant `H`, and let `u(t, ·) = K_t ⋆ g` be its heat flow. For every
order `m ≥ 1` the spatial derivatives of `u` blow up at the initial time at the rate fixed by
parabolic scaling and the regularity of the datum, `‖D^m u(t, x)‖ ≤ C H t^((β - m)/2)`
(`TauCeti.exists_norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith`). This file proves
the matching Hölder bound on the slab `t ≥ δ`: for `β ≤ m` and `0 ≤ α ≤ 1`,

`‖D^m u(t, x) - D^m u(s, y)‖ ≤ C H δ^((β - m - α)/2) (‖x - y‖ + √|t - s|)^α` for `t, s ≥ δ`

(`TauCeti.exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_rpow_of_holderWith`), so
`D^m u` is parabolically `α`-Hölder there with seminorm of order `δ^((β - m - α)/2)`. The constant
depends only on `m`, `β`, `α` and the dimension, not on `g` or `δ`. For a Lipschitz datum and
`m = 2` the seminorm is of order `δ^(-(1 + α)/2)`, below the order `δ^(-(1 + α/2))` that the
parabolic Schauder estimates at positive times allow for merely bounded data
(`TauCeti.ParabolicC2HolderSpace.exists_rpow_mul_norm_restrictL_le_euclideanParabolicOperatorL`).

## The argument

The bound on `D^m u` at order `m + 1` and the mean value inequality make `D^m u(t, ·)` Lipschitz
with constant of order `t^((β - m - 1)/2)`
(`TauCeti.exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_norm`). The kernel bounds
on time differences make `D^m u(·, x)` Lipschitz on `[a, 2a]` with constant of order
`a^((β - m)/2 - 1)`
(`TauCeti.exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_of_holderWith`), and beyond
`2a` the bound on `D^m u` itself is smaller. Interpolating each Lipschitz bound with the bound on
the size of `D^m u` (`Real.le_mul_rpow_mul_rpow_of_le_of_le`) gives the Hölder bound, in space
with the exponent `α` and in time with the exponent `α / 2`.

## References

* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser,
  1995, Chapter 3 (the heat semigroup on Hölder spaces and its smoothing estimates).
* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964,
  Chapter 1 (bounds on the derivatives of the fundamental solution).
-/

public section

namespace TauCeti

open MeasureTheory Real
open scoped Convolution NNReal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `β ≤ m`, the increments of `D^m (K_t ⋆ g)` between times `t ≥ s` and arbitrary points are
at most `C H s^((β - m)/2)`, by the bound on each term. -/
private theorem exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le {m : ℕ} (hm : m ≠ 0)
    {β : ℝ≥0} (hβ : (β : ℝ) ≤ m) :
    ∃ C ≥ 0, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, (∀ᵐ y, ‖g y‖ ≤ M) → HolderWith H β g →
      ∀ {s t : ℝ}, 0 < s → s ≤ t → ∀ x y,
        ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x - iteratedFDeriv ℝ m (heatKernel s ⋆ g) y‖ ≤
          C * H * s ^ (((β : ℝ) - m) / 2) := by
  obtain ⟨C₀, hC₀, hsup⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_convolution_le_of_holderWith (E := E) (F := F) hm β
  refine ⟨2 * C₀, by positivity, fun {g M H} hM hH s t hs hst x y => ?_⟩
  have hts : C₀ * H * t ^ (((β : ℝ) - m) / 2) ≤ C₀ * H * s ^ (((β : ℝ) - m) / 2) := by
    gcongr ?_ * ?_
    exact rpow_le_rpow_of_nonpos hs hst (by linarith)
  calc _ ≤ ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x‖ +
          ‖iteratedFDeriv ℝ m (heatKernel s ⋆ g) y‖ := norm_sub_le _ _
    _ ≤ C₀ * H * t ^ (((β : ℝ) - m) / 2) + C₀ * H * s ^ (((β : ℝ) - m) / 2) :=
        add_le_add (hsup hM hH (hs.trans_le hst) x) (hsup hM hH hs y)
    _ ≤ 2 * C₀ * H * s ^ (((β : ℝ) - m) / 2) := by linarith

/-- The spatial derivative `D^m (K_t ⋆ g)` of order `m ≥ 1` is Lipschitz in time on `[a, ∞)`
with constant `C H a^((β - m)/2 - 1)`, for `β ≤ m`. -/
private theorem exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_sub {m : ℕ}
    (hm : m ≠ 0) {β : ℝ≥0} (hβ : (β : ℝ) ≤ m) :
    ∃ C ≥ 0, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, (∀ᵐ y, ‖g y‖ ≤ M) → HolderWith H β g →
      ∀ {a b : ℝ}, 0 < a → a ≤ b → ∀ x,
        ‖iteratedFDeriv ℝ m (heatKernel b ⋆ g) x - iteratedFDeriv ℝ m (heatKernel a ⋆ g) x‖ ≤
          C * H * a ^ (((β : ℝ) - m) / 2 - 1) * (b - a) := by
  obtain ⟨C₀, hC₀, hsize⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le (E := E) (F := F) hm hβ
  obtain ⟨C₂, hC₂, hnear⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_of_holderWith (E := E) (F := F) hm β
  refine ⟨max C₂ C₀, le_max_of_le_right hC₀, fun {g M H} hM hH a b ha hab x => ?_⟩
  set e : ℝ := ((β : ℝ) - m) / 2
  have hexp : ((β : ℝ) - m - 2) / 2 = e - 1 := by simp only [e]; ring
  rcases le_or_gt b (2 * a) with hb2 | hb2
  · -- Within a factor two, by the kernel bound on time differences.
    calc _ ≤ C₂ * H * (b - a) * a ^ (e - 1) := hexp ▸ hnear hM hH ha hab hb2 x
      _ ≤ max C₂ C₀ * H * a ^ (e - 1) * (b - a) := by
          rw [mul_right_comm _ (b - a)]
          gcongr
          exact le_max_left _ _
  · -- Beyond a factor two, by the bound on each term, since `a ≤ b - a`.
    calc _ ≤ C₀ * H * a ^ e := hsize hM hH ha hab x x
      _ = C₀ * H * a ^ (e - 1) * a := by rw [rpow_sub_one ha.ne']; field_simp
      _ ≤ max C₂ C₀ * H * a ^ (e - 1) * (b - a) := by
          gcongr
          · exact le_max_right _ _
          · linarith

/-- The spatial increments of `D^m (K_t ⋆ g)` at a time `t ≥ δ` are at most
`C H δ^((β - m - α)/2) ‖x - y‖^α`. -/
private theorem exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_rpow_norm {m : ℕ}
    (hm : m ≠ 0) {β : ℝ≥0} (hβ : (β : ℝ) ≤ m) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C ≥ 0, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, (∀ᵐ y, ‖g y‖ ≤ M) → HolderWith H β g →
      ∀ {δ t : ℝ}, 0 < δ → δ ≤ t → ∀ x y,
        ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x - iteratedFDeriv ℝ m (heatKernel t ⋆ g) y‖ ≤
          C * H * δ ^ (((β : ℝ) - m - α) / 2) * ‖x - y‖ ^ α := by
  obtain ⟨C₀, hC₀, hsize⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le (E := E) (F := F) hm hβ
  obtain ⟨C₁, -, hspace⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_norm (E := E) (F := F) (m := m) β
  set K : ℝ := max C₀ C₁
  have hK : 0 ≤ K := le_max_of_le_left hC₀
  refine ⟨K, hK, fun {g M H} hM hH δ t hδ ht x y => ?_⟩
  set e : ℝ := ((β : ℝ) - m) / 2
  have ht₀ := hδ.trans_le ht
  have h₁ : ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x - iteratedFDeriv ℝ m (heatKernel t ⋆ g) y‖ ≤
      K * H * t ^ e :=
    (hsize hM hH ht₀ le_rfl x y).trans (by gcongr; exact le_max_left _ _)
  have h₂ : ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x - iteratedFDeriv ℝ m (heatKernel t ⋆ g) y‖ ≤
      K * H * t ^ (e - 1 / 2) * ‖x - y‖ := by
    refine (hspace hM hH ht₀ x y).trans ?_
    rw [show ((β : ℝ) - m - 1) / 2 = e - 1 / 2 by simp only [e]; ring]
    gcongr
    exact le_max_right _ _
  have h := le_mul_rpow_mul_rpow_of_le_of_le (norm_nonneg _) (mul_nonneg hK H.coe_nonneg) ht₀
    (norm_nonneg _) hα₀ hα₁ h₁ h₂
  rw [show e - 1 / 2 * α = ((β : ℝ) - m - α) / 2 by simp only [e]; ring] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hδ ht (by linarith)) (mul_nonneg hK H.coe_nonneg)) (by positivity))

/-- The temporal increments of `D^m (K_t ⋆ g)` between times `δ ≤ s ≤ t` are at most
`C H δ^((β - m - α)/2) (t - s)^(α/2)`. -/
private theorem exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_rpow_sub {m : ℕ}
    (hm : m ≠ 0) {β : ℝ≥0} (hβ : (β : ℝ) ≤ m) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C ≥ 0, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, (∀ᵐ y, ‖g y‖ ≤ M) → HolderWith H β g →
      ∀ {δ s t : ℝ}, 0 < δ → δ ≤ s → s ≤ t → ∀ x,
        ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x - iteratedFDeriv ℝ m (heatKernel s ⋆ g) x‖ ≤
          C * H * δ ^ (((β : ℝ) - m - α) / 2) * (t - s) ^ (α / 2) := by
  obtain ⟨C₀, hC₀, hsize⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le (E := E) (F := F) hm hβ
  obtain ⟨C₂, -, htime⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_sub (E := E) (F := F) hm hβ
  set K : ℝ := max C₀ C₂
  have hK : 0 ≤ K := le_max_of_le_left hC₀
  refine ⟨K, hK, fun {g M H} hM hH δ s t hδ hs hst x => ?_⟩
  set e : ℝ := ((β : ℝ) - m) / 2
  have hs₀ := hδ.trans_le hs
  have hts := sub_nonneg.2 hst
  have h₁ : ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x - iteratedFDeriv ℝ m (heatKernel s ⋆ g) x‖ ≤
      K * H * s ^ e :=
    (hsize hM hH hs₀ hst x x).trans (by gcongr; exact le_max_left _ _)
  have h₂ : ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x - iteratedFDeriv ℝ m (heatKernel s ⋆ g) x‖ ≤
      K * H * s ^ (e - 1) * (t - s) :=
    (htime hM hH hs₀ hst x).trans (by gcongr; exact le_max_right _ _)
  have h := le_mul_rpow_mul_rpow_of_le_of_le (θ := α / 2) (norm_nonneg _)
    (mul_nonneg hK H.coe_nonneg) hs₀ hts (by linarith) (by linarith) h₁ h₂
  rw [show e - 1 * (α / 2) = ((β : ℝ) - m - α) / 2 by simp only [e]; ring] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hδ hs (by linarith)) (mul_nonneg hK H.coe_nonneg)) (by positivity))

/-- **Parabolic Hölder bound at positive times for the heat flow of Hölder data.** For every
order `m ≥ 1`, every exponent `β ≤ m` and every `0 ≤ α ≤ 1` there is a constant `C`, depending
only on `m`, `β`, `α` and the dimension, such that for every essentially bounded `g` which is
`β`-Hölder with constant `H`, every `δ > 0`, all times `t, s ≥ δ` and all points `x, y`,

`‖D^m (K_t ⋆ g)(x) - D^m (K_s ⋆ g)(y)‖ ≤ C H δ^((β - m - α)/2) (‖x - y‖ + √|t - s|)^α`.

So on the slab `t ≥ δ` the derivative `D^m u` of the heat flow `u(t, ·) = K_t ⋆ g` is
parabolically `α`-Hölder with seminorm of order `δ^((β - m - α)/2)`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_rpow_of_holderWith {m : ℕ}
    (hm : m ≠ 0) {β : ℝ≥0} (hβ : (β : ℝ) ≤ m) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C ≥ 0, ∀ {g : E → F} {M : ℝ} {H : ℝ≥0}, (∀ᵐ y, ‖g y‖ ≤ M) → HolderWith H β g →
      ∀ {δ t s : ℝ}, 0 < δ → δ ≤ t → δ ≤ s → ∀ x y,
        ‖iteratedFDeriv ℝ m (heatKernel t ⋆ g) x - iteratedFDeriv ℝ m (heatKernel s ⋆ g) y‖ ≤
          C * H * δ ^ (((β : ℝ) - m - α) / 2) * (‖x - y‖ + √|t - s|) ^ α := by
  obtain ⟨C₁, hC₁, hspace⟩ := exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_rpow_norm
    (E := E) (F := F) hm hβ hα₀ hα₁
  obtain ⟨C₂, hC₂, htime⟩ := exists_norm_iteratedFDeriv_heatKernel_convolution_sub_le_mul_rpow_sub
    (E := E) (F := F) hm hβ hα₀ hα₁
  refine ⟨C₁ + C₂, by positivity, fun {g M H} hM hH δ t s hδ ht hs x y => ?_⟩
  set D : ℝ → E → _ := fun τ => iteratedFDeriv ℝ m (heatKernel τ ⋆ g)
  set w : ℝ := H * δ ^ (((β : ℝ) - m - α) / 2)
  set r : ℝ := ‖x - y‖ + √|t - s|
  -- The temporal increment at `y`, whichever of `t` and `s` is larger.
  have hy : ‖D t y - D s y‖ ≤ C₂ * w * √|t - s| ^ α := by
    have hsqrt : √|t - s| ^ α = |t - s| ^ (α / 2) := by
      rw [sqrt_eq_rpow, ← rpow_mul (abs_nonneg _)]
      ring_nf
    rw [hsqrt]
    rcases le_total s t with hst | hts
    · simpa only [abs_of_nonneg (sub_nonneg.2 hst), w, mul_assoc] using htime hM hH hδ hs hst y
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hts)]
      simpa only [w, mul_assoc] using htime hM hH hδ ht hts y
  have hx : ‖D t x - D t y‖ ≤ C₁ * w * ‖x - y‖ ^ α := by
    simpa only [w, mul_assoc] using hspace hM hH hδ ht x y
  have hr₁ : ‖x - y‖ ^ α ≤ r ^ α :=
    rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right (sqrt_nonneg _)) hα₀
  have hr₂ : √|t - s| ^ α ≤ r ^ α :=
    rpow_le_rpow (sqrt_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) hα₀
  calc ‖D t x - D s y‖ ≤ ‖D t x - D t y‖ + ‖D t y - D s y‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₁ * w * ‖x - y‖ ^ α + C₂ * w * √|t - s| ^ α := add_le_add hx hy
    _ ≤ C₁ * w * r ^ α + C₂ * w * r ^ α := by gcongr
    _ = (C₁ + C₂) * H * δ ^ (((β : ℝ) - m - α) / 2) * r ^ α := by ring

end TauCeti
