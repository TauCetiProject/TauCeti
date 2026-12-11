/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport

/-!
# Ordered multiplicative convolutions of measure sequences

Ascending iterated multiplicative convolution `TauCeti.ascConv σ j` (`σ 0 ∗ₘ ⋯ ∗ₘ σ (j - 1)`) of a
sequence `σ : ℕ → Measure M` on a measurable monoid `M`, together with s-finiteness
(`TauCeti.sfinite_ascConv`), single-term evaluation (`TauCeti.ascConv_one`), concentration on a
measurable submonoid (`TauCeti.ae_mem_ascConv`), and commutation with a measure commuting with each
factor (`TauCeti.mconv_ascConv_comm`).

## References

* `https://github.com/lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped MeasureTheory Pointwise

namespace TauCeti

variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- Ascending convolution `σ 0 ∗ₘ ⋯ ∗ₘ σ (j - 1)` of the first `j` terms (`dirac 1` at `0`). -/
def ascConv (σ : ℕ → Measure M) : ℕ → Measure M
  | 0 => dirac 1
  | j + 1 => ascConv σ j ∗ₘ σ j

/-- The empty ascending convolution is `dirac 1`. -/
@[simp] theorem ascConv_zero (σ : ℕ → Measure M) : ascConv σ 0 = dirac 1 := (rfl)

/-- A successor ascending convolution appends `σ j` on the right. -/
@[simp] theorem ascConv_succ (σ : ℕ → Measure M) (j : ℕ) :
    ascConv σ (j + 1) = ascConv σ j ∗ₘ σ j := (rfl)

/-- Ascending convolutions of s-finite measures are s-finite. -/
instance sfinite_ascConv (σ : ℕ → Measure M) [∀ k, SFinite (σ k)] (j : ℕ) :
    SFinite (ascConv σ j) := by fun_induction ascConv <;> infer_instance

variable [MeasurableMul₂ M]

/-- A single-term ascending convolution is `σ 0`. -/
theorem ascConv_one (σ : ℕ → Measure M) [SFinite (σ 0)] : ascConv σ 1 = σ 0 := by
  rw [ascConv_succ, ascConv_zero, dirac_one_mconv]

/-- If each factor `σ l` with `l < j` is a.e. in a measurable set `C` with `1 ∈ C` and `C * C ⊆ C`,
then `ascConv σ j` is a.e. in `C`. -/
theorem ae_mem_ascConv {σ : ℕ → Measure M} {C : Set M} (hC : MeasurableSet C) (h1 : 1 ∈ C)
    (hmul : C * C ⊆ C) {j : ℕ} (hσ : ∀ l < j, ∀ᵐ x ∂σ l, x ∈ C) :
    ∀ᵐ x ∂ascConv σ j, x ∈ C := by
  induction j with
  | zero => exact (ae_dirac_iff hC).2 h1
  | succ j ih =>
    exact ae_mem_mconv_of_ae_mem hC hmul (ih fun l hl ↦ hσ l (by omega)) (hσ j (by omega))

/-- If an s-finite measure `ρ` commutes with each factor `σ l` (`l < j`), then `ρ` commutes with
`ascConv σ j`. -/
theorem mconv_ascConv_comm {σ : ℕ → Measure M} {ρ : Measure M} [SFinite ρ] {j : ℕ}
    (hσ : ∀ k < j, SFinite (σ k)) (h : ∀ l < j, ρ ∗ₘ σ l = σ l ∗ₘ ρ) :
    ρ ∗ₘ ascConv σ j = ascConv σ j ∗ₘ ρ := by
  suffices SFinite (ascConv σ j) ∧ ρ ∗ₘ ascConv σ j = ascConv σ j ∗ₘ ρ from this.2
  induction j with
  | zero => exact ⟨by rw [ascConv_zero]; infer_instance,
      by rw [ascConv_zero, mconv_dirac_one, dirac_one_mconv]⟩
  | succ j ih =>
    obtain ⟨h_sf, h_comm⟩ := ih (fun k hk ↦ hσ k (by omega)) (fun l hl ↦ h l (by omega))
    have : SFinite (σ j) := hσ j (by omega)
    exact ⟨by rw [ascConv_succ]; infer_instance, by
      rw [ascConv_succ, ← mconv_assoc, h_comm, mconv_assoc, h j (by omega), ← mconv_assoc]⟩

end TauCeti
