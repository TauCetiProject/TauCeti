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

Noncommutative integration and commutation lemmas for multiplicative measure convolution
(`MeasureTheory.Measure.mconv`), together with the descending and ascending iterated convolutions
`MeasureTheory.Measure.descConv` (`σ_{a+i-1} ∗ₘ ⋯ ∗ₘ σ_a`) and `MeasureTheory.Measure.ascConv`
(`σ_0 ∗ₘ ⋯ ∗ₘ σ_{j-1}`) of a sequence `σ : ℕ → Measure M` on a measurable monoid `M`.

## References

* `https://github.com/lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), `grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory Pointwise

namespace MeasureTheory.Measure

section Convolution
variable {M : Type*} [Monoid M] [MeasurableSpace M] [MeasurableMul₂ M]

/-- Integrating against `μ ∗ₘ dirac s` shifts the argument on the right by `s`. -/
@[to_additive /-- Integrating against `μ ∗ dirac s` shifts the argument on the right by `s`. -/]
theorem lintegral_mconv_dirac {μ : Measure M} {f : M → ℝ≥0∞} (hf : Measurable f) (s : M) :
    ∫⁻ x, f x ∂(μ ∗ₘ dirac s) = ∫⁻ x, f (x * s) ∂μ :=
  (lintegral_mconv hf).trans <|
    lintegral_congr fun x ↦ lintegral_dirac' s (hf.comp (measurable_const_mul x))

/-- Integrating against `dirac s ∗ₘ μ` shifts the argument on the left by `s`. -/
@[to_additive /-- Integrating against `dirac s ∗ μ` shifts the argument on the left by `s`. -/]
theorem lintegral_dirac_mconv {μ : Measure M} [SFinite μ] (s : M) {f : M → ℝ≥0∞}
    (hf : AEMeasurable f (dirac s ∗ₘ μ)) : ∫⁻ x, f x ∂(dirac s ∗ₘ μ) = ∫⁻ x, f (s * x) ∂μ := by
  rw [dirac_mconv] at hf ⊢; exact lintegral_map' hf (measurable_const_mul s).aemeasurable

/-- Iterated-integral formula for `μ ∗ₘ ν` with the right factor outside. -/
@[to_additive /-- Iterated-integral formula for `μ ∗ ν` with the right factor outside. -/]
theorem lintegral_mconv_swap {μ ν : Measure M} [SFinite μ] [SFinite ν] {f : M → ℝ≥0∞}
    (hf : AEMeasurable f (μ ∗ₘ ν)) : ∫⁻ z, f z ∂(μ ∗ₘ ν) = ∫⁻ y, ∫⁻ x, f (x * y) ∂μ ∂ν :=
  (lintegral_map' hf measurable_mul.aemeasurable).trans
    (lintegral_prod_symm _ (hf.comp_measurable measurable_mul))

/-- The mass of a measurable set `s` under `μ ∗ₘ ν` is `∫⁻ y, μ {x | x * y ∈ s} ∂ν`. -/
@[to_additive /-- The mass of `s` under `μ ∗ ν` is `∫⁻ y, μ {x | x + y ∈ s} ∂ν`. -/]
theorem mconv_apply_eq_lintegral {μ ν : Measure M} [SFinite μ] [SFinite ν] {s : Set M}
    (hs : MeasurableSet s) : (μ ∗ₘ ν) s = ∫⁻ y, μ {x | x * y ∈ s} ∂ν :=
  (map_apply measurable_mul hs).trans (prod_apply_symm (measurable_mul hs))

/-- If `dirac s` commutes with `ν` for `μ`-a.e. `s`, then `μ ∗ₘ ν = ν ∗ₘ μ`. -/
@[to_additive /-- If `dirac s` commutes with `ν` for `μ`-a.e. `s`, then `μ ∗ ν = ν ∗ μ`. -/]
theorem mconv_comm_of_ae_dirac_comm {μ ν : Measure M} [SFinite μ] [SFinite ν]
    (h : ∀ᵐ s ∂μ, dirac s ∗ₘ ν = ν ∗ₘ dirac s) : μ ∗ₘ ν = ν ∗ₘ μ := by
  refine ext_of_lintegral _ fun f hf ↦ ?_
  calc ∫⁻ x, f x ∂(μ ∗ₘ ν) = ∫⁻ s, ∫⁻ y, f (s * y) ∂ν ∂μ := lintegral_mconv hf
    _ = ∫⁻ s, ∫⁻ y, f (y * s) ∂ν ∂μ := lintegral_congr_ae <| h.mono fun s hs ↦ by
        dsimp only; rw [← lintegral_dirac_mconv s hf.aemeasurable, hs, lintegral_mconv_dirac hf]
    _ = ∫⁻ x, f x ∂(ν ∗ₘ μ) := (lintegral_mconv_swap hf.aemeasurable).symm
end Convolution

/-- If `dirac s ∗ₘ μ = μ ∗ₘ dirac t` in a measurable group, `x ↦ s⁻¹ * x * t` fixes `∫⁻ · ∂μ`. -/
@[to_additive /-- If `dirac s ∗ μ = μ ∗ dirac t`, `x ↦ -s + x + t` fixes `∫⁻ · ∂μ`. -/]
theorem lintegral_eq_of_dirac_mconv_eq {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] {μ : Measure G} {f : G → ℝ≥0∞} {s t : G}
    (h : dirac s ∗ₘ μ = μ ∗ₘ dirac t) : ∫⁻ x, f x ∂μ = ∫⁻ x, f (s⁻¹ * x * t) ∂μ := by
  by_cases hμ : SFinite μ
  · have h' := congrArg (fun ρ ↦ ∫⁻ x, f (s⁻¹ * x) ∂ρ) h
    rw [dirac_mconv, mconv_dirac] at h'
    have hL := lintegral_map_equiv (fun x ↦ f (s⁻¹ * x)) (MeasurableEquiv.mulLeft s) (μ := μ)
    have hR := lintegral_map_equiv (fun x ↦ f (s⁻¹ * x)) (MeasurableEquiv.mulRight t) (μ := μ)
    simpa only [MeasurableEquiv.coe_mulLeft, MeasurableEquiv.coe_mulRight, inv_mul_cancel_left,
      mul_assoc] using hL.symm.trans (h'.trans hR)
  · have h1 := congrArg (· Set.univ) h
    rw [mconv, prod_eq_zero_of_not_sfinite hμ, Measure.map_zero, mconv,
      map_apply measurable_mul .univ, Set.preimage_univ, ← Set.univ_prod_univ, prod_prod] at h1
    exact absurd ((by simpa using h1.symm : μ = 0) ▸ inferInstance) hμ

section Ordered
variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- Descending convolution `σ (a + i - 1) ∗ₘ ⋯ ∗ₘ σ a` of `i` terms (`dirac 1` at `0`). -/
def descConv (σ : ℕ → Measure M) : ℕ → ℕ → Measure M
  | _, 0 => dirac 1
  | a, i + 1 => descConv σ (a + 1) i ∗ₘ σ a

/-- The empty descending convolution is `dirac 1`. -/
@[simp] theorem descConv_zero (σ : ℕ → Measure M) (a : ℕ) : descConv σ a 0 = dirac 1 := (rfl)

/-- A successor descending convolution appends `σ a` on the right. -/
@[simp] theorem descConv_succ (σ : ℕ → Measure M) (a i : ℕ) :
    descConv σ a (i + 1) = descConv σ (a + 1) i ∗ₘ σ a := (rfl)

/-- Descending convolutions of s-finite measures are s-finite. -/
instance sfinite_descConv (σ : ℕ → Measure M) [∀ k, SFinite (σ k)] (a i : ℕ) :
    SFinite (descConv σ a i) := by fun_induction descConv <;> infer_instance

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

/-- A single-term descending convolution is that term itself. -/
theorem descConv_one (σ : ℕ → Measure M) (a : ℕ) [SFinite (σ a)] :
    descConv σ a 1 = σ a := dirac_one_mconv (σ a)

/-- A single-term ascending convolution is `σ 0`. -/
theorem ascConv_one (σ : ℕ → Measure M) [SFinite (σ 0)] : ascConv σ 1 = σ 0 := dirac_one_mconv _

/-- A descending convolution of `i + j` terms splits after the first `i` indices. -/
theorem descConv_add (σ : ℕ → Measure M) [∀ k, SFinite (σ k)] (a i j : ℕ) :
    descConv σ a (i + j) = descConv σ (a + i) j ∗ₘ descConv σ a i := by
  induction i generalizing a with
  | zero => simp [mconv_dirac_one]
  | succ i ih =>
    rw [Nat.succ_add, descConv_succ, descConv_succ, ih]
    rw [mconv_assoc, Nat.add_right_comm, Nat.add_assoc]

/-- A descending convolution starting at `0` gains `σ i` on the left at step `i + 1`. -/
theorem descConv_zero_succ (σ : ℕ → Measure M) [∀ k, SFinite (σ k)] (i : ℕ) :
    descConv σ 0 (i + 1) = σ i ∗ₘ descConv σ 0 i := by rw [descConv_add, zero_add, descConv_one]

/-- A descending convolution concentrates on a measurable set `C` with `1 ∈ C`, `C * C ⊆ C`. -/
theorem ae_mem_descConv {σ : ℕ → Measure M} {C : Set M} (hC : MeasurableSet C) (h1 : 1 ∈ C)
    (hmul : C * C ⊆ C) {a i : ℕ} (hσ : ∀ l, a ≤ l → l < a + i → ∀ᵐ x ∂σ l, x ∈ C) :
    ∀ᵐ x ∂descConv σ a i, x ∈ C := by
  induction i generalizing a with
  | zero => exact (ae_dirac_iff hC).2 h1
  | succ i ih =>
    exact ae_mem_mconv_of_ae_mem hC hmul
      (ih fun l h1' h2' ↦ hσ l (by omega) (by omega)) (hσ a le_rfl (by omega))

/-- An ascending convolution concentrates on a measurable set `C` with `1 ∈ C`, `C * C ⊆ C`. -/
theorem ae_mem_ascConv {σ : ℕ → Measure M} {C : Set M} (hC : MeasurableSet C) (h1 : 1 ∈ C)
    (hmul : C * C ⊆ C) {j : ℕ} (hσ : ∀ l < j, ∀ᵐ x ∂σ l, x ∈ C) :
    ∀ᵐ x ∂ascConv σ j, x ∈ C := by
  induction j with
  | zero => exact (ae_dirac_iff hC).2 h1
  | succ j ih =>
    exact ae_mem_mconv_of_ae_mem hC hmul (ih fun l hl ↦ hσ l (by omega)) (hσ j (by omega))

/-- If `dirac s` commutes with each factor `σ l` (`l < j`), then it commutes with `ascConv σ j`. -/
theorem dirac_mconv_ascConv_comm {σ : ℕ → Measure M} [∀ k, SFinite (σ k)] {s : M} {j : ℕ}
    (h : ∀ l < j, dirac s ∗ₘ σ l = σ l ∗ₘ dirac s) :
    dirac s ∗ₘ ascConv σ j = ascConv σ j ∗ₘ dirac s := by
  induction j with
  | zero => simp [dirac_mconv_dirac]
  | succ j ih =>
    rw [ascConv_succ, ← mconv_assoc, ih fun l hl ↦ h l (by omega)]
    rw [mconv_assoc, h j (by omega), ← mconv_assoc]
end Ordered

end MeasureTheory.Measure
