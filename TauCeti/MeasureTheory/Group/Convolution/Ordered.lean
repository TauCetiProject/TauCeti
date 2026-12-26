/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport

/-!
# Ordered multiplicative convolutions of measure sequences

Iterated multiplicative convolutions of a sequence `σ : ℕ → Measure M` on a measurable monoid `M`,
in ascending and in descending order of the indices.

## Main definitions

* `TauCeti.ascConv σ j`: the ascending convolution `σ 0 ∗ₘ ⋯ ∗ₘ σ (j - 1)`, built up from `dirac 1`
  by `ascConv σ (j + 1) = ascConv σ j ∗ₘ σ j`.
* `TauCeti.descConv σ a i`: the descending convolution of the `i` terms from index `a` on, the
  left-nested `((dirac 1 ∗ₘ σ (a + i - 1)) ∗ₘ ⋯) ∗ₘ σ a`, from the recursion
  `descConv σ a (i + 1) = descConv σ (a + 1) i ∗ₘ σ a` (`dirac 1` for `i = 0`). If
  `[MeasurableMul₂ M]` holds and the factors are s-finite, then `mconv` is associative on them, and
  for `i > 0` this is the product `σ (a + i - 1) ∗ₘ ⋯ ∗ₘ σ a` in any bracketing.

## Main results

* `TauCeti.sfinite_ascConv`: ascending convolutions of s-finite measures are s-finite.
* `TauCeti.sfinite_descConv`: descending convolutions are s-finite, for any `σ`.
* `TauCeti.ascConv_one`: a single-term ascending convolution is its term, if that term is s-finite.
* `TauCeti.ae_mem_ascConv`: concentration on a measurable submonoid.
* `TauCeti.mconv_ascConv_comm`: commutation with a measure commuting with each factor.
* `TauCeti.ascConv_ne_zero`: an ascending convolution of nonzero s-finite measures is nonzero.
* `TauCeti.descConv_one`: a single-term descending convolution is its term, if that term is
  s-finite.
* `TauCeti.descConv_add`: a descending convolution of `i + j` terms splits after the first `i`
  indices, for any `σ`.
* `TauCeti.descConv_succ'`: a descending convolution gains its next term `σ (a + i)` on the left,
  if `σ (a + i)` is s-finite.
* `TauCeti.lintegral_descConv_succ`: the integral of `f` against `descConv σ a (i + 1)` as an
  iterated integral with `σ a` outside.
* `TauCeti.descConv_ne_zero`: a descending convolution of nonzero s-finite measures is nonzero.
* `TauCeti.ae_mem_descConv`: concentration on a measurable submonoid.
* `TauCeti.ae_mem_descConv_of_antitone`: if each factor `σ l` is carried by `C l`, for sets
  `C l` that decrease in `l` from `l = a` on, and `C a` is a measurable submonoid, then
  `descConv σ a i` is carried by `C a`.
* `TauCeti.lintegral_descConv_eq_add_succ`: if `σ (a + l)` is s-finite, `W l` and `B (l + 1)` are
  a.e. measurable with respect to `descConv σ a (l + 1)`, and
  `B l g = ∫⁻ x, (W l (x * g) + B (l + 1) (x * g)) ∂σ (a + l)` for `descConv σ a l`-almost every
  `g`, then the integral of `B l` against `descConv σ a l` is the sum of the integrals of `W l` and
  `B (l + 1)` against `descConv σ a (l + 1)`.
* `TauCeti.lintegral_descConv_le_lintegral_descConv_zero`: for any `σ` and `B`, if
  `∫⁻ x, B (k + 1) (x * g) ∂σ (a + k) ≤ B k g` for all `k < l` and `descConv σ a k`-almost every
  `g`, then the integral of `B l` against `descConv σ a l` is at most
  `∫⁻ g, B 0 g ∂descConv σ a 0`.

## Provenance

The definitions and the structural lemmas follow the Lean project grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, file
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean` (`New.Floors.ascConv`,
`New.Floors.descConv`, `New.Floors.descConv_add`, `New.Floors.descConv_succ`,
`New.Floors.ae_descConv_mem`). There the measures live on a unitary group and the sets `C l` are
its floor groups; here `M` is any measurable monoid and `C` any sequence of sets that
decreases from the index `a` on and whose term `C a` is a measurable submonoid.
`TauCeti.lintegral_descConv_succ` is the integral step of the stopping-time cut in
`TauCeti.MeasureTheory.Group.Convolution.StoppingCut`.
The two lower-integral results `TauCeti.lintegral_descConv_eq_add_succ` and
`TauCeti.lintegral_descConv_le_lintegral_descConv_zero` are adapted from
`grh/src/New/Spanning/Frames/OneFrame.lean` of the same project and commit.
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

/-- Descending convolution of the `i` terms from index `a` on: the left-nested convolution
`((dirac 1 ∗ₘ σ (a + i - 1)) ∗ₘ ⋯) ∗ₘ σ a`, from the recursion
`descConv σ a (i + 1) = descConv σ (a + 1) i ∗ₘ σ a`, with `dirac 1` for `i = 0`. If
`[MeasurableMul₂ M]` holds and the factors are s-finite, then `mconv` is associative on them, and
for `i > 0` this is the product `σ (a + i - 1) ∗ₘ ⋯ ∗ₘ σ a` in any bracketing. -/
def descConv (σ : ℕ → Measure M) : ℕ → ℕ → Measure M
  | _, 0 => dirac 1
  | a, i + 1 => descConv σ (a + 1) i ∗ₘ σ a

/-- The empty descending convolution is `dirac 1`. -/
@[simp] theorem descConv_zero (σ : ℕ → Measure M) (a : ℕ) : descConv σ a 0 = dirac 1 := (rfl)

/-- A successor descending convolution from `a` ends with `σ a` on the right. -/
@[simp] theorem descConv_succ (σ : ℕ → Measure M) (a i : ℕ) :
    descConv σ a (i + 1) = descConv σ (a + 1) i ∗ₘ σ a := (rfl)

/-- Descending convolutions are s-finite, for any `σ`: a convolution whose right factor is not
s-finite is zero. -/
instance sfinite_descConv (σ : ℕ → Measure M) (a i : ℕ) : SFinite (descConv σ a i) := by
  induction i generalizing a with
  | zero => rw [descConv_zero]; infer_instance
  | succ i ih =>
    have := ih (a + 1)
    rw [descConv_succ]
    by_cases h : SFinite (σ a)
    · infer_instance
    · rw [mconv_eq_zero_of_not_sfinite_right _ h]; infer_instance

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

/-- If each factor `σ l` with `l < j` is nonzero and s-finite, then `ascConv σ j` is nonzero. -/
theorem ascConv_ne_zero {σ : ℕ → Measure M} {j : ℕ} (hσ : ∀ l < j, σ l ≠ 0)
    (hs : ∀ l < j, SFinite (σ l)) : ascConv σ j ≠ 0 := by
  induction j with
  | zero => rw [ascConv_zero]; exact dirac_ne_zero
  | succ j ih =>
    have := hs j (by omega)
    rw [ascConv_succ]
    exact mconv_ne_zero (ih (fun l hl ↦ hσ l (by omega)) fun l hl ↦ hs l (by omega))
      (hσ j (by omega))

/-- A single-term descending convolution from `a` is `σ a`, if `σ a` is s-finite. -/
theorem descConv_one (σ : ℕ → Measure M) (a : ℕ) [SFinite (σ a)] : descConv σ a 1 = σ a := by
  rw [descConv_succ, descConv_zero, dirac_one_mconv]

/-- A descending convolution of `i + j` terms splits after the first `i` indices. No s-finiteness
is needed: if some factor `σ l`, `a ≤ l < a + i + j`, is not s-finite, both sides are zero. -/
theorem descConv_add (σ : ℕ → Measure M) (a i j : ℕ) :
    descConv σ a (i + j) = descConv σ (a + i) j ∗ₘ descConv σ a i := by
  induction i generalizing a with
  | zero => rw [Nat.zero_add, Nat.add_zero, descConv_zero, mconv_dirac_one]
  | succ i ih =>
    rw [Nat.add_right_comm, descConv_succ, ih, descConv_succ, Nat.add_right_comm a 1 i,
      Nat.add_assoc]
    by_cases h : SFinite (σ a)
    · rw [mconv_assoc]
    · simp only [mconv_eq_zero_of_not_sfinite_right _ h, mconv_zero]

/-- A successor descending convolution from `a` gains `σ (a + i)` on the left, if `σ (a + i)` is
s-finite. -/
theorem descConv_succ' (σ : ℕ → Measure M) (a i : ℕ) [SFinite (σ (a + i))] :
    descConv σ a (i + 1) = σ (a + i) ∗ₘ descConv σ a i := by
  rw [descConv_add, descConv_one]

open scoped ENNReal in
/-- The integral of `f` against `descConv σ a (i + 1)` is the iterated integral of `f (τ * x)` with
`x` integrated against the first step `σ a` outside, if `σ a` is s-finite. -/
theorem lintegral_descConv_succ {σ : ℕ → Measure M} {f : M → ℝ≥0∞} (a i : ℕ) [SFinite (σ a)]
    (hf : AEMeasurable f (descConv σ a (i + 1))) :
    ∫⁻ x : M, f x ∂descConv σ a (i + 1) =
      ∫⁻ x : M, ∫⁻ τ : M, f (τ * x) ∂descConv σ (a + 1) i ∂σ a := by
  rw [descConv_succ] at hf ⊢
  exact Measure.lintegral_mconv_symm hf

/-- If each factor `σ l` with `a ≤ l < a + i` is nonzero and s-finite, then `descConv σ a i` is
nonzero. -/
theorem descConv_ne_zero {σ : ℕ → Measure M} {a i : ℕ}
    (hσ : ∀ l, a ≤ l → l < a + i → σ l ≠ 0) (hs : ∀ l, a ≤ l → l < a + i → SFinite (σ l)) :
    descConv σ a i ≠ 0 := by
  induction i generalizing a with
  | zero => rw [descConv_zero]; exact dirac_ne_zero
  | succ i ih =>
    have := hs a le_rfl (by omega)
    rw [descConv_succ]
    exact mconv_ne_zero (ih (fun l hl hl' ↦ hσ l (by omega) (by omega))
      fun l hl hl' ↦ hs l (by omega) (by omega)) (hσ a le_rfl (by omega))

/-- If each factor `σ l` with `a ≤ l < a + i` is a.e. in a measurable set `C` with `1 ∈ C` and
`C * C ⊆ C`, then `descConv σ a i` is a.e. in `C`. -/
theorem ae_mem_descConv {σ : ℕ → Measure M} {C : Set M} (hC : MeasurableSet C) (h1 : 1 ∈ C)
    (hmul : C * C ⊆ C) {a i : ℕ} (hσ : ∀ l, a ≤ l → l < a + i → ∀ᵐ x ∂σ l, x ∈ C) :
    ∀ᵐ x ∂descConv σ a i, x ∈ C := by
  induction i generalizing a with
  | zero => exact (ae_dirac_iff hC).2 h1
  | succ i ih =>
    exact ae_mem_mconv_of_ae_mem hC hmul (ih fun l hl hl' ↦ hσ l (by omega) (by omega))
      (hσ a le_rfl (by omega))

/-- If each factor `σ l` with `a ≤ l < a + i` is a.e. in `C l`, where the `C l` decrease in `l`
for `l ≥ a` and `C a` is measurable, contains `1` and satisfies `C a * C a ⊆ C a`, then
`descConv σ a i` is a.e. in `C a`. -/
theorem ae_mem_descConv_of_antitone {σ : ℕ → Measure M} {C : ℕ → Set M} {a i : ℕ}
    (hC : MeasurableSet (C a)) (h1 : 1 ∈ C a) (hmul : C a * C a ⊆ C a)
    (hanti : AntitoneOn C (Set.Ici a))
    (hσ : ∀ l, a ≤ l → l < a + i → ∀ᵐ x ∂σ l, x ∈ C l) : ∀ᵐ x ∂descConv σ a i, x ∈ C a :=
  ae_mem_descConv hC h1 hmul fun l hl hl' ↦
    (hσ l hl hl').mono fun _ hx ↦ hanti Set.self_mem_Ici (Set.mem_Ici.2 hl) hl hx

open scoped ENNReal in
/-- One-step telescoping along `TauCeti.descConv`: if `σ (a + l)` is s-finite, `W l` and
`B (l + 1)` are a.e. measurable with respect to `descConv σ a (l + 1)`, and
`B l g = ∫⁻ x, (W l (x * g) + B (l + 1) (x * g)) ∂σ (a + l)` for `descConv σ a l`-almost every
`g : M`, then `∫⁻ g, B l g ∂descConv σ a l` equals the sum of the `descConv σ a (l + 1)`-integrals
of `W l` and `B (l + 1)`.

Adapted from `New.Floors.PlaceData.IsPairingKernel.weightedSquareIntegral_eq_add_succ` in
`grh/src/New/Spanning/Frames/OneFrame.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem lintegral_descConv_eq_add_succ {σ : ℕ → Measure M} {W B : ℕ → M → ℝ≥0∞} {a l : ℕ}
    [SFinite (σ (a + l))] (hW : AEMeasurable (W l) (descConv σ a (l + 1)))
    (hB : AEMeasurable (B (l + 1)) (descConv σ a (l + 1)))
    (hrec : ∀ᵐ g ∂descConv σ a l,
      B l g = ∫⁻ x : M, (W l (x * g) + B (l + 1) (x * g)) ∂σ (a + l)) :
    ∫⁻ g : M, B l g ∂descConv σ a l =
      (∫⁻ g : M, W l g ∂descConv σ a (l + 1)) +
        ∫⁻ g : M, B (l + 1) g ∂descConv σ a (l + 1) := by
  rw [← lintegral_add_left' hW]
  rw [descConv_succ'] at hW hB ⊢
  rw [lintegral_mconv_symm (f := fun g ↦ W l g + B (l + 1) g) (hW.add hB)]
  exact lintegral_congr_ae hrec

open scoped ENNReal in
/-- Iterated monotonicity along `TauCeti.descConv`: if
`∫⁻ x, B (k + 1) (x * g) ∂σ (a + k) ≤ B k g` for all `k < l` and `descConv σ a k`-almost every
`g`, then `∫⁻ g, B l g ∂descConv σ a l ≤ ∫⁻ g, B 0 g ∂descConv σ a 0`. Neither measurability of
`B` nor s-finiteness of `σ` is needed: lower integrals are computed through measurable minorants,
and if some factor `σ (a + k)`, `k < l`, is not s-finite, then `descConv σ a l = 0`. The one-step
recursion of `TauCeti.lintegral_descConv_eq_add_succ` gives the hypothesis by `le_add_self`.

Adapted from
`New.Floors.PlaceData.IsPairingKernel.weightedSquareIntegral_le_weightedSquareIntegral_zero` in
`grh/src/New/Spanning/Frames/OneFrame.lean` of [grh-lean](https://github.com/lsernau/grh-lean) at
revision `72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem lintegral_descConv_le_lintegral_descConv_zero {σ : ℕ → Measure M}
    {B : ℕ → M → ℝ≥0∞} {a l : ℕ}
    (hle : ∀ k < l, ∀ᵐ g ∂descConv σ a k, ∫⁻ x : M, B (k + 1) (x * g) ∂σ (a + k) ≤ B k g) :
    ∫⁻ g : M, B l g ∂descConv σ a l ≤ ∫⁻ g : M, B 0 g ∂descConv σ a 0 := by
  induction l with
  | zero => exact le_rfl
  | succ k ih =>
    refine le_trans ?_ (ih fun j hj ↦ hle j (Nat.lt_succ_of_lt hj))
    by_cases hσ : SFinite (σ (a + k))
    · obtain ⟨φ, hφ, hφB, hφeq⟩ :=
        exists_measurable_le_lintegral_eq (μ := descConv σ a (k + 1)) (B (k + 1))
      rw [hφeq, descConv_succ', lintegral_mconv_symm hφ.aemeasurable]
      exact lintegral_mono_ae ((hle k k.lt_succ_self).mono fun g hg ↦
        (lintegral_mono fun x ↦ hφB (x * g)).trans hg)
    · rw [descConv_add σ a k 1, descConv_succ, mconv_eq_zero_of_not_sfinite_right _ hσ, zero_mconv,
        lintegral_zero_measure]
      exact bot_le

end TauCeti
