/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Fiber-convolution symmetry and sum disintegration

Suppose `μ` on `X` and `μ'` on `Y` are disintegrated along maps `π : X → G` and `π' : Y → G` into
a measurable additive group `G` by s-finite kernels `l : Kernel G X` and `l' : Kernel G Y` against
an invariant base measure `ν` on `G`. On the fiber `{(x, y) | π x + π' y = β}` (for abelian `G`),
one may let `x` vary with `μ` and solve for `y` using `l' (β - π x)`, or symmetrically let `y`
vary with `μ'` and solve for `x` using `l (β - π' y)`:

* `TauCeti.lintegral_lintegral_sub_comm`: equality of the two iterated lower integrals against
  `l' (β - π x)` / `μ` and `l (β - π' y)` / `μ'` for any measurable `f : X × Y → ℝ≥0∞` (requiring
  no measurability of `π`, `π'` and no s-finiteness of `μ`, `μ'`).
* `Measurable.compProd_comap_sub_eq_map_swap`: measure-level equality
  `μ ⊗ₘ l'.comap (β - π ·) = (μ' ⊗ₘ l.comap (β - π' ·)).map Prod.swap`.
* `Measurable.lintegral_prod_add_eq`: for any measurable additive group `G` (not necessarily
  abelian), the family `β ↦ μ ⊗ₘ l'.comap (β - π ·)` disintegrates `μ.prod μ'` along
  `(x, y) ↦ π' y + π x` against a right-invariant s-finite measure `ν`.

## References

* Adapted and generalized from `New.Floors.Place.IsDisintegration.lintegral_lintegral_comm` and
  the block-solving disintegration in `grh/src/Lib/DiscreteSeries/Bruhat/QuadricBlocks.lean` of
  grh-lean (`https://github.com/lsernau/grh-lean`, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  generalized from Hermitian quadrics over a place to arbitrary measurable additive groups and
  s-finite disintegration kernels.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

/-- Symmetry of fiber-convolution integrals: if s-finite kernels `l` and `l'` disintegrate `μ` and
`μ'` along `π : X → G` and `π' : Y → G` with respect to a left- and negation-invariant measure `ν`
on a measurable abelian group `G`, then for every `β : G` and measurable `f : X × Y → ℝ≥0∞`,
integrating `l' (β - π x)` against `μ` equals integrating `l (β - π' y)` against `μ'`. -/
theorem lintegral_lintegral_sub_comm
    {G X Y : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μ' : Measure Y} {ν : Measure G}
    [ν.IsAddLeftInvariant] [ν.IsNegInvariant] {π : X → G} {π' : Y → G}
    {l : Kernel G X} {l' : Kernel G Y} [IsSFiniteKernel l] [IsSFiniteKernel l']
    (hl : ∀ F : G × X → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (π x, x) ∂μ = ∫⁻ b, ∫⁻ x, F (b, x) ∂l b ∂ν)
    (hl' : ∀ F : G × Y → ℝ≥0∞, Measurable F →
      ∫⁻ y, F (π' y, y) ∂μ' = ∫⁻ b, ∫⁻ y, F (b, y) ∂l' b ∂ν)
    (β : G) {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f (x, y) ∂l' (β - π x) ∂μ =
      ∫⁻ y, ∫⁻ x, f (x, y) ∂l (β - π' y) ∂μ' := by
  have hmeas : Measurable fun p : G × X ↦ ∫⁻ y, f (p.2, y) ∂l' (β - p.1) := by
    have h := Measurable.lintegral_kernel_prod_right
      (κ := l'.comap (fun p : G × X ↦ β - p.1) (by fun_prop))
      (f := fun p : G × X ↦ fun y ↦ f (p.2, y)) (by fun_prop)
    simpa only [Kernel.comap_apply] using h
  have hmeas' : Measurable fun p : G × Y ↦ ∫⁻ x, f (x, p.2) ∂l (β - p.1) := by
    have h := Measurable.lintegral_kernel_prod_right
      (κ := l.comap (fun p : G × Y ↦ β - p.1) (by fun_prop))
      (f := fun p : G × Y ↦ fun x ↦ f (x, p.2)) (by fun_prop)
    simpa only [Kernel.comap_apply] using h
  calc
    ∫⁻ x, ∫⁻ y, f (x, y) ∂l' (β - π x) ∂μ
        = ∫⁻ b, ∫⁻ x, ∫⁻ y, f (x, y) ∂l' (β - b) ∂l b ∂ν := hl _ hmeas
    _ = ∫⁻ b, ∫⁻ x, ∫⁻ y, f (x, y) ∂l' b ∂l (β - b) ∂ν := by
      rw [← lintegral_sub_left_eq_self _ β]
      simp only [_root_.sub_sub_cancel]
    _ = ∫⁻ b, ∫⁻ y, ∫⁻ x, f (x, y) ∂l (β - b) ∂l' b ∂ν :=
      lintegral_congr fun b ↦ lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ y, ∫⁻ x, f (x, y) ∂l (β - π' y) ∂μ' := (hl' _ hmeas').symm

end TauCeti

namespace Measurable

/-- Measure-level fiber-convolution symmetry: under the hypotheses of
`TauCeti.lintegral_lintegral_sub_comm` with `[SFinite μ]`, `[SFinite μ']`, and measurable `π`,
`π'`, the composition-product `μ ⊗ₘ l'.comap (β - π ·)` equals the swap pushforward of
`μ' ⊗ₘ l.comap (β - π' ·)`. -/
theorem compProd_comap_sub_eq_map_swap
    {G X Y : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] [MeasurableNeg G]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μ' : Measure Y} [SFinite μ] [SFinite μ'] {ν : Measure G}
    [ν.IsAddLeftInvariant] [ν.IsNegInvariant]
    {π : X → G} (hπ : Measurable π) {π' : Y → G} (hπ' : Measurable π')
    {l : Kernel G X} {l' : Kernel G Y} [IsSFiniteKernel l] [IsSFiniteKernel l']
    (hl : ∀ F : G × X → ℝ≥0∞, Measurable F →
      ∫⁻ x, F (π x, x) ∂μ = ∫⁻ b, ∫⁻ x, F (b, x) ∂l b ∂ν)
    (hl' : ∀ F : G × Y → ℝ≥0∞, Measurable F →
      ∫⁻ y, F (π' y, y) ∂μ' = ∫⁻ b, ∫⁻ y, F (b, y) ∂l' b ∂ν)
    (β : G) :
    μ ⊗ₘ l'.comap (fun x ↦ β - π x) (hπ.const_sub β) =
      (μ' ⊗ₘ l.comap (fun y ↦ β - π' y) (hπ'.const_sub β)).map Prod.swap := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_compProd hf, lintegral_map hf measurable_swap,
    Measure.lintegral_compProd (by fun_prop)]
  simpa only [Kernel.comap_apply, Prod.swap_prod_mk] using
    TauCeti.lintegral_lintegral_sub_comm hl hl' β hf

/-- Disintegration of a product measure along a sum: if an s-finite kernel `l'` disintegrates an
s-finite measure `μ'` along a `μ'`-a.e. measurable `π' : Y → G` with respect to an s-finite
right-invariant measure `ν` on a measurable additive group `G`, then for any s-finite `μ` on `X`
and measurable `π : X → G`, the family `β ↦ μ ⊗ₘ l'.comap (β - π ·)` disintegrates `μ.prod μ'`
along `(x, y) ↦ π' y + π x` against `ν`. -/
theorem lintegral_prod_add_eq
    {G X Y : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {μ' : Measure Y} [SFinite μ] [SFinite μ'] {ν : Measure G} [SFinite ν]
    [ν.IsAddRightInvariant] {π : X → G} (hπ : Measurable π) {π' : Y → G}
    (hπ' : AEMeasurable π' μ') {l' : Kernel G Y} [IsSFiniteKernel l']
    (hl' : ∀ F : G × Y → ℝ≥0∞, Measurable F →
      ∫⁻ y, F (π' y, y) ∂μ' = ∫⁻ b, ∫⁻ y, F (b, y) ∂l' b ∂ν)
    {F : G × (X × Y) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (π' p.2 + π p.1, p) ∂(μ.prod μ') =
      ∫⁻ β, ∫⁻ p, F (β, p) ∂(μ ⊗ₘ l'.comap (fun x ↦ β - π x) (hπ.const_sub β)) ∂ν := by
  have hmeas : Measurable fun p : X × G ↦ ∫⁻ y, F (p.2, (p.1, y)) ∂l' (p.2 - π p.1) := by
    have h := Measurable.lintegral_kernel_prod_right
      (κ := l'.comap (fun p : X × G ↦ p.2 - π p.1) (by fun_prop))
      (f := fun p : X × G ↦ fun y ↦ F (p.2, (p.1, y))) (by fun_prop)
    simpa only [Kernel.comap_apply] using h
  have hsum : AEMeasurable (fun p : X × Y ↦ F (π' p.2 + π p.1, p)) (μ.prod μ') := by
    have h1 : AEMeasurable (fun p : X × Y ↦ π' p.2) (μ.prod μ') :=
      hπ'.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2 : AEMeasurable (fun p : X × Y ↦ π p.1) (μ.prod μ') :=
      (hπ.comp measurable_fst).aemeasurable
    exact hF.comp_aemeasurable ((h1.add h2).prodMk aemeasurable_id)
  calc
    ∫⁻ p, F (π' p.2 + π p.1, p) ∂(μ.prod μ')
        = ∫⁻ x, ∫⁻ y, F (π' y + π x, (x, y)) ∂μ' ∂μ := lintegral_prod _ hsum
    _ = ∫⁻ x, ∫⁻ b, ∫⁻ y, F (b + π x, (x, y)) ∂l' b ∂ν ∂μ :=
      lintegral_congr fun x ↦ hl' (fun q : G × Y ↦ F (q.1 + π x, (x, q.2))) (by fun_prop)
    _ = ∫⁻ x, ∫⁻ β, ∫⁻ y, F (β, (x, y)) ∂l' (β - π x) ∂ν ∂μ :=
      lintegral_congr fun x ↦ by
        rw [← lintegral_sub_right_eq_self _ (π x)]
        simp only [sub_add_cancel]
    _ = ∫⁻ β, ∫⁻ x, ∫⁻ y, F (β, (x, y)) ∂l' (β - π x) ∂μ ∂ν :=
      lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ β, ∫⁻ p, F (β, p) ∂(μ ⊗ₘ l'.comap (fun x ↦ β - π x) (hπ.const_sub β)) ∂ν :=
      lintegral_congr fun β ↦ by
        rw [Measure.lintegral_compProd (by fun_prop)]
        simp only [Kernel.comap_apply]

end Measurable
