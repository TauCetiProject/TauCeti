/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Group.Action.Fiber
import TauCeti.MeasureTheory.Group.Measure

/-!
# Translations in lower Lebesgue integrals over groups

On an ordered commutative group with measurable translations, a right-invariant measure gives
the substitution `u = x / d` on a closed interval (`TauCeti.setLIntegral_Icc_comp_div_right`,
additive form `TauCeti.setLIntegral_Icc_comp_sub_right`). For a left-invariant measure also
invariant under measurable inversion, `TauCeti.setLIntegral_Icc_comp_div_left` gives the
reflection `u = d / x` (additive form `TauCeti.setLIntegral_Icc_comp_sub_left`).

For a left and right invariant s-finite measure `μ` on a measurable group `G`, the change of
variables `x = b(p) y k⁻¹`, averaged over an s-finite measure on the translation parameters
`(p, k) ∈ P × K` with `K` a subgroup, moves a weight `g` from the old variable `y` to the new
variable `x` (`MeasureTheory.lintegral_mul_lintegral_translate`). The proof combines Tonelli's
theorem with left and right invariance of `μ`.

When the right translates of a set `K` by a countable family cover `G`, the integral
over `G` is at most the integral over `K` of the sum over the translates
(`MeasureTheory.lintegral_le_setLIntegral_tsum_mul`, additive form
`MeasureTheory.lintegral_le_setLIntegral_tsum_add`).

For a right-invariant measure, a kernel `k` of finite integral and a finite function `g`, the
integral of `(x, y) ↦ k (y / x) * g x` over `Ω × Ω` is at most `(∫ k) * ∫_Ω g`
(`MeasureTheory.lintegral_prod_kernel_div_mul_le`, additive form
`MeasureTheory.lintegral_prod_kernel_sub_mul_le` for `k (y - x)`). Neither `k` nor `g` is assumed
measurable.

Conversely, if the left translates `y i * B` of a measurable set are disjoint and `f x` is at most
`c` times `f` at every point of `x * B`, then `(∑ᵢ f (y i)) * μ B ≤ c * ∫ f dμ`
(`MeasureTheory.tsum_mul_measure_le_lintegral`).

For s-finite measures `ν` and `ρ` with `ν` left invariant, the `ρ`-measure of the part of `t` that
right multiplication by `x` sends into `s`, integrated over `x` against `ν`, is `ν s * ρ t`
(`MeasureTheory.lintegral_measure_preimage_mul_right_inter`, additive form
`MeasureTheory.lintegral_measure_preimage_add_right_inter`).
Similarly, for measurable `A` and `B`, the measures `ρ (A ∩ x • B⁻¹)` of the sets of
representations `x = a * b` with `a ∈ A`, `b ∈ B` depend measurably on `x`
(`MeasureTheory.measurable_measure_inter_smul_inv`). For any `A`, they integrate against `ν` to
`ρ A * ν B` (`MeasureTheory.lintegral_measure_inter_smul_inv`), where both factors may be infinite.
Both integrals are cases of `MeasureTheory.lintegral_measure_smul_mem`.

This file also records `MeasureTheory.lintegral_inv_eq_self_of_aemeasurable` and
`MeasureTheory.lintegral_neg_eq_self_of_aemeasurable`: on a `MeasurableSingletonClass`, an
inversion- or negation-invariant measure preserves `lintegral` of almost everywhere measurable
integrands without requiring `MeasurableInv` or `MeasurableNeg`.

## References

The statement and proof are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean`
(the Fubini and translation step of `New.lintegral_iwasawa`).
`MeasureTheory.tsum_mul_measure_le_lintegral` is ported from `New.tsum_mul_measure_le_lintegral` in
`src/Lib/Adelic/TraceFormula/KernelBound.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0, descended from https://github.com/lsernau/grh-lean).
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- **Change of variables `x = b(p) y k⁻¹`, averaged over a measure on the translations.** For a
left and right invariant s-finite measure `μ` on `G`, a measurable `b : P → G`, a subgroup `K` and
an s-finite measure `π` on `P × K`,
`∫ g(y) ∫ f(b(p) y k⁻¹) dπ(p, k) dμ(y) = ∫ (∫ g(b(p)⁻¹ x k) dπ(p, k)) f(x) dμ(x)`. -/
theorem lintegral_mul_lintegral_translate {G P : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace P] {K : Subgroup G} (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ] {π : Measure (P × K)} [SFinite π]
    {b : P → G} (hb : Measurable b) {g f : G → ℝ≥0∞} (hg : Measurable g) (hf : Measurable f) :
    ∫⁻ y, g y * ∫⁻ h, f (b h.1 * y * h.2⁻¹) ∂π ∂μ =
      ∫⁻ x, (∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) ∂π) * f x ∂μ := by
  have : MeasurableInv K := ⟨measurable_subtypeVal.inv.subtype_mk⟩
  calc ∫⁻ y, g y * ∫⁻ h, f (b h.1 * y * h.2⁻¹) ∂π ∂μ
    _ = ∫⁻ h, ∫⁻ y, g y * f (b h.1 * y * h.2⁻¹) ∂μ ∂π := by
      simp (disch := fun_prop) only [← lintegral_const_mul]
      exact lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ h, ∫⁻ x, g ((b h.1)⁻¹ * (x * h.2)) * f x ∂μ ∂π := by
      congr with ⟨p, k⟩
      rw [← lintegral_mul_left_eq_self _ (b p)⁻¹, ← lintegral_mul_right_eq_self _ (k : G)]
      simp [mul_assoc]
    _ = ∫⁻ x, ∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) * f x ∂π ∂μ :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, (∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) ∂π) * f x ∂μ :=
      lintegral_congr fun x ↦ lintegral_mul_const _ (by fun_prop)

/-- For a kernel `k` of finite integral, a finite function `g` and a right-invariant measure `μ`
with restriction `ν` to `Ω`, the integral of `(x, y) ↦ k (y / x) * g x` over `Ω × Ω` against the
product measure `ν ⊗ ν` is at most `(∫ k dμ) * ∫_Ω g dμ`. Neither function need be measurable. -/
@[to_additive lintegral_prod_kernel_sub_mul_le /-- For a kernel `k` of finite integral, a finite
function `g` and a right-invariant measure `μ` with restriction `ν` to `Ω`, the integral of
`(x, y) ↦ k (y - x) * g x` over `Ω × Ω` against the product measure `ν ⊗ ν` is at most
`(∫ k dμ) * ∫_Ω g dμ`. Neither function need be measurable. -/]
theorem lintegral_prod_kernel_div_mul_le {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulRightInvariant] (Ω : Set G) {k : G → ℝ≥0∞}
    (hk0 : ∫⁻ h, k h ∂μ ≠ ∞) {g : G → ℝ≥0∞} (hg : ∀ x, g x ≠ ∞) :
    ∫⁻ z, k (z.2 / z.1) * g z.1 ∂(μ.restrict Ω).prod (μ.restrict Ω) ≤
      (∫⁻ h, k h ∂μ) * ∫⁻ x in Ω, g x ∂μ :=
  calc _ ≤ ∫⁻ x in Ω, ∫⁻ y in Ω, k (y / x) * g x ∂μ ∂μ := lintegral_prod_le _
    _ ≤ ∫⁻ x in Ω, (∫⁻ h, k h ∂μ) * g x ∂μ := lintegral_mono fun x ↦ by
        rw [lintegral_mul_const' _ _ (hg x)]
        gcongr ?_ * _
        exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq
          (lintegral_div_right_eq_self k x)
    _ = _ := lintegral_const_mul' _ _ hk0

/-- **Integrals over a group covered by translates of a set.** If the right translates `K γᵢ` of
a set `K` by a countable family `γ` cover `G`, then for a right invariant measure `μ`
and a measurable `g`, `∫ g dμ ≤ ∫_K ∑ᵢ g(x γᵢ) dμ(x)`. -/
@[to_additive /-- **Integrals over a group covered by translates of a set.** If the translates
`K + γᵢ` of a set `K` by a countable family `γ` cover `G`, then for a right invariant
measure `μ` and a measurable `g`, `∫ g dμ ≤ ∫_K ∑ᵢ g(x + γᵢ) dμ(x)`. -/]
theorem lintegral_le_setLIntegral_tsum_mul {G ι : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [Countable ι] (μ : Measure G) [μ.IsMulRightInvariant] {K : Set G}
    {γ : ι → G} (hγ : ∀ x, ∃ i, x / γ i ∈ K) {g : G → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ x, g x ∂μ ≤ ∫⁻ x in K, ∑' i, g (x * γ i) ∂μ := by
  have hcover : ⋃ i, (· / γ i) ⁻¹' K = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (hγ x)
  calc ∫⁻ x, g x ∂μ
    _ ≤ ∑' i, ∫⁻ x in (· / γ i) ⁻¹' K, g x ∂μ := by
      rw [← setLIntegral_univ, ← hcover]
      exact lintegral_iUnion_le _ _
    _ = ∑' i, ∫⁻ x in K, g (x * γ i) ∂μ := by
      -- `x ↦ x γᵢ` preserves `μ` and maps `K` onto `{x | x / γᵢ ∈ K}`
      refine tsum_congr fun i ↦ ?_
      rw [← (measurePreserving_mul_right μ (γ i)).setLIntegral_comp_preimage_emb
        (measurableEmbedding_mulRight (γ i))]
      simp only [Set.preimage_preimage, mul_div_cancel_right, Set.preimage_id']
    _ = ∫⁻ x in K, ∑' i, g (x * γ i) ∂μ :=
      (lintegral_tsum fun i ↦ (hg.comp (measurable_mul_const (γ i))).aemeasurable).symm

/-- **Sums over disjoint translates against an integral.** Let `μ` be a left invariant measure on
`G`, `B` a measurable set whose translates `y i * B` are pairwise disjoint, and `f` a function with
`f x ≤ c * f (x * z)` for every `x` and every `z ∈ B`, where `c < ∞`. Then
`(∑ᵢ f (y i)) * μ B ≤ c * ∫ f dμ`. The function `f` need not be measurable. -/
theorem tsum_mul_measure_le_lintegral {G I : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] {y : I → G} {B : Set G}
    (hB : MeasurableSet B) (h_disjoint : ∀ i j : I, ∀ z ∈ B, ∀ z' ∈ B, y i * z = y j * z' → i = j)
    {f : G → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ∞) (h_le : ∀ x, ∀ z ∈ B, f x ≤ c * f (x * z)) :
    (∑' i, f (y i)) * μ B ≤ c * ∫⁻ x, f x ∂μ := by
  -- `S i = y i * B`; the sets `S i` cover each point at most once
  let S (i : I) : Set G := (fun x ↦ (y i)⁻¹ * x) ⁻¹' B
  have hS (i : I) : MeasurableSet (S i) := measurable_const_mul _ hB
  have h_overlap (x : G) : {i | x ∈ S i}.encard ≤ 1 :=
    Set.encard_le_one_iff.2 fun i j hi hj ↦ h_disjoint i j _ hi _ hj (by simp)
  have h_term (i : I) : f (y i) * μ B ≤ ∫⁻ x in S i, c * f x ∂μ := by
    rw [← measure_preimage_mul μ (y i)⁻¹ B, ← setLIntegral_const]
    exact setLIntegral_mono' (hS i) fun x hx ↦ by simpa using h_le (y i) _ hx
  calc (∑' i, f (y i)) * μ B ≤ ∑' i, ∫⁻ x in S i, c * f x ∂μ :=
        ENNReal.tsum_mul_right.ge.trans (tsum_le_tsum h_term)
    _ = ∫⁻ x, c * f x ∂Measure.sum (fun i ↦ μ.restrict (S i)) :=
      (lintegral_sum_measure _ _).symm
    _ ≤ ∫⁻ x, c * f x ∂μ := by
      refine lintegral_mono' ((Measure.sum_restrict_le hS (M := 1) (by simpa using h_overlap)).trans
        ?_) le_rfl
      rw [one_nsmul]
      exact Measure.restrict_le_self
    _ = c * ∫⁻ x, f x ∂μ := lintegral_const_mul' _ _ hc

/-- For an inversion-invariant measure `μ` on a `MeasurableSingletonClass`,
`∫⁻ x, f x⁻¹ ∂μ = ∫⁻ x, f x ∂μ` for any `μ`-a.e. measurable `f`, without requiring
`MeasurableInv G`. -/
@[to_additive /-- For a negation-invariant measure `μ` on a `MeasurableSingletonClass`,
`∫⁻ x, f (-x) ∂μ = ∫⁻ x, f x ∂μ` for any `μ`-a.e. measurable `f`, without requiring
`MeasurableNeg G`. -/]
theorem lintegral_inv_eq_self_of_aemeasurable {G : Type*} [Inv G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {μ : Measure G} [μ.IsInvInvariant] {f : G → ℝ≥0∞}
    (hf : AEMeasurable f μ) : ∫⁻ x, f x⁻¹ ∂μ = ∫⁻ x, f x ∂μ := by
  have h := lintegral_map' (μ := μ) (by rwa [Measure.map_inv_eq_self μ]) μ.aemeasurable_inv
  rw [Measure.map_inv_eq_self μ] at h
  exact h.symm

/-- For s-finite measures `ν` and `ρ` with `ν` left invariant, a measurable set `s` and any set `t`,
the `ρ`-measure of the part of `t` that right multiplication by `x` sends into `s`, integrated over
`x` against `ν`, is `ν s * ρ t`. -/
@[to_additive /-- For s-finite measures `ν` and `ρ` with `ν` left invariant, a measurable set `s`
and any set `t`, the `ρ`-measure of the part of `t` that translation by `x` sends into `s`,
integrated over `x` against `ν`, is `ν s * ρ t`. -/]
theorem lintegral_measure_preimage_mul_right_inter {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] (ν ρ : Measure G) [SFinite ν] [SFinite ρ] [ν.IsMulLeftInvariant]
    {s : Set G} (hs : MeasurableSet s) (t : Set G) :
    ∫⁻ x, ρ ((· * x) ⁻¹' s ∩ t) ∂ν = ν s * ρ t := by
  -- Replace `t` by a measurable set with the same measure on each measurable set.
  rw [← measure_toMeasurable (μ := ρ) t, ← lintegral_measure_smul_mem ρ (f := id)
    ((measurable_fst.mul measurable_snd) hs) (measurePreserving_mul_left ν) hs
    (measurableSet_toMeasurable ρ t)]
  refine lintegral_congr fun x ↦ ?_
  rw [Set.inter_comm]
  exact (Measure.measure_toMeasurable_inter_of_sfinite (measurable_mul_const x hs) t).symm

section InterSmulInv

open Set
open scoped Pointwise

variable {G : Type*} {mG : MeasurableSpace G} [Group G] {μ : Measure G} {A B : Set G}
  [MeasurableMul₂ G] [MeasurableInv G]

@[to_additive]
private theorem measurableSet_setOf_mem_and_inv_mul_mem (hA : MeasurableSet A)
    (hB : MeasurableSet B) : MeasurableSet {p : G × G | p.2 ∈ A ∧ p.2⁻¹ * p.1 ∈ B} :=
  (measurable_snd hA).inter ((measurable_snd.inv.mul measurable_fst) hB)

omit [MeasurableMul₂ G] [MeasurableInv G] in
@[to_additive]
private theorem preimage_prodMk_setOf_mem_and_inv_mul_mem (A B : Set G) (x : G) :
    Prod.mk x ⁻¹' {p : G × G | p.2 ∈ A ∧ p.2⁻¹ * p.1 ∈ B} = A ∩ x • B⁻¹ := by
  ext y
  simp [mem_smul_set_iff_inv_smul_mem]

/-- For measurable `A` and `B`, the measure `μ (A ∩ x • B⁻¹)` of the set of `a ∈ A` with
`a⁻¹ * x ∈ B`, whose real part `μ.real (A ∩ x • B⁻¹)` is the convolution of indicators
`MeasureTheory.indicator_one_mconvolution_indicator_one_apply`, depends measurably on `x`. -/
@[to_additive /-- For measurable `A` and `B`, the measure `μ (A ∩ (x +ᵥ -B))` of the set of
`a ∈ A` with `-a + x ∈ B` depends measurably on `x`. -/]
theorem measurable_measure_inter_smul_inv [SFinite μ] (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    Measurable fun x : G ↦ μ (A ∩ x • B⁻¹) := by
  simpa only [preimage_prodMk_setOf_mem_and_inv_mul_mem] using
    measurable_measure_prodMk_left (ν := μ) (measurableSet_setOf_mem_and_inv_mul_mem hA hB)

/-- Let `ν` and `ρ` be s-finite measures, with `ν` left invariant, `A` any set and `B` a measurable
set. The measures `ρ (A ∩ x • B⁻¹)` of the sets of `a ∈ A` with `a⁻¹ * x ∈ B`, integrated over `x`
against `ν`, give `ρ A * ν B`. For `ν = ρ` this is the `ℝ≥0∞`-valued form of
`MeasureTheory.integral_indicator_one_mconvolution_indicator_one`, and the masses of `A` and `B` may
be infinite. -/
@[to_additive /-- Let `ν` and `ρ` be s-finite measures, with `ν` left invariant, `A` any set and
`B` a measurable set. The measures `ρ (A ∩ (x +ᵥ -B))` of the sets of `a ∈ A` with `-a + x ∈ B`,
integrated over `x` against `ν`, give `ρ A * ν B`. -/]
theorem lintegral_measure_inter_smul_inv (ν ρ : Measure G) [SFinite ν] [SFinite ρ]
    [ν.IsMulLeftInvariant] (A : Set G) (hB : MeasurableSet B) :
    ∫⁻ x, ρ (A ∩ x • B⁻¹) ∂ν = ρ A * ν B := by
  -- Replace `A` by a measurable set with the same measure on each measurable set.
  rw [mul_comm, ← measure_toMeasurable (μ := ρ) A,
    ← lintegral_measure_smul_mem ρ (f := fun a : G ↦ a⁻¹)
      ((measurable_fst.inv.mul measurable_snd) hB) (fun a ↦ measurePreserving_mul_left ν a⁻¹) hB
      (measurableSet_toMeasurable ρ A)]
  refine lintegral_congr fun x ↦ ?_
  have hx : x • B⁻¹ = {a | a⁻¹ • x ∈ B} := by
    ext a
    simp [mem_smul_set_iff_inv_smul_mem]
  rw [hx]
  exact (Measure.measure_toMeasurable_inter_of_sfinite
    ((measurable_inv.mul_const x) hB) A).symm

end InterSmulInv

end MeasureTheory

namespace TauCeti

open MeasureTheory Set

variable {G : Type*} [CommGroup G] [PartialOrder G] [IsOrderedMonoid G]
  [MeasurableSpace G] [MeasurableMul G] {μ : Measure G}

/-- Divide a closed interval by `d` in a lower integral against a right-invariant measure. -/
@[to_additive /-- Translate a closed interval by `-d` in a lower integral against a right-invariant
measure. -/]
theorem setLIntegral_Icc_comp_div_right [μ.IsMulRightInvariant] (f : G → ℝ≥0∞) {a b d : G} :
    ∫⁻ x in Icc a b, f (x / d) ∂μ = ∫⁻ u in Icc (a / d) (b / d), f u ∂μ := by
  rw [(measurePreserving_div_right μ d).setLIntegral_comp_emb
    (measurableEmbedding_divRight d) f, image_div_const_Icc]

/-- Reflect a closed interval by `x ↦ d / x` in a lower integral against a measure invariant
under left translations and inversion. -/
@[to_additive /-- Reflect a closed interval by `x ↦ d - x` in a lower integral against a measure
invariant under left translations and negation. -/]
theorem setLIntegral_Icc_comp_div_left [MeasurableInv G] [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] (f : G → ℝ≥0∞) {a b d : G} :
    ∫⁻ x in Icc a b, f (d / x) ∂μ = ∫⁻ u in Icc (d / b) (d / a), f u ∂μ := by
  rw [(Measure.measurePreserving_div_left μ d).setLIntegral_comp_emb
    (measurableEmbedding_divLeft d) f, image_const_div_Icc]

end TauCeti
