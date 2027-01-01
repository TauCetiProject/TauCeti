/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Prod
import TauCeti.Data.Set.Function
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Topology.Algebra.Monoid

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

For a left invariant measure, the integral over a set `K` of averages of a function over left
translates by elements of a set `C` is bounded by an integral over `C * K`
(`MeasureTheory.setLIntegral_lintegral_mul_left_le`, additive form
`MeasureTheory.setLIntegral_lintegral_add_left_le`).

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

For a left-invariant measure, the measure of the part of `t` that right multiplication by `x`
sends into `s`, integrated over `x`, is `μ s * μ t`
(`MeasureTheory.lintegral_measure_preimage_mul_right_inter`, additive form
`MeasureTheory.lintegral_measure_preimage_add_right_inter`).
Similarly, for an s-finite measure `ν` and measurable `A` and `B` the measures `ν (A ∩ x • B⁻¹)` of
the sets of representations `x = a * b` with `a ∈ A`, `b ∈ B` depend measurably on `x`
(`MeasureTheory.measurable_measure_inter_smul_inv`). They integrate to `ν A * μ B` against `μ`
(`MeasureTheory.lintegral_measure_inter_smul_inv`), with no finiteness assumption and for `A` and
`B` only null-measurable, for `ν` and `μ` respectively. More generally, their
integral over a measurable set `P` is the measure of the set of pairs `(a, b) ∈ A ×ˢ B` with
`a * b ∈ P` (`MeasureTheory.setLIntegral_measure_inter_smul_inv`).

This file also records `MeasureTheory.lintegral_inv_eq_self_of_aemeasurable` and
`MeasureTheory.lintegral_neg_eq_self_of_aemeasurable`: on a `MeasurableSingletonClass`, an
inversion- or negation-invariant measure preserves `lintegral` of almost everywhere measurable
integrands without requiring `MeasurableInv` or `MeasurableNeg`.

For open sets `U` and `W`, an open map and two s-finite measures,
`MeasureTheory.lintegral_measure_image_inter_preimage_mul_left_eq_lintegral` reverses
the order of integration in a family of translated intersections. If the map is
injective on the first set and the source measure is right invariant,
`MeasureTheory.lintegral_measure_image_inter_preimage_mul_left` gives the product formula.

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

open Set in
/-- For open sets `U` and `W` and an open map `f`, integrate the measure of the image of
`U ∩ (g * ·) ⁻¹' W` over `g`. This equals the integral over `y` of the measure of
all `g` for which this image contains `y`. -/
@[to_additive
/-- For open sets `U` and `W` and an open map `f`, integrate the measure of the image of
`U ∩ (g + ·) ⁻¹' W` over `g`. This equals the integral over `y` of the measure of
all `g` for which this image contains `y`. -/]
theorem lintegral_measure_image_inter_preimage_mul_left_eq_lintegral {G X : Type*}
    [Mul G] [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [TopologicalSpace X] [SecondCountableTopologyEither G X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (m : Measure G) [SFinite m] (μ : Measure X) [SFinite μ]
    {U W : Set G} (f : G → X)
    (ho : IsOpenMap f) (hU : IsOpen U) (hW : IsOpen W) :
    (∫⁻ g, μ (f '' (U ∩ (g * ·) ⁻¹' W)) ∂m) =
      ∫⁻ y, m {g | ∃ u ∈ U, f u = y ∧ g * u ∈ W} ∂μ := by
  let S := {p : G × X | ∃ u ∈ U, f u = p.2 ∧ p.1 * u ∈ W}
  have hS : IsOpen S := ho.isOpen_exists_mem_mul_mem hU hW
  have hsec (g : G) : Prod.mk g ⁻¹' S =
      f '' (U ∩ (g * ·) ⁻¹' W) := by
    ext y
    exact ⟨fun ⟨u, hu, hux, hgu⟩ ↦ ⟨u, ⟨hu, hgu⟩, hux⟩,
      fun ⟨u, ⟨hu, hgu⟩, hux⟩ ↦ ⟨u, hu, hux, hgu⟩⟩
  have hsec' (y : X) : (fun g ↦ (g, y)) ⁻¹' S = {g | ∃ u ∈ U, f u = y ∧ g * u ∈ W} :=
    rfl
  simp_rw [← hsec, ← hsec']
  rw [← Measure.prod_apply hS.measurableSet, Measure.prod_apply_symm hS.measurableSet]

open Set in
/-- Let `U` and `W` be open sets. For an open map `f` injective on `U`, integrate the volume of
`f '' (U ∩ (g * ·) ⁻¹' W)` against a right invariant measure. The result is
the product of the volumes of `W` and `f '' U`. -/
@[to_additive
/-- Let `U` and `W` be open sets. For an open map `f` injective on `U`, integrate the volume of
`f '' (U ∩ (g + ·) ⁻¹' W)` against a right invariant measure. The result is
the product of the volumes of `W` and `f '' U`. -/]
theorem lintegral_measure_image_inter_preimage_mul_left {G X : Type*}
    [Mul G] [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [TopologicalSpace X] [SecondCountableTopologyEither G X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (m : Measure G) [SFinite m]
    [SMulInvariantMeasure Gᵐᵒᵖ G m] (μ : Measure X) [SFinite μ] {U W : Set G} (f : G → X)
    (ho : IsOpenMap f) (hU : IsOpen U) (hW : IsOpen W) (hi : InjOn f U) :
    (∫⁻ g, μ (f '' (U ∩ (g * ·) ⁻¹' W)) ∂m) = m W * μ (f '' U) := by
  rw [lintegral_measure_image_inter_preimage_mul_left_eq_lintegral m μ _ ho hU hW,
    ← setLIntegral_const, ← lintegral_indicator (ho U hU).measurableSet]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ f '' U
  · rw [indicator_of_mem hy]
    obtain ⟨u, hu, rfl⟩ := hy
    have he : {g : G | ∃ a ∈ U, f a = f u ∧ g * a ∈ W} = (· * u) ⁻¹' W :=
      hi.setOf_exists_mem_eq_apply hu (fun a ↦ (· * a) ⁻¹' W)
    rw [he]
    exact SMulInvariantMeasure.measure_preimage_smul (μ := m) (MulOpposite.op u) hW.measurableSet
  rw [indicator_of_notMem hy]
  have he : {g : G | ∃ u ∈ U, f u = y ∧ g * u ∈ W} = ∅ :=
    Set.setOf_exists_mem_eq_empty_of_notMem_image hy (fun u ↦ (· * u) ⁻¹' W)
  rw [he, measure_empty]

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

open scoped Pointwise in
/-- **Averages over left translates.** Let `μ` be a left invariant s-finite measure on `G`, and let
`φ` take values in `C` almost everywhere for an s-finite measure `ρ`. Then the integral over `K` of
`g ↦ ∫ F(φ(a) g) dρ(a)` is at most the total mass of `ρ` times the integral of `F` over `C * K`. -/
@[to_additive /-- **Averages over left translates.** Let `μ` be a left invariant s-finite measure on
`G`, and let `φ` take values in `C` almost everywhere for an s-finite measure `ρ`. Then the integral
over `K` of `g ↦ ∫ F(φ(a) + g) dρ(a)` is at most the total mass of `ρ` times the integral of `F`
over `C + K`. -/]
theorem setLIntegral_lintegral_mul_left_le {G α : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableSpace α] (μ : Measure G) [μ.IsMulLeftInvariant] [SFinite μ]
    {ρ : Measure α} [SFinite ρ] {φ : α → G} (hφ : Measurable φ) {C : Set G}
    (hC : ∀ᵐ a ∂ρ, φ a ∈ C) (K : Set G) {F : G → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g in K, ∫⁻ a, F (φ a * g) ∂ρ ∂μ ≤ ρ Set.univ * ∫⁻ g in C * K, F g ∂μ := by
  rw [lintegral_lintegral_swap (by fun_prop), mul_comm, ← lintegral_const]
  refine lintegral_mono_ae (hC.mono fun a ha ↦ ?_)
  rw [(measurePreserving_mul_left μ (φ a)).setLIntegral_comp_emb
    (measurableEmbedding_mulLeft (φ a)) F K]
  exact lintegral_mono_set (Set.image_subset_iff.2 fun g hg ↦ Set.mul_mem_mul ha hg)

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

/-- For a left-invariant s-finite measure `μ` and measurable sets `s` and `t`, the measure of the
part of `t` that right multiplication by `x` sends into `s`, integrated over `x`, is `μ s * μ t`:
Tonelli's theorem for the set of pairs `(x, y)` with `y * x ∈ s` and `y ∈ t`. -/
@[to_additive /-- For a left-invariant s-finite measure `μ` and measurable sets `s` and `t`, the
measure of the part of `t` that translation by `x` sends into `s`, integrated over `x`, is
`μ s * μ t`: Tonelli's theorem for the set of pairs `(x, y)` with `y + x ∈ s` and `y ∈ t`. -/]
theorem lintegral_measure_preimage_mul_right_inter {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] {s t : Set G}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∫⁻ x, μ ((· * x) ⁻¹' s ∩ t) ∂μ = μ s * μ t := by
  have hS : MeasurableSet {p : G × G | p.2 * p.1 ∈ s ∧ p.2 ∈ t} :=
    ((measurable_snd.mul measurable_fst) hs).inter (measurable_snd ht)
  -- Integrate the indicator of the set of pairs in either order.
  refine (Measure.prod_apply hS).symm.trans ((Measure.prod_apply_symm hS).trans ?_)
  rw [← lintegral_indicator_const ht]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ t
  · simp only [Set.indicator_of_mem hy, Set.preimage_ofPred_eq, hy, and_true]
    exact measure_preimage_mul μ y s
  · simp [hy]

section InterSmulInv

open Set
open scoped Pointwise

variable {G : Type*} {mG : MeasurableSpace G} [Group G] {μ ν : Measure G} {A B : Set G}
  [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [SFinite ν] [μ.IsMulLeftInvariant]

omit [SFinite μ] [SFinite ν] [μ.IsMulLeftInvariant] in
@[to_additive]
private theorem measurableSet_setOf_mem_and_inv_mul_mem (hA : MeasurableSet A)
    (hB : MeasurableSet B) : MeasurableSet {p : G × G | p.2 ∈ A ∧ p.2⁻¹ * p.1 ∈ B} :=
  (measurable_snd hA).inter ((measurable_snd.inv.mul measurable_fst) hB)

omit [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [SFinite ν] [μ.IsMulLeftInvariant] in
@[to_additive]
private theorem preimage_prodMk_setOf_mem_and_inv_mul_mem (A B : Set G) (x : G) :
    Prod.mk x ⁻¹' {p : G × G | p.2 ∈ A ∧ p.2⁻¹ * p.1 ∈ B} = A ∩ x • B⁻¹ := by
  ext y
  simp [mem_smul_set_iff_inv_smul_mem]

omit [SFinite μ] [μ.IsMulLeftInvariant] in
/-- For measurable `A` and `B`, the measure `ν (A ∩ x • B⁻¹)` of the set of `a ∈ A` with
`a⁻¹ * x ∈ B`, whose real part `ν.real (A ∩ x • B⁻¹)` is the convolution of indicators
`MeasureTheory.indicator_one_mconvolution_indicator_one_apply`, depends measurably on `x`. -/
@[to_additive /-- For measurable `A` and `B`, the measure `ν (A ∩ (x +ᵥ -B))` of the set of
`a ∈ A` with `-a + x ∈ B` depends measurably on `x`. -/]
theorem measurable_measure_inter_smul_inv (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable fun x : G ↦ ν (A ∩ x • B⁻¹) := by
  simpa only [preimage_prodMk_setOf_mem_and_inv_mul_mem] using
    measurable_measure_prodMk_left (ν := ν) (measurableSet_setOf_mem_and_inv_mul_mem hA hB)

/-- For s-finite measures `μ` and `ν` with `μ` left invariant, and sets `A` and `B`,
null-measurable for `ν` and `μ` respectively, the measures `ν (A ∩ x • B⁻¹)` of the sets of
representations `x = a * b` with `a ∈ A` and `b ∈ B`, integrated over `x ∈ P` against `μ`, give the
measure of the set of pairs `(a, b) ∈ A ×ˢ B` with `a * b ∈ P`. -/
@[to_additive /-- For s-finite measures `μ` and `ν` with `μ` left invariant, and sets `A` and `B`,
null-measurable for `ν` and `μ` respectively, the measures `ν (A ∩ (x +ᵥ -B))` of the sets of
representations `x = a + b` with `a ∈ A` and `b ∈ B`, integrated over `x ∈ P` against `μ`, give the
measure of the set of pairs `(a, b) ∈ A ×ˢ B` with `a + b ∈ P`. -/]
theorem setLIntegral_measure_inter_smul_inv (hA : NullMeasurableSet A ν)
    (hB : NullMeasurableSet B μ) {P : Set G} (hP : MeasurableSet P) :
    ∫⁻ x in P, ν (A ∩ x • B⁻¹) ∂μ = (ν.prod μ) (A ×ˢ B ∩ {p | p.1 * p.2 ∈ P}) := by
  -- The sets `A ∩ x • B⁻¹` are the slices of the preimage of `A ×ˢ B` under the
  -- measure-preserving map `(x, y) ↦ (y, y⁻¹ * x)`.
  have hT := measurePreserving_prod_inv_mul_swap μ ν
  have hAB := hA.prod hB
  have hE := hAB.preimage hT.quasiMeasurePreserving
  have hPu : MeasurableSet (P ×ˢ (univ : Set G)) := hP.prod .univ
  have hr : (μ.restrict P).prod ν = (μ.prod ν).restrict (P ×ˢ univ) :=
    Measure.restrict_prod_eq_prod_univ P
  have hS : MeasurableSet {p : G × G | p.1 * p.2 ∈ P} := measurable_mul hP
  rw [← hT.measure_preimage (hAB.inter hS.nullMeasurableSet)]
  trans ((μ.restrict P).prod ν) ((fun z : G × G ↦ (z.2, z.2⁻¹ * z.1)) ⁻¹' A ×ˢ B)
  · rw [Measure.prod_apply₀ (hr ▸ hE.mono_ac Measure.restrict_le_self.absolutelyContinuous)]
    exact lintegral_congr fun x ↦ by rw [← preimage_prodMk_setOf_mem_and_inv_mul_mem A B x]; rfl
  · rw [hr, Measure.restrict_apply' hPu]
    congr 1
    ext p
    simp

/-- For s-finite measures `μ` and `ν` with `μ` left invariant, and sets `A` and `B`,
null-measurable for `ν` and `μ` respectively, the measures `ν (A ∩ x • B⁻¹)` of the sets of
representations `x = a * b` with `a ∈ A` and `b ∈ B` integrate to `ν A * μ B` against `μ`. This is
the `ℝ≥0∞`-valued form of `MeasureTheory.integral_indicator_one_mconvolution_indicator_one` and
needs no finiteness. -/
@[to_additive /-- For s-finite measures `μ` and `ν` with `μ` left invariant, and sets `A` and `B`,
null-measurable for `ν` and `μ` respectively, the measures `ν (A ∩ (x +ᵥ -B))` of the sets of
representations `x = a + b` with `a ∈ A` and `b ∈ B` integrate to `ν A * μ B` against `μ`. -/]
theorem lintegral_measure_inter_smul_inv (hA : NullMeasurableSet A ν)
    (hB : NullMeasurableSet B μ) :
    ∫⁻ x, ν (A ∩ x • B⁻¹) ∂μ = ν A * μ B := by
  simpa using setLIntegral_measure_inter_smul_inv hA hB .univ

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
