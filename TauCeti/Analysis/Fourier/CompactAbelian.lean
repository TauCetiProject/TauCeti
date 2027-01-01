/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.Topology.Algebra.AddChar

import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Integral.AddChar
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.ContinuousMap.StoneWeierstrass

/-!
# Fourier analysis for separating character families on compact abelian groups

When `G` is a compact topological additive group and `χ : AddChar I (AddChar G Circle)` is a family
of continuous characters that separates points of `G` (which forces `G` to be Hausdorff and
abelian), the characters form a `star`-closed submonoid of `C(G, ℂ)` separating points. By the
complex Stone–Weierstrass theorem their linear span is dense in `C(G, ℂ)`
(`AddChar.dense_span_range_addCharContinuousMap`). Consequently:

* For any nonzero finite right-invariant measure `μ` on `G`, a continuous Banach-space-valued
  function whose Fourier coefficients vanish at all characters respecting its quasi-periods must
  vanish identically (`AddChar.eq_zero_of_forall_integral_addChar_smul_eq_zero`).
* If `μ` is a right-invariant probability measure and `χ` is injective, any continuous function
  `f : C(G, ℂ)` with summable Fourier coefficients is the uniform (and pointwise) sum of its
  Fourier series (`AddChar.hasSum_addChar_smul_continuousMap`, `AddChar.hasSum_addChar_mul`),
  proved via term-by-term extraction (`AddChar.tsum_eq_integral_tsum_smul`).

## Main definitions and results

* `AddChar.toContinuousMapCircle`: the complex-valued continuous lift of a single character.
* `AddChar.addCharContinuousMap`: the bundled `AddChar I C(G, ℂ)` of a continuous character family,
  with conjugation law `star_addCharContinuousMap`.
* `AddChar.dense_span_range_addCharContinuousMap`: Stone–Weierstrass density of the linear span of
  a point-separating family of continuous characters in `C(G, ℂ)`.
* `AddChar.eq_zero_of_forall_integral_addChar_smul_eq_zero`: a continuous function into a complex
  Banach space vanishes if its Fourier coefficients vanish at every character respecting its
  quasi-periods.
* `AddChar.eq_zero_of_forall_quotientMean_addChar_smul_eq_zero`: the same for a continuous function
  on a group `G` invariant under a normal subgroup `H` with compact quotient, with Fourier
  coefficients written as means over `G ⧸ H`.
* `AddChar.hasSum_addChar_smul_continuousMap` and `AddChar.hasSum_addChar_mul`: uniform and
  pointwise Fourier inversion for continuous functions with summable Fourier coefficients.
* `AddChar.hasSum_addChar_mul_quotientMean`: pointwise Fourier inversion for a continuous function
  on a group `G` invariant under a normal subgroup `H` with compact quotient.

## Provenance

Adapted from `New.stone_weierstrass_span`, `New.IsDualFamily.quotMean_eq_ite`,
`New.IsDualFamily.tsum_coeff_eq_quotMean`, `New.IsDualFamily.fourier_inversion`, and
`New.IsDualFamily.eq_zero_of_quotMean_mul_eq_zero` in
`src/Lib/General/Analysis/FourierTransforms.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2016, Chapter 4.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1962, Chapter 1.
-/

public section

noncomputable section

open MeasureTheory ContinuousMap Set Submodule Complex
open scoped Pointwise

namespace AddChar

/-! ### Continuous character maps and Stone–Weierstrass density -/

section CompactAbelian

variable {G I : Type*} [AddGroup G] [TopologicalSpace G]

/-- **Stone–Weierstrass density for a separating character family.** Let `G` be an additive group
with a topology. If an additive family `χ : AddChar I (AddChar G Circle)` of continuous characters
separates points of `G`, then the `ℂ`-linear span of `{x ↦ (χ i x : ℂ) | i : I}` is dense in
`C(G, ℂ)` for uniform convergence on compact sets, which is uniform convergence if `G` is
compact. -/
theorem dense_span_range_addCharContinuousMap [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (hcont : ∀ i : I, Continuous (χ i))
    (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0) :
    Dense (span ℂ (range (addCharContinuousMap χ hcont)) : Set C(G, ℂ)) := by
  set c := addCharContinuousMap χ hcont
  have hrange : range c = range c.toMonoidHom := by
    ext f
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Multiplicative.ofAdd i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨Multiplicative.toAdd i, hi⟩⟩
  rw [hrange, ← MonoidHom.coe_mrange]
  apply Submonoid.dense_span_of_separatesPoints
  · rintro _ ⟨i, rfl⟩
    refine ⟨Multiplicative.ofAdd (-i.toAdd), ?_⟩
    rw [AddChar.toMonoidHom_apply, AddChar.toMonoidHom_apply, toAdd_ofAdd]
    exact (star_addCharContinuousMap χ hcont i.toAdd).symm
  · intro x y hxy
    obtain ⟨i, hi⟩ := AddChar.exists_ne_of_separates hsep hxy
    refine ⟨c i, ⟨Multiplicative.ofAdd i, ?_⟩, fun h ↦ hi (Circle.ext (by simpa [c] using h))⟩
    rw [AddChar.toMonoidHom_apply, toAdd_ofAdd]

/-! ### Quasi-period vanishing and Fourier inversion -/

variable [MeasurableSpace G]

/-- **Quasi-period vanishing criterion.** Let `f : G → E` be a continuous function from a compact
topological additive group `G` (with a nonzero finite right-invariant measure `μ`) into a complex
Banach space `E`, and let `χ : AddChar I (AddChar G Circle)` be a separating family of continuous
characters. If `∫ y, (χ i y : ℂ) • f y ∂μ = 0` for every `i : I` that respects all quasi-periods
of `f` (meaning `(χ i a : ℂ) = c` whenever `∀ x, c • f (x + a) = f x`), then `f = 0`. In
particular, if all Fourier coefficients `∫ y, (χ i y : ℂ) • f y ∂μ` vanish, then `f = 0`. -/
theorem eq_zero_of_forall_integral_addChar_smul_eq_zero [CompactSpace G] [OpensMeasurableSpace G]
    [MeasurableAdd G] [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (μ : Measure G)
    [μ.IsAddRightInvariant] [IsFiniteMeasure μ] [NeZero μ]
    (hcont : ∀ i : I, Continuous (χ i))
    (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : G → E}
    (hf : Continuous f)
    (hmean : ∀ i : I, (∀ (a : G) (c : ℂ), (∀ x : G, c • f (x + a) = f x) → (χ i a : ℂ) = c) →
      ∫ y, (χ i y : ℂ) • f y ∂μ = 0) :
    f = 0 := by
  have hall (i : I) : ∫ y, (χ i y : ℂ) • f y ∂μ = 0 := by
    by_cases hq : ∀ (a : G) (c : ℂ), (∀ x : G, c • f (x + a) = f x) → (χ i a : ℂ) = c
    · exact hmean i hq
    · push Not at hq
      obtain ⟨a, c, hper, hne⟩ := hq
      exact (χ i).integral_smul_eq_zero_of_smul_comp_add μ hper hne
  have htop : (span ℂ (range (addCharContinuousMap χ hcont))).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp
      (dense_span_range_addCharContinuousMap χ hcont hsep)
  have : ContinuousAdd G :=
    (AddChar.isClosedEmbedding_pi_toAddMonoidHom_of_separates hcont hsep).isInducing.continuousAdd
  have : μ.IsOpenPosMeasure := by
    have hsupp : μ.support.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : μ univ = 0 :=
        Measure.measure_eq_zero_of_isCompact_subset_compl_support isCompact_univ (by simp [hne])
      exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp h0)
    obtain ⟨x₀, hx₀⟩ := hsupp
    refine ⟨fun U hU ⟨y, hy⟩ ↦ ?_⟩
    have hpre : (· + (-x₀ + y)) ⁻¹' U ∈ nhds x₀ :=
      (hU.preimage (continuous_add_const (-x₀ + y))).mem_nhds (by simpa [← add_assoc] using hy)
    have hpos : 0 < μ ((· + (-x₀ + y)) ⁻¹' U) :=
      (Measure.mem_support_iff_forall x₀).mp hx₀ _ hpre
    rw [measure_preimage_add_right] at hpos
    exact hpos.ne'
  funext x
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun L ↦ ?_
  have hint_f (i : I) : Integrable (fun y : G ↦ (χ i y : ℂ) • f y) μ :=
    ((continuous_subtypeVal.comp (hcont i)).smul hf).integrable_of_compactSpace
  have hLf_int : Integrable (fun y : G ↦ L (f y)) μ :=
    (L.continuous.comp hf).integrable_of_compactSpace
  have hLf_zero : ∀ φ ∈ range (addCharContinuousMap χ hcont), ∫ y, φ y • L (f y) ∂μ = 0 := by
    rintro _ ⟨i, rfl⟩
    have hL := L.integral_comp_comm (hint_f i)
    simp only [map_smul] at hL
    simp only [addCharContinuousMap_apply, AddChar.toContinuousMapCircle_apply]
    rw [hL, hall i, map_zero]
  have hLf_eq : (fun y : G ↦ L (f y)) = 0 :=
    (L.continuous.comp hf).eq_zero_of_forall_integral_smul_eq_zero
      (hLf_int.integral_smul_eq_zero_of_span_closure_eq_top continuous_id htop hLf_zero)
  exact congrFun hLf_eq x

/-- **Uniform Fourier inversion on a compact additive group.** Let `f : C(G, ℂ)` be a continuous
function on a compact topological additive group `G` with a right-invariant probability measure
`μ`, and let `χ : AddChar I (AddChar G Circle)` be a separating injective family of continuous
characters. If the Fourier coefficients `a i = ∫ y, (χ (-i) y : ℂ) * f y ∂μ` are summable, then
`fun i ↦ a i • addCharContinuousMap χ hcont i` converges unconditionally to `f` in `C(G, ℂ)`. -/
theorem hasSum_addChar_smul_continuousMap [CompactSpace G] [OpensMeasurableSpace G]
    [MeasurableAdd G] [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (μ : Measure G)
    [μ.IsAddRightInvariant] [IsProbabilityMeasure μ]
    (hcont : ∀ i : I, Continuous (χ i))
    (hinj : Function.Injective χ) (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0)
    (f : C(G, ℂ)) {a : I → ℂ} (ha : Summable a)
    (hcoef : ∀ i : I, a i = ∫ y, (χ (-i) y : ℂ) * f y ∂μ) :
    HasSum (fun i : I ↦ a i • addCharContinuousMap χ hcont i) f := by
  have hsum_C : Summable fun i : I ↦ a i • addCharContinuousMap χ hcont i :=
    Summable.of_norm <| by
      simpa only [norm_smul, addCharContinuousMap_apply, AddChar.norm_toContinuousMapCircle,
        mul_one] using ha.norm
  set g : C(G, ℂ) := ∑' i : I, a i • addCharContinuousMap χ hcont i
  have hcoeff_eq (k : I) : ∫ y, (χ (-k) y : ℂ) * (g y - f y) ∂μ = 0 := by
    have hgy (y : G) : (χ (-k) y : ℂ) * g y = ∑' i : I, (χ (i - k) y : ℂ) • a i := by
      have hg_eval : g y = ∑' i : I, a i * (χ i y : ℂ) := by
        simpa only [g, smul_apply, smul_eq_mul, addCharContinuousMap_apply,
          AddChar.toContinuousMapCircle_apply] using
          tsum_apply hsum_C y
      rw [hg_eval, ← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      rw [smul_eq_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, _root_.mul_apply, Circle.coe_mul]
      ring
    have hS (i : I) : χ (i - k) = 1 ↔ i ∈ ({k} : Set I) := by
      rw [mem_singleton_iff, hinj.eq_iff' χ.map_zero_eq_one, sub_eq_zero]
    have hmeas (i : I) : AEStronglyMeasurable (fun y : G ↦ (χ (i - k) y : ℂ)) μ :=
      (continuous_subtypeVal.comp (hcont (i - k))).aestronglyMeasurable
    have hga : a k = ∫ y, (χ (-k) y : ℂ) * g y ∂μ := by
      simpa only [hgy, tsum_singleton] using
        AddChar.tsum_eq_integral_tsum_smul μ hmeas ha.norm hS
    have hint (h : C(G, ℂ)) : Integrable (fun y : G ↦ (χ (-k) y : ℂ) * h y) μ :=
      ((continuous_subtypeVal.comp (hcont (-k))).mul h.continuous).integrable_of_compactSpace
    simp_rw [mul_sub]
    rw [integral_sub (hint g) (hint f), ← hga, ← hcoef k, sub_self]
  have hgf : (fun y : G ↦ g y - f y) = 0 :=
    χ.eq_zero_of_forall_integral_addChar_smul_eq_zero μ hcont hsep (g.continuous.sub f.continuous)
      fun k _ ↦ by simpa only [smul_eq_mul, neg_neg] using hcoeff_eq (-k)
  have heq : g = f := DFunLike.ext _ _ fun y ↦ sub_eq_zero.mp (congrFun hgf y)
  exact heq ▸ hsum_C.hasSum

/-- **Pointwise Fourier inversion on a compact additive group.** Under the hypotheses of
`AddChar.hasSum_addChar_smul_continuousMap`, `fun i ↦ (χ i x : ℂ) * a i` has sum `f x` for
every `x : G`. -/
theorem hasSum_addChar_mul [CompactSpace G] [OpensMeasurableSpace G] [MeasurableAdd G]
    [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (μ : Measure G)
    [μ.IsAddRightInvariant] [IsProbabilityMeasure μ]
    (hcont : ∀ i : I, Continuous (χ i))
    (hinj : Function.Injective χ) (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0)
    {f : G → ℂ} (hf : Continuous f) {a : I → ℂ} (ha : Summable a)
    (hcoef : ∀ i : I, a i = ∫ y, (χ (-i) y : ℂ) * f y ∂μ) (x : G) :
    HasSum (fun i : I ↦ (χ i x : ℂ) * a i) (f x) := by
  have h := χ.hasSum_addChar_smul_continuousMap μ hcont hinj hsep ⟨f, hf⟩ ha hcoef
  simpa only [smul_apply, smul_eq_mul, addCharContinuousMap_apply,
    AddChar.toContinuousMapCircle_apply, ContinuousMap.coe_mk, mul_comm] using
    hasSum_apply h x

end CompactAbelian

/-- **Fourier uniqueness for periodic functions.** Let `H` be a normal subgroup of a topological
additive group `G` with compact quotient, and let `χ` be a homomorphism from an additive group `I`
to the group of characters of `G ⧸ H`, whose values `χ i` are continuous and separate the points of
`G ⧸ H`. A continuous function `F` on `G` with values in a complex Banach space, invariant under
`H`, is zero if for every `i` the mean over `G ⧸ H` of `x ↦ χ i x • F x` is zero. -/
theorem eq_zero_of_forall_quotientMean_addChar_smul_eq_zero {G I E : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {H : AddSubgroup G} [H.Normal]
    [CompactSpace (G ⧸ H)] [AddGroup I] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (χ : AddChar I (AddChar (G ⧸ H) Circle)) (hcont : ∀ i, Continuous (χ i))
    (hsep : ∀ q, (∀ i, χ i q = 1) → q = 0) {F : G → E} (hF : Continuous F)
    (hper : ∀ x, ∀ h ∈ H, F (x + h) = F x)
    (hmean : ∀ i, H.quotientMean (fun x ↦ (χ i (x : G ⧸ H) : ℂ) • F x) = 0) : F = 0 := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have : (Measure.addHaarMeasure ⊤ : Measure (G ⧸ H)).IsAddRightInvariant :=
    Measure.isAddRightInvariant_of_isAddHaarMeasure_of_isFiniteMeasure _
  have hzero : QuotientAddGroup.liftPeriodic H F hper = 0 :=
    eq_zero_of_forall_integral_addChar_smul_eq_zero χ (Measure.addHaarMeasure ⊤) hcont hsep
      (QuotientAddGroup.continuous_liftPeriodic hF hper) fun i _ ↦ by
      rw [← AddSubgroup.quotientMean_comp_mk H, ← hmean i]
      simp only [Function.comp_def, QuotientAddGroup.liftPeriodic_mk]
  funext x
  simpa using congrFun hzero (x : G ⧸ H)

/-- **Fourier inversion for periodic functions.** Let `H` be a normal subgroup of a topological
additive group `G` with compact quotient, and let `χ` be an injective homomorphism from an additive
group `I` to the group of characters of `G ⧸ H`, whose values `χ i` are continuous and separate the
points of `G ⧸ H`. A continuous function `F` on `G` invariant under `H` is the sum of its Fourier
series, with coefficients the means over `G ⧸ H` of `x ↦ χ (-i) x * F x`, if these are summable. -/
theorem hasSum_addChar_mul_quotientMean {G I : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] {H : AddSubgroup G} [H.Normal]
    [CompactSpace (G ⧸ H)] [AddGroup I]
    (χ : AddChar I (AddChar (G ⧸ H) Circle)) (hcont : ∀ i, Continuous (χ i))
    (hinj : Function.Injective χ)
    (hsep : ∀ q, (∀ i, χ i q = 1) → q = 0) {F : G → ℂ} (hF : Continuous F)
    (hper : ∀ x, ∀ h ∈ H, F (x + h) = F x)
    (hs : Summable fun i ↦ H.quotientMean fun x ↦ (χ (-i) (x : G ⧸ H) : ℂ) * F x) (x : G) :
    HasSum (fun i ↦ (χ i (x : G ⧸ H) : ℂ) *
      H.quotientMean fun y ↦ (χ (-i) (y : G ⧸ H) : ℂ) * F y) (F x) := by
  let : MeasurableSpace (G ⧸ H) := borel _
  have : BorelSpace (G ⧸ H) := ⟨rfl⟩
  have : (Measure.addHaarMeasure ⊤ : Measure (G ⧸ H)).IsAddRightInvariant :=
    Measure.isAddRightInvariant_of_isAddHaarMeasure_of_isFiniteMeasure _
  have : IsProbabilityMeasure (Measure.addHaarMeasure ⊤ : Measure (G ⧸ H)) :=
    ⟨Measure.addHaarMeasure_self⟩
  rw [← QuotientAddGroup.liftPeriodic_mk H F hper x]
  refine χ.hasSum_addChar_mul (Measure.addHaarMeasure ⊤) hcont hinj hsep
    (QuotientAddGroup.continuous_liftPeriodic hF hper) hs (fun i ↦ ?_) x
  rw [← AddSubgroup.quotientMean_comp_mk H]
  simp only [Function.comp_def, QuotientAddGroup.liftPeriodic_mk]

end AddChar

end
