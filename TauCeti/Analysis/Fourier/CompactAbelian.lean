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
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Integral.AddChar

/-!
# Fourier analysis for separating character families on compact abelian groups

When `G` is a compact topological additive group and `χ : AddChar I (AddChar G Circle)` is a family
of continuous characters that separates points of `G` (which forces `G` to be Hausdorff and
abelian), the characters form a `star`-closed submonoid of `C(G, ℂ)` separating points. By the
complex Stone–Weierstrass theorem their linear span is dense in `C(G, ℂ)`
(`TauCeti.dense_span_range_addCharContinuousMap`). Consequently:

* For any nonzero finite right-invariant measure `μ` on `G`, a continuous Banach-space-valued
  function whose Fourier coefficients vanish at all characters respecting its quasi-periods must
  vanish identically (`TauCeti.eq_zero_of_forall_integral_addChar_smul_eq_zero`).
* If `μ` is a right-invariant probability measure and `χ` is injective, any continuous function
  `f : C(G, ℂ)` with summable Fourier coefficients is the uniform (and pointwise) sum of its
  Fourier series (`TauCeti.hasSum_addChar_smul_continuousMap`, `TauCeti.hasSum_addChar_mul`),
  proved via term-by-term extraction (`AddChar.tsum_eq_integral_tsum_smul`).

## Main definitions and results

* `TauCeti.addCharContinuousMap`: the continuous function `x ↦ (χ i x : ℂ)` in `C(G, ℂ)`, with
  algebraic lemmas `addCharContinuousMap_zero`, `addCharContinuousMap_add`, and
  `star_addCharContinuousMap`.
* `TauCeti.dense_span_range_addCharContinuousMap`: Stone–Weierstrass density of the linear span of
  a point-separating family of continuous characters in `C(G, ℂ)`.
* `TauCeti.eq_zero_of_forall_integral_addChar_smul_eq_zero`: a continuous function into a complex
  Banach space vanishes if its Fourier coefficients vanish at every character respecting its
  quasi-periods.
* `TauCeti.hasSum_addChar_smul_continuousMap` and `TauCeti.hasSum_addChar_mul`: uniform and
  pointwise Fourier inversion for continuous functions with summable Fourier coefficients.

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

namespace TauCeti

/-! ### Continuous character maps and Stone–Weierstrass density -/

section ContinuousMap

variable {G I : Type*} [AddMonoid G] [TopologicalSpace G]

/-- The continuous function `G → ℂ` given by the `i`-th character `χ i`. -/
def addCharContinuousMap (χ : I → AddChar G Circle) (hcont : ∀ i : I, Continuous (χ i)) (i : I) :
    C(G, ℂ) :=
  ⟨fun x ↦ (χ i x : ℂ), continuous_subtypeVal.comp (hcont i)⟩

/-- Evaluating `addCharContinuousMap χ hcont i` at `x` yields `(χ i x : ℂ)`. -/
@[simp]
theorem addCharContinuousMap_apply (χ : I → AddChar G Circle) (hcont : ∀ i : I, Continuous (χ i))
    (i : I) (x : G) : addCharContinuousMap χ hcont i x = (χ i x : ℂ) := (rfl)

/-- At `0`, an additive family of continuous characters gives the constant function `1`. -/
@[simp]
theorem addCharContinuousMap_zero [AddMonoid I] (χ : AddChar I (AddChar G Circle))
    (hcont : ∀ i : I, Continuous (χ i)) :
    addCharContinuousMap χ hcont 0 = 1 := by
  ext x; simp

/-- An additive family of continuous characters sends addition in `I` to pointwise
multiplication. -/
@[simp]
theorem addCharContinuousMap_add [AddMonoid I] (χ : AddChar I (AddChar G Circle))
    (hcont : ∀ i : I, Continuous (χ i)) (i j : I) :
    addCharContinuousMap χ hcont (i + j) =
      addCharContinuousMap χ hcont i * addCharContinuousMap χ hcont j := by
  ext x; simp [AddChar.map_add_eq_mul]

/-- The `star` of a continuous character in an additive family is the character at `-i`. -/
@[simp]
theorem star_addCharContinuousMap [AddGroup I] (χ : AddChar I (AddChar G Circle))
    (hcont : ∀ i : I, Continuous (χ i)) (i : I) :
    star (addCharContinuousMap χ hcont i) = addCharContinuousMap χ hcont (-i) := by
  ext x; simp [← Circle.coe_inv_eq_conj]

end ContinuousMap

section CompactAbelian

variable {G I : Type*} [AddGroup G] [TopologicalSpace G]

private theorem continuous_add_right_of_separates [CompactSpace G] {χ : I → AddChar G Circle}
    (hcont : ∀ i : I, Continuous (χ i)) (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0) (a : G) :
    Continuous (· + a) := by
  let φ : G → I → Circle := fun x i ↦ χ i x
  have hφ_cont : Continuous φ := continuous_pi hcont
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨i, hi⟩ := AddChar.exists_ne_of_separates hsep hne
    exact hi (congrFun hxy i)
  have hφ_ind : Topology.IsInducing φ := (hφ_cont.isClosedEmbedding hφ_inj).isInducing
  rw [hφ_ind.continuous_iff]
  have hcomp : φ ∘ (· + a) = (· * φ a) ∘ φ := by
    funext x i
    exact AddChar.map_add_eq_mul (χ i) x a
  rw [hcomp]
  exact (continuous_id.mul continuous_const).comp hφ_cont

private theorem isOpenPosMeasure_of_separates [CompactSpace G] [MeasurableSpace G]
    [MeasurableAdd G] (μ : Measure G) [μ.IsAddRightInvariant] [NeZero μ]
    {χ : I → AddChar G Circle} (hcont : ∀ i : I, Continuous (χ i))
    (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0) :
    μ.IsOpenPosMeasure := by
  refine ⟨fun U hU hUne ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hUne
  have hopen (x : G) : IsOpen ((· + (-x + x₀)) ⁻¹' U) :=
    hU.preimage (continuous_add_right_of_separates hcont hsep (-x + x₀))
  have hcov : (univ : Set G) ⊆ ⋃ x : G, (· + (-x + x₀)) ⁻¹' U := fun x _ ↦
    mem_iUnion.mpr ⟨x, by simpa [← add_assoc] using hx₀⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : G ↦ (· + (-x + x₀)) ⁻¹' U)
    hopen hcov
  intro hμU
  have h0 : μ univ = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc μ univ
        ≤ μ (⋃ x ∈ s, (· + (-x + x₀)) ⁻¹' U) := measure_mono hs
      _ ≤ ∑ x ∈ s, μ ((· + (-x + x₀)) ⁻¹' U) := measure_biUnion_finset_le s _
      _ = ∑ _x ∈ s, μ U := Finset.sum_congr rfl fun x _ ↦ measure_preimage_add_right μ (-x + x₀) U
      _ = 0 := by simp [hμU]
  exact NeZero.ne μ (Measure.measure_univ_eq_zero.mp h0)

/-- **Stone–Weierstrass density for a separating character family.** On a compact topological
additive group `G`, if an additive family `χ : AddChar I (AddChar G Circle)` of continuous
characters separates points of `G`, then the `ℂ`-linear span of `{x ↦ (χ i x : ℂ) | i : I}` is
dense in `C(G, ℂ)`. -/
theorem dense_span_range_addCharContinuousMap [CompactSpace G] [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (hcont : ∀ i : I, Continuous (χ i))
    (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0) :
    Dense (span ℂ (range (addCharContinuousMap χ hcont)) : Set C(G, ℂ)) := by
  let c : AddChar I C(G, ℂ) :=
    { toFun := addCharContinuousMap χ hcont
      map_zero_eq_one' := addCharContinuousMap_zero χ hcont
      map_add_eq_mul' := addCharContinuousMap_add χ hcont }
  have hM : Submonoid.closure (range c ∪ star (range c)) ≤ MonoidHom.mrange c.toMonoidHom := by
    refine Submonoid.closure_le.mpr (union_subset ?_ (star_subset.mpr ?_))
    · rintro _ ⟨i, rfl⟩
      exact ⟨Multiplicative.ofAdd i, by simp⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨Multiplicative.ofAdd (-i), by simp [c]⟩
  have hsep_alg : (StarAlgebra.adjoin ℂ (range c)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := AddChar.exists_ne_of_separates hsep hxy
    exact ⟨c i, ⟨c i, StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩, rfl⟩,
      fun h ↦ hi (Circle.ext h)⟩
  have htop : (StarAlgebra.adjoin ℂ (range c)).topologicalClosure = ⊤ :=
    starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep_alg
  intro f
  have hmem : f ∈ closure (span ℂ (Submonoid.closure (range c ∪ star (range c)) : Set C(G, ℂ)) :
      Set C(G, ℂ)) := by
    rw [← StarAlgebra.adjoin_eq_span, Subalgebra.coe_toSubmodule, StarSubalgebra.coe_toSubalgebra,
      ← StarSubalgebra.topologicalClosure_coe, htop]
    trivial
  refine closure_mono (span_mono ?_) hmem
  exact (SetLike.coe_subset_coe.mpr hM).trans fun _ ⟨i, hi⟩ ↦
    ⟨Multiplicative.toAdd i, by simpa [c, AddChar.toMonoidHom_apply] using hi⟩

/-! ### Quasi-period vanishing and Fourier inversion -/

variable [MeasurableSpace G] (μ : Measure G)

omit [TopologicalSpace G] in
private theorem integral_addChar_smul_eq_zero_of_quasiPeriods [MeasurableAdd G]
    [μ.IsAddRightInvariant] [AddGroup I] (χ : AddChar I (AddChar G Circle)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : G → E} (i : I)
    (hmean : (∀ (a : G) (c : ℂ), (∀ x : G, c • f (x + a) = f x) → (χ i a : ℂ) = c) →
      ∫ y, (χ i y : ℂ) • f y ∂μ = 0) :
    ∫ y, (χ i y : ℂ) • f y ∂μ = 0 := by
  by_contra hne
  refine hne (hmean fun a c hper ↦ ?_)
  have hshift : (χ i a : ℂ) • ∫ y, (χ i y : ℂ) • f (y + a) ∂μ =
      ∫ y, (χ i y : ℂ) • f y ∂μ := by
    rw [← integral_smul, ← integral_add_right_eq_self (fun y : G ↦ (χ i y : ℂ) • f y) a]
    congr 1
    funext y
    rw [AddChar.map_add_eq_mul, Circle.coe_mul, smul_smul, mul_comm]
  have hcmul : (χ i a : ℂ) • ∫ y, (χ i y : ℂ) • f y ∂μ =
      c • ∫ y, (χ i y : ℂ) • f y ∂μ := by
    calc (χ i a : ℂ) • ∫ y, (χ i y : ℂ) • f y ∂μ
        = (χ i a : ℂ) • ∫ y, c • ((χ i y : ℂ) • f (y + a)) ∂μ := by
          congr 2
          funext y
          rw [smul_comm, hper y]
      _ = c • ((χ i a : ℂ) • ∫ y, (χ i y : ℂ) • f (y + a) ∂μ) := by
          rw [integral_smul, smul_comm]
      _ = c • ∫ y, (χ i y : ℂ) • f y ∂μ := by rw [hshift]
  have hsub : ((χ i a : ℂ) - c) • ∫ y, (χ i y : ℂ) • f y ∂μ = 0 := by
    rw [sub_smul, hcmul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)

/-- **Quasi-period vanishing criterion.** Let `f : G → E` be a continuous function from a compact
topological additive group `G` (with a nonzero finite right-invariant measure `μ`) into a complex
Banach space `E`, and let `χ : AddChar I (AddChar G Circle)` be a separating family of continuous
characters. If `∫ y, (χ i y : ℂ) • f y ∂μ = 0` for every `i : I` that respects all quasi-periods
of `f` (meaning `(χ i a : ℂ) = c` whenever `∀ x, c • f (x + a) = f x`), then `f = 0`. In
particular, if all Fourier coefficients `∫ y, (χ i y : ℂ) • f y ∂μ` vanish, then `f = 0`. -/
theorem eq_zero_of_forall_integral_addChar_smul_eq_zero [CompactSpace G] [OpensMeasurableSpace G]
    [MeasurableAdd G] [μ.IsAddRightInvariant] [IsFiniteMeasure μ] [NeZero μ] [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (hcont : ∀ i : I, Continuous (χ i))
    (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : G → E}
    (hf : Continuous f)
    (hmean : ∀ i : I, (∀ (a : G) (c : ℂ), (∀ x : G, c • f (x + a) = f x) → (χ i a : ℂ) = c) →
      ∫ y, (χ i y : ℂ) • f y ∂μ = 0) :
    f = 0 := by
  have hall (i : I) : ∫ y, (χ i y : ℂ) • f y ∂μ = 0 :=
    integral_addChar_smul_eq_zero_of_quasiPeriods μ χ i (hmean i)
  have htop : (span ℂ (range (addCharContinuousMap χ hcont))).topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp
      (dense_span_range_addCharContinuousMap χ hcont hsep)
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_separates μ hcont hsep
  funext x
  obtain ⟨L, -, hLx⟩ := exists_dual_vector'' ℂ (f x)
  have hint_f (i : I) : Integrable (fun y : G ↦ (χ i y : ℂ) • f y) μ :=
    ((continuous_subtypeVal.comp (hcont i)).smul hf).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hLf_int : Integrable (fun y : G ↦ L (f y)) μ :=
    (L.continuous.comp hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hLf_zero : ∀ φ ∈ range (addCharContinuousMap χ hcont), ∫ y, φ y • L (f y) ∂μ = 0 := by
    rintro _ ⟨i, rfl⟩
    have hL := L.integral_comp_comm (hint_f i)
    simp only [map_smul] at hL
    simp only [addCharContinuousMap_apply]
    rw [hL, hall i, map_zero]
  have htest := hLf_int.integral_smul_eq_zero_of_span_closure_eq_top htop hLf_zero
    ⟨fun y ↦ star (L (f y)), continuous_star.comp (L.continuous.comp hf)⟩
  have hint_sq : Integrable (fun y : G ↦ star (L (f y)) * L (f y)) μ :=
    ((continuous_star.comp (L.continuous.comp hf)).mul
      (L.continuous.comp hf)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsq : ∫ y : G, ‖L (f y)‖ ^ 2 ∂μ = 0 := by
    have hre := congrArg RCLike.re htest
    simp only [ContinuousMap.coe_mk, smul_eq_mul, map_zero] at hre
    rw [← integral_re hint_sq] at hre
    simpa [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow] using hre
  have hae : (fun y : G ↦ ‖L (f y)‖ ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (((L.continuous.comp hf).norm.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _))).mp hsq
  have h0 : ‖L (f x)‖ ^ 2 = 0 := congrFun ((Continuous.ae_eq_iff_eq μ
    ((L.continuous.comp hf).norm.pow 2) continuous_const).mp hae) x
  rw [sq_eq_zero_iff, norm_eq_zero] at h0
  rw [h0] at hLx
  exact norm_eq_zero.mp (Complex.ofReal_eq_zero.mp hLx.symm)

/-- **Uniform Fourier inversion on a compact additive group.** Let `f : C(G, ℂ)` be a continuous
function on a compact topological additive group `G` with a right-invariant probability measure
`μ`, and let `χ : AddChar I (AddChar G Circle)` be a separating injective family of continuous
characters. If the Fourier coefficients `a i = ∫ y, (χ i y : ℂ) * f y ∂μ` are summable, then
`fun i ↦ a i • addCharContinuousMap χ hcont (-i)` converges unconditionally to `f` in `C(G, ℂ)`. -/
theorem hasSum_addChar_smul_continuousMap [CompactSpace G] [OpensMeasurableSpace G]
    [MeasurableAdd G] [μ.IsAddRightInvariant] [IsProbabilityMeasure μ] [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (hcont : ∀ i : I, Continuous (χ i))
    (hinj : Function.Injective χ) (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0)
    (f : C(G, ℂ)) {a : I → ℂ} (ha : Summable a)
    (hcoef : ∀ i : I, a i = ∫ y, (χ i y : ℂ) * f y ∂μ) :
    HasSum (fun i : I ↦ a i • addCharContinuousMap χ hcont (-i)) f := by
  have hsum_C : Summable fun i : I ↦ a i • addCharContinuousMap χ hcont (-i) :=
    Summable.of_norm <| ha.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((norm_le _ zero_le_one).mpr fun x ↦ by simp)
  set g : C(G, ℂ) := ∑' i : I, a i • addCharContinuousMap χ hcont (-i)
  have hcoeff_eq (k : I) : ∫ y, (χ k y : ℂ) * (g y - f y) ∂μ = 0 := by
    have hgy (y : G) : (χ k y : ℂ) * g y = ∑' i : I, (χ (k - i) y : ℂ) • a i := by
      have hg_eval : g y = ∑' i : I, a i * (χ (-i) y : ℂ) := by
        simpa [ContinuousMap.evalCLM_apply, smul_eq_mul] using
          (hsum_C.hasSum.map (ContinuousMap.evalCLM ℂ y)
            (ContinuousMap.evalCLM ℂ y).continuous).tsum_eq.symm
      rw [hg_eval, ← tsum_mul_left]
      refine tsum_congr fun i ↦ ?_
      rw [smul_eq_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, _root_.mul_apply, Circle.coe_mul]
      ring
    have hS (i : I) : χ (k - i) = 1 ↔ i ∈ ({k} : Set I) := by
      rw [mem_singleton_iff, ← AddChar.map_zero_eq_one (ψ := χ), hinj.eq_iff, sub_eq_zero, eq_comm]
    have hmeas (i : I) : AEStronglyMeasurable (fun y : G ↦ (χ (k - i) y : ℂ)) μ :=
      (continuous_subtypeVal.comp (hcont (k - i))).aestronglyMeasurable
    have hga : a k = ∫ y, (χ k y : ℂ) * g y ∂μ := by
      simpa only [hgy, tsum_singleton] using
        AddChar.tsum_eq_integral_tsum_smul μ hmeas ha.norm hS
    have hint (h : C(G, ℂ)) : Integrable (fun y : G ↦ (χ k y : ℂ) * h y) μ :=
      ((continuous_subtypeVal.comp (hcont k)).mul h.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    simp_rw [mul_sub]
    rw [integral_sub (hint g) (hint f), ← hga, ← hcoef k, sub_self]
  have hgf : (fun y : G ↦ g y - f y) = 0 :=
    eq_zero_of_forall_integral_addChar_smul_eq_zero μ χ hcont hsep (g.continuous.sub f.continuous)
      fun k _ ↦ by simpa only [smul_eq_mul] using hcoeff_eq k
  have heq : g = f := DFunLike.ext _ _ fun y ↦ sub_eq_zero.mp (congrFun hgf y)
  exact heq ▸ hsum_C.hasSum

/-- **Pointwise Fourier inversion on a compact additive group.** Under the hypotheses of
`TauCeti.hasSum_addChar_smul_continuousMap`, `fun i ↦ (χ (-i) x : ℂ) * a i` has sum `f x` for
every `x : G`. -/
theorem hasSum_addChar_mul [CompactSpace G] [OpensMeasurableSpace G] [MeasurableAdd G]
    [μ.IsAddRightInvariant] [IsProbabilityMeasure μ] [AddGroup I]
    (χ : AddChar I (AddChar G Circle)) (hcont : ∀ i : I, Continuous (χ i))
    (hinj : Function.Injective χ) (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0)
    {f : G → ℂ} (hf : Continuous f) {a : I → ℂ} (ha : Summable a)
    (hcoef : ∀ i : I, a i = ∫ y, (χ i y : ℂ) * f y ∂μ) (x : G) :
    HasSum (fun i : I ↦ (χ (-i) x : ℂ) * a i) (f x) := by
  have h := hasSum_addChar_smul_continuousMap μ χ hcont hinj hsep ⟨f, hf⟩ ha hcoef
  have hx := h.map (ContinuousMap.evalCLM ℂ x) (ContinuousMap.evalCLM ℂ x).continuous
  refine hx.congr_fun fun i ↦ ?_
  rw [Function.comp_apply, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
    addCharContinuousMap_apply, mul_comm]

end CompactAbelian

end TauCeti

end
