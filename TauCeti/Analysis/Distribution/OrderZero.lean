/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Distribution
public import TauCeti.Analysis.Distribution.Mass.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Signed
import TauCeti.Topology.ContinuousMap.CompactlySupported

/-!
# Distributions of order zero and positive distributions are Radon measures

Let `Ω` be an open set of a real normed space `E`; the substantive case is finite-dimensional `E`,
since in infinite dimensions every test function is zero and the statements below hold trivially.
A linear functional `T` on the test functions `𝓓(Ω, ℝ)` has **order zero** (it satisfies
`Distribution.HasLocallyFiniteMass`) if on each compact `K ⊆ Ω` it is bounded in the sup
norm: `|T φ| ≤ C_K ‖φ‖_∞` for the test functions `φ` supported in `K`. Such a functional is the
difference of two regular measures on `Ω`: `T φ = ∫ φ dν₁ - ∫ φ dν₂`, and conversely such a
difference has order zero (`Distribution.hasLocallyFiniteMass_iff_exists_regular`). The measures
are finite on compact subsets of `Ω` but need not be finite. The bound is the defining estimate of
a distribution of order zero, so the theorem is stated for any linear functional on `𝓓(Ω, ℝ)`
(a `LinearMapClass`), with distributions `T : 𝓓'(Ω, ℝ)` as the main case; continuity is not
used.

This is how a derivative of locally finite total variation becomes a measure: the distributional
derivatives of a function of locally bounded variation have order zero.

For finite-dimensional `E`, the proof extends `T` to compactly supported continuous functions on
`Ω`. Mollifying a continuous function with compact support in `Ω` by bumps of small radius gives
test functions supported in a fixed compact subset of `Ω` that converge to it uniformly
(`Continuous.exists_testFunction_dist_le`), and the sup-norm bound makes the values of `T` along
such a sequence converge, to a limit independent of the sequence. The extension is a linear
functional on `C_c(Ω, ℝ)` that is bounded on order intervals, so the Riesz–Markov–Kakutani theorem
for order-bounded functionals (`TauCeti.RealRMK.forall_bddAbove_image_Icc_iff_exists_regular`)
represents it by two regular measures.

The converse uses the sup-norm bound for integrals of test functions
(`TestFunction.norm_integral_le_measureReal_mul_norm`).

A **positive** functional, one that is nonnegative on nonnegative test functions, has order zero:
on a compact `K ⊆ Ω`, `|T φ| ≤ T χ ‖φ‖_∞` for a cutoff `χ` equal to one on `K`. Its extension to
`C_c(Ω, ℝ)` is again positive, so Mathlib's Riesz–Markov–Kakutani theorem for positive
functionals (`RealRMK.integral_rieszMeasure`) represents it by a single regular measure. This is
how the distributional Laplacian of a subharmonic function becomes a measure.

## Main results

* `Distribution.hasLocallyFiniteMass_iff_exists_regular`: a linear functional on the test
  functions has order zero (`Distribution.HasLocallyFiniteMass`) if and only if it is the
  difference of the integrals against two regular measures on `Ω`. No finite-dimensionality of `E`
  is assumed.
* `Distribution.hasLocallyFiniteMass_of_forall_nonneg`: a positive linear functional on the test
  functions has order zero.
* `Distribution.forall_nonneg_iff_exists_regular`: a linear functional on the test functions is
  positive if and only if it is the integral against a regular measure on `Ω`.
* `MeasureTheory.Measure.ext_of_integral_eq_on_testFunction`: over a finite-dimensional space, a
  regular measure on `Ω` is determined by its integrals of test functions.
* `MeasureTheory.Measure.restrict_eq_restrict_of_forall_integral_eq_of_contDiff` and
  `MeasureTheory.Measure.ext_of_forall_integral_eq_of_contDiff`: on an open subset of a
  finite-dimensional space, or on the whole space, a measure that is finite on the compact subsets
  is determined by its integrals of smooth functions with compact support there.
* `MeasureTheory.Measure.restrict_eq_withDensity_of_forall_integral_eq`: a measure whose integrals
  of such functions are those of a continuous nonnegative density has that density.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, §2.1 (distributions
  of order zero are measures; Theorem 2.1.7, positive distributions are positive measures).
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  §1.8 (the Riesz representation theorem) and §5.1 (its use for functions of bounded
  variation).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter Metric Set CompactlySupportedContinuousMap
open scoped Distributions Topology BoundedContinuousFunction CompactlySupported

variable {E : Type*} [NormedAddCommGroup E] {Ω : Opens E}

namespace Distribution

/-! ### The extension of an order-zero distribution to continuous functions -/

private lemma isCompact_image_tsupport (f : C_c(Ω, ℝ)) :
    IsCompact (((↑) : Ω → E) '' tsupport f) :=
  f.hasCompactSupport.isCompact.image continuous_subtypeVal

variable [NormedSpace ℝ E] {𝓕 : Type*} [FunLike 𝓕 𝓓(Ω, ℝ) ℝ]

/-- `φ` is a sequence of test functions, supported in a common compact subset of `Ω`, that
approximates the extension by zero of `f` uniformly, with error at most `ε n` at step `n`. -/
private def IsApprox (f : C_c(Ω, ℝ)) (φ : ℕ → 𝓓(Ω, ℝ)) (ε : ℕ → ℝ) : Prop :=
  (∃ K, IsCompact K ∧ K ⊆ Ω ∧ ∀ n, tsupport (φ n) ⊆ K) ∧
    ∀ n x, |φ n x - f.extendZero Ω.isOpenEmbedding' x| ≤ ε n

private lemma isApprox_toCompactlySupportedContinuousMap (φ : 𝓓(Ω, ℝ)) :
    IsApprox φ.toCompactlySupportedContinuousMap (fun _ => φ) 0 :=
  ⟨⟨tsupport φ, φ.hasCompactSupport.isCompact, φ.tsupport_subset, fun _ => subset_rfl⟩,
    fun _ x => by simp⟩

private lemma IsApprox.add {f g : C_c(Ω, ℝ)} {φ ψ : ℕ → 𝓓(Ω, ℝ)} {ε ε' : ℕ → ℝ}
    (hφ : IsApprox f φ ε) (hψ : IsApprox g ψ ε') :
    IsApprox (f + g) (φ + ψ) fun n => ε n + ε' n := by
  obtain ⟨⟨K, hK, hKΩ, hφK⟩, hφε⟩ := hφ
  obtain ⟨⟨K', hK', hK'Ω, hψK⟩, hψε⟩ := hψ
  refine ⟨⟨K ∪ K', hK.union hK', union_subset hKΩ hK'Ω, fun n => ?_⟩, fun n x => ?_⟩
  · exact (tsupport_add (φ n) (ψ n)).trans (union_subset_union (hφK n) (hψK n))
  · calc |(φ + ψ) n x - (f + g).extendZero Ω.isOpenEmbedding' x|
        = |(φ n x - f.extendZero Ω.isOpenEmbedding' x) +
            (ψ n x - g.extendZero Ω.isOpenEmbedding' x)| := by
          rw [extendZero_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply, coe_add, Pi.add_apply]
          congr 1
          ring
      _ ≤ ε n + ε' n := (abs_add_le _ _).trans (add_le_add (hφε n x) (hψε n x))

private lemma IsApprox.smul {f : C_c(Ω, ℝ)} {φ : ℕ → 𝓓(Ω, ℝ)} {ε : ℕ → ℝ}
    (hφ : IsApprox f φ ε) (c : ℝ) : IsApprox (c • f) (c • φ) (fun n => |c| * ε n) := by
  obtain ⟨⟨K, hK, hKΩ, hφK⟩, hφε⟩ := hφ
  refine ⟨⟨K, hK, hKΩ, fun n => ?_⟩, fun n x => ?_⟩
  · exact (closure_mono (Function.support_const_smul_subset c _)).trans (hφK n)
  · simpa [← mul_sub, abs_mul] using
      mul_le_mul_of_nonneg_left (hφε n x) (abs_nonneg c)

variable [LinearMapClass 𝓕 ℝ 𝓓(Ω, ℝ) ℝ] {T : 𝓕} (hT : HasLocallyFiniteMass (T : 𝓓(Ω, ℝ) → ℝ))
include hT

/-- Two approximating sequences of the same function have values under `T` that are close, up to
a constant times the sum of their errors. -/
private lemma IsApprox.exists_abs_sub_le {f : C_c(Ω, ℝ)} {φ ψ : ℕ → 𝓓(Ω, ℝ)} {ε ε' : ℕ → ℝ}
    (hφ : IsApprox f φ ε) (hψ : IsApprox f ψ ε') :
    ∃ C, 0 ≤ C ∧ ∀ m n, |T (φ m) - T (ψ n)| ≤ C * (ε m + ε' n) := by
  obtain ⟨⟨K, hK, hKΩ, hφK⟩, hφε⟩ := hφ
  obtain ⟨⟨K', hK', hK'Ω, hψK⟩, hψε⟩ := hψ
  obtain ⟨C, hC0, hC⟩ := hT.exists_nonneg_bound (hK.union hK') (union_subset hKΩ hK'Ω)
  refine ⟨C, hC0, fun m n => ?_⟩
  rw [← map_sub]
  refine hC _ ?_ _ fun x => ?_
  · refine closure_minimal ?_ (hK.union hK').isClosed
    simpa using (Function.support_sub (φ m) (ψ n)).trans
      (union_subset_union ((subset_tsupport _).trans (hφK m)) ((subset_tsupport _).trans (hψK n)))
  · simpa using (abs_sub_le (φ m x) (f.extendZero Ω.isOpenEmbedding' x) (ψ n x)).trans
      (add_le_add (hφε m x) ((abs_sub_comm _ _).trans_le (hψε n x)))

variable [FiniteDimensional ℝ E]

omit hT in
/-- Every compactly supported continuous function on `Ω` has an approximating sequence with
errors `1 / (n + 1)`, supported in any closed thickening inside `Ω` of a compact set containing
its support. -/
private lemma exists_isApprox_of_subset (f : C_c(Ω, ℝ)) {K : Set E} (hK : IsCompact K)
    (hfK : ((↑) : Ω → E) '' tsupport f ⊆ K) {δ : ℝ} (hδ : 0 < δ) (hKΩ : cthickening δ K ⊆ Ω) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), (∀ n, tsupport (φ n) ⊆ cthickening δ K) ∧
      IsApprox f φ fun n => 1 / ((n : ℝ) + 1) := by
  have h (n : ℕ) := (f.extendZero Ω.isOpenEmbedding').continuous.exists_testFunction_dist_le
    hK ((tsupport_extendZero _ f).trans_subset hfK) hδ hKΩ (Nat.one_div_pos_of_nat (n := n))
  choose φ hφK hφ using h
  exact ⟨φ, hφK, ⟨cthickening δ K, hK.cthickening, hKΩ, hφK⟩,
    fun n x => by simpa [Real.dist_eq] using hφ n x⟩

omit hT in
private lemma exists_isApprox (f : C_c(Ω, ℝ)) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), IsApprox f φ fun n => 1 / ((n : ℝ) + 1) := by
  obtain ⟨K, hK, hKΩ, -, happrox⟩ := f.exists_isCompact_forall_exists_testFunction_dist_le
  choose φ hφK hφ using fun n : ℕ => happrox _ (Nat.one_div_pos_of_nat (n := n))
  refine ⟨φ, ⟨K, hK, hKΩ, hφK⟩, fun n x => ?_⟩
  by_cases h : x ∈ Ω
  · rw [extendZero_apply _ _ (⟨x, h⟩ : Ω)]
    simpa [Real.dist_eq] using hφ n ⟨x, h⟩
  · rw [extendZero_apply_of_notMem_range _ _ (by simpa using h), (φ n).zero_on_compl h, sub_zero,
      Pi.zero_apply, abs_zero]
    positivity

omit hT in
/-- The extension of `T` to a compactly supported continuous function `f` on `Ω`: the limit of
the values of `T` along a chosen approximating sequence of `f`. -/
private def extend (T : 𝓕) (f : C_c(Ω, ℝ)) : ℝ :=
  limUnder atTop fun n => T ((exists_isApprox f).choose n)

/-- Along every approximating sequence of `f` with errors tending to zero, the values of `T`
converge to the extension of `T` at `f`. -/
private lemma IsApprox.tendsto_extend {f : C_c(Ω, ℝ)} {φ : ℕ → 𝓓(Ω, ℝ)} {ε : ℕ → ℝ}
    (hφ : IsApprox f φ ε) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => T (φ n)) atTop (𝓝 (extend T f)) := by
  set a := (exists_isApprox f).choose
  have ha : IsApprox f a fun n => 1 / ((n : ℝ) + 1) := (exists_isApprox f).choose_spec
  -- The chosen sequence is Cauchy under `T`, so it converges to `extend T f`.
  have hlim : Tendsto (fun n => T (a n)) atTop (𝓝 (extend T f)) := by
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
    obtain ⟨C, hC0, hC⟩ := ha.exists_abs_sub_le hT ha
    refine cauchySeq_of_le_tendsto_0 (fun N => C * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)))
      (fun m n N hm hn => ?_) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.add
        tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C)
    have hle (k : ℕ) (hk : N ≤ k) : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      Nat.one_div_le_one_div hk
    rw [Real.dist_eq]
    exact (hC m n).trans (mul_le_mul_of_nonneg_left (add_le_add (hle m hm) (hle n hn)) hC0)
  obtain ⟨C, -, hC⟩ := hφ.exists_abs_sub_le hT ha
  have hsub : Tendsto (fun n => T (φ n) - T (a n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => hC n n)
      (by simpa using (hε.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C)
  simpa using hsub.add hlim

/-- The extension of `T` as a linear functional on `C_c(Ω, ℝ)`. -/
private def extendₗ : C_c(Ω, ℝ) →ₗ[ℝ] ℝ where
  toFun := extend T
  map_add' f g := by
    have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hf := (exists_isApprox f).choose_spec.tendsto_extend hT h₀
    have hg := (exists_isApprox g).choose_spec.tendsto_extend hT h₀
    have hfg := ((exists_isApprox f).choose_spec.add (exists_isApprox g).choose_spec).tendsto_extend
      hT (by simpa using h₀.add h₀)
    exact tendsto_nhds_unique hfg ((hf.add hg).congr fun n => (map_add T _ _).symm)
  map_smul' c f := by
    have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hf := (exists_isApprox f).choose_spec
    have hcf := (hf.smul c).tendsto_extend hT (by simpa using h₀.const_mul |c|)
    exact tendsto_nhds_unique hcf (((hf.tendsto_extend hT h₀).const_mul c).congr fun n => by
      rw [Pi.smul_apply, map_smul, smul_eq_mul])

private lemma extendₗ_apply (f : C_c(Ω, ℝ)) : extendₗ hT f = extend T f :=
  rfl

private lemma extendₗ_toCompactlySupportedContinuousMap (φ : 𝓓(Ω, ℝ)) :
    extendₗ hT φ.toCompactlySupportedContinuousMap = T φ :=
  tendsto_nhds_unique
    ((isApprox_toCompactlySupportedContinuousMap φ).tendsto_extend hT tendsto_const_nhds)
    tendsto_const_nhds

/-- On a compact `K ⊆ Ω`, the extension of `T` keeps an order-zero bound: for the compactly
supported continuous functions `g` supported in `K`, `|extendₗ hT g|` is at most a constant times
any pointwise bound on `g`. -/
private lemma exists_bound_extendₗ {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C, ∀ g : C_c(Ω, ℝ), ((↑) : Ω → E) '' tsupport g ⊆ K → ∀ c,
      (∀ x, |g.extendZero Ω.isOpenEmbedding' x| ≤ c) → |extendₗ hT g| ≤ C * c := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  obtain ⟨C, -, hC⟩ := hT.exists_nonneg_bound hK.cthickening hδΩ
  refine ⟨C, fun g hgK c hc => ?_⟩
  obtain ⟨φ, hφK, hφ⟩ := exists_isApprox_of_subset g hK hgK hδ hδΩ
  have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine le_of_tendsto_of_tendsto' (hφ.tendsto_extend hT h₀).abs
    (by simpa only [add_zero] using (h₀.const_add c).const_mul C)
    fun n => hC _ (hφK n) _ fun x => ?_
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (φ n x) (g.extendZero Ω.isOpenEmbedding' x), hφ.2 n x, hc x]

/-- The extension of `T` is bounded above on every order interval `[0, f]`. -/
private lemma bddAbove_extendₗ_image_Icc (f : C_c(Ω, ℝ)) :
    BddAbove (extendₗ hT '' Icc 0 f) := by
  obtain ⟨C, hC⟩ := exists_bound_extendₗ hT (isCompact_image_tsupport f)
    (Subtype.coe_image_subset _ _)
  obtain ⟨B, hB⟩ := (map_continuous _).bounded_above_of_compact_support
    (f.extendZero Ω.isOpenEmbedding').hasCompactSupport
  refine ⟨C * B, ?_⟩
  rintro _ ⟨g, ⟨hg, hgf⟩, rfl⟩
  -- `g` is supported where `f` is and is dominated by `f`.
  refine (le_abs_self _).trans (hC g (image_mono (closure_mono fun y hy => ?_)) B fun x => ?_)
  · exact (lt_of_lt_of_le (lt_of_le_of_ne (le_def.1 hg y) (Ne.symm hy)) (le_def.1 hgf y)).ne'
  · refine le_trans ?_ (by simpa using hB x)
    by_cases h : x ∈ range ((↑) : Ω → E)
    · obtain ⟨y, rfl⟩ := h
      simp only [extendZero_apply]
      exact abs_le_abs (le_def.1 hgf y)
        (by linarith [show 0 ≤ g y by simpa using le_def.1 hg y, le_def.1 hgf y])
    · simp [extendZero_apply_of_notMem_range _ _ h]

/-! ### The Radon representation -/

omit hT [FiniteDimensional ℝ E] in
/-- **A distribution of order zero is a signed Radon measure.** A linear functional `T` on the
test functions of `Ω` has locally finite mass (`Distribution.HasLocallyFiniteMass`: it is bounded
on each compact `K ⊆ Ω` in the sup norm, `|T φ| ≤ C_K ‖φ‖_∞` for the test functions `φ` supported
in `K`) if and only if there are regular measures `ν₁` and `ν₂`
on `Ω` with `T φ = ∫ φ dν₁ - ∫ φ dν₂` for every test function `φ`. The measures are finite on
compact subsets of `Ω` but need not be finite. The bound is the defining estimate of a
distribution of order zero, so `T` need not be assumed continuous; the main case is a distribution
`T : 𝓓'(Ω, ℝ)`. -/
theorem hasLocallyFiniteMass_iff_exists_regular [MeasurableSpace E] [BorelSpace E]
    (T : 𝓕) :
    HasLocallyFiniteMass (T : 𝓓(Ω, ℝ) → ℝ) ↔
    ∃ ν₁ ν₂ : Measure Ω, ν₁.Regular ∧ ν₂.Regular ∧
      ∀ φ : 𝓓(Ω, ℝ), T φ = ∫ x, φ x ∂ν₁ - ∫ x, φ x ∂ν₂ := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · -- In an infinite-dimensional space every test function vanishes.
    have h0 (φ : 𝓓(Ω, ℝ)) := TestFunction.eq_zero_of_not_finiteDimensional φ hE
    exact iff_of_true
      (hasLocallyFiniteMass_def.2 fun K _ _ => ⟨0, le_rfl, fun φ _ => by simp [h0 φ]⟩)
      ⟨0, 0, inferInstance, inferInstance, fun φ => by simp [h0 φ]⟩
  refine ⟨fun hT => ?_, ?_⟩
  · have := Ω.isOpen.locallyCompactSpace
    obtain ⟨ν₁, ν₂, h₁, h₂, h⟩ :=
      (TauCeti.RealRMK.forall_bddAbove_image_Icc_iff_exists_regular (extendₗ hT)).1
        (bddAbove_extendₗ_image_Icc hT)
    refine ⟨ν₁, ν₂, h₁, h₂, fun φ => ?_⟩
    simpa using (extendₗ_toCompactlySupportedContinuousMap hT φ).symm.trans
      (h φ.toCompactlySupportedContinuousMap)
  · rintro ⟨ν₁, ν₂, h₁, h₂, h⟩
    refine hasLocallyFiniteMass_def.2 fun K hK hKΩ => ?_
    refine ⟨ν₁.real (((↑) : Ω → E) ⁻¹' K) + ν₂.real (((↑) : Ω → E) ⁻¹' K), by positivity,
      fun φ hφ => ?_⟩
    have hK' : IsCompact (((↑) : Ω → E) ⁻¹' K) :=
      Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK (by simpa using hKΩ)
    rw [Real.norm_eq_abs, h, add_mul, ← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans
      (add_le_add (φ.norm_integral_le_measureReal_mul_norm hK'.measure_lt_top
          ((subset_tsupport φ).trans hφ))
        (φ.norm_integral_le_measureReal_mul_norm hK'.measure_lt_top
          ((subset_tsupport φ).trans hφ)))

end Distribution

/-! ### Positive distributions -/

namespace Distribution

variable [NormedSpace ℝ E] {𝓕 : Type*} [FunLike 𝓕 𝓓(Ω, ℝ) ℝ]
  [LinearMapClass 𝓕 ℝ 𝓓(Ω, ℝ) ℝ] {T : 𝓕}

/-- **Positive distributions have order zero.** A linear functional on the test functions of `Ω`
that is nonnegative on nonnegative test functions has locally finite mass. -/
theorem hasLocallyFiniteMass_of_forall_nonneg (hT : ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ T φ) :
    HasLocallyFiniteMass (T : 𝓓(Ω, ℝ) → ℝ) := by
  refine hasLocallyFiniteMass_def.2 fun K hK hKΩ => ?_
  by_cases hE : FiniteDimensional ℝ E
  swap
  · exact ⟨0, le_rfl, fun φ _ => by simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]⟩
  obtain ⟨χ, hχ01, hχ1, -⟩ :=
    TestFunction.exists_cutoff_tsupport_subset (n := ⊤) hK univ_mem hKΩ
  refine ⟨T χ, hT χ fun x => (hχ01 x).1, fun φ hφ => ?_⟩
  set c := ‖φ.toBoundedContinuousFunction‖
  -- `φ` is squeezed between `-c χ` and `c χ`.
  have hle (x : E) : |φ x| ≤ c * χ x := by
    by_cases hx : x ∈ K
    · rw [hχ1.self_of_nhdsSet x hx, mul_one, ← Real.norm_eq_abs]
      simpa [c, TestFunction.coe_toBoundedContinuousFunction] using
        φ.toBoundedContinuousFunction.norm_coe_le_norm x
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ h), abs_zero]
      exact mul_nonneg (norm_nonneg _) (hχ01 x).1
  have h₁ := hT (c • χ - φ) fun x => by simpa using (abs_le.1 (hle x)).2
  have h₂ := hT (c • χ + φ) fun x => by simpa [neg_le_iff_add_nonneg'] using (abs_le.1 (hle x)).1
  simp only [map_sub, map_add, map_smul, smul_eq_mul] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- Integrals against a measure finite on compact sets converge along an approximating sequence
of a compactly supported continuous function. -/
private lemma IsApprox.tendsto_integral [MeasurableSpace E] [BorelSpace E] {f : C_c(Ω, ℝ)}
    {φ : ℕ → 𝓓(Ω, ℝ)} {ε : ℕ → ℝ} (hφ : IsApprox f φ ε) (hε : Tendsto ε atTop (𝓝 0))
    (ν : Measure Ω) [IsFiniteMeasureOnCompacts ν] :
    Tendsto (fun n => ∫ x, φ n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨⟨K, hK, hKΩ, hφK⟩, hφε⟩ := hφ
  -- All the functions involved vanish off a fixed compact subset `S` of `Ω`.
  set S : Set Ω := ((↑) : Ω → E) ⁻¹' K ∪ tsupport f
  have hS : IsCompact S :=
    (Ω.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hK
      (by simpa using hKΩ)).union f.hasCompactSupport.isCompact
  have hbound (n : ℕ) : ‖∫ x, φ n x ∂ν - ∫ x, f x ∂ν‖ ≤ ε n * ν.real S := by
    rw [← integral_sub (φ n).integrable_subtype f.integrable,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    · refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun x _ => ?_
      simpa [extendZero_apply] using hφε n x
    · rw [mem_union, not_or] at hx
      rw [image_eq_zero_of_notMem_tsupport fun h => hx.1 (hφK n h),
        image_eq_zero_of_notMem_tsupport hx.2, sub_zero]
  exact tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero_norm' (Eventually.of_forall fun n =>
    by simpa using hbound n) (by simpa using hε.mul_const (ν.real S))

/-- **Regular measures are determined by their integrals against test functions.** Two regular
measures on an open subset `Ω` of a finite-dimensional space that give every test function the
same integral are equal. -/
theorem _root_.MeasureTheory.Measure.ext_of_integral_eq_on_testFunction [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν₁ ν₂ : Measure Ω} [ν₁.Regular] [ν₂.Regular]
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, φ x ∂ν₁ = ∫ x, φ x ∂ν₂) : ν₁ = ν₂ := by
  have := Ω.isOpen.locallyCompactSpace
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  obtain ⟨φ, hφ⟩ := exists_isApprox f
  have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact tendsto_nhds_unique ((hφ.tendsto_integral h₀ ν₁).congr fun n => h (φ n))
    (hφ.tendsto_integral h₀ ν₂)

open scoped ContDiff in
/-- **Smooth compactly supported functions determine a measure on an open set.** Two measures on a
finite-dimensional space that are finite on the compact subsets of an open set `U` agree on `U` when
every smooth function with compact support in `U` has the same integral against both. -/
theorem _root_.MeasureTheory.Measure.restrict_eq_restrict_of_forall_integral_eq_of_contDiff
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    {U : Set E} (hU : IsOpen U) (hμ : ∀ K, IsCompact K → K ⊆ U → μ K < ⊤)
    (hν : ∀ K, IsCompact K → K ⊆ U → ν K < ⊤)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ y, φ y ∂μ = ∫ y, φ y ∂ν) :
    μ.restrict U = ν.restrict U := by
  let V : Opens E := ⟨U, hU⟩
  have := V.isOpen.locallyCompactSpace
  have hemb : MeasurableEmbedding ((↑) : V → E) := .subtypeVal hU.measurableSet
  have hfin (ρ : Measure E) (hρ : ∀ K, IsCompact K → K ⊆ U → ρ K < ⊤) :
      IsFiniteMeasureOnCompacts (ρ.comap ((↑) : V → E)) := ⟨fun K hK ↦ by
    rw [hemb.comap_apply]
    exact hρ _ (hK.image continuous_subtypeVal) (Subtype.coe_image_subset _ K)⟩
  have := hfin μ hμ
  have := hfin ν hν
  rw [← map_comap_subtypeVal hU.measurableSet μ, ← map_comap_subtypeVal hU.measurableSet ν]
  refine congrArg _ (Measure.ext_of_integral_eq_on_testFunction (Ω := V) fun φ ↦ ?_)
  have hoff (x) (hx : x ∉ U) : φ x = 0 := φ.zero_on_compl hx
  refine (integral_subtype_comap hU.measurableSet φ).trans (Eq.trans ?_
    (integral_subtype_comap hU.measurableSet φ).symm)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  exact h φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset

open scoped ContDiff in
/-- **Smooth compactly supported functions determine a measure.** Two measures on a
finite-dimensional space that are finite on compact sets are equal when every smooth compactly
supported function has the same integral against both. -/
theorem _root_.MeasureTheory.Measure.ext_of_forall_integral_eq_of_contDiff [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ y, φ y ∂μ = ∫ y, φ y ∂ν) :
    μ = ν := by
  simpa using Measure.restrict_eq_restrict_of_forall_integral_eq_of_contDiff isOpen_univ
    (fun _ hK _ ↦ hK.measure_lt_top) (fun _ hK _ ↦ hK.measure_lt_top) fun φ hφ hφc _ ↦ h φ hφ hφc

open scoped ContDiff in
/-- **Densities are determined by test functions.** Let `μ` be a locally finite measure and `ν` a
measure finite on compact sets on a finite-dimensional space, `U` an open set and `q` a continuous
function, nonnegative on `U`. If `∫ φ dν = ∫ φ q dμ` for every smooth function `φ` with compact
support in `U`, then on `U` the measure `ν` has density `q` with respect to `μ`. -/
theorem _root_.MeasureTheory.Measure.restrict_eq_withDensity_of_forall_integral_eq
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsLocallyFiniteMeasure μ] [IsFiniteMeasureOnCompacts ν] {U : Set E} (hU : IsOpen U)
    {q : E → ℝ} (hq : Continuous q) (hq0 : ∀ x ∈ U, 0 ≤ q x)
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, φ x ∂ν = ∫ x, φ x * q x ∂μ) :
    ν.restrict U = (μ.restrict U).withDensity fun x ↦ ENNReal.ofReal (q x) := by
  have hofReal : Measurable fun x ↦ ENNReal.ofReal (q x) :=
    ENNReal.measurable_ofReal.comp hq.measurable
  have : IsLocallyFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hq
  rw [← restrict_withDensity hU.measurableSet]
  refine Measure.restrict_eq_restrict_of_forall_integral_eq_of_contDiff hU
    (fun _ hK _ ↦ hK.measure_lt_top) (fun _ hK _ ↦ hK.measure_lt_top) fun φ hφ hφc hφU ↦ ?_
  rw [h φ hφ hφc hφU, integral_withDensity_eq_integral_toReal_smul hofReal (by simp)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ U
  · simp [ENNReal.toReal_ofReal (hq0 x hx), mul_comm]
  · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hφU h)]

/-- The extension to compactly supported continuous functions of a linear functional that is
nonnegative on nonnegative test functions is again nonnegative on nonnegative functions. -/
private lemma extendₗ_nonneg [FiniteDimensional ℝ E] (hT : HasLocallyFiniteMass (T : 𝓓(Ω, ℝ) → ℝ))
    (hpos : ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ T φ) {f : C_c(Ω, ℝ)} (hf : 0 ≤ f) :
    0 ≤ extendₗ hT f := by
  rw [extendₗ_apply]
  obtain ⟨φ, hφ⟩ := exists_isApprox f
  obtain ⟨⟨K, hK, hKΩ, hφK⟩, hφε⟩ := id hφ
  obtain ⟨χ, hχ01, hχ1, -⟩ :=
    TestFunction.exists_cutoff_tsupport_subset (n := ⊤) hK univ_mem hKΩ
  have hf0 (x : E) : 0 ≤ f.extendZero Ω.isOpenEmbedding' x := by
    by_cases h : x ∈ range ((↑) : Ω → E)
    · obtain ⟨y, rfl⟩ := h
      simpa [extendZero_apply] using le_def.1 hf y
    · simp [extendZero_apply_of_notMem_range _ _ h]
  -- Lifting `φ n` by its error times the cutoff `χ` makes it nonnegative.
  have hnonneg (n : ℕ) : 0 ≤ T (φ n) + 1 / ((n : ℝ) + 1) * T χ := by
    have h := hpos (φ n + (1 / ((n : ℝ) + 1)) • χ) fun x => ?_
    · simpa only [map_add, map_smul, smul_eq_mul] using h
    by_cases hx : x ∈ K
    · have := (abs_le.1 (hφε n x)).1
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        hχ1.self_of_nhdsSet x hx, smul_eq_mul, mul_one]
      linarith [hf0 x]
    · simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        image_eq_zero_of_notMem_tsupport fun h => hx (hφK n h), smul_eq_mul, zero_add]
      exact mul_nonneg (by positivity) (hχ01 x).1
  have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim : Tendsto (fun n : ℕ => T (φ n) + 1 / ((n : ℝ) + 1) * T χ) atTop
      (𝓝 (extend T f)) := by
    simpa using (hφ.tendsto_extend hT h₀).add (h₀.mul_const (T χ))
  exact ge_of_tendsto hlim (Eventually.of_forall hnonneg)

/-- **Positive distributions are positive Radon measures.** A linear functional `T` on the test
functions of `Ω` is nonnegative on nonnegative test functions if and only if there is a regular
measure `ν` on `Ω` with `T φ = ∫ φ dν` for every test function `φ`. The measure is finite on
compact subsets of `Ω` but need not be finite. Over a finite-dimensional space it is unique
(`MeasureTheory.Measure.ext_of_integral_eq_on_testFunction`). Neither continuity of `T` nor
finite-dimensionality of `E` is assumed. -/
theorem forall_nonneg_iff_exists_regular [MeasurableSpace E] [BorelSpace E] (T : 𝓕) :
    (∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) → 0 ≤ T φ) ↔
      ∃ ν : Measure Ω, ν.Regular ∧ ∀ φ : 𝓓(Ω, ℝ), T φ = ∫ x, φ x ∂ν := by
  refine ⟨fun hpos => ?_, ?_⟩
  · by_cases hE : FiniteDimensional ℝ E
    swap
    · exact ⟨0, inferInstance, fun φ => by
        simp [TestFunction.eq_zero_of_not_finiteDimensional φ hE]⟩
    have := Ω.isOpen.locallyCompactSpace
    have hT := hasLocallyFiniteMass_of_forall_nonneg hpos
    -- The extension of `T` to `C_c(Ω, ℝ)` is positive, so Riesz–Markov–Kakutani applies.
    let Λ : C_c(Ω, ℝ) →ₚ[ℝ] ℝ := .mk₀ (extendₗ hT) fun f hf => extendₗ_nonneg hT hpos hf
    refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun φ => ?_⟩
    simpa [Λ] using (extendₗ_toCompactlySupportedContinuousMap hT φ).symm.trans
      (RealRMK.integral_rieszMeasure Λ φ.toCompactlySupportedContinuousMap).symm
  · rintro ⟨ν, -, h⟩ φ hφ
    rw [h]
    exact integral_nonneg fun x => hφ x

end Distribution
