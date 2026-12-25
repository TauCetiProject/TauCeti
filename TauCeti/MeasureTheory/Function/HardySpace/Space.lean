/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.HardySpace.AtomicNorm
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# The atomic Hardy space `H¹_q(X)`

For a pseudometric measure space `(X, d, μ)`, scalars `𝕜` (`[RCLike 𝕜]`) and an exponent
`1 ≤ q ≤ ∞`, the **atomic Hardy space** `TauCeti.AtomicHardySpace 𝕜 q μ` consists of the
almost-everywhere classes `f : X →ₘ[μ] 𝕜` with finite atomic `(1, q)`-norm
`TauCeti.eAtomicNorm f q μ`. With the norm `‖f‖ = (eAtomicNorm f q μ).toReal` it is a Banach
space, continuously embedded in `L¹(μ)`. No doubling condition on `μ` is needed.

Completeness follows from countable subadditivity of the atomic norm
(`TauCeti.eAtomicNorm_le_tsum_of_ae_hasSum`): an absolutely convergent series in `H¹_q(X)`
converges absolutely almost everywhere, and the atomic norm of each tail of its pointwise sum is at
most the sum of the norms of the remaining terms.

## Main declarations

* `TauCeti.AtomicHardySpace`: the space `H¹_q(X)` as a subspace of `X →ₘ[μ] 𝕜`.
* `TauCeti.AtomicHardySpace.norm_def`, `eNorm_def`: the norm and the extended norm are the atomic
  norm.
* `TauCeti.AtomicHardySpace.instNormedAddCommGroup`, `instNormedSpace`, `instCompleteSpace`: the
  Banach space structure.
* `TauCeti.AtomicHardySpace.toLpCLM`: the embedding `H¹_q(X) →L[𝕜] L¹(μ)`, of norm at most `1`.
* `TauCeti.AtomicHardySpace.inclusionCLM`: the inclusion `H¹_{q₁}(X) →L[𝕜] H¹_{q₂}(X)` for
  `1 ≤ q₂ ≤ q₁`, of norm at most `1`.
* `TauCeti.AtomicHardySpace.integral_eq_zero`: elements have integral zero if `μ univ = ∞`.
* `MeasureTheory.MemLp.mk_mem_atomicHardySpace_of_integral_eq_zero`: functions in `L^q` with
  integral zero that vanish outside a ball of finite measure belong to `H¹_q(X)`.
* `TauCeti.AtomicHardySpace.const_mem`, `norm_const`: if `μ` is finite, the constants belong to
  `H¹_q(X)`, and `c` has norm `‖c‖ * μ(X)`.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public noncomputable section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X 𝕜 : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [RCLike 𝕜]
  {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] {μ : Measure X}

variable (𝕜 q μ) in
/-- The **atomic Hardy space** `H¹_q(X)` for `1 ≤ q ≤ ∞`: the subspace of those almost-everywhere
classes `f : X →ₘ[μ] 𝕜` whose atomic `(1, q)`-norm `eAtomicNorm f q μ` is finite. The hypothesis
`1 ≤ q` is needed because for `q < 1` no function, not even `0`, has finite atomic norm. -/
def AtomicHardySpace : Submodule 𝕜 (X →ₘ[μ] 𝕜) where
  carrier := {f | eAtomicNorm f q μ < ∞}
  add_mem' {f g} hf hg := by
    rw [mem_ofPred_eq, eAtomicNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact eAtomicNorm_add_le.trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  zero_mem' := by
    rw [mem_ofPred_eq, eAtomicNorm_congr_ae AEEqFun.coeFn_zero, eAtomicNorm_zero hq.out]
    exact ENNReal.zero_lt_top
  smul_mem' c f hf := by
    rw [mem_ofPred_eq, eAtomicNorm_congr_ae (AEEqFun.coeFn_smul c f),
      eAtomicNorm_const_smul hq.out]
    exact ENNReal.mul_lt_top eNorm_lt_top hf

/-- A class belongs to `H¹_q(X)` if and only if its atomic `(1, q)`-norm is finite. -/
theorem mem_atomicHardySpace_iff {f : X →ₘ[μ] 𝕜} :
    f ∈ AtomicHardySpace 𝕜 q μ ↔ eAtomicNorm f q μ < ∞ :=
  Iff.rfl

/-- The class of an almost everywhere strongly measurable function `f` belongs to `H¹_q(X)` if and
only if `f` has finite atomic `(1, q)`-norm. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.mk_mem_atomicHardySpace_iff {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) :
    AEEqFun.mk f hf ∈ AtomicHardySpace 𝕜 q μ ↔ eAtomicNorm f q μ < ∞ := by
  rw [mem_atomicHardySpace_iff, eAtomicNorm_congr_ae (AEEqFun.coeFn_mk f hf)]

namespace AtomicHardySpace

instance instCoeFun : CoeFun (AtomicHardySpace 𝕜 q μ) fun _ ↦ X → 𝕜 :=
  ⟨fun f ↦ ((f : X →ₘ[μ] 𝕜) : X → 𝕜)⟩

/-- Elements of `H¹_q(X)` that agree almost everywhere are equal. -/
@[ext high]
theorem ext {f g : AtomicHardySpace 𝕜 q μ} (h : f =ᵐ[μ] g) : f = g :=
  Subtype.ext (AEEqFun.ext h)

theorem eAtomicNorm_lt_top (f : AtomicHardySpace 𝕜 q μ) : eAtomicNorm f q μ < ∞ :=
  f.property

theorem coeFn_zero : ⇑(0 : AtomicHardySpace 𝕜 q μ) =ᵐ[μ] 0 :=
  AEEqFun.coeFn_zero

theorem coeFn_neg (f : AtomicHardySpace 𝕜 q μ) : ⇑(-f) =ᵐ[μ] -f :=
  AEEqFun.coeFn_neg _

theorem coeFn_add (f g : AtomicHardySpace 𝕜 q μ) : ⇑(f + g) =ᵐ[μ] f + g :=
  AEEqFun.coeFn_add _ _

theorem coeFn_sub (f g : AtomicHardySpace 𝕜 q μ) : ⇑(f - g) =ᵐ[μ] f - g :=
  AEEqFun.coeFn_sub _ _

theorem coeFn_smul (c : 𝕜) (f : AtomicHardySpace 𝕜 q μ) : ⇑(c • f) =ᵐ[μ] c • ⇑f :=
  AEEqFun.coeFn_smul _ _

/-! ### The norm -/

instance instNorm : Norm (AtomicHardySpace 𝕜 q μ) where
  norm f := (eAtomicNorm f q μ).toReal

/-- The norm of `H¹_q(X)` is the atomic `(1, q)`-norm. -/
theorem norm_def (f : AtomicHardySpace 𝕜 q μ) : ‖f‖ = (eAtomicNorm f q μ).toReal :=
  (rfl)

/-- For `1 ≤ q`, the atomic norm makes `H¹_q(X)` a normed group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (AtomicHardySpace 𝕜 q μ) :=
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (‖·‖)
        map_zero' := by
          rw [norm_def, eAtomicNorm_congr_ae coeFn_zero, eAtomicNorm_zero hq.out,
            ENNReal.toReal_zero]
        neg' f := by
          rw [norm_def, norm_def, eAtomicNorm_congr_ae (coeFn_neg f), eAtomicNorm_neg]
        add_le' f g := by
          have hfg := ENNReal.add_lt_top.2 ⟨eAtomicNorm_lt_top f, eAtomicNorm_lt_top g⟩
          rw [norm_def, norm_def, norm_def, eAtomicNorm_congr_ae (coeFn_add f g),
            ← ENNReal.toReal_add (eAtomicNorm_lt_top f).ne (eAtomicNorm_lt_top g).ne]
          exact ENNReal.toReal_mono hfg.ne eAtomicNorm_add_le
        eq_zero_of_map_eq_zero' f hf := by
          rw [norm_def, ENNReal.toReal_eq_zero_iff] at hf
          exact ext <| ((eAtomicNorm_eq_zero_iff hq.out).1 <|
            hf.resolve_right (eAtomicNorm_lt_top f).ne).trans coeFn_zero.symm }
    with }

/-- The extended norm of `H¹_q(X)` is the atomic `(1, q)`-norm. -/
theorem eNorm_def (f : AtomicHardySpace 𝕜 q μ) : ‖f‖ₑ = eAtomicNorm f q μ := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_toReal (eAtomicNorm_lt_top f).ne]

/-- For `1 ≤ q`, `H¹_q(X)` is a normed space over `𝕜`. -/
instance instNormedSpace : NormedSpace 𝕜 (AtomicHardySpace 𝕜 q μ) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, eAtomicNorm_congr_ae (coeFn_smul c f), eAtomicNorm_const_smul hq.out,
      ENNReal.toReal_mul, toReal_eNorm]

/-! ### The embedding into `L¹` and the inclusions between exponents -/

variable (𝕜 q μ) in
/-- The continuous linear embedding `H¹_q(X) →L[𝕜] L¹(μ)` for `1 ≤ q`. -/
def toLpCLM : AtomicHardySpace 𝕜 q μ →L[𝕜] Lp 𝕜 1 μ :=
  LinearMap.mkContinuous
    { toFun f := ⟨f, Lp.mem_Lp_iff_memLp.2
        (memLp_one_of_eAtomicNorm_ne_top (eAtomicNorm_lt_top f).ne)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun f ↦ by
      rw [one_mul, norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (eAtomicNorm_lt_top f).ne eLpNorm_one_le_eAtomicNorm

/-- The embedding into `L¹(μ)` does not change the underlying class. -/
@[simp]
theorem coe_toLpCLM_apply (f : AtomicHardySpace 𝕜 q μ) :
    (toLpCLM 𝕜 q μ f : X →ₘ[μ] 𝕜) = f :=
  (rfl)

theorem toLpCLM_injective : Function.Injective (toLpCLM 𝕜 q μ) := fun f g h ↦
  Subtype.ext <| by rw [← coe_toLpCLM_apply f, h, coe_toLpCLM_apply]

/-- The embedding `H¹_q(X) →L[𝕜] L¹(μ)` has operator norm at most `1`. -/
theorem norm_toLpCLM_le_one : ‖toLpCLM 𝕜 q μ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

variable (𝕜 μ) in
/-- The continuous linear inclusion `H¹_{q₁}(X) →L[𝕜] H¹_{q₂}(X)` for `1 ≤ q₂ ≤ q₁`. -/
def inclusionCLM {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [hq₂ : Fact (1 ≤ q₂)] (h : q₂ ≤ q₁) :
    AtomicHardySpace 𝕜 q₁ μ →L[𝕜] AtomicHardySpace 𝕜 q₂ μ :=
  LinearMap.mkContinuous
    (Submodule.inclusion fun _ hf ↦ (eAtomicNorm_mono_exponent hq₂.out h).trans_lt hf)
    1 fun f ↦ by
      rw [one_mul, norm_def, norm_def]
      exact ENNReal.toReal_mono (eAtomicNorm_lt_top f).ne (eAtomicNorm_mono_exponent hq₂.out h)

/-- The inclusion between exponents does not change the underlying class. -/
@[simp]
theorem coe_inclusionCLM_apply {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (h : q₂ ≤ q₁)
    (f : AtomicHardySpace 𝕜 q₁ μ) : (inclusionCLM 𝕜 μ h f : X →ₘ[μ] 𝕜) = f :=
  (rfl)

/-- For `1 ≤ q₂ ≤ q₁`, the inclusion `H¹_{q₁}(X) →L[𝕜] H¹_{q₂}(X)` has operator norm at most
`1`. -/
theorem norm_inclusionCLM_le_one {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (h : q₂ ≤ q₁) :
    ‖inclusionCLM 𝕜 μ h‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-! ### Integrals and members -/

/-- If `μ univ = ∞`, then every element of `H¹_q(X)` has integral zero. -/
theorem integral_eq_zero (hμ : μ univ = ∞) (f : AtomicHardySpace 𝕜 q μ) : ∫ x, f x ∂μ = 0 :=
  integral_eq_zero_of_eAtomicNorm_ne_top hμ (eAtomicNorm_lt_top f).ne

/-- If `f` belongs to `L^q(μ)`, vanishes almost everywhere outside a ball of finite measure and has
integral zero, then its class belongs to `H¹_q(X)`. -/
theorem _root_.MeasureTheory.MemLp.mk_mem_atomicHardySpace_of_integral_eq_zero {f : X → 𝕜}
    (hf : MemLp f q μ) {x : X} {r : ℝ} (hμ : μ (ball x r) ≠ ∞)
    (hsupp : ∀ᵐ y ∂μ, y ∉ ball x r → f y = 0) (hmean : ∫ y, f y ∂μ = 0) :
    AEEqFun.mk f hf.aestronglyMeasurable ∈ AtomicHardySpace 𝕜 q μ := by
  rw [hf.aestronglyMeasurable.mk_mem_atomicHardySpace_iff]
  exact (eAtomicNorm_le_measure_ball_rpow_mul_eLpNorm_of_integral_eq_zero hq.out hsupp
    hmean).trans_lt <| ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (ENNReal.one_sub_one_div_toReal_nonneg hq.out) hμ)
      hf.eLpNorm_lt_top

/-- If `μ` is finite, the class of every constant function belongs to `H¹_q(X)`. -/
theorem const_mem [IsFiniteMeasure μ] (c : 𝕜) :
    AEEqFun.const X c ∈ AtomicHardySpace 𝕜 q μ := by
  rw [AEEqFun.const, aestronglyMeasurable_const.mk_mem_atomicHardySpace_iff,
    eAtomicNorm_const hq.out]
  exact ENNReal.mul_lt_top eNorm_lt_top (measure_lt_top μ univ)

/-- If `μ` is finite, the constant `c` has norm `‖c‖ * μ(X)` in `H¹_q(X)`. -/
theorem norm_const [IsFiniteMeasure μ] (c : 𝕜) :
    ‖(⟨AEEqFun.const X c, const_mem c⟩ : AtomicHardySpace 𝕜 q μ)‖ = ‖c‖ * μ.real univ := by
  have h : eAtomicNorm (AEEqFun.const X c : X →ₘ[μ] 𝕜) q μ = ‖c‖ₑ * μ univ :=
    (eAtomicNorm_congr_ae (AEEqFun.coeFn_const X c)).trans (eAtomicNorm_const hq.out c)
  rw [norm_def]
  exact (congrArg ENNReal.toReal h).trans <| by
    rw [ENNReal.toReal_mul, toReal_eNorm, measureReal_def]

/-! ### Completeness -/

/-- For `1 ≤ q ≤ ∞`, the atomic Hardy space `H¹_q(X)` is a Banach space. -/
instance instCompleteSpace : CompleteSpace (AtomicHardySpace 𝕜 q μ) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  have htail (N : ℕ) :
      ∑' n, eAtomicNorm (u (n + N)) q μ = ENNReal.ofReal (∑' n, ‖u (n + N)‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) ((summable_nat_add_iff N).2 hu)]
    simp_rw [ofReal_norm, eNorm_def]
  -- The series converges absolutely almost everywhere; let `L` be its pointwise sum.
  have hsum : ∀ᵐ x ∂μ, Summable fun n ↦ u n x := by
    have hfin : ∑' n, eLpNorm (u n) 1 μ ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
        (tsum_le_tsum fun _ ↦ eLpNorm_one_le_eAtomicNorm).trans_eq (htail 0)
    exact (summable_norm_of_tsum_eLpNorm_ne_top le_rfl hfin).mono fun x hx ↦ hx.of_norm
  obtain ⟨L, hL⟩ : ∃ L : X →ₘ[μ] 𝕜, L =ᵐ[μ] fun x ↦ ∑' n, u n x :=
    ⟨.mk _ (aestronglyMeasurable_of_ae_hasSum
      (fun n ↦ (u n : X →ₘ[μ] 𝕜).aestronglyMeasurable) (hsum.mono fun _ hx ↦ hx.hasSum)),
      AEEqFun.coeFn_mk _ _⟩
  -- The distance from `L` to a partial sum is at most the sum of the norms of the other terms.
  have hdist (N : ℕ) : eAtomicNorm (L - ∑ i ∈ Finset.range N, (u i : X →ₘ[μ] 𝕜)) q μ ≤
      ENNReal.ofReal (∑' n, ‖u (n + N)‖) := by
    rw [← htail N]
    refine eAtomicNorm_le_tsum_of_ae_hasSum ?_
    filter_upwards [hsum, hL,
      AEEqFun.coeFn_sub L (∑ i ∈ Finset.range N, (u i : X →ₘ[μ] 𝕜)),
      AEEqFun.coeFn_fun_finsetSum (Finset.range N) fun i ↦ (u i : X →ₘ[μ] 𝕜)] with x hx h₁ h₂ h₃
    rw [h₂, Pi.sub_apply, h₁, h₃]
    exact (hasSum_nat_add_iff' N).2 hx.hasSum
  have hmem : L ∈ AtomicHardySpace 𝕜 q μ :=
    mem_atomicHardySpace_iff.2 <| by simpa using (hdist 0).trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨L, hmem⟩, tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (tendsto_sum_nat_add fun n ↦ ‖u n‖)⟩
  rw [norm_sub_rev, norm_def]
  exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _) (by simpa using hdist N)

end AtomicHardySpace

end TauCeti
