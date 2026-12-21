/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.HardySpace.Atom
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# The atomic Hardy space `H¹_q(X)`

For a pseudometric measure space `(X, d, μ)`, a real Banach space `E`, and an exponent
`1 ≤ q ≤ ∞`, the **atomic Hardy space** `TauCeti.AtomicHardySpace E q μ` is the additive subgroup
of almost-everywhere equivalence classes `f : X →ₘ[μ] E` with finite atomic `(1, q)`-norm
`TauCeti.eAtomicNorm f q μ < ∞`.

Endowed with the norm `‖f‖ = (eAtomicNorm f q μ).toReal`, `AtomicHardySpace E q μ` is a Banach
space (`TauCeti.AtomicHardySpace.instCompleteSpace`) continuously embedded into `Lp E 1 μ` with
operator norm at most `1` (`TauCeti.AtomicHardySpace.toLpCLM`). For `1 ≤ q₂ ≤ q₁ ≤ ∞`, the
natural inclusion `H¹_{q₁}(X) →L[𝕜] H¹_{q₂}(X)` (`TauCeti.AtomicHardySpace.inclusionCLM`) has
operator norm at most `1`.

## Main declarations

* `TauCeti.AtomicHardySpace`: the atomic Hardy space `H¹_q(X)` as an `AddSubgroup (X →ₘ[μ] E)`.
* `TauCeti.MemAtomicHardy.toAtomicHardy`: the class in `AtomicHardySpace E q μ` of a function
  satisfying `MemAtomicHardy f q μ`.
* `TauCeti.AtomicHardySpace.instNormedAddCommGroup`,
  `TauCeti.AtomicHardySpace.instNormedSpace`,
  `TauCeti.AtomicHardySpace.instCompleteSpace`: the Banach space structure on `H¹_q(X)`.
* `TauCeti.AtomicHardySpace.toLpCLM`: the continuous linear embedding `H¹_q(X) →L[𝕜] Lp E 1 μ`.
* `TauCeti.AtomicHardySpace.inclusionCLM`: the continuous linear inclusion
  `H¹_{q₁}(X) →L[𝕜] H¹_{q₂}(X)` for `q₂ ≤ q₁`.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞} {μ : Measure X}

variable (E q μ) in
/-- The **atomic Hardy space** `H¹_q(X)`: the additive subgroup of almost-everywhere classes
`f : X →ₘ[μ] E` with finite atomic `(1, q)`-norm. -/
def AtomicHardySpace : AddSubgroup (X →ₘ[μ] E) where
  carrier := {f | MemAtomicHardy f q μ}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    exact MemAtomicHardy.zero.congr_ae AEEqFun.coeFn_zero.symm
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq]
    exact (MemAtomicHardy.add hf hg).congr_ae (AEEqFun.coeFn_add f g).symm
  neg_mem' {f} hf := by
    rw [Set.mem_ofPred_eq]
    exact hf.neg.congr_ae (AEEqFun.coeFn_neg f).symm

/-- The element of `AtomicHardySpace E q μ` represented by a function in `MemAtomicHardy`. -/
def MemAtomicHardy.toAtomicHardy (f : X → E) (hf : MemAtomicHardy f q μ) :
    AtomicHardySpace E q μ :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, hf.congr_ae (AEEqFun.coeFn_mk _ _).symm⟩

theorem MemAtomicHardy.coeFn_toAtomicHardy {f : X → E} (hf : MemAtomicHardy f q μ) :
    (hf.toAtomicHardy f : X →ₘ[μ] E) =ᵐ[μ] f :=
  AEEqFun.coeFn_mk _ _

namespace AtomicHardySpace

instance instCoeFun : CoeFun (AtomicHardySpace E q μ) (fun _ ↦ X → E) :=
  ⟨fun f ↦ ((f : X →ₘ[μ] E) : X → E)⟩

@[ext high]
theorem ext {f g : AtomicHardySpace E q μ} (h : f =ᵐ[μ] g) : f = g := by
  ext
  exact h

theorem mem_atomicHardySpace_iff {f : X →ₘ[μ] E} :
    f ∈ AtomicHardySpace E q μ ↔ MemAtomicHardy f q μ :=
  Iff.rfl

protected theorem memAtomicHardy (f : AtomicHardySpace E q μ) : MemAtomicHardy f q μ :=
  f.prop

theorem eAtomicNorm_lt_top (f : AtomicHardySpace E q μ) : eAtomicNorm f q μ < ∞ :=
  (AtomicHardySpace.memAtomicHardy f).eAtomicNorm_lt_top

theorem eAtomicNorm_ne_top (f : AtomicHardySpace E q μ) : eAtomicNorm f q μ ≠ ∞ :=
  (AtomicHardySpace.memAtomicHardy f).eAtomicNorm_ne_top

@[fun_prop]
protected theorem stronglyMeasurable (f : AtomicHardySpace E q μ) : StronglyMeasurable f :=
  f.val.stronglyMeasurable

@[fun_prop]
protected theorem aestronglyMeasurable (f : AtomicHardySpace E q μ) :
    AEStronglyMeasurable f μ :=
  f.val.aestronglyMeasurable

@[simp]
theorem toAtomicHardy_coeFn (f : AtomicHardySpace E q μ) (hf : MemAtomicHardy f q μ) :
    hf.toAtomicHardy f = f :=
  ext hf.coeFn_toAtomicHardy

variable (E q μ) in
theorem coeFn_zero : ⇑(0 : AtomicHardySpace E q μ) =ᵐ[μ] 0 :=
  AEEqFun.coeFn_zero

theorem coeFn_neg (f : AtomicHardySpace E q μ) : ⇑(-f) =ᵐ[μ] -f :=
  AEEqFun.coeFn_neg _

theorem coeFn_add (f g : AtomicHardySpace E q μ) : ⇑(f + g) =ᵐ[μ] f + g :=
  AEEqFun.coeFn_add _ _

theorem coeFn_sub (f g : AtomicHardySpace E q μ) : ⇑(f - g) =ᵐ[μ] f - g :=
  AEEqFun.coeFn_sub _ _

/-! ### The norm -/

instance instNorm : Norm (AtomicHardySpace E q μ) where
  norm f := (eAtomicNorm f q μ).toReal

theorem norm_def (f : AtomicHardySpace E q μ) : ‖f‖ = (eAtomicNorm f q μ).toReal :=
  (rfl)

theorem ofReal_norm (f : AtomicHardySpace E q μ) :
    ENNReal.ofReal ‖f‖ = eAtomicNorm f q μ := by
  rw [norm_def, ENNReal.ofReal_toReal (eAtomicNorm_ne_top f)]

@[simp]
theorem norm_toAtomicHardy {f : X → E} (hf : MemAtomicHardy f q μ) :
    ‖hf.toAtomicHardy f‖ = (eAtomicNorm f q μ).toReal := by
  rw [norm_def, eAtomicNorm_congr_ae hf.coeFn_toAtomicHardy]

theorem norm_sub_eq (f g : AtomicHardySpace E q μ) :
    ‖f - g‖ = (eAtomicNorm (⇑f - ⇑g) q μ).toReal := by
  rw [norm_def, eAtomicNorm_congr_ae (coeFn_sub f g)]

/-- For `1 ≤ q`, the atomic norm makes `AtomicHardySpace E q μ` a normed additive group. -/
instance instNormedAddCommGroup [OpensMeasurableSpace X] [hq : Fact (1 ≤ q)] :
    NormedAddCommGroup (AtomicHardySpace E q μ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := (‖·‖ : AtomicHardySpace E q μ → ℝ)
      map_zero' := by
        rw [norm_def, eAtomicNorm_congr_ae (coeFn_zero E q μ), eAtomicNorm_zero,
          ENNReal.toReal_zero]
      neg' f := by
        rw [norm_def, norm_def, eAtomicNorm_congr_ae (coeFn_neg f), eAtomicNorm_neg]
      add_le' f g := by
        rw [norm_def, norm_def, norm_def, eAtomicNorm_congr_ae (coeFn_add f g),
          ← ENNReal.toReal_add (eAtomicNorm_ne_top f) (eAtomicNorm_ne_top g)]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨eAtomicNorm_ne_top f, eAtomicNorm_ne_top g⟩)
          (eAtomicNorm_add_le _ _)
      eq_zero_of_map_eq_zero' f hf := by
        refine ext <| .trans ?_ (coeFn_zero E q μ).symm
        exact (eAtomicNorm_eq_zero_iff hq.out).1 <|
          (ENNReal.toReal_eq_zero_iff _).1 hf |>.resolve_right (eAtomicNorm_ne_top f) }

/-! ### Scalar multiplication -/

section SMul

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
  [SMulCommClass ℝ 𝕜 E]

theorem const_smul_mem (c : 𝕜) (f : AtomicHardySpace E q μ) :
    c • (f : X →ₘ[μ] E) ∈ AtomicHardySpace E q μ := by
  rw [mem_atomicHardySpace_iff]
  exact ((AtomicHardySpace.memAtomicHardy f).smul c).congr_ae (AEEqFun.coeFn_smul _ _).symm

instance instSMul : SMul 𝕜 (AtomicHardySpace E q μ) where
  smul c f := ⟨c • (f : X →ₘ[μ] E), const_smul_mem c f⟩

theorem coeFn_smul (c : 𝕜) (f : AtomicHardySpace E q μ) : ⇑(c • f) =ᵐ[μ] c • ⇑f :=
  AEEqFun.coeFn_smul _ _

@[simp]
theorem coe_smul (c : 𝕜) (f : AtomicHardySpace E q μ) :
    ((c • f : AtomicHardySpace E q μ) : X →ₘ[μ] E) = c • (f : X →ₘ[μ] E) :=
  rfl

instance instModule : Module 𝕜 (AtomicHardySpace E q μ) :=
  Function.Injective.module 𝕜 (AtomicHardySpace E q μ).subtype Subtype.val_injective coe_smul

instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [OpensMeasurableSpace X] [hq : Fact (1 ≤ q)] :
    NormedSpace 𝕜 (AtomicHardySpace E q μ) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, eAtomicNorm_congr_ae (coeFn_smul c f), eAtomicNorm_smul,
      ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]

end SMul

/-! ### Embedding into `L¹` and exponent inclusion -/

section Embeddings

variable [OpensMeasurableSpace X]

/-- The underlying `L¹` class of an element of `AtomicHardySpace E q μ`. -/
def toLp [hq : Fact (1 ≤ q)] (f : AtomicHardySpace E q μ) : Lp E 1 μ :=
  ((AtomicHardySpace.memAtomicHardy f).memLp_one hq.out).toLp f

theorem coeFn_toLp [Fact (1 ≤ q)] (f : AtomicHardySpace E q μ) :
    ⇑(toLp f) =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

theorem norm_toLp_le [hq : Fact (1 ≤ q)] (f : AtomicHardySpace E q μ) :
    ‖toLp f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, norm_def, eLpNorm_congr_ae (coeFn_toLp f)]
  exact ENNReal.toReal_mono (eAtomicNorm_ne_top f) (eLpNorm_one_le_eAtomicNorm hq.out f)

/-- The continuous linear embedding `H¹_q(X) →L[𝕜] L¹(μ; E)` of operator norm at most `1`. -/
def toLpCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    [hq : Fact (1 ≤ q)] :
    AtomicHardySpace E q μ →L[𝕜] Lp E 1 μ :=
  LinearMap.mkContinuous
    { toFun := toLp
      map_add' f g := by
        ext1
        filter_upwards [coeFn_toLp f, coeFn_toLp g, coeFn_toLp (f + g), coeFn_add f g,
          Lp.coeFn_add (toLp f) (toLp g)] with x hfx hgx hfgx hadd hlp
        rw [hfgx, hadd, Pi.add_apply, ← hfx, ← hgx, ← Pi.add_apply, ← hlp]
      map_smul' c f := by
        ext1
        filter_upwards [coeFn_toLp f, coeFn_toLp (c • f), coeFn_smul c f,
          Lp.coeFn_smul c (toLp f)] with x hfx hcfx hsm hlp
        rw [hcfx, hsm, Pi.smul_apply, ← hfx, ← Pi.smul_apply, ← hlp, RingHom.id_apply] }
    1 (fun f ↦ by simpa using norm_toLp_le f)

theorem norm_toLpCLM_le_one (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] [Fact (1 ≤ q)] :
    ‖toLpCLM (X := X) (E := E) (q := q) (μ := μ) 𝕜‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The continuous linear inclusion `H¹_{q₁}(X) →L[𝕜] H¹_{q₂}(X)` for `1 ≤ q₂ ≤ q₁`, with
operator norm at most `1`. -/
def inclusionCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    {q₁ q₂ : ℝ≥0∞} [hq₁ : Fact (1 ≤ q₁)] [hq₂ : Fact (1 ≤ q₂)] (hq : q₂ ≤ q₁) :
    AtomicHardySpace E q₁ μ →L[𝕜] AtomicHardySpace E q₂ μ :=
  LinearMap.mkContinuous
    { toFun f := ⟨(f : X →ₘ[μ] E), (AtomicHardySpace.memAtomicHardy f).mono_exponent hq⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 (fun f ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_def]
      exact ENNReal.toReal_mono (eAtomicNorm_ne_top f) (eAtomicNorm_mono_exponent hq f))

theorem norm_inclusionCLM_le_one (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hq : q₂ ≤ q₁) :
    ‖inclusionCLM (X := X) (E := E) (μ := μ) 𝕜 hq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem integral_eq_zero_of_measure_univ_eq_top [CompleteSpace E] [hq : Fact (1 ≤ q)]
    (hμ : μ Set.univ = ∞) (f : AtomicHardySpace E q μ) : ∫ x, f x ∂μ = 0 :=
  (AtomicHardySpace.memAtomicHardy f).integral_eq_zero_of_measure_univ_eq_top hq.out hμ

end Embeddings

/-! ### Completeness (Banach space structure) -/

private theorem tendsto_tail_tsum_of_summable {a : ℕ → ℝ} (ha : Summable a) :
    Tendsto (fun N ↦ ∑' n, if N ≤ n then a n else 0) atTop (𝓝 0) := by
  have h1 := ha.hasSum.tendsto_sum_nat
  have h2 : ∀ N, ∑' n, (if N ≤ n then a n else 0) =
      (∑' n, a n) - ∑ n ∈ Finset.range N, a n := by
    intro N
    have hsplit := ha.sum_add_tsum_nat_add N
    have hshift : ∑' n, (if N ≤ n then a n else 0) = ∑' k, a (k + N) := by
      refine HasSum.tsum_eq ?_
      have hcomp : HasSum (fun k ↦ a (k + N)) (∑' k, a (k + N)) :=
        (ha.comp_injective (add_left_injective N)).hasSum
      rw [← hasSum_nat_add_iff' N]
      have hzero : ∑ i ∈ Finset.range N, (if N ≤ i then a i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        simp [Nat.not_le.2 hi]
      rw [hzero, sub_zero]
      exact hcomp.congr_fun fun k ↦ by simp
    rw [hshift]
    linarith
  simp_rw [h2]
  simpa [sub_self] using (tendsto_const_nhds (x := ∑' n, a n)).sub h1

private theorem coeFn_finset_sum_toLp [OpensMeasurableSpace X] [Fact (1 ≤ q)]
    (u : ℕ → AtomicHardySpace E q μ) (N : ℕ) :
    ⇑(∑ n ∈ Finset.range N, u n) =ᵐ[μ] ⇑(∑ n ∈ Finset.range N, toLp (u n)) := by
  have h1 : ∀ M : ℕ, ⇑(∑ n ∈ Finset.range M, u n) =ᵐ[μ]
      fun x ↦ ∑ n ∈ Finset.range M, u n x := by
    intro M
    induction M with
    | zero =>
      filter_upwards [coeFn_zero E q μ] with x hx
      simpa using hx
    | succ m ih =>
      filter_upwards [coeFn_add (∑ n ∈ Finset.range m, u n) (u m), ih] with x hadd hm
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hadd, Pi.add_apply, hm]
  have h2 := Lp.coeFn_fun_finsetSum (Finset.range N) (fun n ↦ toLp (u n))
  have h3 : ∀ n, ⇑(toLp (u n)) =ᵐ[μ] ⇑(u n) := fun n ↦ coeFn_toLp (u n)
  filter_upwards [h1 N, h2, ae_all_iff.2 h3] with x hx1 hx2 hx3
  rw [hx1, hx2]
  exact Finset.sum_congr rfl fun n _ ↦ (hx3 n).symm

/-- The atomic Hardy space `H¹_q(X)` is a Banach space for `1 ≤ q ≤ ∞`. -/
instance instCompleteSpace [OpensMeasurableSpace X] [CompleteSpace E] [hq : Fact (1 ≤ q)] :
    CompleteSpace (AtomicHardySpace E q μ) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  -- Step 1: For each `n`, choose an atomic decomposition `d n` of `u n` with weight sum
  -- strictly less than `‖u n‖ + (1/2)^(n+1)`.
  have hex : ∀ n, ∃ d : AtomicDecomp (u n) q μ,
      ∑' j, (d.coeff j : ℝ≥0∞) < ENNReal.ofReal (‖u n‖ + (2 : ℝ)⁻¹ ^ (n + 1)) := by
    intro n
    have hlt : eAtomicNorm (u n) q μ < ENNReal.ofReal (‖u n‖ + (2 : ℝ)⁻¹ ^ (n + 1)) := by
      rw [← ofReal_norm (u n)]
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [norm_nonneg (u n)])).2 (by linarith)
    exact exists_atomicDecomp_lt hlt
  choose d hd using hex
  -- Step 2: Summability of the total weight `∑' n, ∑' j, (d n).coeff j`.
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) :=
    (summable_geometric_two.comp_injective (fun _ _ h ↦ Nat.succ.inj h)).congr fun n ↦ by
      simp [one_div]
  have hsum_bound : Summable (fun n : ℕ ↦ ‖u n‖ + (2 : ℝ)⁻¹ ^ (n + 1)) := hu.add hgeom
  have hrow_ne_top : ∀ n, ∑' j, ((d n).coeff j : ℝ≥0∞) ≠ ∞ :=
    fun n ↦ ((hd n).trans ENNReal.ofReal_lt_top).ne
  have htotal_lt : ∑' n, ∑' j, ((d n).coeff j : ℝ≥0∞) < ∞ := by
    have hle : ∑' n, ∑' j, ((d n).coeff j : ℝ≥0∞) ≤
        ∑' n, ENNReal.ofReal (‖u n‖ + (2 : ℝ)⁻¹ ^ (n + 1)) :=
      tsum_le_tsum fun n ↦ (hd n).le
    refine hle.trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ add_nonneg (norm_nonneg _) (by positivity)) hsum_bound]
    exact ENNReal.ofReal_lt_top
  -- Step 3: Reindex the double family via `Nat.pairEquiv : ℕ × ℕ ≃ ℕ` and form its `L¹` sum.
  let c : ℕ → ℝ≥0 := fun k ↦ (d (Nat.pairEquiv.symm k).1).coeff (Nat.pairEquiv.symm k).2
  let a : ℕ → X → E := fun k ↦ (d (Nat.pairEquiv.symm k).1).atom (Nat.pairEquiv.symm k).2
  have hc_tsum : ∑' k, (c k : ℝ≥0∞) = ∑' n, ∑' j, ((d n).coeff j : ℝ≥0∞) :=
    (Nat.pairEquiv.symm.tsum_eq (fun p : ℕ × ℕ ↦ ((d p.1).coeff p.2 : ℝ≥0∞))).trans
      (tsum_prod' (f := fun p : ℕ × ℕ ↦ ((d p.1).coeff p.2 : ℝ≥0∞)))
  have hc_lt_top : ∑' k, (c k : ℝ≥0∞) < ∞ := hc_tsum ▸ htotal_lt
  have hc_summ : Summable c := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    exact hc_lt_top.ne
  have hterm_int : ∀ k, Integrable (fun x ↦ (c k : ℝ) • a k x) μ :=
    fun k ↦ (d (Nat.pairEquiv.symm k).1).integrable_term hq.out (Nat.pairEquiv.symm k).2
  let g : ℕ → Lp E 1 μ := fun k ↦ (hterm_int k).toL1 _
  have hg_norm : ∀ k, ‖g k‖ₑ ≤ (c k : ℝ≥0∞) := fun k ↦ by
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hterm_int k).coeFn_toL1]
    exact (d (Nat.pairEquiv.symm k).1).eLpNorm_term_le hq.out (Nat.pairEquiv.symm k).2
  have hg_tsum_ne_top : ∑' k, ‖g k‖ₑ ≠ ∞ :=
    ((tsum_le_tsum hg_norm).trans_lt hc_lt_top).ne
  have hg_summ : Summable g := Summable.of_eNorm hg_tsum_ne_top
  -- Step 4: The `L¹` sum `v = ∑' k, g k` has an atomic decomposition and hence lies in `H¹_q`.
  let v : Lp E 1 μ := ∑' k, g k
  have hv_ae : ∀ᵐ x ∂μ, HasSum (fun k ↦ (c k : ℝ) • a k x) (v x) := by
    have h1 := Lp.hasSum_coeFn_tsum hg_tsum_ne_top
    have h2 : ∀ k, (g k : X → E) =ᵐ[μ] fun x ↦ (c k : ℝ) • a k x :=
      fun k ↦ (hterm_int k).coeFn_toL1
    filter_upwards [h1, ae_all_iff.2 h2] with x hx hkx
    exact hx.congr_fun fun k ↦ (hkx k).symm
  let dv : AtomicDecomp (v : X → E) q μ :=
    { coeff := c
      atom := a
      isAtom k hk := (d (Nat.pairEquiv.symm k).1).isAtom (Nat.pairEquiv.symm k).2 hk
      summable_coeff := hc_summ
      ae_hasSum := hv_ae }
  have hv_mem : MemAtomicHardy (v : X → E) q μ :=
    memAtomicHardy_iff.2 ⟨Lp.aestronglyMeasurable v, (eAtomicNorm_le dv).trans_lt hc_lt_top⟩
  let w : AtomicHardySpace E q μ := hv_mem.toAtomicHardy v
  refine ⟨w, ?_⟩
  -- Step 5: Bound the tail `‖(∑ n ∈ Finset.range N, u n) - w‖` by the tail of the double sum.
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsumm_real : Summable (fun n ↦ (∑' j, ((d n).coeff j : ℝ≥0∞)).toReal) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hsum_bound
    exact (ENNReal.toReal_le_toReal (hrow_ne_top n) ENNReal.ofReal_ne_top).2 (hd n).le
      |>.trans (ENNReal.toReal_ofReal (by positivity)).le
  have htail_tendsto := tendsto_tail_tsum_of_summable hsumm_real
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 htail_tendsto) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  -- Build an atomic decomposition of `v - ∑ n ∈ Finset.range N, u n` from the tail `N ≤ n`.
  let cN : ℕ → ℝ≥0 := fun k ↦ if N ≤ (Nat.pairEquiv.symm k).1 then c k else 0
  have hcN_le : ∀ k, cN k ≤ c k := fun k ↦ by
    dsimp only [cN]; split_ifs <;> simp
  have hcN_summ : Summable cN :=
    NNReal.summable_coe.1 <|
      Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _)
        (fun k ↦ NNReal.coe_le_coe.2 (hcN_le k)) (NNReal.summable_coe.2 hc_summ)
  let gN : ℕ → Lp E 1 μ := fun k ↦ if N ≤ (Nat.pairEquiv.symm k).1 then g k else 0
  have hgN_norm : ∀ k, ‖gN k‖ₑ ≤ (cN k : ℝ≥0∞) := fun k ↦ by
    dsimp only [gN, cN]
    split_ifs
    · exact hg_norm k
    · simp
  have hgN_tsum_ne_top : ∑' k, ‖gN k‖ₑ ≠ ∞ :=
    ((tsum_le_tsum fun k ↦ (hgN_norm k).trans (ENNReal.coe_le_coe.2 (hcN_le k))).trans_lt
      hc_lt_top).ne
  -- Compare `v - ∑ n ∈ Finset.range N, toLp (u n)` with `∑' k, gN k` in `L¹`.
  have hrow_hasSum : ∀ n : ℕ,
      HasSum (fun p : ℕ × ℕ ↦ if p.1 = n then g (Nat.pairEquiv p) else 0) (toLp (u n)) := by
    intro n
    have h1 : HasSum (fun j : ℕ ↦ g (Nat.pairEquiv (n, j))) (toLp (u n)) := by
      have hL1 := (d n).hasSum_toL1 hq.out
      have htoLp : ((d n).integrable hq.out).toL1 (u n) = toLp (u n) := by
        ext1
        exact ((d n).integrable hq.out).coeFn_toL1.trans (coeFn_toLp (u n)).symm
      rw [htoLp] at hL1
      refine hL1.congr_fun fun j ↦ ?_
      ext1
      refine ((hterm_int (Nat.pairEquiv (n, j))).coeFn_toL1.trans ?_).trans
        ((d n).integrable_term hq.out j).coeFn_toL1.symm
      dsimp only [c, a]; rw [Nat.pairEquiv.symm_apply_apply]
    have hinj : Function.Injective (fun j : ℕ ↦ (n, j)) := fun _ _ h ↦ (Prod.mk.inj h).2
    refine (hinj.hasSum_iff (f := fun p : ℕ × ℕ ↦ if p.1 = n then g (Nat.pairEquiv p) else 0)
      ?_).1 (h1.congr_fun fun j ↦ by simp)
    intro p hp
    have hne : p.1 ≠ n := fun h ↦ hp ⟨p.2, Prod.ext h.symm rfl⟩
    simp [hne]
  have hhead_hasSum : HasSum (fun p : ℕ × ℕ ↦ if p.1 < N then g (Nat.pairEquiv p) else 0)
      (∑ n ∈ Finset.range N, toLp (u n)) := by
    have hfin := hasSum_sum (s := Finset.range N) (fun n _ ↦ hrow_hasSum n)
    refine hfin.congr_fun fun p ↦ ?_
    by_cases hp : p.1 < N
    · simp [hp, Finset.mem_range.2 hp]
    · simp only [hp, ↓reduceIte]
      exact (Finset.sum_eq_zero fun n hn ↦ by
        have hne : p.1 ≠ n := fun h ↦ hp (h ▸ Finset.mem_range.1 hn)
        simp [hne]).symm
  have hpair_hasSum : HasSum (fun p : ℕ × ℕ ↦ g (Nat.pairEquiv p)) v :=
    Nat.pairEquiv.hasSum_iff.2 hg_summ.hasSum
  have htail_pair : HasSum (fun p : ℕ × ℕ ↦ if N ≤ p.1 then g (Nat.pairEquiv p) else 0)
      (v - ∑ n ∈ Finset.range N, toLp (u n)) := by
    refine (hpair_hasSum.sub hhead_hasSum).congr_fun fun p ↦ ?_
    by_cases hp : N ≤ p.1
    · have hlt : ¬ p.1 < N := Nat.not_lt.2 hp
      simp [hp, hlt]
    · have hlt : p.1 < N := Nat.lt_of_not_ge hp
      simp [hp, hlt]
  have htail_hasSum : HasSum gN (v - ∑ n ∈ Finset.range N, toLp (u n)) := by
    have h1 := Nat.pairEquiv.symm.hasSum_iff.2 htail_pair
    refine h1.congr_fun fun k ↦ ?_
    dsimp only [gN, Function.comp_apply]
    rw [Nat.pairEquiv.apply_symm_apply]
  have hgN_tsum_eq : ∑' k, gN k = v - ∑ n ∈ Finset.range N, toLp (u n) :=
    htail_hasSum.tsum_eq
  -- Build an atomic decomposition of `w - ∑ n ∈ Finset.range N, u n` with weights `cN`.
  have hsub_ae : (⇑(w - ∑ n ∈ Finset.range N, u n)) =ᵐ[μ]
      ⇑(v - ∑ n ∈ Finset.range N, toLp (u n)) := by
    filter_upwards [coeFn_sub w (∑ n ∈ Finset.range N, u n), hv_mem.coeFn_toAtomicHardy,
      Lp.coeFn_sub v (∑ n ∈ Finset.range N, toLp (u n)), coeFn_finset_sum_toLp u N]
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h4, h3, Pi.sub_apply]
  have hgN_ae : ∀ᵐ x ∂μ, HasSum (fun k ↦ (cN k : ℝ) • a k x)
      ((w - ∑ n ∈ Finset.range N, u n) x) := by
    have h1 := Lp.hasSum_coeFn_tsum hgN_tsum_ne_top
    rw [hgN_tsum_eq] at h1
    have h2 : ∀ k, (gN k : X → E) =ᵐ[μ] fun x ↦ (cN k : ℝ) • a k x := by
      intro k
      dsimp only [gN, cN]
      split_ifs
      · exact (hterm_int k).coeFn_toL1
      · filter_upwards [Lp.coeFn_zero E 1 μ] with x hx
        rw [hx]
        simp
    filter_upwards [h1, ae_all_iff.2 h2, hsub_ae] with x hx hkx hsub
    rw [hsub]
    exact hx.congr_fun fun k ↦ (hkx k).symm
  let dN : AtomicDecomp (w - ∑ n ∈ Finset.range N, u n) q μ :=
    { coeff := cN
      atom := a
      isAtom k hk := by
        have hck : c k ≠ 0 := by
          dsimp only [cN] at hk
          split_ifs at hk with h
          · exact hk
          · exact absurd rfl hk
        exact (d (Nat.pairEquiv.symm k).1).isAtom (Nat.pairEquiv.symm k).2 hck
      summable_coeff := hcN_summ
      ae_hasSum := hgN_ae }
  -- Bound `dist (∑ n ∈ Finset.range N, u n) w` by the tail of the double sum.
  have hcN_tsum : ∑' k, (cN k : ℝ≥0∞) =
      ∑' n, if N ≤ n then ∑' j, ((d n).coeff j : ℝ≥0∞) else 0 := by
    have h1 : ∑' k, (cN k : ℝ≥0∞) =
        ∑' p : ℕ × ℕ, ((if N ≤ p.1 then (d p.1).coeff p.2 else 0 : ℝ≥0) : ℝ≥0∞) :=
      Nat.pairEquiv.symm.tsum_eq
        (fun p : ℕ × ℕ ↦ ((if N ≤ p.1 then (d p.1).coeff p.2 else 0 : ℝ≥0) : ℝ≥0∞))
    rw [h1, tsum_prod'
      (f := fun p : ℕ × ℕ ↦ ((if N ≤ p.1 then (d p.1).coeff p.2 else 0 : ℝ≥0) : ℝ≥0∞))]
    congr 1; ext n
    split_ifs <;> simp
  have htail_ne_top : (∑' n, if N ≤ n then ∑' j, ((d n).coeff j : ℝ≥0∞) else 0) ≠ ∞ := by
    refine ((tsum_le_tsum fun n ↦ ?_).trans_lt htotal_lt).ne
    split_ifs
    · exact le_rfl
    · exact bot_le
  have hdist_le : dist (∑ n ∈ Finset.range N, u n) w ≤
      ∑' n, if N ≤ n then (∑' j, ((d n).coeff j : ℝ≥0∞)).toReal else 0 := by
    rw [dist_comm, dist_eq_norm, norm_def]
    have h1 : eAtomicNorm (w - ∑ n ∈ Finset.range N, u n) q μ ≤
        ∑' n, if N ≤ n then ∑' j, ((d n).coeff j : ℝ≥0∞) else 0 :=
      (eAtomicNorm_le dN).trans hcN_tsum.le
    calc (eAtomicNorm (w - ∑ n ∈ Finset.range N, u n) q μ).toReal
        ≤ (∑' n, if N ≤ n then ∑' j, ((d n).coeff j : ℝ≥0∞) else 0).toReal :=
          ENNReal.toReal_mono htail_ne_top h1
      _ = ∑' n, (if N ≤ n then ∑' j, ((d n).coeff j : ℝ≥0∞) else 0).toReal :=
          ENNReal.tsum_toReal_eq fun n ↦ by split_ifs; exacts [hrow_ne_top n, ENNReal.zero_ne_top]
      _ = ∑' n, if N ≤ n then (∑' j, ((d n).coeff j : ℝ≥0∞)).toReal else 0 := by
          congr 1; ext n; split_ifs <;> simp
  have hN_lt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n ↦ by
    split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl])] at hN_lt
  exact hdist_le.trans_lt hN_lt

end AtomicHardySpace

end TauCeti
