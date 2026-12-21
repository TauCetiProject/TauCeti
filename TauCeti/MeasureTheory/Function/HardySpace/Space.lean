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
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {q : ℝ≥0∞} {μ : Measure X}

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

theorem _root_.TauCeti.MemAtomicHardy.toAtomicHardy_eq_toAtomicHardy_iff
    {f g : X → E} {hf : MemAtomicHardy f q μ} {hg : MemAtomicHardy g q μ} :
    hf.toAtomicHardy f = hg.toAtomicHardy g ↔ f =ᵐ[μ] g :=
  ⟨fun h ↦ hf.coeFn_toAtomicHardy.symm.trans (by rw [h]; exact hg.coeFn_toAtomicHardy),
    fun h ↦ ext (hf.coeFn_toAtomicHardy.trans (h.trans hg.coeFn_toAtomicHardy.symm))⟩

@[simp]
theorem _root_.TauCeti.MemAtomicHardy.toAtomicHardy_zero :
    (MemAtomicHardy.zero (X := X) (E := E) (q := q) (μ := μ)).toAtomicHardy 0 = 0 :=
  ext (MemAtomicHardy.zero.coeFn_toAtomicHardy.trans (coeFn_zero E q μ).symm)

theorem _root_.TauCeti.MemAtomicHardy.toAtomicHardy_add
    {f g : X → E} (hf : MemAtomicHardy f q μ) (hg : MemAtomicHardy g q μ) :
    (hf.add hg).toAtomicHardy (f + g) = hf.toAtomicHardy f + hg.toAtomicHardy g :=
  ext <| (hf.add hg).coeFn_toAtomicHardy.trans <|
    (hf.coeFn_toAtomicHardy.add hg.coeFn_toAtomicHardy).symm.trans (coeFn_add _ _).symm

theorem _root_.TauCeti.MemAtomicHardy.toAtomicHardy_neg
    {f : X → E} (hf : MemAtomicHardy f q μ) :
    hf.neg.toAtomicHardy (-f) = -hf.toAtomicHardy f :=
  ext <| hf.neg.coeFn_toAtomicHardy.trans <|
    hf.coeFn_toAtomicHardy.neg.symm.trans (coeFn_neg _).symm

theorem _root_.TauCeti.MemAtomicHardy.toAtomicHardy_sub
    {f g : X → E} (hf : MemAtomicHardy f q μ) (hg : MemAtomicHardy g q μ) :
    (hf.sub hg).toAtomicHardy (f - g) = hf.toAtomicHardy f - hg.toAtomicHardy g :=
  ext <| (hf.sub hg).coeFn_toAtomicHardy.trans <|
    (hf.coeFn_toAtomicHardy.sub hg.coeFn_toAtomicHardy).symm.trans (coeFn_sub _ _).symm

/-! ### The norm -/

instance instNorm : Norm (AtomicHardySpace E q μ) where
  norm f := (eAtomicNorm f q μ).toReal

theorem norm_def (f : AtomicHardySpace E q μ) : ‖f‖ = (eAtomicNorm f q μ).toReal :=
  (rfl)

theorem ofReal_norm_eq_eAtomicNorm (f : AtomicHardySpace E q μ) :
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

theorem _root_.TauCeti.MemAtomicHardy.toAtomicHardy_smul
    {f : X → E} (c : 𝕜) (hf : MemAtomicHardy f q μ) :
    (hf.smul c).toAtomicHardy (c • f) = c • hf.toAtomicHardy f :=
  ext <| (hf.smul c).coeFn_toAtomicHardy.trans <|
    (hf.coeFn_toAtomicHardy.const_smul c).symm.trans (coeFn_smul c _).symm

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

@[simp]
theorem toLpCLM_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] [Fact (1 ≤ q)] (f : AtomicHardySpace E q μ) :
    toLpCLM 𝕜 f = toLp f := by rfl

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

@[simp]
theorem coe_inclusionCLM_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₂ ≤ q₁)
    (f : AtomicHardySpace E q₁ μ) :
    ((inclusionCLM 𝕜 hq f : AtomicHardySpace E q₂ μ) : X →ₘ[μ] E) = f := by rfl

theorem coeFn_inclusionCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] (hq : q₂ ≤ q₁)
    (f : AtomicHardySpace E q₁ μ) :
    ⇑(inclusionCLM 𝕜 hq f) =ᵐ[μ] f :=
  Filter.EventuallyEq.rfl

theorem norm_inclusionCLM_le_one (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    (hq : q₂ ≤ q₁) :
    ‖inclusionCLM (X := X) (E := E) (μ := μ) 𝕜 hq‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem integral_eq_zero_of_measure_univ_eq_top [hq : Fact (1 ≤ q)]
    (hμ : μ Set.univ = ∞) (f : AtomicHardySpace E q μ) : ∫ x, f x ∂μ = 0 :=
  (AtomicHardySpace.memAtomicHardy f).integral_eq_zero_of_measure_univ_eq_top hq.out hμ

end Embeddings

/-! ### Completeness (Banach space structure) -/

private theorem coeFn_finset_sum_toLp [OpensMeasurableSpace X] [Fact (1 ≤ q)]
    (u : ℕ → AtomicHardySpace E q μ) (N : ℕ) :
    ⇑(∑ n ∈ Finset.range N, u n) =ᵐ[μ] ⇑(∑ n ∈ Finset.range N, toLp (u n)) := by
  have h1 : ⇑(∑ n ∈ Finset.range N, u n) =ᵐ[μ] fun x ↦ ∑ n ∈ Finset.range N, u n x := by
    -- Unfold the CoeFun coercion through the AddSubgroup subtype to `X →ₘ[μ] E`.
    change ⇑((∑ n ∈ Finset.range N, u n : AtomicHardySpace E q μ) : X →ₘ[μ] E) =ᵐ[μ] _
    rw [AddSubmonoidClass.coe_finsetSum]
    exact AEEqFun.coeFn_fun_finsetSum (Finset.range N) (fun n ↦ (u n : X →ₘ[μ] E))
  have h2 := Lp.coeFn_fun_finsetSum (Finset.range N) (fun n ↦ toLp (u n))
  filter_upwards [h1, h2, ae_all_iff.2 fun n ↦ coeFn_toLp (u n)] with x hx1 hx2 hx3
  rw [hx1, hx2]
  exact Finset.sum_congr rfl fun n _ ↦ (hx3 n).symm

/-- Reindexing a doubly-indexed sequence of atomic decompositions with finite total weight into a
single atomic decomposition of the `L¹` sum `∑' n, toLp (u n)`. -/
private theorem exists_atomicDecomp_tsum [OpensMeasurableSpace X] [hq : Fact (1 ≤ q)]
    (u : ℕ → AtomicHardySpace E q μ) (d : ∀ n, AtomicDecomp (u n) q μ)
    (htotal : ∑' n, ∑' j, ((d n).coeff j : ℝ≥0∞) < ∞) :
    Summable (fun n ↦ toLp (u n)) ∧
      ∃ D : AtomicDecomp (⇑(∑' n, toLp (u n))) q μ,
        ∑' k, (D.coeff k : ℝ≥0∞) = ∑' n, ∑' j, ((d n).coeff j : ℝ≥0∞) := by
  let c : ℕ → ℝ≥0 := fun k ↦ (d (Nat.pairEquiv.symm k).1).coeff (Nat.pairEquiv.symm k).2
  let a : ℕ → X → E := fun k ↦ (d (Nat.pairEquiv.symm k).1).atom (Nat.pairEquiv.symm k).2
  have hc_tsum : ∑' k, (c k : ℝ≥0∞) = ∑' n, ∑' j, ((d n).coeff j : ℝ≥0∞) :=
    (Nat.pairEquiv.symm.tsum_eq (fun p : ℕ × ℕ ↦ ((d p.1).coeff p.2 : ℝ≥0∞))).trans
      (tsum_prod' (f := fun p : ℕ × ℕ ↦ ((d p.1).coeff p.2 : ℝ≥0∞)))
  have hc_summ : Summable c := (ENNReal.tsum_coe_ne_top_iff_summable).1 (hc_tsum ▸ htotal).ne
  have hterm_int : ∀ k, Integrable (fun x ↦ (c k : ℝ) • a k x) μ :=
    fun k ↦ (d (Nat.pairEquiv.symm k).1).integrable_term hq.out (Nat.pairEquiv.symm k).2
  let g : ℕ → Lp E 1 μ := fun k ↦ (hterm_int k).toL1 _
  have hg_tsum_ne_top : ∑' k, ‖g k‖ₑ ≠ ∞ := by
    refine ((tsum_le_tsum fun k ↦ ?_).trans_lt (hc_tsum ▸ htotal)).ne
    rw [Lp.eNorm_def, eLpNorm_congr_ae (hterm_int k).coeFn_toL1]
    exact (d (Nat.pairEquiv.symm k).1).eLpNorm_term_le hq.out (Nat.pairEquiv.symm k).2
  have hg_summ : Summable g := Summable.of_eNorm hg_tsum_ne_top
  have hp_summ : Summable (fun p : ℕ × ℕ ↦ g (Nat.pairEquiv p)) :=
    Nat.pairEquiv.summable_iff.2 hg_summ
  have hrow : ∀ n, HasSum (fun j ↦ g (Nat.pairEquiv (n, j))) (toLp (u n)) := fun n ↦ by
    have hL1 := (d n).hasSum_toL1 hq.out
    have htoLp : ((d n).integrable hq.out).toL1 (u n) = toLp (u n) := by
      ext1; exact ((d n).integrable hq.out).coeFn_toL1.trans (coeFn_toLp (u n)).symm
    rw [htoLp] at hL1
    refine hL1.congr_fun fun j ↦ ?_
    ext1
    refine ((hterm_int (Nat.pairEquiv (n, j))).coeFn_toL1.trans ?_).trans
      ((d n).integrable_term hq.out j).coeFn_toL1.symm
    dsimp only [c, a]; rw [Nat.pairEquiv.symm_apply_apply]
  have hv_hasSum : HasSum (fun n ↦ toLp (u n)) (∑' k, g k) := by
    rw [← Nat.pairEquiv.tsum_eq g]
    exact hp_summ.hasSum.prod_fiberwise hrow
  refine ⟨hv_hasSum.summable, ⟨c, a,
    fun k hk ↦ (d (Nat.pairEquiv.symm k).1).isHardyAtom (Nat.pairEquiv.symm k).2 hk,
    fun k hk ↦ (d (Nat.pairEquiv.symm k).1).atom_eq_zero (Nat.pairEquiv.symm k).2 hk,
    hc_summ, ?_⟩, hc_tsum⟩
  rw [hv_hasSum.tsum_eq]
  filter_upwards [Lp.hasSum_coeFn_tsum hg_tsum_ne_top,
    ae_all_iff.2 fun k ↦ (hterm_int k).coeFn_toL1] with x hx hkx
  exact hx.congr_fun fun k ↦ (hkx k).symm

/-- The atomic Hardy space `H¹_q(X)` is a Banach space for `1 ≤ q ≤ ∞`. -/
instance instCompleteSpace [OpensMeasurableSpace X] [hq : Fact (1 ≤ q)] :
    CompleteSpace (AtomicHardySpace E q μ) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  have hex : ∀ n, ∃ d : AtomicDecomp (u n) q μ,
      ∑' j, (d.coeff j : ℝ≥0∞) < ENNReal.ofReal (‖u n‖ + (2 : ℝ)⁻¹ ^ (n + 1)) := fun n ↦
    exists_atomicDecomp_lt <| by
      rw [← ofReal_norm_eq_eAtomicNorm (u n)]
      have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [norm_nonneg (u n)])).2 (by linarith)
  choose d hd using hex
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) :=
    (summable_geometric_two.comp_injective Nat.succ_injective).congr fun n ↦ by simp [one_div]
  have hsum_bound : Summable (fun n : ℕ ↦ ‖u n‖ + (2 : ℝ)⁻¹ ^ (n + 1)) := hu.add hgeom
  have hrow_ne_top : ∀ n, ∑' j, ((d n).coeff j : ℝ≥0∞) ≠ ∞ :=
    fun n ↦ ((hd n).trans ENNReal.ofReal_lt_top).ne
  have htotal_lt : ∑' n, ∑' j, ((d n).coeff j : ℝ≥0∞) < ∞ :=
    (tsum_le_tsum fun n ↦ (hd n).le).trans_lt <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ add_nonneg (norm_nonneg _) (by positivity)) hsum_bound]
      exact ENNReal.ofReal_lt_top
  obtain ⟨hu_toLp, dv, hdv⟩ := exists_atomicDecomp_tsum u d htotal_lt
  let v : Lp E 1 μ := ∑' n, toLp (u n)
  have hv_mem : MemAtomicHardy (v : X → E) q μ :=
    memAtomicHardy_iff.2 ⟨Lp.aestronglyMeasurable v, (eAtomicNorm_le dv).trans_lt (hdv ▸ htotal_lt)⟩
  let w : AtomicHardySpace E q μ := hv_mem.toAtomicHardy v
  refine ⟨w, ?_⟩
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ ?_)
    (_root_.tendsto_sum_nat_add (fun n ↦ (∑' j, ((d n).coeff j : ℝ≥0∞)).toReal))
  have htail_lt : ∑' n, ∑' j, ((d (n + N)).coeff j : ℝ≥0∞) < ∞ := by
    have hle : ∑' n, ∑' j, ((d (n + N)).coeff j : ℝ≥0∞) ≤ ∑' n, ∑' j, ((d n).coeff j : ℝ≥0∞) :=
      tsum_comp_le_tsum_of_injective (add_left_injective N) (fun n ↦ ∑' j, ((d n).coeff j : ℝ≥0∞))
    exact hle.trans_lt htotal_lt
  obtain ⟨_, dN, hdN⟩ := exists_atomicDecomp_tsum (fun n ↦ u (n + N)) (fun n ↦ d (n + N)) htail_lt
  have htail_eq : ∑' n, toLp (u (n + N)) = v - ∑ n ∈ Finset.range N, toLp (u n) :=
    eq_sub_of_add_eq' (hu_toLp.sum_add_tsum_nat_add N)
  have hsub_ae : (⇑(w - ∑ n ∈ Finset.range N, u n)) =ᵐ[μ] ⇑(∑' n, toLp (u (n + N))) := by
    rw [htail_eq]
    filter_upwards [coeFn_sub w (∑ n ∈ Finset.range N, u n), hv_mem.coeFn_toAtomicHardy,
      Lp.coeFn_sub v (∑ n ∈ Finset.range N, toLp (u n)), coeFn_finset_sum_toLp u N]
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h4, h3, Pi.sub_apply]
  rw [dist_comm, dist_eq_norm, norm_def, eAtomicNorm_congr_ae hsub_ae]
  exact (ENNReal.toReal_mono htail_lt.ne ((eAtomicNorm_le dN).trans hdN.le)).trans_eq
    (ENNReal.tsum_toReal_eq fun n ↦ hrow_ne_top (n + N))

end AtomicHardySpace

end TauCeti
