/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.DenseSpan

/-!
# Coordinate evaluation and finite families of operators in sequence-valued `Lᵖ`

Evaluation at any coordinate preserves membership in `Lᵖ` (`MeasureTheory.MemLp.eval_lp`).

For a finite set `s` of indices and continuous linear maps `Tⱼ : E → Lᵖ(μ, Fⱼ)`,
`MeasureTheory.Lp.lpPi q s T` is the operator `f ↦ (Tⱼ f)_{j ∈ s}` into `Lᵖ(μ, ℓ^q(F))`, placing
`Tⱼ f` in coordinate `j` and `0` in the coordinates outside `s`
(`MeasureTheory.Lp.lpPi_apply`). Almost everywhere it is
`x ↦ ∑_{j ∈ s} lp.single q j (Tⱼ f x)` (`MeasureTheory.Lp.coeFn_lpPi`). Evaluating coordinate
`j` gives `Tⱼ` for `j ∈ s` and `0` otherwise (`MeasureTheory.Lp.evalCLM_compLpL_comp_lpPi`);
applied to `f`, this is `MeasureTheory.Lp.evalCLM_compLp_lpPi` and
`MeasureTheory.Lp.evalCLM_compLp_lpPi_of_notMem`. For `p = q = 2` between Hilbert spaces, the
adjoint of `lpPi 2 s T` is `(gⱼ) ↦ ∑_{j ∈ s} Tⱼ† gⱼ` (`MeasureTheory.Lp.adjoint_lpPi`).

For finite exponents, single-coordinate functions span a dense subspace even for varying
fibres (`MeasureTheory.Lp.topologicalClosure_iSup_range_compLpL_single_eq_top`). For a constant
fibre this gives `MeasureTheory.Lp.denseRange_lsum_compLpL_single`. In an unconditional expansion,
coordinate evaluation recovers each summand
(`HasSum.evalCLM_compLp_single`).

A typical use is a vector-valued square function: with `q = 2` and blocks `Tⱼ`, the norm of
`lpPi 2 s T f` at `x` is `(∑_{j ∈ s} ‖Tⱼ f x‖²)^{1/2}` for `μ`-almost every `x`, so the `Lᵖ` norm
of this square function is the norm of `lpPi 2 s T f`
(`MeasureTheory.Lp.eLpNorm_sum_enorm_sq_rpow_eq_enorm_lpPi`).
-/
public section

open scoped ENNReal

/-- Evaluation at a coordinate preserves `MemLp` for sequence-valued functions. -/
theorem MeasureTheory.MemLp.eval_lp {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : α → lp E p} (hF : MemLp F q μ) (i : ι) : MemLp (fun t ↦ F t i) q μ :=
  (lp.lipschitzWith_one_eval (E := E) p i).comp_memLp (by simp) hF

namespace MeasureTheory.Lp

variable {α 𝕜 ι E : Type*} {F : ι → Type*} {m : MeasurableSpace α} {μ : Measure α}
  {p : ℝ≥0∞} [NontriviallyNormedField 𝕜] [TopologicalSpace E] [AddCommMonoid E] [Module 𝕜 E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)] [Fact (1 ≤ p)] [DecidableEq ι]

variable (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The operator `f ↦ (Tⱼ f)_{j ∈ s}` from `E` to `Lᵖ(μ, ℓ^q(F))` built from operators
`Tⱼ : E → Lᵖ(μ, Fⱼ)`; the coordinates outside `s` vanish. -/
noncomputable def lpPi (s : Finset ι) (T : ∀ j, E →L[𝕜] Lp (F j) p μ) :
    E →L[𝕜] Lp (lp F q) p μ :=
  ∑ j ∈ s, (lp.singleContinuousLinearMap 𝕜 F q j).compLpL p μ ∘L T j

/-- `lpPi q s T f` is the sum over `j ∈ s` of `Tⱼ f` placed in coordinate `j`. -/
theorem lpPi_apply (s : Finset ι) (T : ∀ j, E →L[𝕜] Lp (F j) p μ) (f : E) :
    lpPi q s T f = ∑ j ∈ s, (lp.singleContinuousLinearMap 𝕜 F q j).compLpL p μ (T j f) := by
  simp [lpPi]

omit [Fact (1 ≤ p)] in
/-- A finite sum of single-coordinate functions is represented almost everywhere by the
pointwise sum, for every outer exponent. -/
theorem coeFn_sum_compLp_single (s : Finset ι) (x : ∀ i, Lp (F i) p μ) :
    ⇑(∑ i ∈ s, (lp.singleContinuousLinearMap 𝕜 F q i).compLp (x i)) =ᵐ[μ]
      fun a ↦ ∑ i ∈ s, lp.single q i (x i a) := by
  let S := lp.singleContinuousLinearMap 𝕜 F q
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i ↦ (S i).compLp (x i)),
    (Filter.eventually_all_finset s).2 (fun i _ ↦ (S i).coeFn_compLp (x i))] with a ha hi
  rw [ha, Finset.sum_congr rfl hi]
  simp only [S, lp.singleContinuousLinearMap_apply]

/-- Almost everywhere, `lpPi q s T f` is `x ↦ ∑_{j ∈ s} lp.single q j (Tⱼ f x)`. -/
theorem coeFn_lpPi (s : Finset ι) (T : ∀ j, E →L[𝕜] Lp (F j) p μ) (f : E) :
    lpPi q s T f =ᵐ[μ] fun x ↦ ∑ j ∈ s, lp.single q j (T j f x) := by
  rw [lpPi_apply]
  exact coeFn_sum_compLp_single (𝕜 := 𝕜) (F := F) q s (fun j ↦ T j f)

/-- **Square functions as `ℓ²`-valued norms.** The `Lᵖ` seminorm of the square function
`x ↦ (∑_{j ∈ s} ‖Tⱼ f x‖²)^{1/2}` is the norm of `lpPi 2 s T f` in `Lᵖ(μ, ℓ²(F))`. -/
theorem eLpNorm_sum_enorm_sq_rpow_eq_enorm_lpPi (s : Finset ι) (T : ∀ j, E →L[𝕜] Lp (F j) p μ)
    (f : E) :
    eLpNorm (fun x ↦ (∑ j ∈ s, ‖T j f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p μ = ‖lpPi 2 s T f‖ₑ := by
  rw [Lp.eNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [coeFn_lpPi 2 s T f] with x hx
  rw [hx, lp.enorm_sum_single]

/-- Coordinate `j` of `lpPi q s T` is `Tⱼ` if `j ∈ s` and zero otherwise. -/
@[simp]
theorem evalCLM_compLpL_comp_lpPi (s : Finset ι) (T : ∀ j, E →L[𝕜] Lp (F j) p μ) (j : ι) :
    (lp.evalCLM 𝕜 F q j).compLpL p μ ∘L lpPi q s T = if j ∈ s then T j else 0 := by
  ext f : 1
  apply Lp.ext
  filter_upwards [(lp.evalCLM 𝕜 F q j).coeFn_compLpL (lpPi q s T f), coeFn_lpPi q s T f,
    Lp.coeFn_zero (F j) p μ] with x h₁ h₂ h₃
  rw [ContinuousLinearMap.comp_apply, h₁, h₂, lp.evalCLM_apply, FunLike.coe_sum, Finset.sum_apply]
  split_ifs with hj
  · simp [hj]
  · rw [_root_.zero_apply, h₃, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [lp.single_apply_ne]
      rintro rfl
      exact hj hi

/-- Coordinate `j ∈ s` of `lpPi q s T f` is `Tⱼ f`. -/
@[simp]
theorem evalCLM_compLp_lpPi {s : Finset ι} (T : ∀ j, E →L[𝕜] Lp (F j) p μ) {j : ι}
    (hj : j ∈ s) (f : E) :
    (lp.evalCLM 𝕜 F q j).compLp (lpPi q s T f) = T j f := by
  change ((lp.evalCLM 𝕜 F q j).compLpL p μ ∘L lpPi q s T) f = T j f
  rw [evalCLM_compLpL_comp_lpPi]
  simp [hj]

/-- Coordinate `j ∉ s` of `lpPi q s T f` is zero. -/
@[simp]
theorem evalCLM_compLp_lpPi_of_notMem {s : Finset ι} (T : ∀ j, E →L[𝕜] Lp (F j) p μ) {j : ι}
    (hj : j ∉ s) (f : E) :
    (lp.evalCLM 𝕜 F q j).compLp (lpPi q s T f) = 0 := by
  change ((lp.evalCLM 𝕜 F q j).compLpL p μ ∘L lpPi q s T) f = 0
  rw [evalCLM_compLpL_comp_lpPi]
  simp [hj]

end MeasureTheory.Lp

namespace MeasureTheory.Lp

open scoped InnerProductSpace

variable {α 𝕜 ι E : Type*} {F : ι → Type*} {m : MeasurableSpace α} {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)] [∀ i, CompleteSpace (F i)]
  [DecidableEq ι]

/-- The adjoint of `lpPi 2 s T` is `(gⱼ) ↦ ∑_{j ∈ s} Tⱼ† gⱼ`. -/
theorem adjoint_lpPi (s : Finset ι) (T : ∀ j, E →L[𝕜] Lp (F j) 2 μ) :
    ContinuousLinearMap.adjoint (lpPi 2 s T) =
      ∑ j ∈ s, ContinuousLinearMap.adjoint (T j) ∘L (lp.evalCLM 𝕜 F 2 j).compLpL 2 μ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g f ↦ ?_).symm
  simp only [lpPi_apply, sum_apply, ContinuousLinearMap.comp_apply,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_evalCLM_compLpL]

end MeasureTheory.Lp

namespace MeasureTheory.Lp

variable {α 𝕜 ι E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [DecidableEq ι]

/-- For finite exponents, the single-coordinate subspaces span a dense subspace of
`Lᵖ(μ; ℓ^q(F))`, even when the fibres vary with the index. -/
theorem topologicalClosure_iSup_range_compLpL_single_eq_top {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)] (hp : p ≠ ∞) (hq : q ≠ ∞) :
    (⨆ i, LinearMap.range ((lp.singleContinuousLinearMap 𝕜 F q i).compLpL p μ).toLinearMap
      ).topologicalClosure = ⊤ := by
  let D := {c : lp F q | ∃ i v, lp.single q i v = c}
  have hD : (Submodule.span 𝕜 D).topologicalClosure = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun c ↦ ?_
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine mem_closure_of_tendsto (lp.hasSum_single hq c) (.of_forall fun s ↦ ?_)
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, c i, rfl⟩
  refine eq_top_of_forall_indicatorConstLp_mem hp hD (Submodule.isClosed_topologicalClosure _) ?_
  rintro s hs hμs _ ⟨i, v, rfl⟩
  refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ?_)
  exact ⟨indicatorConstLp p hs hμs v, by simp [ContinuousLinearMap.compLp_indicatorConstLp]⟩

/-- For finite exponents, finite sums of single-coordinate functions are dense in
`Lᵖ(μ; ℓ^q(ι; E))`. Neither the measure nor the index set needs a countability hypothesis. -/
theorem denseRange_lsum_compLpL_single (hp : p ≠ ∞) (hq : q ≠ ∞) :
    DenseRange (Finsupp.lsum 𝕜 fun i : ι ↦
      ((lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ E) q i).compLpL p μ).toLinearMap) := by
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top]
  refine top_unique ?_
  rw [← topologicalClosure_iSup_range_compLpL_single_eq_top (F := fun _ : ι ↦ E)
    (𝕜 := 𝕜) (μ := μ) hp hq]
  refine Submodule.topologicalClosure_mono (iSup_le fun i ↦ ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨Finsupp.single i x, Finsupp.lsum_single 𝕜 _ i x⟩

/-- An unconditional sum of single-coordinate functions recovers its summands by evaluation
in `Lᵖ`. This implication also holds at either infinite exponent. -/
theorem _root_.HasSum.evalCLM_compLp_single {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace 𝕜 (F i)] {x : ∀ i, Lp (F i) p μ} {f : Lp (lp F q) p μ}
    (h : HasSum (fun i ↦ (lp.singleContinuousLinearMap 𝕜 F q i).compLp (x i)) f) (j : ι) :
    (lp.evalCLM 𝕜 F q j).compLp f = x j := by
  have hj := h.mapL ((lp.evalCLM 𝕜 F q j).compLpL p μ)
  refine hj.unique ((hasSum_ite_eq j (x j)).congr_fun fun i ↦ ?_)
  rw [ContinuousLinearMap.compLpL_apply, ContinuousLinearMap.compLp_compLp]
  by_cases hij : i = j
  · subst i
    simp [ContinuousLinearMap.id_compLp]
  · have hz : (lp.evalCLM 𝕜 F q j).comp (lp.singleContinuousLinearMap 𝕜 F q i) = 0 := by
      ext v
      simp [Ne.symm hij]
    simp [hz, hij, ContinuousLinearMap.zero_compLp]

end MeasureTheory.Lp
