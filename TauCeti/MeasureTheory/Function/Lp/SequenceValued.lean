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
import TauCeti.Analysis.Normed.Operator.RangeClosure
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Indicator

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

For finite exponents, finite sums of single-coordinate functions are dense
(`MeasureTheory.Lp.denseRange_lsum_compLpL_single`). In an unconditional expansion,
coordinate evaluation recovers each summand
(`HasSum.evalCLM_compLp_single`).

A typical use is a vector-valued square function: with `q = 2` and blocks `Tⱼ`, the norm of
`lpPi 2 s T f` at `x` is `(∑_{j ∈ s} ‖Tⱼ f x‖²)^{1/2}` for `μ`-almost every `x`.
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

/-- Almost everywhere, `lpPi q s T f` is `x ↦ ∑_{j ∈ s} lp.single q j (Tⱼ f x)`. -/
theorem coeFn_lpPi (s : Finset ι) (T : ∀ j, E →L[𝕜] Lp (F j) p μ) (f : E) :
    lpPi q s T f =ᵐ[μ] fun x ↦ ∑ j ∈ s, lp.single q j (T j f x) := by
  have hj : ∀ j ∈ s, ∀ᵐ x ∂μ,
      (lp.singleContinuousLinearMap 𝕜 F q j).compLpL p μ (T j f) x =
        lp.single q j (T j f x) := fun j _ ↦
    (lp.singleContinuousLinearMap 𝕜 F q j).coeFn_compLpL (T j f)
  filter_upwards [Lp.coeFn_fun_finsetSum s fun j ↦
    (lp.singleContinuousLinearMap 𝕜 F q j).compLpL p μ (T j f),
    (Filter.eventually_all_finset s).2 hj] with x hx hjx
  rw [lpPi_apply, hx]
  exact Finset.sum_congr rfl hjx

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

/-- For finite exponents, finite sums of single-coordinate functions are dense in
`Lᵖ(μ; ℓ^q(ι; E))`. Neither the measure nor the index set needs a countability hypothesis. -/
theorem denseRange_lsum_compLpL_single (hp : p ≠ ∞) (hq : q ≠ ∞) :
    DenseRange (Finsupp.lsum 𝕜 fun i : ι ↦
      ((lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ E) q i).compLpL p μ).toLinearMap) := by
  let S (i : ι) := ((lp.singleContinuousLinearMap 𝕜 (fun _ : ι ↦ E) q i).compLpL p μ).toLinearMap
  let R := Finsupp.lsum 𝕜 S
  intro f
  rw [← R.mem_rangeClosure_iff]
  induction f using Lp.induction hp with
  | indicatorConst c hs hμs =>
    rw [Lp.simpleFunc.coe_indicatorConst]
    have h := (lp.hasSum_single hq c).mapL (TauCeti.indicatorConstLpL 𝕜 p hs hμs.ne)
    rw [TauCeti.indicatorConstLpL_apply] at h
    refine R.isClosed_rangeClosure.mem_of_tendsto h (.of_forall fun s ↦ ?_)
    refine R.rangeClosure.sum_mem fun i _ ↦ ?_
    simpa only [R, S, Finsupp.lsum_single, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.compLpL_apply, ContinuousLinearMap.compLp_indicatorConstLp,
      lp.singleContinuousLinearMap_apply, TauCeti.indicatorConstLpL_apply] using
      R.apply_mem_rangeClosure (Finsupp.single i (indicatorConstLp p hs hμs.ne (c i)))
  | add _ _ _ hf hg => exact R.rangeClosure.add_mem hf hg
  | isClosed => exact R.isClosed_rangeClosure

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
