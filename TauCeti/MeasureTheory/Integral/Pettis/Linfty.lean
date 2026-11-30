/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.DoubleDual
public import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
public import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Function.Holder

/-!
# Pettis integrals against essentially bounded multipliers

Let `X` be a normed space over `𝕜 = ℝ` or `ℂ` and let `f : S → X` have integrable scalar tests:
`s ↦ x' (f s)` is integrable for every `x' ∈ X*`. The closed graph theorem makes
`T_f : X* → L¹(μ)`, `x' ↦ [x' ∘ f]`, a bounded operator (`TauCeti.scalarEvalLp`). Every
`g ∈ L∞(μ)` defines the bounded integration functional `h ↦ ∫ g h` on `L¹(μ)`, and its transpose
under `T_f` is the bidual functional

`x' ↦ ∫ s, g s * x' (f s) ∂μ`,

recorded as `TauCeti.dunfordLinftyCLM f hf : L∞(μ) →L[𝕜] X**`. Only the integration map from
`L∞(μ)` to the dual of `L¹(μ)` is used, not its injectivity or surjectivity, so the measure is
arbitrary.

The function `f` is Pettis integrable when, for every measurable set `A`, the Dunford set
integral `x' ↦ ∫ s in A, x' (f s) ∂μ` is represented by a vector of `X`. These are the values of
`dunfordLinftyCLM f hf` at the indicators `𝟙_A`. For complete `X` this file proves the adjoint
characterization of Pettis integrability (`TauCeti.range_dunfordLinftyCLM_subset_iff`): the set
integrals are represented by vectors of `X` exactly when the whole range of
`dunfordLinftyCLM f hf` lies in the canonical image of `X` in its bidual.

The resulting vectors depend linearly and boundedly on `g`. For a Pettis integrable `f` this
gives the Pettis integration operator `TauCeti.pettisLinftyCLM f hf hP : L∞(μ) →L[𝕜] X`, the
unique map with `x' (pettisLinftyCLM f hf hP g) = ∫ s, g s * x' (f s) ∂μ`, whose values have
the norms of the corresponding values of `dunfordLinftyCLM f hf`. Its value at `𝟙_A` is the
Pettis integral of `f` over `A`. Taking `g = 𝟙_A φ` shows that Pettis integrability is stable
under multiplication by an essentially bounded scalar function `φ`
(`TauCeti.exists_forall_strongDual_apply_smul_eq_setIntegral`).

## Main declarations

* `TauCeti.dunfordLinftyCLM`: the bidual functionals `x' ↦ ∫ g * x' ∘ f`, `g ∈ L∞(μ)`.
* `TauCeti.range_dunfordLinftyCLM_subset_iff`: their range lies in the canonical image of `X`
  exactly when every measurable set integral of `f` is represented by a vector of `X`.
* `TauCeti.pettisLinftyCLM`: the Pettis integration operator `g ↦ (P)∫ g • f` from `L∞(μ)` to `X`,
  with `TauCeti.strongDual_apply_pettisLinftyCLM`, `TauCeti.norm_pettisLinftyCLM_apply` and
  `TauCeti.norm_pettisLinftyCLM_le`.
* `TauCeti.integrable_strongDual_apply_smul` and
  `TauCeti.exists_forall_strongDual_apply_smul_eq_setIntegral`: Pettis integrability is stable
  under multiplication by essentially bounded scalar functions.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Definition 1.2.35 and Proposition 1.2.36.
-/

public section

noncomputable section

open MeasureTheory NormedSpace Set
open scoped ENNReal

namespace TauCeti

section NontriviallyNormedField

variable {S 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {mS : MeasurableSpace S} {μ : Measure S} {f : S → X}

/-- Multiplying a function with integrable scalar tests by an essentially bounded scalar function
keeps its scalar tests integrable. -/
theorem integrable_strongDual_apply_smul
    (hf : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ) {φ : S → 𝕜}
    (hφ : MemLp φ ∞ μ) (x' : StrongDual 𝕜 X) : Integrable (fun s ↦ x' (φ s • f s)) μ := by
  simp_rw [map_smul, smul_eq_mul]
  exact (hf x').mul_of_top_right hφ

end NontriviallyNormedField

variable {S 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {mS : MeasurableSpace S} {μ : Measure S} {f : S → X}

/-- The bidual functionals `x' ↦ ∫ s, g s * x' (f s) ∂μ`, for `g ∈ L∞(μ)`, of a function `f` with
integrable scalar tests. The functional of `g` is the transpose of the scalar-evaluation operator
`x' ↦ [x' ∘ f]` into `L¹(μ)`, applied to the integration functional `h ↦ ∫ g h` of `g`. -/
def dunfordLinftyCLM (f : S → X) (hf : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ) :
    Lp 𝕜 ∞ μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  ContinuousLinearMap.precomp 𝕜
      (scalarEvalLp f (.id 𝕜 _) fun x' ↦ memLp_one_iff_integrable.2 (hf x')) ∘L
    (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ ∞ 1

variable {hf : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ}

/-- The functional of `g ∈ L∞(μ)` is `x' ↦ ∫ s, g s * x' (f s) ∂μ`. -/
@[simp]
theorem dunfordLinftyCLM_apply (g : Lp 𝕜 ∞ μ) (x' : StrongDual 𝕜 X) :
    dunfordLinftyCLM f hf g x' = ∫ s, g s * x' (f s) ∂μ := by
  rw [dunfordLinftyCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scalarEvalLp (ι := .id 𝕜 (StrongDual 𝕜 X))
    (hf := fun x' ↦ memLp_one_iff_integrable.2 (hf x')) x'] with s hs
  rw [ContinuousLinearMap.mul_apply', hs, ContinuousLinearMap.id_apply]

/-- The functional of the class of an essentially bounded `g` is `x' ↦ ∫ g * x' ∘ f`, computed
with `g` itself. -/
theorem dunfordLinftyCLM_toLp {g : S → 𝕜} (hg : MemLp g ∞ μ) (x' : StrongDual 𝕜 X) :
    dunfordLinftyCLM f hf (hg.toLp g) x' = ∫ s, g s * x' (f s) ∂μ := by
  rw [dunfordLinftyCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with s hs
  rw [hs]

/-- The integral of a constant multiple of an indicator against a scalar function. -/
private theorem integral_indicator_const_mul {A : Set S} (hA : MeasurableSet A) (c : 𝕜)
    (h : S → 𝕜) : ∫ s, A.indicator (fun _ ↦ c) s * h s ∂μ = c * ∫ s in A, h s ∂μ := by
  simp_rw [← indicator_mul_left, integral_indicator hA, integral_const_mul]

/-- The simple function equal to `c` on `A` and to `0` off `A` is the indicator of `A` with
value `c`. -/
private theorem coe_piecewise_const_zero {A : Set S} (hA : MeasurableSet A) (c : 𝕜) :
    ⇑(SimpleFunc.piecewise A hA (.const S c) (.const S 0)) = A.indicator fun _ ↦ c := by
  ext s
  by_cases hs : s ∈ A <;> simp [hs]

/-- The functional of the class of `c 𝟙_A` is `c` times the Dunford set integral over `A`. -/
theorem dunfordLinftyCLM_toLp_indicator {A : Set S} (hA : MeasurableSet A) (c : 𝕜)
    (x' : StrongDual 𝕜 X) :
    dunfordLinftyCLM f hf (((memLp_top_const c).indicator hA.nullMeasurableSet).toLp _) x' =
      c * ∫ s in A, x' (f s) ∂μ := by
  rw [dunfordLinftyCLM_toLp, integral_indicator_const_mul hA]

/-- Hölder's inequality for the bidual functionals: the functional of `g` has norm at most
`‖T_f‖ ‖g‖_∞`, where `T_f` is the scalar-evaluation operator `x' ↦ [x' ∘ f]` into `L¹(μ)`. -/
theorem norm_dunfordLinftyCLM_apply_le (g : Lp 𝕜 ∞ μ) :
    ‖dunfordLinftyCLM f hf g‖ ≤
      ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) fun x' ↦ memLp_one_iff_integrable.2 (hf x')‖ *
        ‖g‖ := by
  set T := scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) fun x' ↦ memLp_one_iff_integrable.2 (hf x')
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x' ↦ ?_
  rw [dunfordLinftyCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply]
  calc _ ≤ ‖ContinuousLinearMap.mul 𝕜 𝕜‖ * ‖g‖ * ‖T x'‖ :=
        (ContinuousLinearMap.mul 𝕜 𝕜).norm_lpPairing_apply_apply_le g (T x')
    _ ≤ 1 * ‖g‖ * (‖T‖ * ‖x'‖) := by
      gcongr
      exacts [ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜, T.le_opNorm x']
    _ = ‖T‖ * ‖g‖ * ‖x'‖ := by ring

/-- If every measurable set integral of `f` is represented by a vector of `X`, so is the
functional of every `g ∈ L∞(μ)`: these functionals form a closed set containing those of the
simple functions, which are dense in `L∞(μ)`. -/
private theorem dunfordLinftyCLM_mem_range [CompleteSpace X]
    (hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ)
    (g : Lp 𝕜 ∞ μ) : dunfordLinftyCLM f hf g ∈ range (inclusionInDoubleDual 𝕜 X) := by
  -- the canonical image of the Banach space `X` is complete, hence closed
  have hR : IsClosed (range (inclusionInDoubleDual 𝕜 X)) :=
    (inclusionInDoubleDualLi 𝕜 (E := X)).isometry.isUniformInducing.isComplete_range.isClosed
  -- the functional of the class of a simple function `φ` is `x' ↦ ∫ φ * x' ∘ f`
  have hD (φ : SimpleFunc S 𝕜) (x' : StrongDual 𝕜 X) :
      dunfordLinftyCLM f hf (SimpleFunc.toLpTop μ 𝕜 φ) x' = ∫ s, φ s * x' (f s) ∂μ := by
    rw [dunfordLinftyCLM_apply]
    refine integral_congr_ae ?_
    filter_upwards [SimpleFunc.coeFn_toLpTop (μ := μ) (𝕜 := 𝕜) φ] with s hs
    rw [hs]
  refine (SimpleFunc.denseRange_toLpTop (μ := μ) (𝕜 := 𝕜) (E := 𝕜)).induction_on g
    (hR.preimage (dunfordLinftyCLM f hf).continuous) fun φ ↦ ?_
  induction φ using SimpleFunc.induction with
  | @const c A hA =>
    obtain ⟨x, hx⟩ := hP A hA
    refine ⟨c • x, ContinuousLinearMap.ext fun x' ↦ ?_⟩
    rw [dual_def, map_smul, hx, smul_eq_mul, hD, coe_piecewise_const_zero hA,
      integral_indicator_const_mul hA]
  | add _ hφ hψ =>
    obtain ⟨x, hx⟩ := hφ
    obtain ⟨y, hy⟩ := hψ
    exact ⟨x + y, by rw [map_add, map_add, map_add, hx, hy]⟩

/-- **Adjoint characterization of Pettis integrability.** Let `f` have integrable scalar tests
with values in a Banach space `X`. Every measurable set integral `x' ↦ ∫ s in A, x' (f s) ∂μ` is
represented by a vector of `X` exactly when every bidual functional
`x' ↦ ∫ s, g s * x' (f s) ∂μ`, `g ∈ L∞(μ)`, lies in the canonical image of `X`. -/
theorem range_dunfordLinftyCLM_subset_iff [CompleteSpace X] :
    range (dunfordLinftyCLM f hf) ⊆ range (inclusionInDoubleDual 𝕜 X) ↔
      ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ := by
  refine ⟨fun h A hA ↦ ?_, fun hP ↦ range_subset_iff.2 (dunfordLinftyCLM_mem_range hP)⟩
  obtain ⟨x, hx⟩ := h (mem_range_self
    (((memLp_top_const (1 : 𝕜)).indicator hA.nullMeasurableSet).toLp _))
  refine ⟨x, fun x' ↦ ?_⟩
  rw [← dual_def 𝕜 X x x', hx, dunfordLinftyCLM_toLp_indicator hA, one_mul]

section Pettis

variable [CompleteSpace X]
  {hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ}

variable (f hf) in
/-- The Pettis integration operator `g ↦ (P)∫ g • f` from `L∞(μ)` to a Banach space `X`, for a
function `f` with integrable scalar tests all of whose measurable set integrals are represented by
vectors of `X`. Its value at `g` is the unique `x ∈ X` with `x' x = ∫ s, g s * x' (f s) ∂μ` for
every `x' ∈ X*` (`TauCeti.pettisLinftyCLM_apply_eq_iff`). -/
def pettisLinftyCLM
    (hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ) :
    Lp 𝕜 ∞ μ →L[𝕜] X :=
  (dunfordLinftyCLM f hf).liftDoubleDual (dunfordLinftyCLM_mem_range hP)

/-- The canonical image of the Pettis integral `(P)∫ g • f` in the bidual is the functional
`x' ↦ ∫ g * x' ∘ f`. -/
@[simp]
theorem inclusionInDoubleDual_pettisLinftyCLM (g : Lp 𝕜 ∞ μ) :
    inclusionInDoubleDual 𝕜 X (pettisLinftyCLM f hf hP g) = dunfordLinftyCLM f hf g :=
  ContinuousLinearMap.inclusionInDoubleDual_liftDoubleDual _ _ g

/-- The scalar tests of the Pettis integral `(P)∫ g • f` are the integrals of `g` against the
scalar tests of `f`. -/
@[simp]
theorem strongDual_apply_pettisLinftyCLM (g : Lp 𝕜 ∞ μ) (x' : StrongDual 𝕜 X) :
    x' (pettisLinftyCLM f hf hP g) = ∫ s, g s * x' (f s) ∂μ := by
  rw [← dual_def 𝕜 X, inclusionInDoubleDual_pettisLinftyCLM, dunfordLinftyCLM_apply]

/-- The Pettis integral `(P)∫ g • f` is the unique vector whose scalar tests are the integrals of
`g` against the scalar tests of `f`. -/
theorem pettisLinftyCLM_apply_eq_iff (g : Lp 𝕜 ∞ μ) (x : X) :
    pettisLinftyCLM f hf hP g = x ↔ ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, g s * x' (f s) ∂μ := by
  rw [pettisLinftyCLM, ContinuousLinearMap.liftDoubleDual_apply_eq_iff]
  refine ⟨fun h x' ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun x' ↦ ?_⟩
  · rw [← dual_def 𝕜 X x x', h, dunfordLinftyCLM_apply]
  · rw [dual_def, h, dunfordLinftyCLM_apply]

/-- The value of the Pettis integration operator at the class of `𝟙_A` is the Pettis integral of
`f` over the measurable set `A`. -/
theorem strongDual_apply_pettisLinftyCLM_toLp_indicator {A : Set S} (hA : MeasurableSet A)
    (x' : StrongDual 𝕜 X) :
    x' (pettisLinftyCLM f hf hP
        (((memLp_top_const (1 : 𝕜)).indicator hA.nullMeasurableSet).toLp _)) =
      ∫ s in A, x' (f s) ∂μ := by
  rw [← dual_def 𝕜 X, inclusionInDoubleDual_pettisLinftyCLM, dunfordLinftyCLM_toLp_indicator hA,
    one_mul]

/-- The Pettis integral `(P)∫ g • f` has the norm of the functional `x' ↦ ∫ g * x' ∘ f`, since the
canonical embedding of `X` into its bidual is isometric. -/
theorem norm_pettisLinftyCLM_apply (g : Lp 𝕜 ∞ μ) :
    ‖pettisLinftyCLM f hf hP g‖ = ‖dunfordLinftyCLM f hf g‖ :=
  ContinuousLinearMap.norm_liftDoubleDual_apply _ _ g

/-- The Pettis integration operator is bounded by the norm of the scalar-evaluation operator
`x' ↦ [x' ∘ f]` into `L¹(μ)`. -/
theorem norm_pettisLinftyCLM_le :
    ‖pettisLinftyCLM f hf hP‖ ≤
      ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) fun x' ↦ memLp_one_iff_integrable.2 (hf x')‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦
    (norm_pettisLinftyCLM_apply g).trans_le (norm_dunfordLinftyCLM_apply_le g)

end Pettis

section Multiplier

/-- **Pettis integrability is stable under bounded multipliers.** If every measurable set
integral of a function `f` with integrable scalar tests is represented by a vector of the Banach
space `X`, the same holds for `φ • f`, for every essentially bounded scalar function `φ`. -/
theorem exists_forall_strongDual_apply_smul_eq_setIntegral [CompleteSpace X]
    (hf : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ)
    (hP : ∀ A, MeasurableSet A → ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ)
    {φ : S → 𝕜} (hφ : MemLp φ ∞ μ) {A : Set S} (hA : MeasurableSet A) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (φ s • f s) ∂μ := by
  refine ⟨pettisLinftyCLM f hf hP ((hφ.indicator hA.nullMeasurableSet).toLp _), fun x' ↦ ?_⟩
  rw [← dual_def 𝕜 X, inclusionInDoubleDual_pettisLinftyCLM, dunfordLinftyCLM_toLp,
    ← integral_indicator hA]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [map_smul, smul_eq_mul, indicator_mul_left]

end Multiplier

end TauCeti
