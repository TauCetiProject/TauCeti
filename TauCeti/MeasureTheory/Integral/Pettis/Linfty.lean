/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.DoubleDual
public import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
import TauCeti.MeasureTheory.Function.Holder

/-!
# Pettis integrals against essentially bounded multipliers

Let `X` be a normed space over `𝕜 = ℝ` or `ℂ` and let `f : S → X` be weakly integrable
(`TauCeti.WeaklyIntegrable`): `s ↦ x' (f s)` is integrable for every `x' ∈ X*`. The closed graph
theorem makes `T_f : X* → L¹(μ)`, `x' ↦ [x' ∘ f]`, a bounded operator (`TauCeti.scalarEvalLp`).
Every `g ∈ L∞(μ)` defines the bounded integration functional `h ↦ ∫ g h` on `L¹(μ)`, and its
transpose under `T_f` is the bidual functional

`x' ↦ ∫ s, g s * x' (f s) ∂μ`,

recorded as `TauCeti.dunfordLinftyCLM f hf : L∞(μ) →L[𝕜] X**`. Its value at the class of `c 𝟙_A`
is `c` times the Dunford set integral of `f` over `A` (`TauCeti.dunfordLinftyCLM_toLp_indicator`).
Only the integration map from `L∞(μ)` to the dual of `L¹(μ)` is used, not its injectivity or
surjectivity, so the measure is arbitrary.

For complete `X` this file proves the adjoint characterization of Pettis integrability
(`TauCeti.pettisIntegrable_iff_range_dunfordLinftyCLM_subset`): `f` is Pettis integrable exactly
when the whole range of `dunfordLinftyCLM f hf` lies in the canonical image of `X` in its bidual.

The resulting vectors depend linearly and boundedly on `g`. For a Pettis integrable `f` this
gives the Pettis integration operator `TauCeti.pettisLinftyCLM f hf : L∞(μ) →L[𝕜] X`, the
unique map with `x' (pettisLinftyCLM f hf g) = ∫ s, g s * x' (f s) ∂μ`, whose values have
the norms of the corresponding values of `dunfordLinftyCLM`. Pettis integrability is stable under
multiplication by an essentially bounded scalar function `φ`
(`TauCeti.PettisIntegrable.smul_of_top_right`), and the Pettis integral of `φ • f` is the value
of the Pettis integration operator at the class of `φ` (`TauCeti.pettisLinftyCLM_toLp`). In
particular its value at the class of `𝟙_A` is the Pettis integral of `f` over `A`
(`TauCeti.pettisLinftyCLM_toLp_indicator`).

## Main declarations

* `TauCeti.dunfordLinftyCLM`: the bidual functionals `x' ↦ ∫ g * x' ∘ f`, `g ∈ L∞(μ)`.
* `TauCeti.pettisIntegrable_iff_range_dunfordLinftyCLM_subset`: a weakly integrable `f` is Pettis
  integrable exactly when these functionals lie in the canonical image of `X`.
* `TauCeti.pettisLinftyCLM`: the Pettis integration operator `g ↦ (P)∫ g • f` from `L∞(μ)` to `X`,
  with `TauCeti.strongDual_apply_pettisLinftyCLM`, `TauCeti.norm_pettisLinftyCLM_apply` and
  `TauCeti.norm_pettisLinftyCLM_le`.
* `TauCeti.PettisIntegrable.smul_of_top_right` and `TauCeti.pettisLinftyCLM_toLp`: Pettis
  integrability is stable under multiplication by essentially bounded scalar functions, and the
  Pettis integral of the product is computed by the Pettis integration operator.

## References

* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Definition 1.2.35 and Proposition 1.2.36.
-/

public section

noncomputable section

open MeasureTheory NormedSpace Set
open scoped ENNReal

namespace TauCeti

variable {S 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {mS : MeasurableSpace S} {μ : Measure S} {f : S → X}

/-- The bidual functionals `x' ↦ ∫ s, g s * x' (f s) ∂μ`, for `g ∈ L∞(μ)`, of a function `f` with
integrable scalar tests. The functional of `g` is the transpose of the scalar-evaluation operator
`x' ↦ [x' ∘ f]` into `L¹(μ)`, applied to the integration functional `h ↦ ∫ g h` of `g`. -/
def dunfordLinftyCLM (f : S → X) (hf : WeaklyIntegrable 𝕜 f μ) :
    Lp 𝕜 ∞ μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  ContinuousLinearMap.precomp 𝕜
      (scalarEvalLp f (.id 𝕜 _) fun x' ↦ memLp_one_iff_integrable.2 (hf.integrable_apply x')) ∘L
    (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ ∞ 1

section Dunford

variable {hf : WeaklyIntegrable 𝕜 f μ}

/-- The functional of `g ∈ L∞(μ)` is `x' ↦ ∫ s, g s * x' (f s) ∂μ`. -/
@[simp]
theorem dunfordLinftyCLM_apply (g : Lp 𝕜 ∞ μ) (x' : StrongDual 𝕜 X) :
    dunfordLinftyCLM f hf g x' = ∫ s, g s * x' (f s) ∂μ := by
  rw [dunfordLinftyCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scalarEvalLp (ι := .id 𝕜 (StrongDual 𝕜 X))
    (hf := fun x' ↦ memLp_one_iff_integrable.2 (hf.integrable_apply x')) x'] with s hs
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
private theorem integral_indicator_const_mul {A : Set S} (hA : NullMeasurableSet A μ) (c : 𝕜)
    (h : S → 𝕜) : ∫ s, A.indicator (fun _ ↦ c) s * h s ∂μ = c * ∫ s in A, h s ∂μ := by
  simp_rw [← indicator_mul_left, integral_indicator₀ hA, integral_const_mul]

/-- The functional of the class of `c 𝟙_A` is `c` times the Dunford set integral over `A`. -/
theorem dunfordLinftyCLM_toLp_indicator {A : Set S} (hA : NullMeasurableSet A μ) (c : 𝕜) :
    dunfordLinftyCLM f hf (((memLp_top_const c).indicator hA).toLp _) =
      c • dunfordSetIntegral f hf A :=
  ContinuousLinearMap.ext fun x' ↦ by
    rw [dunfordLinftyCLM_toLp, integral_indicator_const_mul hA, smul_apply,
      dunfordSetIntegral_apply, smul_eq_mul]

/-- Hölder's inequality for the bidual functionals: the functional of `g` has norm at most
`‖T_f‖ ‖g‖_∞`, where `T_f` is the scalar-evaluation operator `x' ↦ [x' ∘ f]` into `L¹(μ)`. -/
theorem norm_dunfordLinftyCLM_apply_le (g : Lp 𝕜 ∞ μ) :
    ‖dunfordLinftyCLM f hf g‖ ≤
      ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X))
          fun x' ↦ memLp_one_iff_integrable.2 (hf.integrable_apply x')‖ * ‖g‖ := by
  set T := scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X))
    fun x' ↦ memLp_one_iff_integrable.2 (hf.integrable_apply x')
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x' ↦ ?_
  rw [dunfordLinftyCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply]
  calc _ ≤ ‖ContinuousLinearMap.mul 𝕜 𝕜‖ * ‖g‖ * ‖T x'‖ :=
        (ContinuousLinearMap.mul 𝕜 𝕜).norm_lpPairing_apply_apply_le g (T x')
    _ ≤ 1 * ‖g‖ * (‖T‖ * ‖x'‖) := by
      gcongr
      exacts [ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜, T.le_opNorm x']
    _ = ‖T‖ * ‖g‖ * ‖x'‖ := by ring

/-- If `f` is Pettis integrable, the functional of every `g ∈ L∞(μ)` is represented by a vector
of `X`. -/
private theorem dunfordLinftyCLM_mem_range [CompleteSpace X] (hP : PettisIntegrable 𝕜 f μ)
    (g : Lp 𝕜 ∞ μ) : dunfordLinftyCLM f hf g ∈ range (inclusionInDoubleDual 𝕜 X) := by
  -- these functionals form a closed set containing those of the simple functions, which are
  -- dense in `L∞(μ)`; closedness holds because the canonical image of the Banach space `X` is
  -- complete
  have hR : IsClosed (range (inclusionInDoubleDual 𝕜 X)) :=
    (inclusionInDoubleDualLi 𝕜 (E := X)).isometry.isUniformInducing.isComplete_range.isClosed
  -- the functional of the class of a simple function `φ` is `x' ↦ ∫ φ * x' ∘ f`
  have hD (φ : SimpleFunc S 𝕜) (x' : StrongDual 𝕜 X) :
      dunfordLinftyCLM f hf (SimpleFunc.toLpTop μ 𝕜 φ) x' = ∫ s, φ s * x' (f s) ∂μ := by
    rw [← dunfordLinftyCLM_toLp (φ.memLp_top μ), Lp.ext ((SimpleFunc.coeFn_toLpTop (μ := μ)
      (𝕜 := 𝕜) φ).trans (φ.memLp_top μ).coeFn_toLp.symm)]
  refine (SimpleFunc.denseRange_toLpTop (μ := μ) (𝕜 := 𝕜) (E := 𝕜)).induction_on g
    (hR.preimage (dunfordLinftyCLM f hf).continuous) fun φ ↦ ?_
  induction φ using SimpleFunc.induction with
  | @const c A hA =>
    obtain ⟨x, hx⟩ := hP.exists_strongDual_apply_eq_setIntegral hA
    refine ⟨c • x, ContinuousLinearMap.ext fun x' ↦ ?_⟩
    rw [dual_def, map_smul, hx, smul_eq_mul, hD]
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      FunLike.coe_zero, Set.piecewise_eq_indicator]
    exact (integral_indicator_const_mul hA.nullMeasurableSet c _).symm
  | add _ hφ hψ =>
    obtain ⟨x, hx⟩ := hφ
    obtain ⟨y, hy⟩ := hψ
    exact ⟨x + y, by rw [map_add, map_add, map_add, hx, hy]⟩

end Dunford

/-- **Adjoint characterization of Pettis integrability.** A weakly integrable function `f` with
values in a Banach space `X` is Pettis integrable exactly when every bidual functional
`x' ↦ ∫ s, g s * x' (f s) ∂μ`, `g ∈ L∞(μ)`, lies in the canonical image of `X`. -/
theorem pettisIntegrable_iff_range_dunfordLinftyCLM_subset [CompleteSpace X]
    (hf : WeaklyIntegrable 𝕜 f μ) :
    PettisIntegrable 𝕜 f μ ↔ range (dunfordLinftyCLM f hf) ⊆ range (inclusionInDoubleDual 𝕜 X) := by
  refine ⟨fun hP ↦ range_subset_iff.2 (dunfordLinftyCLM_mem_range hP), fun h ↦ ?_⟩
  refine pettisIntegrable_iff_forall_dunfordSetIntegral_mem_range.2 ⟨hf, fun A hA ↦ ?_⟩
  simpa [dunfordLinftyCLM_toLp_indicator hA.nullMeasurableSet] using
    h (mem_range_self (((memLp_top_const (1 : 𝕜)).indicator hA.nullMeasurableSet).toLp _))

section Pettis

variable [CompleteSpace X] {hf : PettisIntegrable 𝕜 f μ}

variable (f) in
/-- The Pettis integration operator `g ↦ (P)∫ g • f` from `L∞(μ)` to a Banach space `X`, for a
Pettis integrable function `f`. Its value at `g` is the unique `x ∈ X` with
`x' x = ∫ s, g s * x' (f s) ∂μ` for every `x' ∈ X*` (`TauCeti.pettisLinftyCLM_apply_eq_iff`). -/
def pettisLinftyCLM (hf : PettisIntegrable 𝕜 f μ) : Lp 𝕜 ∞ μ →L[𝕜] X :=
  (dunfordLinftyCLM f hf.weaklyIntegrable).liftDoubleDual (dunfordLinftyCLM_mem_range hf)

/-- The canonical image of the Pettis integral `(P)∫ g • f` in the bidual is the functional
`x' ↦ ∫ g * x' ∘ f`. -/
@[simp]
theorem inclusionInDoubleDual_pettisLinftyCLM (g : Lp 𝕜 ∞ μ) :
    inclusionInDoubleDual 𝕜 X (pettisLinftyCLM f hf g) =
      dunfordLinftyCLM f hf.weaklyIntegrable g :=
  ContinuousLinearMap.inclusionInDoubleDual_liftDoubleDual _ _ g

/-- The scalar tests of the Pettis integral `(P)∫ g • f` are the integrals of `g` against the
scalar tests of `f`. -/
@[simp]
theorem strongDual_apply_pettisLinftyCLM (g : Lp 𝕜 ∞ μ) (x' : StrongDual 𝕜 X) :
    x' (pettisLinftyCLM f hf g) = ∫ s, g s * x' (f s) ∂μ := by
  rw [← dual_def 𝕜 X, inclusionInDoubleDual_pettisLinftyCLM, dunfordLinftyCLM_apply]

/-- The Pettis integral `(P)∫ g • f` is the unique vector whose scalar tests are the integrals of
`g` against the scalar tests of `f`. -/
theorem pettisLinftyCLM_apply_eq_iff (g : Lp 𝕜 ∞ μ) (x : X) :
    pettisLinftyCLM f hf g = x ↔ ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, g s * x' (f s) ∂μ := by
  rw [pettisLinftyCLM, ContinuousLinearMap.liftDoubleDual_apply_eq_iff]
  refine ⟨fun h x' ↦ ?_, fun h ↦ ContinuousLinearMap.ext fun x' ↦ ?_⟩
  · rw [← dual_def 𝕜 X x x', h, dunfordLinftyCLM_apply]
  · rw [dual_def, h, dunfordLinftyCLM_apply]

/-- The Pettis integral `(P)∫ g • f` has the norm of the functional `x' ↦ ∫ g * x' ∘ f`, since the
canonical embedding of `X` into its bidual is isometric. -/
theorem norm_pettisLinftyCLM_apply (g : Lp 𝕜 ∞ μ) :
    ‖pettisLinftyCLM f hf g‖ = ‖dunfordLinftyCLM f hf.weaklyIntegrable g‖ :=
  ContinuousLinearMap.norm_liftDoubleDual_apply _ _ g

/-- The Pettis integration operator is bounded by the norm of the scalar-evaluation operator
`x' ↦ [x' ∘ f]` into `L¹(μ)`. -/
theorem norm_pettisLinftyCLM_le :
    ‖pettisLinftyCLM f hf‖ ≤
      ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X))
          fun x' ↦ memLp_one_iff_integrable.2 (hf.weaklyIntegrable.integrable_apply x')‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun g ↦
    (norm_pettisLinftyCLM_apply g).trans_le (norm_dunfordLinftyCLM_apply_le g)

/-- **Pettis integrability is stable under bounded multipliers.** The product `φ • f` of a Pettis
integrable function `f` with values in a Banach space and an essentially bounded scalar function
`φ` is Pettis integrable. -/
theorem PettisIntegrable.smul_of_top_right (hf : PettisIntegrable 𝕜 f μ) {φ : S → 𝕜}
    (hφ : MemLp φ ∞ μ) : PettisIntegrable 𝕜 (φ • f) μ := by
  refine pettisIntegrable_iff.2 ⟨hf.weaklyIntegrable.smul_of_top_right hφ, fun A hA ↦
    ⟨pettisLinftyCLM f hf ((hφ.indicator hA.nullMeasurableSet).toLp _), fun x' ↦ ?_⟩⟩
  rw [← dual_def 𝕜 X, inclusionInDoubleDual_pettisLinftyCLM, dunfordLinftyCLM_toLp,
    ← integral_indicator hA]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [Pi.smul_apply', map_smul, smul_eq_mul, indicator_mul_left]

/-- The Pettis integral of `φ • f`, for an essentially bounded scalar function `φ`, is the value of
the Pettis integration operator of `f` at the class of `φ`. -/
theorem pettisLinftyCLM_toLp {φ : S → 𝕜} (hφ : MemLp φ ∞ μ) :
    pettisLinftyCLM f hf (hφ.toLp φ) = pettisIntegral 𝕜 μ (φ • f) := by
  refine (((hf.smul_of_top_right hφ).pettisIntegral_eq_iff).2 fun x' ↦ ?_).symm
  rw [← dual_def 𝕜 X, inclusionInDoubleDual_pettisLinftyCLM, dunfordLinftyCLM_toLp]
  simp only [Pi.smul_apply', map_smul, smul_eq_mul]

/-- The value of the Pettis integration operator at the class of `𝟙_A` is the Pettis integral of
`f` over the null-measurable set `A`. -/
theorem pettisLinftyCLM_toLp_indicator {A : Set S} (hA : NullMeasurableSet A μ) :
    pettisLinftyCLM f hf (((memLp_top_const (1 : 𝕜)).indicator hA).toLp _) =
      pettisIntegral 𝕜 (μ.restrict A) f :=
  (pettisLinftyCLM_apply_eq_iff _ _).2 fun x' ↦ by
    rw [hf.strongDual_apply_pettisIntegral_restrict hA,
      ← dunfordLinftyCLM_apply (hf := hf.weaklyIntegrable), dunfordLinftyCLM_toLp_indicator hA,
      one_smul, dunfordSetIntegral_apply]

end Pettis

end TauCeti
