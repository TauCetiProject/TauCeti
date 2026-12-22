/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.DoubleDual
public import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
public import TauCeti.MeasureTheory.Integral.Pettis.DunfordLp

/-!
# Pettis integrals against essentially bounded multipliers

Let `X` be a normed space over `𝕜 = ℝ` or `ℂ` and let `f : S → X` be weakly integrable
(`TauCeti.WeaklyIntegrable`): `s ↦ x' (f s)` is integrable for every `x' ∈ X*`. The closed graph
theorem makes `T_f : X* → L¹(μ)`, `x' ↦ [x' ∘ f]`, a bounded operator (`TauCeti.scalarEvalLp`).
Every `g ∈ L∞(μ)` defines the bounded integration functional `h ↦ ∫ g h` on `L¹(μ)`, and its
transpose under `T_f` is the bidual functional

`x' ↦ ∫ s, g s * x' (f s) ∂μ`,

recorded as `TauCeti.dunfordLinftyCLM f hf : L∞(μ) →L[𝕜] X**`. This is the Dunford integration
operator `TauCeti.dunfordLpCLM` at the exponents `p = 1`, `q = ∞`
(`TauCeti.dunfordLinftyCLM_eq_dunfordLpCLM`). Its value at the class of `c 𝟙_A`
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

* `TauCeti.dunfordLinftyCLM`: the bidual functionals `x' ↦ ∫ g * x' ∘ f`, `g ∈ L∞(μ)`;
  `TauCeti.dunfordLinftyCLM_eq_dunfordLpCLM` identifies them with `TauCeti.dunfordLpCLM` at
  `p = 1`.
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
`x' ↦ [x' ∘ f]` into `L¹(μ)`, applied to the integration functional `h ↦ ∫ g h` of `g`.
This is `TauCeti.dunfordLpCLM` at `p = 1`, `q = ∞`, with the scalar-test hypothesis stated as
weak integrability. -/
def dunfordLinftyCLM (f : S → X) (hf : WeaklyIntegrable 𝕜 f μ) :
    Lp 𝕜 ∞ μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  dunfordLpCLM f fun x' ↦ memLp_one_iff_integrable.2 (hf.integrable_apply x')

section Dunford

variable {hf : WeaklyIntegrable 𝕜 f μ}

/-- The bidual functionals of `g ∈ L∞(μ)` are those of the Dunford integration operator
`TauCeti.dunfordLpCLM` at the exponents `p = 1`, `q = ∞`. -/
theorem dunfordLinftyCLM_eq_dunfordLpCLM :
    dunfordLinftyCLM f hf =
      dunfordLpCLM f fun x' ↦ memLp_one_iff_integrable.2 (hf.integrable_apply x') := by
  rw [dunfordLinftyCLM]

/-- The functional of `g ∈ L∞(μ)` is `x' ↦ ∫ s, g s * x' (f s) ∂μ`. -/
@[simp]
theorem dunfordLinftyCLM_apply (g : Lp 𝕜 ∞ μ) (x' : StrongDual 𝕜 X) :
    dunfordLinftyCLM f hf g x' = ∫ s, g s * x' (f s) ∂μ := by
  rw [dunfordLinftyCLM_eq_dunfordLpCLM, dunfordLpCLM_apply]

/-- The functional of the class of an essentially bounded `g` is `x' ↦ ∫ g * x' ∘ f`, computed
with `g` itself. -/
theorem dunfordLinftyCLM_toLp {g : S → 𝕜} (hg : MemLp g ∞ μ) (x' : StrongDual 𝕜 X) :
    dunfordLinftyCLM f hf (hg.toLp g) x' = ∫ s, g s * x' (f s) ∂μ := by
  rw [dunfordLinftyCLM_eq_dunfordLpCLM, dunfordLpCLM_toLp]

/-- The functional of the class of `c 𝟙_A` is `c` times the Dunford set integral over `A`. -/
theorem dunfordLinftyCLM_toLp_indicator {A : Set S} (hA : NullMeasurableSet A μ) (c : 𝕜) :
    dunfordLinftyCLM f hf (((memLp_top_const c).indicator hA).toLp _) =
      c • dunfordSetIntegral f hf A :=
  ContinuousLinearMap.ext fun x' ↦ by
    rw [dunfordLinftyCLM_toLp, smul_apply, dunfordSetIntegral_apply, smul_eq_mul]
    simp_rw [← indicator_mul_left _ _ fun s ↦ x' (f s), integral_indicator₀ hA, integral_const_mul]

/-- Hölder's inequality for the bidual functionals: the functional of `g` has norm at most
`‖T_f‖ ‖g‖_∞`, where `T_f` is the scalar-evaluation operator `x' ↦ [x' ∘ f]` into `L¹(μ)`. -/
theorem norm_dunfordLinftyCLM_apply_le (g : Lp 𝕜 ∞ μ) :
    ‖dunfordLinftyCLM f hf g‖ ≤
      ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X))
          fun x' ↦ memLp_one_iff_integrable.2 (hf.integrable_apply x')‖ * ‖g‖ := by
  rw [dunfordLinftyCLM_eq_dunfordLpCLM]
  exact norm_dunfordLpCLM_apply_le f _ g

/-- If `f` is Pettis integrable, the functional of every `g ∈ L∞(μ)` is represented by a vector
of `X`. -/
private theorem dunfordLinftyCLM_mem_range [CompleteSpace X] (hP : PettisIntegrable 𝕜 f μ)
    (g : Lp 𝕜 ∞ μ) : dunfordLinftyCLM f hf g ∈ range (inclusionInDoubleDual 𝕜 X) := by
  -- these functionals form a closed set containing those of the simple functions, which are
  -- dense in `L∞(μ)`; closedness holds because the canonical image of the Banach space `X` is
  -- closed in the bidual
  -- the functional of the class of a simple function `φ` is `x' ↦ ∫ φ * x' ∘ f`
  have hD (φ : SimpleFunc S 𝕜) (x' : StrongDual 𝕜 X) :
      dunfordLinftyCLM f hf (SimpleFunc.toLpTop μ 𝕜 φ) x' = ∫ s, φ s * x' (f s) ∂μ := by
    rw [← dunfordLinftyCLM_toLp (φ.memLp_top μ), Lp.ext ((SimpleFunc.coeFn_toLpTop (μ := μ)
      (𝕜 := 𝕜) φ).trans (φ.memLp_top μ).coeFn_toLp.symm)]
  refine (SimpleFunc.denseRange_toLpTop (μ := μ) (𝕜 := 𝕜) (E := 𝕜)).induction_on g
    ((isClosed_range_inclusionInDoubleDual 𝕜 X).preimage (dunfordLinftyCLM f hf).continuous)
    fun φ ↦ ?_
  induction φ using SimpleFunc.induction with
  | @const c A hA =>
    obtain ⟨x, hx⟩ := hP.exists_strongDual_apply_eq_setIntegral hA
    refine ⟨c • x, ContinuousLinearMap.ext fun x' ↦ ?_⟩
    rw [dual_def, map_smul, hx, smul_eq_mul, hD]
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      FunLike.coe_zero, Set.piecewise_eq_indicator]
    simp_rw [← indicator_mul_left _ _ fun s ↦ x' (f s), Function.const_apply,
      integral_indicator hA, integral_const_mul]
  | add _ hφ hψ =>
    obtain ⟨x, hx⟩ := hφ
    obtain ⟨y, hy⟩ := hψ
    exact ⟨x + y, by rw [map_add, map_add, map_add, hx, hy]⟩

/-- If `f` is Pettis integrable, the values of the Dunford integration operator
`TauCeti.dunfordLpCLM` at `p = 1`, `q = ∞` are represented by vectors of `X`. -/
private theorem dunfordLpCLM_one_mem_range [CompleteSpace X] (hP : PettisIntegrable 𝕜 f μ)
    (g : Lp 𝕜 ∞ μ) :
    dunfordLpCLM f (fun x' ↦ memLp_one_iff_integrable.2 (hP.weaklyIntegrable.integrable_apply x'))
      g ∈ range (inclusionInDoubleDual 𝕜 X) := by
  rw [← dunfordLinftyCLM_eq_dunfordLpCLM (hf := hP.weaklyIntegrable)]
  exact dunfordLinftyCLM_mem_range hP g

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
`x' x = ∫ s, g s * x' (f s) ∂μ` for every `x' ∈ X*` (`TauCeti.pettisLinftyCLM_apply_eq_iff`).
It is defined as the lift to `X` of the Dunford integration operator `TauCeti.dunfordLpCLM` at
`p = 1`, `q = ∞`. -/
def pettisLinftyCLM (hf : PettisIntegrable 𝕜 f μ) : Lp 𝕜 ∞ μ →L[𝕜] X :=
  ContinuousLinearMap.liftDoubleDual
    (dunfordLpCLM f fun x' ↦ memLp_one_iff_integrable.2 (hf.weaklyIntegrable.integrable_apply x'))
    (dunfordLpCLM_one_mem_range hf)

/-- The canonical image of the Pettis integral `(P)∫ g • f` in the bidual is the functional
`x' ↦ ∫ g * x' ∘ f`. -/
@[simp]
theorem inclusionInDoubleDual_pettisLinftyCLM (g : Lp 𝕜 ∞ μ) :
    inclusionInDoubleDual 𝕜 X (pettisLinftyCLM f hf g) =
      dunfordLinftyCLM f hf.weaklyIntegrable g := by
  rw [pettisLinftyCLM, dunfordLinftyCLM_eq_dunfordLpCLM]
  exact ContinuousLinearMap.inclusionInDoubleDual_liftDoubleDual _ _ g

/-- The scalar tests of the Pettis integral `(P)∫ g • f` are the integrals of `g` against the
scalar tests of `f`. -/
@[simp]
theorem strongDual_apply_pettisLinftyCLM (g : Lp 𝕜 ∞ μ) (x' : StrongDual 𝕜 X) :
    x' (pettisLinftyCLM f hf g) = ∫ s, g s * x' (f s) ∂μ := by
  rw [pettisLinftyCLM]
  exact strongDual_apply_liftDoubleDual_dunfordLpCLM g x'

/-- The Pettis integral `(P)∫ g • f` is the unique vector whose scalar tests are the integrals of
`g` against the scalar tests of `f`. -/
theorem pettisLinftyCLM_apply_eq_iff (g : Lp 𝕜 ∞ μ) (x : X) :
    pettisLinftyCLM f hf g = x ↔ ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, g s * x' (f s) ∂μ := by
  rw [pettisLinftyCLM]
  exact liftDoubleDual_dunfordLpCLM_apply_eq_iff g x

/-- The Pettis integral `(P)∫ g • f` has the norm of the functional `x' ↦ ∫ g * x' ∘ f`, since the
canonical embedding of `X` into its bidual is isometric. -/
theorem norm_pettisLinftyCLM_apply (g : Lp 𝕜 ∞ μ) :
    ‖pettisLinftyCLM f hf g‖ = ‖dunfordLinftyCLM f hf.weaklyIntegrable g‖ := by
  rw [pettisLinftyCLM, dunfordLinftyCLM_eq_dunfordLpCLM]
  exact ContinuousLinearMap.norm_liftDoubleDual_apply _ _ g

/-- The Pettis integration operator is bounded by the norm of the scalar-evaluation operator
`x' ↦ [x' ∘ f]` into `L¹(μ)`. -/
theorem norm_pettisLinftyCLM_le :
    ‖pettisLinftyCLM f hf‖ ≤
      ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X))
          fun x' ↦ memLp_one_iff_integrable.2 (hf.weaklyIntegrable.integrable_apply x')‖ := by
  rw [pettisLinftyCLM]
  exact norm_liftDoubleDual_dunfordLpCLM_le

/-- **Pettis integrability is stable under bounded multipliers.** The product `φ • f` of a Pettis
integrable function `f` with values in a Banach space and an essentially bounded scalar function
`φ` is Pettis integrable. -/
theorem PettisIntegrable.smul_of_top_right (hf : PettisIntegrable 𝕜 f μ) {φ : S → 𝕜}
    (hφ : MemLp φ ∞ μ) : PettisIntegrable 𝕜 (φ • f) μ :=
  pettisIntegrable_smul_of_dunfordLpCLM_mem_range (dunfordLpCLM_one_mem_range hf) hφ

/-- The Pettis integral of `φ • f`, for an essentially bounded scalar function `φ`, is the value of
the Pettis integration operator of `f` at the class of `φ`. -/
theorem pettisLinftyCLM_toLp {φ : S → 𝕜} (hφ : MemLp φ ∞ μ) :
    pettisLinftyCLM f hf (hφ.toLp φ) = pettisIntegral 𝕜 μ (φ • f) := by
  rw [pettisLinftyCLM]
  exact liftDoubleDual_dunfordLpCLM_toLp hφ

/-- The value of the Pettis integration operator at the class of `𝟙_A` is the Pettis integral of
`f` over the null-measurable set `A`. -/
theorem pettisLinftyCLM_toLp_indicator {A : Set S} (hA : NullMeasurableSet A μ) :
    pettisLinftyCLM f hf (((memLp_top_const (1 : 𝕜)).indicator hA).toLp _) =
      pettisIntegral 𝕜 (μ.restrict A) f := by
  rw [pettisLinftyCLM]
  exact (liftDoubleDual_dunfordLpCLM_toLp_indicator hA (memLp_top_const (1 : 𝕜))).trans
    (by simp only [← Pi.one_def, one_smul])

end Pettis

end TauCeti
