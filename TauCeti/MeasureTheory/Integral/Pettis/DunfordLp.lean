/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Normed.Module.DoubleDual
public import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
public import TauCeti.MeasureTheory.Integral.Pettis.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Holder

/-!
# Dunford integration against scalar L^q multipliers

For conjugate exponents `p` and `q`, a function `f : S → X` whose scalar tests lie in `Lᵖ(μ)`
defines a bounded operator `TauCeti.dunfordLpCLM` from scalar `L^q(μ)` to the bidual of `X`.
Its value at `φ` is the functional `x' ↦ ∫ s, φ s * x' (f s) ∂μ`, characterized by
`TauCeti.dunfordLpCLM_apply`, or by `TauCeti.dunfordLpCLM_toLp` at the class of a function.
The estimate `TauCeti.norm_dunfordLpCLM_apply_le` bounds its values by the norm of the
scalar-evaluation operator times `‖φ‖`.

This construction includes the endpoint `p = 1`, `q = ∞` and does not assume that `X` is
complete or that the bidual values are represented by vectors of `X`.

When every value of `TauCeti.dunfordLpCLM f hfp` lies in the canonical image of `X`, its lift
`(dunfordLpCLM f hfp).liftDoubleDual h : Lp 𝕜 q μ →L[𝕜] X` is a Pettis integration operator
`φ ↦ (P)∫ φ • f`. Its scalar pairings (`TauCeti.strongDual_apply_liftDoubleDual_dunfordLpCLM`, and
`TauCeti.strongDual_apply_liftDoubleDual_dunfordLpCLM_toLp` at the class of a function),
the characterization of its values (`TauCeti.liftDoubleDual_dunfordLpCLM_apply_eq_iff`), its values
at the classes of `𝟙_A φ`
(`TauCeti.strongDual_apply_liftDoubleDual_dunfordLpCLM_toLp_indicator`) and its norm bound
(`TauCeti.norm_liftDoubleDual_dunfordLpCLM_le`) apply to all conjugate exponents. In this case
`φ • f` is Pettis integrable for every scalar `φ ∈ L^q(μ)`
(`TauCeti.pettisIntegrable_smul_of_dunfordLpCLM_mem_range`), also over every null-measurable set
`A` for `φ ∈ L^q(μ|_A)` (`TauCeti.pettisIntegrable_smul_restrict_of_dunfordLpCLM_mem_range`), and
the values of the lift at the classes of `𝟙_A φ` and of `φ` are the Pettis integrals of `φ • f`
over `A` and over the whole space (`TauCeti.liftDoubleDual_dunfordLpCLM_toLp_indicator`,
`TauCeti.liftDoubleDual_dunfordLpCLM_toLp`).

The construction is adapted from
[Tau Ceti PR #52818](https://github.com/TauCetiProject/TauCeti/pull/52818).
-/

public section

noncomputable section

open MeasureTheory NormedSpace
open scoped ENNReal

namespace TauCeti

variable {S 𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {mS : MeasurableSpace S} {μ : Measure S} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

/-- The functional `x' ↦ ∫ φ * x' ∘ f` on `X*`, as an element of the bidual depending continuously
on `φ ∈ L^q(μ)`: the pairing of `φ` with the scalar-evaluation operator of `f`. -/
def dunfordLpCLM (f : S → X) (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) :
    Lp 𝕜 q μ →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
  -- `hfp` is the scalar-test hypothesis of `scalarEvalLp` for the identity of `X*`, since
  -- `ContinuousLinearMap.id_apply` holds by `rfl`.
  ContinuousLinearMap.precomp 𝕜 (scalarEvalLp f (.id 𝕜 _) hfp) ∘L
    (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ q p

/-- The functional of `φ ∈ L^q(μ)` is the transpose of the scalar-evaluation operator
`x' ↦ [x' ∘ f]` applied to the Hölder pairing of `φ`: its value at `x'` is the pairing of `φ` with
the scalar test `[x' ∘ f] ∈ Lᵖ(μ)`. -/
theorem dunfordLpCLM_apply_eq_lpPairing (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (φ : Lp 𝕜 q μ)
    (x' : StrongDual 𝕜 X) :
    dunfordLpCLM f hfp φ x' =
      (ContinuousLinearMap.mul 𝕜 𝕜).lpPairing μ q p φ (scalarEvalLp f (.id 𝕜 _) hfp x') := by
  simp only [dunfordLpCLM, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.precomp_apply]

/-- The scalar pairing of the Dunford integration operator is the integral against the scalar
test. -/
@[simp]
theorem dunfordLpCLM_apply (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (φ : Lp 𝕜 q μ)
    (x' : StrongDual 𝕜 X) : dunfordLpCLM f hfp φ x' = ∫ s, φ s * x' (f s) ∂μ := by
  rw [dunfordLpCLM_apply_eq_lpPairing, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_scalarEvalLp (ι := .id 𝕜 _) (hf := hfp) x'] with s hs
  rw [ContinuousLinearMap.mul_apply', hs, ContinuousLinearMap.id_apply]

/-- The functional of the class of a function `φ ∈ L^q(μ)` is `x' ↦ ∫ φ * x' ∘ f`, computed with
`φ` itself. -/
theorem dunfordLpCLM_toLp (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) {φ : S → 𝕜} (hφ : MemLp φ q μ)
    (x' : StrongDual 𝕜 X) : dunfordLpCLM f hfp (hφ.toLp φ) x' = ∫ s, φ s * x' (f s) ∂μ := by
  rw [dunfordLpCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp] with s hs
  rw [hs]

/-- Hölder's inequality for the bidual functional of `φ`: its norm is at most `‖T_f‖ ‖φ‖_q`. -/
theorem norm_dunfordLpCLM_apply_le (f : S → X)
    (hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ) (φ : Lp 𝕜 q μ) :
    ‖dunfordLpCLM f hfp φ‖ ≤ ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hfp‖ * ‖φ‖ := by
  set T := scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hfp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x' ↦ ?_
  rw [dunfordLpCLM_apply_eq_lpPairing]
  calc _ ≤ ‖ContinuousLinearMap.mul 𝕜 𝕜‖ * ‖φ‖ * ‖T x'‖ :=
        (ContinuousLinearMap.mul 𝕜 𝕜).norm_lpPairing_apply_apply_le φ (T x')
    _ ≤ 1 * ‖φ‖ * (‖T‖ * ‖x'‖) := by
      gcongr
      exacts [ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜, T.le_opNorm x']
    _ = ‖T‖ * ‖φ‖ * ‖x'‖ := by ring

section LiftDoubleDual

variable {f : S → X} {hfp : ∀ x' : StrongDual 𝕜 X, MemLp (fun s ↦ x' (f s)) p μ}
  {h : ∀ φ : Lp 𝕜 q μ, dunfordLpCLM f hfp φ ∈ Set.range (inclusionInDoubleDual 𝕜 X)}

/-- The scalar pairing of the lift of the Dunford integration operator to `X`, when its values lie
in the canonical image of `X`: the value at `φ` pairs with `x'` to `∫ s, φ s * x' (f s) ∂μ`. -/
@[simp]
theorem strongDual_apply_liftDoubleDual_dunfordLpCLM (φ : Lp 𝕜 q μ) (x' : StrongDual 𝕜 X) :
    x' ((dunfordLpCLM f hfp).liftDoubleDual h φ) = ∫ s, φ s * x' (f s) ∂μ := by
  rw [← dual_def 𝕜 X, ContinuousLinearMap.inclusionInDoubleDual_liftDoubleDual,
    dunfordLpCLM_apply]

/-- The lift of the Dunford integration operator to `X` takes at `φ` the unique value whose scalar
pairings are the integrals `∫ s, φ s * x' (f s) ∂μ`. -/
theorem liftDoubleDual_dunfordLpCLM_apply_eq_iff (φ : Lp 𝕜 q μ) (x : X) :
    (dunfordLpCLM f hfp).liftDoubleDual h φ = x ↔
      ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, φ s * x' (f s) ∂μ := by
  rw [ContinuousLinearMap.liftDoubleDual_apply_eq_iff]
  refine ⟨fun hx x' ↦ ?_, fun hx ↦ ContinuousLinearMap.ext fun x' ↦ ?_⟩
  · rw [← dual_def 𝕜 X x x', hx, dunfordLpCLM_apply]
  · rw [dual_def, hx, dunfordLpCLM_apply]

/-- The value of the lift of the Dunford integration operator to `X` at the class of a function
`φ ∈ L^q(μ)` pairs with `x'` to `∫ s, φ s * x' (f s) ∂μ`, computed with `φ` itself. -/
theorem strongDual_apply_liftDoubleDual_dunfordLpCLM_toLp {φ : S → 𝕜} (hφ : MemLp φ q μ)
    (x' : StrongDual 𝕜 X) :
    x' ((dunfordLpCLM f hfp).liftDoubleDual h (hφ.toLp φ)) = ∫ s, φ s * x' (f s) ∂μ := by
  rw [← dual_def 𝕜 X, ContinuousLinearMap.inclusionInDoubleDual_liftDoubleDual,
    dunfordLpCLM_toLp]

/-- The value of the lift of the Dunford integration operator to `X` at the class of `𝟙_A φ`, for
`φ ∈ L^q(μ|_A)`, represents the integral of `φ • f` over the null-measurable set `A`. -/
theorem strongDual_apply_liftDoubleDual_dunfordLpCLM_toLp_indicator {φ : S → 𝕜} {A : Set S}
    (hA : NullMeasurableSet A μ) (hφ : MemLp φ q (μ.restrict A)) (x' : StrongDual 𝕜 X) :
    x' ((dunfordLpCLM f hfp).liftDoubleDual h
        (((memLp_indicator_iff_restrict hA).2 hφ).toLp _)) =
      ∫ s in A, x' (φ s • f s) ∂μ := by
  rw [← dual_def 𝕜 X, ContinuousLinearMap.inclusionInDoubleDual_liftDoubleDual,
    dunfordLpCLM_toLp, ← integral_indicator₀ hA]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  simp only [map_smul, smul_eq_mul, Set.indicator_mul_left]

/-- When the values of the Dunford integration operator lie in the canonical image of `X`, the
function `φ • f` is Pettis integrable on every null-measurable set `A`, for `φ ∈ L^q(μ|_A)`: its
integral over a measurable set `B` is represented by the value of the lift at the class of
`𝟙_{B ∩ A} φ`. -/
theorem pettisIntegrable_smul_restrict_of_dunfordLpCLM_mem_range
    (h : ∀ φ : Lp 𝕜 q μ, dunfordLpCLM f hfp φ ∈ Set.range (inclusionInDoubleDual 𝕜 X))
    {φ : S → 𝕜} {A : Set S} (hA : NullMeasurableSet A μ) (hφ : MemLp φ q (μ.restrict A)) :
    PettisIntegrable 𝕜 (φ • f) (μ.restrict A) := by
  refine pettisIntegrable_iff.2
    ⟨weaklyIntegrable_smul_of_memLp (fun x' ↦ (hfp x').restrict A) hφ, fun B hB ↦ ?_⟩
  have hφB : MemLp φ q (μ.restrict (B ∩ A)) := by
    rw [← Measure.restrict_restrict hB]
    exact hφ.restrict B
  refine ⟨(dunfordLpCLM f hfp).liftDoubleDual h
    (((memLp_indicator_iff_restrict (hB.nullMeasurableSet.inter hA)).2 hφB).toLp _), fun x' ↦ ?_⟩
  rw [strongDual_apply_liftDoubleDual_dunfordLpCLM_toLp_indicator (hB.nullMeasurableSet.inter hA)
    hφB, Measure.restrict_restrict hB]
  simp only [Pi.smul_apply']

/-- When the values of the Dunford integration operator lie in the canonical image of `X`, the
function `φ • f` is Pettis integrable for every scalar `φ ∈ L^q(μ)`. -/
theorem pettisIntegrable_smul_of_dunfordLpCLM_mem_range
    (h : ∀ φ : Lp 𝕜 q μ, dunfordLpCLM f hfp φ ∈ Set.range (inclusionInDoubleDual 𝕜 X))
    {φ : S → 𝕜} (hφ : MemLp φ q μ) : PettisIntegrable 𝕜 (φ • f) μ := by
  simpa only [Measure.restrict_univ] using
    pettisIntegrable_smul_restrict_of_dunfordLpCLM_mem_range h nullMeasurableSet_univ
      (hφ.restrict Set.univ)

/-- The value of the lift of the Dunford integration operator to `X` at the class of `𝟙_A φ`, for
`φ ∈ L^q(μ|_A)`, is the Pettis integral of `φ • f` over the null-measurable set `A`. -/
theorem liftDoubleDual_dunfordLpCLM_toLp_indicator {φ : S → 𝕜} {A : Set S}
    (hA : NullMeasurableSet A μ) (hφ : MemLp φ q (μ.restrict A)) :
    (dunfordLpCLM f hfp).liftDoubleDual h (((memLp_indicator_iff_restrict hA).2 hφ).toLp _) =
      pettisIntegral 𝕜 (μ.restrict A) (φ • f) :=
  ((pettisIntegrable_smul_restrict_of_dunfordLpCLM_mem_range h hA hφ).pettisIntegral_eq_iff.2
    (strongDual_apply_liftDoubleDual_dunfordLpCLM_toLp_indicator hA hφ)).symm

/-- The value of the lift of the Dunford integration operator to `X` at the class of `φ` is the
Pettis integral of `φ • f`. -/
theorem liftDoubleDual_dunfordLpCLM_toLp {φ : S → 𝕜} (hφ : MemLp φ q μ) :
    (dunfordLpCLM f hfp).liftDoubleDual h (hφ.toLp φ) = pettisIntegral 𝕜 μ (φ • f) :=
  ((pettisIntegrable_smul_of_dunfordLpCLM_mem_range h hφ).pettisIntegral_eq_iff.2 fun x' ↦ by
    rw [strongDual_apply_liftDoubleDual_dunfordLpCLM_toLp]
    simp only [Pi.smul_apply', map_smul, smul_eq_mul]).symm

/-- The lift of the Dunford integration operator to `X` has norm at most the norm of the
scalar-evaluation operator `x' ↦ [x' ∘ f]` from `X*` to `Lᵖ(μ)`. -/
theorem norm_liftDoubleDual_dunfordLpCLM_le :
    ‖(dunfordLpCLM f hfp).liftDoubleDual h‖ ≤ ‖scalarEvalLp f (.id 𝕜 (StrongDual 𝕜 X)) hfp‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦
    (ContinuousLinearMap.norm_liftDoubleDual_apply _ h φ).trans_le
      (norm_dunfordLpCLM_apply_le f hfp φ)

end LiftDoubleDual

end TauCeti
