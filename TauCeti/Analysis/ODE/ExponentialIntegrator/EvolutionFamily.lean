/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.VariationOfConstants
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Evolution families and mild solutions

An *evolution family* `U : ℝ → ℝ → E →L[ℝ] E` on a real normed space `E` represents the
two-parameter solution operator `U t s` from time `s` to time `t` (`s ≤ t`) of a linear
evolution equation `x' = A(t) x`. It satisfies `U t t = 1`, the cocycle law
`U t r ∘ U r s = U t s` for `s ≤ r ≤ t`, and strong continuity of `(t, s) ↦ U t s v` on
`{(t, s) | s ≤ t}` for every `v : E`.

In the convergence theory of exponential integrators, the linear part enters only through `U`
and a *growth bound* `‖U t s‖ ≤ M exp (ω (t - s))` (`s ≤ t`), rather than through `‖A(t)‖`.
A curve `x` is a *mild solution* on `[a, c]` of the semilinear equation
`x' = A(t) x + b(t) F(t, x)` with scalar weight `b` when it satisfies the variation-of-constants
identity

`x t = U t s (x s) + ∫ r in s..t, b r • U t r (F r (x r))`

for all `a ≤ s ≤ t ≤ c`.

## Main definitions and results

* `TauCeti.IsEvolutionFamily`: two-parameter evolution families on a real normed space.
* `TauCeti.HasGrowthBound`: the exponential growth bound `‖U t s‖ ≤ M exp (ω (t - s))`.
* `TauCeti.IsMildSolutionOn`: mild solutions on `[a, c]` via variation of constants.
* `TauCeti.IsEvolutionFamily.continuousOn_smul_apply_of_hasGrowthBound` and
  `TauCeti.IsEvolutionFamily.intervalIntegrable_smul_apply_of_hasGrowthBound`: continuity and
  interval integrability of the Duhamel integrand `r ↦ b r • U t r (g r)`.
* `TauCeti.isEvolutionFamily_propagator`, `TauCeti.hasGrowthBound_propagator_of_norm_le`, and
  `TauCeti.isMildSolutionOn_propagator_of_hasDerivWithinAt`: the propagator `TauCeti.propagator P`
  of a locally integrable (in particular continuous) operator family `P` is an evolution family
  (with `TauCeti.propagator_zero_eq_dysonSeriesLeft` equating `propagator P t 0` to
  `TauCeti.dysonSeriesLeft P t`), and differentiable solutions of `x' = P(t) x + b(t) F(t, x)` are
  mild solutions.
* `TauCeti.isEvolutionFamily_exp_smul` and `TauCeti.hasGrowthBound_exp_smul`: the constant-generator
  family `(t, s) ↦ exp ((t - s) • A)` and its growth bound `(1, ‖A‖)`.
* `TauCeti.isEvolutionFamily_exp_integral_smul_one` and
  `TauCeti.hasGrowthBound_exp_integral_smul_one`: the scalar linear family
  `(t, s) ↦ exp (∫ r in s..t, a r) • 1` and its growth bound `(1, ω)` when `a ≤ ω`.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.isEvolutionFamily`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.toEvolutionFamily`, and
  `TauCeti.Semigroups.IsMildSolution.isMildSolutionOn`: strongly continuous semigroups induce
  evolution families, and their homogeneous mild solutions agree on `[0, ∞)`.
-/

public section

open MeasureTheory NormedSpace Set intervalIntegral
open scoped Topology

noncomputable section

namespace TauCeti

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An **evolution family** `U : ℝ → ℝ → E →L[ℝ] E` on a real normed space `E`: `U t t = 1`,
`U t r ∘ U r s = U t s` for `s ≤ r ≤ t`, and `(t, s) ↦ U t s v` is continuous on `{(t, s) | s ≤ t}`
for every `v : E`. -/
structure IsEvolutionFamily (U : ℝ → ℝ → E →L[ℝ] E) : Prop where
  /-- The solution operator over an interval of length zero is the identity. -/
  apply_self : ∀ t, U t t = 1
  /-- Composition along consecutive intervals. -/
  comp : ∀ s r t, s ≤ r → r ≤ t → (U t r).comp (U r s) = U t s
  /-- Strong continuity on `{(t, s) | s ≤ t}`. -/
  continuousOn : ∀ v : E, ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2 v) {p | p.2 ≤ p.1}

theorem isEvolutionFamily_iff {U : ℝ → ℝ → E →L[ℝ] E} :
    IsEvolutionFamily U ↔
      (∀ t, U t t = 1) ∧
      (∀ s r t, s ≤ r → r ≤ t → (U t r).comp (U r s) = U t s) ∧
      (∀ v : E, ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2 v) {p | p.2 ≤ p.1}) :=
  ⟨fun h ↦ ⟨h.apply_self, h.comp, h.continuousOn⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsEvolutionFamily

variable {U : ℝ → ℝ → E →L[ℝ] E} (hU : IsEvolutionFamily U)
include hU

/-- Pointwise form of `IsEvolutionFamily.apply_self`: `U t t v = v`. -/
theorem apply_self_apply (t : ℝ) (v : E) : U t t v = v := by
  rw [hU.apply_self]
  rfl

/-- Pointwise form of `IsEvolutionFamily.comp`: `U t r (U r s v) = U t s v` for `s ≤ r ≤ t`. -/
theorem comp_apply {s r t : ℝ} (hsr : s ≤ r) (hrt : r ≤ t) (v : E) :
    U t r (U r s v) = U t s v := by
  rw [← ContinuousLinearMap.comp_apply, hU.comp s r t hsr hrt]

/-- Forward-time strong continuity of `t ↦ U t s v` on `[s, ∞)`. -/
theorem continuousOn_left (s : ℝ) (v : E) :
    ContinuousOn (fun t ↦ U t s v) (Ici s) :=
  (hU.continuousOn v).comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ ht ↦ ht

/-- Backward-time strong continuity of `s ↦ U t s v` on `(-∞, t]`. -/
theorem continuousOn_right (t : ℝ) (v : E) :
    ContinuousOn (fun s ↦ U t s v) (Iic t) :=
  (hU.continuousOn v).comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hs ↦ hs

/-- Backward-time strong continuity of `s ↦ U t s v` on `[a, t]`. -/
theorem continuousOn_right_Icc (a t : ℝ) (v : E) :
    ContinuousOn (fun s ↦ U t s v) (Icc a t) :=
  (hU.continuousOn_right t v).mono fun _ hs ↦ hs.2

end IsEvolutionFamily

/-- The **exponential growth bound** `‖U t s‖ ≤ M * exp (ω * (t - s))` for `s ≤ t`. -/
def HasGrowthBound (U : ℝ → ℝ → E →L[ℝ] E) (M ω : ℝ) : Prop :=
  ∀ s t, s ≤ t → ‖U t s‖ ≤ M * Real.exp (ω * (t - s))

theorem hasGrowthBound_iff {U : ℝ → ℝ → E →L[ℝ] E} {M ω : ℝ} :
    HasGrowthBound U M ω ↔ ∀ s t, s ≤ t → ‖U t s‖ ≤ M * Real.exp (ω * (t - s)) :=
  Iff.rfl

namespace HasGrowthBound

variable {U : ℝ → ℝ → E →L[ℝ] E} {M ω : ℝ}

/-- Operator-norm bound from a growth bound for `s ≤ t`. -/
theorem norm_le (hUg : HasGrowthBound U M ω) {s t : ℝ} (hst : s ≤ t) :
    ‖U t s‖ ≤ M * Real.exp (ω * (t - s)) :=
  hUg s t hst

/-- Vector-norm bound from a growth bound for `s ≤ t`. -/
theorem norm_apply_le (hUg : HasGrowthBound U M ω) {s t : ℝ} (hst : s ≤ t) (v : E) :
    ‖U t s v‖ ≤ M * Real.exp (ω * (t - s)) * ‖v‖ :=
  (U t s).le_of_opNorm_le (hUg s t hst) v

/-- The multiplicative constant in a growth bound is always nonnegative. -/
theorem nonneg (hUg : HasGrowthBound U M ω) : 0 ≤ M := by
  have h := hUg 0 0 le_rfl
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h
  exact (norm_nonneg _).trans h

/-- For an evolution family on a nontrivial space, any growth bound has `1 ≤ M`. -/
theorem one_le [Nontrivial E] (hU : IsEvolutionFamily U) (hUg : HasGrowthBound U M ω) :
    1 ≤ M := by
  have h := hUg 0 0 le_rfl
  simpa [hU.apply_self 0] using h

/-- Monotonicity of a growth bound in both `M` and `ω`. -/
theorem mono (hUg : HasGrowthBound U M ω) {M' ω' : ℝ} (hM : M ≤ M') (hω : ω ≤ ω') :
    HasGrowthBound U M' ω' := by
  intro s t hst
  have hM0 := hUg.nonneg
  have hexp : Real.exp (ω * (t - s)) ≤ Real.exp (ω' * (t - s)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hω (sub_nonneg.mpr hst))
  exact (hUg s t hst).trans (mul_le_mul hM hexp (Real.exp_nonneg _) (hM0.trans hM))

/-- Monotonicity of a growth bound in the exponential rate `ω`. -/
theorem mono_omega (hUg : HasGrowthBound U M ω) {ω' : ℝ} (hω : ω ≤ ω') :
    HasGrowthBound U M ω' :=
  hUg.mono le_rfl hω

/-- Monotonicity of a growth bound in the multiplicative constant `M`. -/
theorem mono_const (hUg : HasGrowthBound U M ω) {M' : ℝ} (hM : M ≤ M') :
    HasGrowthBound U M' ω :=
  hUg.mono hM le_rfl

/-- A growth bound with nonpositive rate `ω ≤ 0` implies the growth bound with rate `0`. -/
theorem zero_of_nonpos (hUg : HasGrowthBound U M ω) (hω : ω ≤ 0) :
    HasGrowthBound U M 0 :=
  hUg.mono_omega hω

/-- Envelope bound over an elapsed time at most `T`: `‖U t s‖ ≤ M * exp (max ω 0 * T)` whenever
`s ≤ t` and `t - s ≤ T`. -/
theorem norm_le_mul_exp_max_zero_mul (hUg : HasGrowthBound U M ω) {s t T : ℝ}
    (hst : s ≤ t) (hT : t - s ≤ T) :
    ‖U t s‖ ≤ M * Real.exp (max ω 0 * T) := by
  refine ((hUg.mono_omega (le_max_left ω 0)).norm_le hst).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT (le_max_right ω 0))) hUg.nonneg

end HasGrowthBound

/-- `x` is a **mild solution** on `[a, c]` of the semilinear equation with evolution family `U`,
scalar weight `b` and nonlinearity `F`: for all `a ≤ s ≤ t ≤ c`,
`x t = U t s (x s) + ∫ r in s..t, b r • U t r (F r (x r))`. -/
def IsMildSolutionOn (U : ℝ → ℝ → E →L[ℝ] E) (b : ℝ → ℝ) (F : ℝ → E → E) (x : ℝ → E)
    (a c : ℝ) : Prop :=
  ∀ s t, a ≤ s → s ≤ t → t ≤ c →
    x t = U t s (x s) + ∫ r in s..t, b r • U t r (F r (x r))

theorem isMildSolutionOn_iff {U : ℝ → ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {F : ℝ → E → E}
    {x : ℝ → E} {a c : ℝ} :
    IsMildSolutionOn U b F x a c ↔
      ∀ s t, a ≤ s → s ≤ t → t ≤ c →
        x t = U t s (x s) + ∫ r in s..t, b r • U t r (F r (x r)) :=
  Iff.rfl

namespace IsMildSolutionOn

/-- Extract the variation-of-constants identity on a subinterval `[s, t] ⊆ [a, c]`. -/
theorem eq {U : ℝ → ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {F : ℝ → E → E} {x : ℝ → E} {a c : ℝ}
    (hx : IsMildSolutionOn U b F x a c) {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htc : t ≤ c) :
    x t = U t s (x s) + ∫ r in s..t, b r • U t r (F r (x r)) :=
  hx s t has hst htc

/-- Restrict a mild solution to a smaller interval `[a', c'] ⊆ [a, c]`. -/
theorem mono {U : ℝ → ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {F : ℝ → E → E} {x : ℝ → E} {a c a' c' : ℝ}
    (hx : IsMildSolutionOn U b F x a c) (haa' : a ≤ a') (hc'c : c' ≤ c) :
    IsMildSolutionOn U b F x a' c' :=
  fun _ _ has hst htc ↦ hx _ _ (haa'.trans has) hst (htc.trans hc'c)

/-- With zero nonlinearity `F = 0`, a mild solution is simply an orbit of `U`. -/
theorem zero_iff {U : ℝ → ℝ → E →L[ℝ] E} {b : ℝ → ℝ} {x : ℝ → E} {a c : ℝ} :
    IsMildSolutionOn U b 0 x a c ↔
      ∀ s t, a ≤ s → s ≤ t → t ≤ c → x t = U t s (x s) := by
  simp [IsMildSolutionOn]

end IsMildSolutionOn

end Definitions

section IntegrandContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `U` is an evolution family with a growth bound and `g` is continuous on `[a, t]`, then
`r ↦ U t r (g r)` is continuous on `[a, t]`. -/
theorem IsEvolutionFamily.continuousOn_apply_of_hasGrowthBound
    {U : ℝ → ℝ → E →L[ℝ] E} {M ω a t : ℝ} {g : ℝ → E}
    (hU : IsEvolutionFamily U) (hUg : HasGrowthBound U M ω) (hg : ContinuousOn g (Icc a t)) :
    ContinuousOn (fun r ↦ U t r (g r)) (Icc a t) := by
  intro r₀ hr₀
  have hbound : ∀ᶠ r in 𝓝[Icc a t] r₀, ‖U t r‖ ≤ M * Real.exp (max ω 0 * (t - a)) := by
    refine eventually_nhdsWithin_of_forall fun r hr ↦ ?_
    exact hUg.norm_le_mul_exp_max_zero_mul hr.2 (sub_le_sub_left hr.1 t)
  exact ContinuousLinearMap.tendsto_apply_of_eventually_norm_le hbound
    (hU.continuousOn_right_Icc a t (g r₀) r₀ hr₀) (hg r₀ hr₀)

/-- If `U` is an evolution family with a growth bound and `b`, `g` are continuous on `[a, t]`, then
`r ↦ b r • U t r (g r)` is continuous on `[a, t]`. -/
theorem IsEvolutionFamily.continuousOn_smul_apply_of_hasGrowthBound
    {U : ℝ → ℝ → E →L[ℝ] E} {M ω a t : ℝ} {b : ℝ → ℝ} {g : ℝ → E}
    (hU : IsEvolutionFamily U) (hUg : HasGrowthBound U M ω)
    (hb : ContinuousOn b (Icc a t)) (hg : ContinuousOn g (Icc a t)) :
    ContinuousOn (fun r ↦ b r • U t r (g r)) (Icc a t) :=
  hb.smul (hU.continuousOn_apply_of_hasGrowthBound hUg hg)

/-- If `U` is an evolution family with a growth bound and `b`, `g` are continuous on `[a, t]`, then
`r ↦ b r • U t r (g r)` is interval integrable on `s..t` for `a ≤ s ≤ t`. -/
theorem IsEvolutionFamily.intervalIntegrable_smul_apply_of_hasGrowthBound
    {U : ℝ → ℝ → E →L[ℝ] E} {M ω a s t : ℝ} {b : ℝ → ℝ} {g : ℝ → E}
    (hU : IsEvolutionFamily U) (hUg : HasGrowthBound U M ω)
    (hb : ContinuousOn b (Icc a t)) (hg : ContinuousOn g (Icc a t))
    (has : a ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r ↦ b r • U t r (g r)) volume s t := by
  refine ((hU.continuousOn_smul_apply_of_hasGrowthBound hUg hb hg).mono
    (uIcc_subset_Icc ⟨has, hst⟩ ⟨has.trans hst, le_rfl⟩)).intervalIntegrable

end IntegrandContinuity

section Families

section Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The constant-identity family `(t, s) ↦ 1` is an evolution family. -/
theorem isEvolutionFamily_one :
    IsEvolutionFamily (fun _ _ : ℝ ↦ (1 : E →L[ℝ] E)) where
  apply_self _ := rfl
  comp _ _ _ _ _ := ContinuousLinearMap.comp_id 1
  continuousOn _ := continuousOn_const

/-- The constant-identity family has growth bound `(1, 0)`. -/
theorem hasGrowthBound_one :
    HasGrowthBound (fun _ _ : ℝ ↦ (1 : E →L[ℝ] E)) 1 0 := by
  intro _ _ _
  simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le

end Trivial

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Scalar linear parts.** For a locally integrable function `a : ℝ → ℝ`,
`U t s = exp (∫ r in s..t, a r) • 1` is an evolution family on any real normed space. -/
theorem isEvolutionFamily_exp_integral_smul_one {a : ℝ → ℝ} (ha : LocallyIntegrable a) :
    IsEvolutionFamily (fun t s ↦ Real.exp (∫ r in s..t, a r) • (1 : E →L[ℝ] E)) where
  apply_self t := by simp
  comp s r t _ _ := by
    have h1 : IntervalIntegrable a volume s r :=
      (ha.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have h2 : IntervalIntegrable a volume r t :=
      (ha.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add,
      add_comm (∫ u in r..t, a u) (∫ u in s..r, a u),
      intervalIntegral.integral_add_adjacent_intervals h1 h2]
  continuousOn v := by
    have hprim : Continuous fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, a r :=
      intervalIntegral.continuous_primitive
        (fun u w ↦ (ha.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0
    have hint : Continuous fun p : ℝ × ℝ ↦ ∫ r in p.2..p.1, a r := by
      have heq : (fun p : ℝ × ℝ ↦ ∫ r in p.2..p.1, a r) =
          fun p : ℝ × ℝ ↦ (∫ r in (0 : ℝ)..p.1, a r) - ∫ r in (0 : ℝ)..p.2, a r := by
        ext p
        exact (intervalIntegral.integral_interval_sub_left
          ((ha.integrableOn_isCompact isCompact_uIcc).intervalIntegrable)
          ((ha.integrableOn_isCompact isCompact_uIcc).intervalIntegrable)).symm
      rw [heq]
      exact (hprim.comp continuous_fst).sub (hprim.comp continuous_snd)
    exact ((hint.rexp.smul continuous_const).clm_apply continuous_const).continuousOn

/-- **Growth bound for scalar linear parts.** If `a : ℝ → ℝ` is locally integrable and `a r ≤ ω`
for all `r`, then `U t s = exp (∫ r in s..t, a r) • 1` has growth bound `(1, ω)`. -/
theorem hasGrowthBound_exp_integral_smul_one {a : ℝ → ℝ} (ha : LocallyIntegrable a) {ω : ℝ}
    (hω : ∀ r, a r ≤ ω) :
    HasGrowthBound (fun t s ↦ Real.exp (∫ r in s..t, a r) • (1 : E →L[ℝ] E)) 1 ω := by
  intro s t hst
  have hint : ∫ r in s..t, a r ≤ ω * (t - s) := by
    have hmono := intervalIntegral.integral_mono_on hst
      (ha.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
      intervalIntegrable_const fun r _ ↦ hω r
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  calc ‖Real.exp (∫ r in s..t, a r) • (1 : E →L[ℝ] E)‖
      = Real.exp (∫ r in s..t, a r) * ‖(1 : E →L[ℝ] E)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp (∫ r in s..t, a r) * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_pos _).le
    _ ≤ 1 * Real.exp (ω * (t - s)) := by
        rw [mul_one, one_mul]
        exact Real.exp_le_exp.mpr hint

end Scalar

section Propagator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Bounded time-dependent linear parts.** For a locally integrable (in particular, continuous)
operator family `P : ℝ → E →L[ℝ] E` on a Banach space `E`, `TauCeti.propagator P` is an
evolution family. -/
theorem isEvolutionFamily_propagator {P : ℝ → E →L[ℝ] E} (hP : LocallyIntegrable P) :
    IsEvolutionFamily (propagator P) where
  apply_self t := propagator_self P t
  comp s r t hsr hrt := by
    have hPI : IntegrableOn P (Icc s t) := hP.integrableOn_isCompact isCompact_Icc
    exact propagator_comp_propagator hPI ⟨hsr, hrt⟩ ⟨le_rfl, hsr.trans hrt⟩
      ⟨hsr.trans hrt, le_rfl⟩
  continuousOn v := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ propagator P p.1 p.2 := by
      refine continuous_iff_continuousAt.2 fun p ↦ ?_
      have hPI : IntegrableOn P (Icc (min p.1 p.2 - 1) (max p.1 p.2 + 1)) :=
        hP.integrableOn_isCompact isCompact_Icc
      have h1 : min p.1 p.2 - 1 < p.1 := by linarith [min_le_left p.1 p.2]
      have h2 : p.1 < max p.1 p.2 + 1 := by linarith [le_max_left p.1 p.2]
      have h3 : min p.1 p.2 - 1 < p.2 := by linarith [min_le_right p.1 p.2]
      have h4 : p.2 < max p.1 p.2 + 1 := by linarith [le_max_right p.1 p.2]
      have hnhds : Icc (min p.1 p.2 - 1) (max p.1 p.2 + 1) ×ˢ
          Icc (min p.1 p.2 - 1) (max p.1 p.2 + 1) ∈ 𝓝 p := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod (Icc_mem_nhds h1 h2) (Icc_mem_nhds h3 h4)
      exact (continuousOn_propagator hPI).continuousAt hnhds
    exact (hcont.clm_apply continuous_const).continuousOn

/-- **Growth bound from uniform norm bound on the linear part.** If `P` is locally integrable and
`‖P r‖ ≤ ω` for all `r`, then `TauCeti.propagator P` has growth bound `(1, ω)`. -/
theorem hasGrowthBound_propagator_of_norm_le {P : ℝ → E →L[ℝ] E} (hP : LocallyIntegrable P)
    {ω : ℝ} (hω : ∀ r, ‖P r‖ ≤ ω) :
    HasGrowthBound (propagator P) 1 ω := by
  intro s t hst
  rcases hst.eq_or_lt with rfl | _
  · simp only [propagator_self, sub_self, mul_zero, Real.exp_zero, mul_one]
    exact ContinuousLinearMap.norm_id_le
  · have hω0 : 0 ≤ ω := (norm_nonneg (P s)).trans (hω s)
    have hPst : IntervalIntegrable P volume s t :=
      (hP.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hnorm := norm_propagator_le_of_norm_le hPst intervalIntegrable_const
      (Filter.Eventually.of_forall fun r _ ↦ hω r)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hst) hω0), mul_comm (t - s) ω] at hnorm
    simpa only [one_mul] using hnorm

/-- **Differentiable solutions are mild solutions.** If `P` and `r ↦ b r • F r (x r)` are
integrable on `[a, c]` (in particular, continuous there) and `x` satisfies
`HasDerivWithinAt x (P r (x r) + b r • F r (x r)) (Icc a c) r` for all `r ∈ [a, c]`, then `x` is
a mild solution on `[a, c]` for `TauCeti.propagator P`. -/
theorem isMildSolutionOn_propagator_of_hasDerivWithinAt {P : ℝ → E →L[ℝ] E} {b : ℝ → ℝ}
    {F : ℝ → E → E} {x : ℝ → E} {a c : ℝ} (hP : IntegrableOn P (Icc a c))
    (hbF : IntegrableOn (fun r ↦ b r • F r (x r)) (Icc a c))
    (hx : ∀ r ∈ Icc a c, HasDerivWithinAt x (P r (x r) + b r • F r (x r)) (Icc a c) r) :
    IsMildSolutionOn (propagator P) b F x a c := by
  have hx_cont : ContinuousOn x (Icc a c) := fun r hr ↦ (hx r hr).continuousWithinAt
  have hPx : IntegrableOn (fun r ↦ P r (x r)) (Icc a c) :=
    hP.clm_apply_continuousOn hx_cont isCompact_Icc
  intro s t has hst htc
  have hint_eq : ∀ r ∈ Icc a c,
      x r = x s + ∫ u in s..r, (P u (x u) + b u • F u (x u)) := by
    intro r hr
    have hsub : uIcc s r ⊆ Icc a c := uIcc_subset_Icc ⟨has, hst.trans htc⟩ hr
    have hint : IntervalIntegrable (fun u ↦ P u (x u) + b u • F u (x u)) volume s r :=
      ((hPx.add hbF).mono_set hsub).intervalIntegrable
    have hr_int : x r - x s = ∫ u in s..r, (P u (x u) + b u • F u (x u)) := by
      rcases le_total s r with hsr | hrs
      · refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hsr
          (hx_cont.mono (Icc_subset_Icc has hr.2)) (fun u hu ↦ ?_) hint).symm
        have hau : a < u := has.trans_lt hu.1
        have huc : u < c := hu.2.trans_le hr.2
        exact ((hx u ⟨hau.le, huc.le⟩).hasDerivAt (Icc_mem_nhds hau huc)).hasDerivWithinAt
      · rw [intervalIntegral.integral_symm]
        have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hrs
          (hx_cont.mono (Icc_subset_Icc hr.1 (hst.trans htc))) (fun u hu ↦ ?_) hint.symm
        · rw [h, neg_sub]
        · have hau : a < u := hr.1.trans_lt hu.1
          have huc : u < c := hu.2.trans_le (hst.trans htc)
          exact ((hx u ⟨hau.le, huc.le⟩).hasDerivAt (Icc_mem_nhds hau huc)).hasDerivWithinAt
    exact eq_add_of_sub_eq' hr_int
  have hvoc := eq_propagator_apply_add_integral hP hbF
    ⟨has, hst.trans htc⟩ ⟨has.trans hst, htc⟩ hx_cont hint_eq
  refine hvoc.trans (congrArg (propagator P t s (x s) + ·) ?_)
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [ContinuousLinearMap.map_smul]

end Propagator

section Semigroups

open TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Semigroup evolution family from a growth bound.** Without requiring completeness of `X`, a
strongly continuous semigroup equipped with a growth bound yields an evolution family via
`U t s = S.realOperator (t - s)`. -/
theorem _root_.TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.isEvolutionFamily
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hb : S.HasGrowthBound ω M) :
    IsEvolutionFamily (fun t s ↦ S.realOperator (t - s)) where
  apply_self t := by simp [S.realOperator_zero, ContinuousLinearMap.one_def]
  comp s r t hsr hrt := by
    rw [← S.realOperator_add (t - r) (r - s) (sub_nonneg.mpr hrt) (sub_nonneg.mpr hsr),
      sub_add_sub_cancel]
  continuousOn v :=
    ((hb.continuous_realOperator_apply v).comp (continuous_fst.sub continuous_snd)).continuousOn

/-- **Semigroup evolution family on a Banach space.** Every strongly continuous semigroup `S` on a
Banach space defines an evolution family `U t s = S.realOperator (t - s)`. -/
theorem _root_.TauCeti.Semigroups.StronglyContinuousSemigroup.isEvolutionFamily [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) :
    IsEvolutionFamily (fun t s ↦ S.realOperator (t - s)) where
  apply_self t := by simp [S.realOperator_zero, ContinuousLinearMap.one_def]
  comp s r t hsr hrt := by
    rw [← S.realOperator_add (t - r) (r - s) (sub_nonneg.mpr hrt) (sub_nonneg.mpr hsr),
      sub_add_sub_cancel]
  continuousOn v :=
    ((S.continuous_realOperator_apply v).comp (continuous_fst.sub continuous_snd)).continuousOn

/-- A semigroup growth bound `S.HasGrowthBound ω M` gives the evolution-family growth bound
`HasGrowthBound (fun t s ↦ S.realOperator (t - s)) M ω`. -/
theorem _root_.TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.toEvolutionFamily
    {S : StronglyContinuousSemigroup X} {ω M : ℝ} (hb : S.HasGrowthBound ω M) :
    HasGrowthBound (fun t s ↦ S.realOperator (t - s)) M ω :=
  fun s t hst ↦ hb.bound (t - s) (sub_nonneg.mpr hst)

/-- **Agreement of mild solutions for `F = 0`.** Any Tau Ceti mild solution `u` of `u' = A u`
for the generator `A` of a strongly continuous semigroup `S` is a mild solution in the sense of
`TauCeti.IsMildSolutionOn` with `F = 0` on every `[a, c]` with `0 ≤ a`, for every weight `b`. -/
theorem _root_.TauCeti.Semigroups.IsMildSolution.isMildSolutionOn [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {x : X} {u : ℝ → X}
    (hu : IsMildSolution S.generator x u) (b : ℝ → ℝ) {a c : ℝ} (ha : 0 ≤ a) :
    IsMildSolutionOn (fun t s ↦ S.realOperator (t - s)) b 0 u a c := by
  rw [IsMildSolutionOn.zero_iff]
  intro s t has hst _
  rw [hu.eq_realOperator (ha.trans (has.trans hst)), hu.eq_realOperator (ha.trans has),
    ← S.realOperator_add_apply (t - s) s (sub_nonneg.mpr hst) (ha.trans has), sub_add_cancel]

end Semigroups

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Constant linear parts.** For `A : E →L[ℝ] E` on a Banach space,
`U t s = exp ((t - s) • A)` is an evolution family. -/
theorem isEvolutionFamily_exp_smul (A : E →L[ℝ] E) :
    IsEvolutionFamily (fun t s ↦ exp ((t - s) • A)) where
  apply_self t := by simp [ContinuousLinearMap.one_def]
  comp s r t _ _ := by
    rw [← ContinuousLinearMap.exp_add_smul, sub_add_sub_cancel]
  continuousOn v := by
    have hcont : Continuous fun p : ℝ × ℝ ↦ exp ((p.1 - p.2) • A) :=
      (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_fst.sub continuous_snd)
    exact (hcont.clm_apply continuous_const).continuousOn

/-- For `s ≤ t`, the constant-generator evolution family `exp ((t - s) • A)` agrees with the
semigroup `StronglyContinuousSemigroup.ofBounded A`. -/
theorem exp_smul_eq_ofBounded_realOperator (A : E →L[ℝ] E) {s t : ℝ} (hst : s ≤ t) :
    exp ((t - s) • A) =
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded A).realOperator (t - s) :=
  (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg A
    (sub_nonneg.mpr hst)).symm

/-- **Growth bound for constant linear parts.** On a Banach space,
`U t s = exp ((t - s) • A)` has growth bound `(1, ‖A‖)`. -/
theorem hasGrowthBound_exp_smul (A : E →L[ℝ] E) :
    HasGrowthBound (fun t s ↦ exp ((t - s) • A)) 1 ‖A‖ := by
  intro s t hst
  dsimp only
  rw [exp_smul_eq_ofBounded_realOperator A hst]
  exact (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound A).bound
    (t - s) (sub_nonneg.mpr hst)

end Constant

end Families

end TauCeti
