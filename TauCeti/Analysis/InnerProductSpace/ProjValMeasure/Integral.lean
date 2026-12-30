/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Integral
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Basic
public import TauCeti.MeasureTheory.Function.SimpleFunc.Basic
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Order
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Integration of bounded Borel symbols against a projection-valued measure

For a projection-valued measure `P` on `X` acting on a complex Hilbert space `H`, this file
constructs the operator integral `P.integral f = ∫ f dP` of a bounded Borel symbol
`f : BoundedBorelFunction X` as a unital star algebra homomorphism
`BoundedBorelFunction X →⋆ₐ[ℂ] (H →L[ℂ] H)`.

On a simple symbol taking the value `c` on the measurable fibre `s ⁻¹' {c}`, the integral is
the finite sum `∑ c • P(s ⁻¹' {c})`. Rather than repeating the simple-function extension and
contraction bound here, `P.integral` specializes the shared POVM integration map
`P.toPosOpValMeasure.integral` from
`TauCeti/Analysis/InnerProductSpace/PosOpValMeasure/Integral.lean`, where contractivity is
proved via the C⋆-algebra Cauchy–Schwarz inequality and extension to all bounded Borel symbols
goes through `SimpleFunc.setToSimpleFunc` and `LinearMap.extendOfNorm`. Using `P.proj_inter` on
simple symbols and density of simple symbols upgrades the integration map to a unital star
algebra homomorphism.

The vector measure `B ↦ P(B) ξ` need not have finite variation, so this integral is not an
instance of integration against a vector measure; the underlying POVM construction handles the
continuous extension from simple functions.

## Main declarations

* `ProjValMeasure.integral`: the integral against `P`, a unital star algebra homomorphism.
* `ProjValMeasure.integral_ofSimpleFunc`: the integral of a simple symbol is the finite sum of
  its values times the projections of its fibres.
* `ProjValMeasure.integral_ofSimpleFunc_map`: the integral of `g ∘ s` for a simple function `s`
  is the combination `∑ g c • P(s ⁻¹' {c})` of the projections of its fibres.
* `ProjValMeasure.sum_proj_preimage_singleton`: the projections of the fibres of a simple function
  sum to the identity.
* `ProjValMeasure.eq_integral_of_continuous`: a continuous map agreeing with the integral on
  simple symbols is the integral.
* `ProjValMeasure.integral_indicator`, `ProjValMeasure.proj_mul_integral`, and
  `ProjValMeasure.integral_mul_proj`: the integral of a measurable indicator is the projection, and
  composing a projection with an integral restricts the symbol to that set.
* `ProjValMeasure.integral_mul_proj_of_eqOn`: if the symbol is constant on a measurable set,
  its integral acts by that scalar on the range of the corresponding projection.
* `ProjValMeasure.forall_commute_integral_iff`: an operator commutes with every integral iff it
  commutes with every projection.
* `ProjValMeasure.intertwines_integral_of_intertwines_proj`: a bounded linear operator
  intertwining the projections of two PVMs intertwines their bounded Borel integrals.
* `ProjValMeasure.integral_mem_closure_span_proj`: every integral lies in the norm closure of the
  complex linear span of the measurable-set projections.
* `ProjValMeasure.topologicalClosure_span_integral_eq`: the closed linear span of bounded Borel
  integrals applied to a family of vectors equals that of the spectral projections.
* `ProjValMeasure.integral_diag_eq_inner_integral` and `ProjValMeasure.inner_integral_star_left`:
  diagonal matrix elements of the integral and moving `P.integral (star g)` across the inner
  product.
* `ProjValMeasure.norm_integral_le`: a pointwise bound on the symbol bounds the operator norm.
* `ProjValMeasure.norm_integral_diag_sub_le` and `ProjValMeasure.abs_integral_diag_sub_le`:
  Lipschitz bounds for integrals against `P.diag` as a function of the vector.
* `ProjValMeasure.norm_sq_integral_apply`, `ProjValMeasure.enorm_sq_integral_apply`, and
  `ProjValMeasure.enorm_integral_apply_eq_eLpNorm`: the vector norm identities
  `‖(∫ f dP) ξ‖ ^ 2 = ∫ ‖f x‖ ^ 2 d(P.diag ξ)(x)`,
  `‖(∫ f dP) ξ‖ₑ ^ 2 = ∫⁻ ‖f x‖ₑ ^ 2 d(P.diag ξ)(x)`, and
  `‖(∫ f dP) ξ‖ₑ = eLpNorm f 2 (P.diag ξ)`.
* `ProjValMeasure.diag_integral`: the diagonal measure of `(∫ f dP) ξ` is `P.diag ξ` with density
  `x ↦ ‖f x‖ₑ ^ 2`.
* `ProjValMeasure.integral_apply_eq_zero_iff`: `(∫ f dP) ξ = 0` iff `f = 0` almost everywhere
  for `P.diag ξ`.
* `ProjValMeasure.isSelfAdjoint_integral_ofRealFunction`: real-valued bounded Borel symbols
  integrate to self-adjoint operators.
* `ProjValMeasure.integral_exp`: exponential compatibility
  `P.integral (NormedSpace.exp f) = NormedSpace.exp (P.integral f)`.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 12.21.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer GTM 265, 2012,
  Section 4.2.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace TauCeti
namespace ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## The integral of a bounded Borel symbol -/

/-- The **integral** of a bounded Borel symbol against a projection-valued measure `P`,
`P.integral f = ∫ f dP`, as a unital star algebra homomorphism. It is built on the underlying
POVM integration map `P.toPosOpValMeasure.integral`, adding multiplicativity on simple symbols
and passing to the limit by continuity; see `eq_integral_of_continuous`. -/
def integral (P : ProjValMeasure X H) : BoundedBorelFunction X →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := P.toPosOpValMeasure.integral
  map_zero' := map_zero P.toPosOpValMeasure.integral
  map_add' := map_add P.toPosOpValMeasure.integral
  map_one' := P.toPosOpValMeasure.integral_one
  map_mul' f g := by
    induction f, g using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on₂ with
    | hp =>
      exact isClosed_eq (P.toPosOpValMeasure.continuous_integral.comp
          (continuous_fst.mul continuous_snd))
        ((P.toPosOpValMeasure.continuous_integral.comp continuous_fst).mul
          (P.toPosOpValMeasure.continuous_integral.comp continuous_snd))
    | h s t =>
      rw [← map_mul BoundedBorelFunction.ofSimpleFunc]
      induction s using SimpleFunc.induction with
      | const c hA =>
        induction t using SimpleFunc.induction with
        | const d hB =>
          simp only [SimpleFunc.const_zero, SimpleFunc.piecewise_zero_mul_piecewise_zero,
            SimpleFunc.const_mul_const, BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero,
            map_smul, PosOpValMeasure.integral_indicator, toPosOpValMeasure_effect,
            smul_mul_smul_comm, P.proj_inter]
        | add _ ht₁ ht₂ =>
          simp only [mul_add, map_add, ht₁, ht₂]
      | add _ hs₁ hs₂ =>
        simp only [add_mul, map_add, hs₁, hs₂]
  commutes' c := by
    rw [P.toPosOpValMeasure.integral_algebraMap, Algebra.algebraMap_eq_smul_one]
  map_star' := P.toPosOpValMeasure.integral.map_star

/-- Integrating against `P.toPosOpValMeasure` agrees with integrating against `P`. -/
@[simp]
theorem toPosOpValMeasure_integral (P : ProjValMeasure X H) (f : BoundedBorelFunction X) :
    P.toPosOpValMeasure.integral f = P.integral f :=
  (rfl)

/-- The integral against `P` is continuous for the supremum norm on symbols, so uniform limits of
symbols have the limiting integral. -/
theorem continuous_integral (P : ProjValMeasure X H) : Continuous P.integral :=
  P.toPosOpValMeasure.continuous_integral

/-- A continuous map on bounded Borel symbols that agrees with `P.integral` on simple symbols is
`P.integral`, since simple symbols are dense. -/
theorem eq_integral_of_continuous (P : ProjValMeasure X H)
    {Φ : BoundedBorelFunction X → H →L[ℂ] H} (hΦ : Continuous Φ)
    (h : ∀ s, Φ (BoundedBorelFunction.ofSimpleFunc s) =
      P.integral (BoundedBorelFunction.ofSimpleFunc s)) :
    Φ = ⇑P.integral :=
  P.toPosOpValMeasure.eq_integral_of_continuous hΦ h

/-- The integral of a simple symbol `s` is `∑ c • P(s ⁻¹' {c})`, the sum running over the values
of `s`. -/
theorem integral_ofSimpleFunc (P : ProjValMeasure X H) (s : SimpleFunc X ℂ) :
    P.integral (BoundedBorelFunction.ofSimpleFunc s) =
      ∑ c ∈ s.range, c • P.proj (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  simpa using P.toPosOpValMeasure.integral_ofSimpleFunc s

/-- Integrating a constant scalar symbol gives the corresponding scalar multiple of the identity. -/
@[simp]
theorem integral_algebraMap (P : ProjValMeasure X H) (c : ℂ) :
    P.integral (algebraMap ℂ (BoundedBorelFunction X) c) = c • (1 : H →L[ℂ] H) :=
  P.toPosOpValMeasure.integral_algebraMap c

/-- The integral of the indicator of a measurable set `B` is the projection `P(B)`. -/
@[simp]
theorem integral_indicator (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B) :
    P.integral (BoundedBorelFunction.indicator B hB 1) = P.proj B hB := by
  rw [← toPosOpValMeasure_integral, PosOpValMeasure.integral_indicator, toPosOpValMeasure_effect]

/-- The integral of the symbol `g ∘ s`, for a simple function `s` with values in any type, is the
combination `∑ g c • P(s ⁻¹' {c})` of the projections of the fibres of `s`. -/
theorem integral_ofSimpleFunc_map {β : Type*} (P : ProjValMeasure X H) (s : SimpleFunc X β)
    (g : β → ℂ) :
    P.integral (BoundedBorelFunction.ofSimpleFunc (s.map g)) =
      ∑ c ∈ s.range, g c • P.proj (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  simpa using P.toPosOpValMeasure.integral_ofSimpleFunc_map s g

/-- The projections `P(s ⁻¹' {c})` of the fibres of a simple function `s` sum to the identity:
the fibres partition `X`. -/
theorem sum_proj_preimage_singleton {β : Type*} (P : ProjValMeasure X H) (s : SimpleFunc X β) :
    ∑ c ∈ s.range, P.proj (s ⁻¹' {c}) (s.measurableSet_fiber c) = 1 := by
  simpa using P.toPosOpValMeasure.sum_effect_preimage_singleton s

/-- Multiplying an operator integral on the left by `P(B)` restricts the symbol to `B`. -/
theorem proj_mul_integral (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B)
    (f : BoundedBorelFunction X) :
    P.proj B hB * P.integral f = P.integral (BoundedBorelFunction.indicator B hB f) := by
  rw [← P.integral_indicator hB, ← map_mul, BoundedBorelFunction.indicator_one_mul]

/-- Multiplying an operator integral on the right by `P(B)` restricts the symbol to `B`. -/
theorem integral_mul_proj (P : ProjValMeasure X H) (f : BoundedBorelFunction X) {B : Set X}
    (hB : MeasurableSet B) :
    P.integral f * P.proj B hB = P.integral (BoundedBorelFunction.indicator B hB f) := by
  rw [← P.integral_indicator hB, ← map_mul, BoundedBorelFunction.mul_indicator_one]

/-- If `f` equals `c` on `B`, its integral acts by `c` on the range of `P(B)`. -/
theorem integral_mul_proj_of_eqOn (P : ProjValMeasure X H) (f : BoundedBorelFunction X)
    {B : Set X} (hB : MeasurableSet B) {c : ℂ} (hf : Set.EqOn f (fun _ => c) B) :
    P.integral f * P.proj B hB = c • P.proj B hB := by
  rw [P.integral_mul_proj, ← P.integral_indicator, ← map_smul]
  congr 1
  ext x
  simp only [smul_apply, BoundedBorelFunction.indicator_apply, FunLike.coe_one,
    Set.indicator_congr hf, Set.smul_indicator_one_apply]

/-- Applying `P(B)` to `(∫ f dP) ξ` gives `(∫ 1_B f dP) ξ`. -/
theorem proj_integral_apply (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B)
    (f : BoundedBorelFunction X) (ξ : H) :
    P.proj B hB (P.integral f ξ) = P.integral (BoundedBorelFunction.indicator B hB f) ξ := by
  rw [← mul_apply_eq_comp, P.proj_mul_integral]

/-- Applying `∫ f dP` to `P(B) ξ` gives `(∫ 1_B f dP) ξ`. -/
theorem integral_proj_apply (P : ProjValMeasure X H) (f : BoundedBorelFunction X) {B : Set X}
    (hB : MeasurableSet B) (ξ : H) :
    P.integral f (P.proj B hB ξ) = P.integral (BoundedBorelFunction.indicator B hB f) ξ := by
  rw [← mul_apply_eq_comp, P.integral_mul_proj]

/-- An operator commutes with the integral of every bounded Borel symbol iff it commutes with the
projection of every measurable set: integrals of simple symbols are linear combinations of
projections, and simple symbols are dense. -/
theorem forall_commute_integral_iff (P : ProjValMeasure X H) (A : H →L[ℂ] H) :
    (∀ f, Commute A (P.integral f)) ↔ ∀ B hB, Commute A (P.proj B hB) := by
  refine ⟨fun h B hB => P.integral_indicator hB ▸ h _, fun h f => ?_⟩
  induction f using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.mul P.continuous_integral)
      (P.continuous_integral.mul continuous_const)
  | ih s =>
    rw [integral_ofSimpleFunc]
    exact Commute.sum_right _ _ _ fun c _ => (h _ _).smul_right c

/-- If a bounded linear operator `U : H →L[ℂ] H'` intertwines the spectral projections of
`P` and `Q`, then it intertwines their bounded Borel integrals. -/
theorem intertwines_integral_of_intertwines_proj
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (P : ProjValMeasure X H) (Q : ProjValMeasure X H') (U : H →L[ℂ] H')
    (hUQ : ∀ (B : Set X) (hB : MeasurableSet B) (x : H),
      U (P.proj B hB x) = Q.proj B hB (U x))
    (g : BoundedBorelFunction X) (x : H) :
    U (P.integral g x) = Q.integral g (U x) := by
  simpa using P.toPosOpValMeasure.intertwines_integral_of_intertwines_effect
    Q.toPosOpValMeasure U (by simpa using hUQ) g x

/-- Every integral against `P` lies in the operator-norm closure of the complex linear span of the
measurable-set projections of `P`. -/
theorem integral_mem_closure_span_proj (P : ProjValMeasure X H) (f : BoundedBorelFunction X) :
    P.integral f ∈
      closure (Submodule.span ℂ {p | ∃ B hB, P.proj B hB = p} : Set (H →L[ℂ] H)) := by
  simpa using P.toPosOpValMeasure.integral_mem_closure_span_effect f

/-- For any PVM `P` and any family of vectors `v : ι → H`, the closed linear span of the bounded
Borel integrals `P.integral g (v i)` equals the closed linear span of the spectral projections
`P.proj B hB (v i)`. -/
theorem topologicalClosure_span_integral_eq {ι : Type*} (P : ProjValMeasure X H) (v : ι → H) :
    (Submodule.span ℂ {x : H |
      ∃ (g : BoundedBorelFunction X) (i : ι), x = P.integral g (v i)}).topologicalClosure =
    (Submodule.span ℂ {x : H |
      ∃ (B : Set X) (hB : MeasurableSet B) (i : ι), x = P.proj B hB (v i)}).topologicalClosure := by
  simpa using P.toPosOpValMeasure.topologicalClosure_span_integral_eq v

/-- Diagonal matrix elements of the integral are integrals against the diagonal measures:
`∫ f d(P.diag ξ) = ⟪ξ, (∫ f dP) ξ⟫`. -/
theorem integral_diag_eq_inner_integral (P : ProjValMeasure X H) (f : BoundedBorelFunction X)
    (ξ : H) : ∫ x, f x ∂(P.diag ξ) = ⟪ξ, P.integral f ξ⟫_ℂ := by
  simpa using P.toPosOpValMeasure.integral_diag_eq_inner_integral f ξ

/-- Moving `P.integral` with conjugated symbol across the inner product. -/
theorem inner_integral_star_left (P : ProjValMeasure X H) (g : BoundedBorelFunction X)
    (y x : H) :
    ⟪P.integral (star g) y, x⟫_ℂ = ⟪y, P.integral g x⟫_ℂ := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- A pointwise bound `‖f x‖ ≤ M` on a symbol bounds the operator norm of its integral. This
includes an empty space, where every symbol and every operator integral has norm zero. -/
theorem norm_integral_le (P : ProjValMeasure X H) {f : BoundedBorelFunction X} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, ‖f x‖ ≤ M) : ‖P.integral f‖ ≤ M :=
  (NonUnitalStarAlgHom.norm_apply_le P.integral f).trans
    ((BoundedBorelFunction.norm_le hM).2 hf)

/-- Perturbation bound for integrals against diagonal measures:
`‖∫ f d(P.diag η) - ∫ f d(P.diag ξ)‖ ≤ ‖f‖ * (‖η‖ + ‖ξ‖) * ‖η - ξ‖`. -/
theorem norm_integral_diag_sub_le (P : ProjValMeasure X H) (f : BoundedBorelFunction X)
    (ξ η : H) :
    ‖(∫ x, f x ∂(P.diag η)) - ∫ x, f x ∂(P.diag ξ)‖ ≤ ‖f‖ * (‖η‖ + ‖ξ‖) * ‖η - ξ‖ := by
  have hnorm : ‖P.integral f‖ ≤ ‖f‖ := NonUnitalStarAlgHom.norm_apply_le P.integral f
  have heq : (∫ x, f x ∂(P.diag η)) - ∫ x, f x ∂(P.diag ξ) =
      ⟪η - ξ, P.integral f η⟫_ℂ + ⟪ξ, P.integral f (η - ξ)⟫_ℂ := by
    rw [P.integral_diag_eq_inner_integral, P.integral_diag_eq_inner_integral,
      inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [heq]
  calc ‖⟪η - ξ, P.integral f η⟫_ℂ + ⟪ξ, P.integral f (η - ξ)⟫_ℂ‖
    _ ≤ ‖⟪η - ξ, P.integral f η⟫_ℂ‖ + ‖⟪ξ, P.integral f (η - ξ)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖η - ξ‖ * ‖P.integral f η‖ + ‖ξ‖ * ‖P.integral f (η - ξ)‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖η - ξ‖ * (‖f‖ * ‖η‖) + ‖ξ‖ * (‖f‖ * ‖η - ξ‖) := by
        gcongr
        · exact ((P.integral f).le_opNorm η).trans
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
        · exact ((P.integral f).le_opNorm (η - ξ)).trans
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    _ = ‖f‖ * (‖η‖ + ‖ξ‖) * ‖η - ξ‖ := by ring

/-- Perturbation bound for integrals of bounded measurable real-valued functions against diagonal
measures: `|∫ f d(P.diag η) - ∫ f d(P.diag ξ)| ≤ C * (‖η‖ + ‖ξ‖) * ‖η - ξ‖`. -/
theorem abs_integral_diag_sub_le (P : ProjValMeasure X H) {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ x, |f x| ≤ C) (ξ η : H) :
    |(∫ x, f x ∂(P.diag η)) - ∫ x, f x ∂(P.diag ξ)| ≤ C * (‖η‖ + ‖ξ‖) * ‖η - ξ‖ := by
  let fB : BoundedBorelFunction X :=
    BoundedBorelFunction.ofFunction (fun x ↦ (f x : ℂ))
      (Complex.continuous_ofReal.measurable.comp hf)
      ⟨C, hC, fun x ↦ by simpa [Complex.norm_real] using hfC x⟩
  have hfB_norm : ‖fB‖ ≤ C :=
    (BoundedBorelFunction.norm_le hC).mpr fun x ↦ by simpa [fB, Complex.norm_real] using hfC x
  have heq : ‖(((∫ x, f x ∂(P.diag η)) - ∫ x, f x ∂(P.diag ξ) : ℝ) : ℂ)‖ =
      ‖(∫ x, fB x ∂(P.diag η)) - ∫ x, fB x ∂(P.diag ξ)‖ := by
    push_cast
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    simp only [fB, BoundedBorelFunction.ofFunction_apply]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, heq]
  refine (P.norm_integral_diag_sub_le fB ξ η).trans ?_
  gcongr

/-- **Vector norm identity** for the integral against a projection-valued measure:
`‖(∫ f dP) ξ‖ ^ 2 = ∫ ‖f x‖ ^ 2 d(P.diag ξ)(x)`. -/
theorem norm_sq_integral_apply (P : ProjValMeasure X H) (f : BoundedBorelFunction X) (ξ : H) :
    ‖P.integral f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂(P.diag ξ) := by
  rw [norm_sq_apply_eq_re_inner_star_mul P.integral ξ f,
    ← P.integral_diag_eq_inner_integral]
  simp only [_root_.mul_apply, BoundedBorelFunction.star_apply, RCLike.star_def,
    integral_conj_mul_self, RCLike.ofReal_re]

/-- The integral of `f` vanishes on `ξ` exactly when `f` vanishes almost everywhere for the
diagonal measure `P.diag ξ`. -/
theorem integral_apply_eq_zero_iff (P : ProjValMeasure X H) (f : BoundedBorelFunction X)
    (ξ : H) : P.integral f ξ = 0 ↔ ⇑f =ᵐ[P.diag ξ] 0 := by
  rw [← norm_eq_zero, ← pow_eq_zero_iff (n := 2) two_ne_zero, norm_sq_integral_apply,
    integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (f.integrable_norm_pow (P.diag ξ) 2)]
  simp [EventuallyEq]

/-- The diagonal measure of `(∫ g dP) ξ` is `P.diag ξ` weighted by `x ↦ ‖g x‖ₑ ^ 2`. -/
@[simp]
theorem diag_integral (P : ProjValMeasure X H) (g : BoundedBorelFunction X) (ξ : H) :
    P.diag (P.integral g ξ) = (P.diag ξ).withDensity fun x => ‖g x‖ₑ ^ 2 := by
  have hint : Integrable (fun x => ‖g x‖ ^ 2) (P.diag ξ) := g.integrable_norm_pow (P.diag ξ) 2
  ext B hB
  have hind : (fun x => ‖BoundedBorelFunction.indicator B hB g x‖ ^ 2) =
      B.indicator fun x => ‖g x‖ ^ 2 := by
    ext x
    by_cases hx : x ∈ B <;> simp [hx]
  calc
    P.diag (P.integral g ξ) B = ENNReal.ofReal ((P.diag (P.integral g ξ) B).toReal) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal (∫ x in B, ‖g x‖ ^ 2 ∂(P.diag ξ)) := by
      rw [← P.norm_sq_proj_apply B hB, P.proj_integral_apply hB g ξ, P.norm_sq_integral_apply,
        hind, MeasureTheory.integral_indicator hB]
    _ = ∫⁻ x in B, ‖g x‖ₑ ^ 2 ∂(P.diag ξ) := by
      simpa only [ENNReal.rpow_two] using
        MeasureTheory.ofReal_setIntegral_norm_sq_eq hint.integrableOn
    _ = ((P.diag ξ).withDensity fun x => ‖g x‖ₑ ^ 2) B := (withDensity_apply _ hB).symm

/-- Integrating a real-valued bounded Borel symbol against a projection-valued measure yields a
self-adjoint operator. -/
theorem isSelfAdjoint_integral_ofRealFunction (P : ProjValMeasure X H) (g : X → ℝ)
    (hg : Measurable g) (hbound) :
    IsSelfAdjoint (P.integral (BoundedBorelFunction.ofRealFunction g hg hbound)) :=
  (BoundedBorelFunction.isSelfAdjoint_ofRealFunction g hg hbound).map P.integral

/-- **Exponential compatibility of projection-valued measure integrals.** For every bounded Borel
symbol `f : BoundedBorelFunction X`, `∫ exp f dP = exp (∫ f dP)`. -/
theorem integral_exp (P : ProjValMeasure X H) (f : BoundedBorelFunction X) :
    P.integral (NormedSpace.exp f) = NormedSpace.exp (P.integral f) := by
  let +nondep : NormedAlgebra ℚ (BoundedBorelFunction X) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp P.integral P.continuous_integral f

/-- The squared extended norm of `(∫ g dP) ξ` is the second moment of `‖g‖ₑ` against
`P.diag ξ`. -/
theorem enorm_sq_integral_apply (P : ProjValMeasure X H) (g : BoundedBorelFunction X)
    (ξ : H) :
    ‖P.integral g ξ‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂(P.diag ξ) := by
  rw [← P.diag_univ, P.diag_integral, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

/-- The extended norm of `(∫ g dP) ξ` is the `L²` seminorm `eLpNorm g 2 (P.diag ξ)`. -/
theorem enorm_integral_apply_eq_eLpNorm (P : ProjValMeasure X H) (g : BoundedBorelFunction X)
    (ξ : H) :
    ‖P.integral g ξ‖ₑ = eLpNorm g 2 (P.diag ξ) := by
  refine ENNReal.rpow_left_injective (show (2 : ℝ) ≠ 0 by norm_num) ?_
  dsimp only
  rw [ENNReal.rpow_two, P.enorm_sq_integral_apply,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      g.measurable.aestronglyMeasurable, ← ENNReal.rpow_mul]
  simp

end ProjValMeasure
end TauCeti
