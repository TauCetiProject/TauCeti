/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AffineExponential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.SobolevCoefficient
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.PointwiseLimit

/-!
# Exponential gauge transformations of one-forms of Sobolev class

Let `∇` be a smooth connection on a vector bundle `V` over a compact manifold `M`, and `Q` a smooth
bilinear bundle map which turns a one-form `a` and a section `ξ` of `V` into a one-form `Q(a, ξ)`
with values in `V`. For `dim M < 2 s` the operator `∇_a ξ = ∇ ξ + Q(a, ξ)` is bounded from
`H^(s + 1)(V)` to `H^s(T*M ⊗ V)` for every `a` of class `H^s`
(`CovariantDerivative.sobolevCovariantDerivativeAddCLM`). Each `ξ ∈ H^(s + 1)(V)` thus gives an
affine vector field `a ↦ ∇_a ξ` on the Hilbert space `H^s(T*M ⊗ V)`. This file studies its time-one
flow

`a ↦ exp(ξ) · a = a + ∑ₙ (n + 1)!⁻¹ Q(·, ξ)ⁿ (∇_a ξ)`,

`CovariantDerivative.sobolevGaugeExp`. If `V = ad P` is the adjoint bundle of a principal bundle,
`∇` is induced by a connection `Θ` and `Q(a, ξ) = [a, ξ]`, then `∇_a ξ` is the infinitesimal
action of the gauge transformation `ξ` on the connection `Θ + a`. For smooth `ξ` and `a`,
`Θ + exp(ξ) · a` is the transform of `Θ + a` by the gauge transformation `exp ξ`
(`TauCeti.AssociatedBundle.sobolevGaugeExp_ofContMDiffSection_eq_expGaugeTransform`). The
definition applies to every `ξ` of class `H^(s + 1)`, not only smooth ones: it uses only the flow on
`H^s(T*M ⊗ V)`, and needs neither a gauge transformation `exp ξ` of that class nor a manifold
structure on the group of such transformations.

The map `(ξ, a) ↦ exp(ξ) · a` is analytic, has derivative `(ξ, b) ↦ ∇_{a₀} ξ + b` at `(0, a₀)`, and
`exp(-ξ)` inverts `exp(ξ)`. For smooth `ξ` and `a` it is computed fibrewise by the same series
(`CovariantDerivative.sobolevGaugeExp_ofContMDiffSection_eq_of_hasSum`): the partial sums converge
in `H^s` to `exp(ξ) · a` and pointwise to the fibrewise sum, and the two limits agree.

## Main definitions

* `CovariantDerivative.sobolevGaugeExp`: the time-one flow of `a ↦ ∇_a ξ` on one-forms of class
  `H^s`.
* `CovariantDerivative.sobolevGaugeExpHomeomorph`: the action of `ξ` as a homeomorphism.

## Main results

* `CovariantDerivative.hasDerivAt_sobolevGaugeExp_smul`,
  `CovariantDerivative.eq_sobolevGaugeExp_smul_of_hasDerivAt`: the flow equation and the uniqueness
  of its solutions.
* `CovariantDerivative.sobolevGaugeExp_add_smul`,
  `CovariantDerivative.sobolevGaugeExp_neg_sobolevGaugeExp`: the one-parameter group law and the
  inverse.
* `CovariantDerivative.hasSum_sobolevGaugeExp_sub_self`: the series.
* `CovariantDerivative.contDiff_sobolevGaugeExp`,
  `CovariantDerivative.hasFDerivAt_sobolevGaugeExp_zero`: joint analyticity and the derivative.
* `CovariantDerivative.sobolevGaugeExp_ofContMDiffSection_eq_of_hasSum`: the values on smooth
  sections.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2.1 (the action of gauge transformations of class `L²_(k + 1)` on connections of class
  `L²_k`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module TauCeti
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

-- Instance search does not find the operator norm on bilinear maps inside the space of trilinear
-- maps below.
attribute [local instance] instNormedAddCommGroupBilinearCLM instNormedSpaceBilinearCLM

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, E) F V)
  [ContMDiffCovariantDerivative cov ∞]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (Q : Cₛ^∞⟮𝓘(ℝ, E); (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E →L[ℝ] F,
    fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) →L[ℝ] V x →L[ℝ]
      TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯)
  {s : ℝ} (hs : finrank ℝ E < 2 * s)

/-- The linear part `ξ ↦ (a ↦ Q(a, ξ))` of the affine vector fields `a ↦ ∇ ξ + Q(a, ξ)`. -/
private def sobolevLinearPart :
    A.sobolevSpace (s + 1) →L[ℝ] B.sobolevSpace s →L[ℝ] B.sobolevSpace s :=
  (B.sobolevBilinOfFinrankLtTwoMulL A B Q hs).flip ∘L A.inclusion (lt_add_one s).le

private theorem sobolevCovariantDerivativeCLM_add_linearPart (a : B.sobolevSpace s) :
    cov.sobolevCovariantDerivativeCLM A B (le_refl (s + 1)) + (sobolevLinearPart A B Q hs).flip a =
      cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
        a := by
  ext1 ξ
  simp [sobolevCovariantDerivativeAddCLM_apply, sobolevLinearPart]

/-- **The exponential of an infinitesimal gauge transformation of class `H^(s + 1)`** acting on
one-forms of class `H^s`: for `ξ ∈ H^(s + 1)(V)`, the time-one flow of the affine vector field
`a ↦ ∇_a ξ = ∇ ξ + Q(a, ξ)` on `H^s(T*M ⊗ V)`, `dim M < 2 s`. -/
def sobolevGaugeExp (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) : B.sobolevSpace s :=
  ContinuousLinearMap.affineExp (sobolevLinearPart A B Q hs ξ)
    (cov.sobolevCovariantDerivativeCLM A B (le_refl (s + 1)) ξ) a

/-- Unfolding of `CovariantDerivative.sobolevGaugeExp` as the exponential of the affine vector field
`a ↦ ∇ ξ + Q(a, ξ)`. -/
theorem sobolevGaugeExp_def (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) :
    cov.sobolevGaugeExp A B Q hs ξ a = ContinuousLinearMap.affineExp
      (((B.sobolevBilinOfFinrankLtTwoMulL A B Q hs).flip ∘L A.inclusion (lt_add_one s).le) ξ)
      (cov.sobolevCovariantDerivativeCLM A B (le_refl (s + 1)) ξ) a :=
  (rfl)

/-- `exp(0) · a = a`. -/
@[simp]
theorem sobolevGaugeExp_zero (a : B.sobolevSpace s) : cov.sobolevGaugeExp A B Q hs 0 a = a := by
  rw [sobolevGaugeExp, (sobolevLinearPart A B Q hs).map_zero, ContinuousLinearMap.map_zero,
    ContinuousLinearMap.affineExp_zero, add_zero]

/-- `exp(-ξ) · (exp(ξ) · a) = a`. -/
@[simp]
theorem sobolevGaugeExp_neg_sobolevGaugeExp (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) :
    cov.sobolevGaugeExp A B Q hs (-ξ) (cov.sobolevGaugeExp A B Q hs ξ a) = a := by
  rw [sobolevGaugeExp, sobolevGaugeExp, (sobolevLinearPart A B Q hs).map_neg,
    ContinuousLinearMap.map_neg, ContinuousLinearMap.affineExp_neg_neg_affineExp]

/-- `exp(ξ) · (exp(-ξ) · a) = a`. -/
@[simp]
theorem sobolevGaugeExp_sobolevGaugeExp_neg (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) :
    cov.sobolevGaugeExp A B Q hs ξ (cov.sobolevGaugeExp A B Q hs (-ξ) a) = a := by
  simpa only [neg_neg] using cov.sobolevGaugeExp_neg_sobolevGaugeExp A B Q hs (-ξ) a

/-- **The one-parameter group law**: `exp((r + t) ξ) · a = exp(t ξ) · (exp(r ξ) · a)`. -/
theorem sobolevGaugeExp_add_smul (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) (r t : ℝ) :
    cov.sobolevGaugeExp A B Q hs ((r + t) • ξ) a =
      cov.sobolevGaugeExp A B Q hs (t • ξ) (cov.sobolevGaugeExp A B Q hs (r • ξ) a) := by
  simp only [sobolevGaugeExp, map_smul]
  exact ContinuousLinearMap.affineExp_add_smul _ _ a r t

/-- If `∇_a ξ = 0`, then `exp(ξ)` fixes `a`. -/
theorem sobolevGaugeExp_eq_self {ξ : A.sobolevSpace (s + 1)} {a : B.sobolevSpace s}
    (h : cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
      a ξ = 0) : cov.sobolevGaugeExp A B Q hs ξ a = a := by
  rw [← sobolevCovariantDerivativeCLM_add_linearPart, add_apply,
    ContinuousLinearMap.flip_apply] at h
  rw [sobolevGaugeExp]
  exact ContinuousLinearMap.affineExp_eq_self h

/-- **The flow equation.** The curve `t ↦ a_t = exp(t ξ) · a` satisfies `a_t' = ∇_{a_t} ξ`. -/
theorem hasDerivAt_sobolevGaugeExp_smul (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s)
    (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cov.sobolevGaugeExp A B Q hs (t • ξ) a)
      (cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
        (cov.sobolevGaugeExp A B Q hs (t • ξ) a) ξ) t := by
  rw [← sobolevCovariantDerivativeCLM_add_linearPart]
  exact ContinuousLinearMap.hasDerivAt_affineExp_comp_smul _ (sobolevLinearPart A B Q hs) ξ a t

/-- **Uniqueness of the flow.** A curve `y` with `y' = ∇_y ξ` is `t ↦ exp(t ξ) · y(0)`. -/
theorem eq_sobolevGaugeExp_smul_of_hasDerivAt {ξ : A.sobolevSpace (s + 1)}
    {y : ℝ → B.sobolevSpace s}
    (hy : ∀ t, HasDerivAt y (cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs
      (lt_add_one s).le le_rfl (y t) ξ) t) (t : ℝ) :
    y t = cov.sobolevGaugeExp A B Q hs (t • ξ) (y 0) := by
  simp only [← sobolevCovariantDerivativeCLM_add_linearPart, add_apply,
    ContinuousLinearMap.flip_apply] at hy
  rw [sobolevGaugeExp, map_smul, map_smul]
  exact ContinuousLinearMap.eq_affineExp_smul_of_hasDerivAt hy t

/-- **Joint analyticity**: `(ξ, a) ↦ exp(ξ) · a` is analytic, and in particular smooth, from
`H^(s + 1)(V) × H^s(T*M ⊗ V)` to `H^s(T*M ⊗ V)`. -/
theorem contDiff_sobolevGaugeExp {n : ℕ∞ω} :
    ContDiff ℝ n fun p : A.sobolevSpace (s + 1) × B.sobolevSpace s ↦
      cov.sobolevGaugeExp A B Q hs p.1 p.2 :=
  ContinuousLinearMap.contDiff_affineExp_comp _ _

/-- The exponential of an infinitesimal gauge transformation `ξ` of class `H^(s + 1)` as a
homeomorphism of the one-forms of class `H^s`, with inverse the exponential of `-ξ`. -/
def sobolevGaugeExpHomeomorph (ξ : A.sobolevSpace (s + 1)) :
    B.sobolevSpace s ≃ₜ B.sobolevSpace s where
  toFun := cov.sobolevGaugeExp A B Q hs ξ
  invFun := cov.sobolevGaugeExp A B Q hs (-ξ)
  left_inv := cov.sobolevGaugeExp_neg_sobolevGaugeExp A B Q hs ξ
  right_inv := cov.sobolevGaugeExp_sobolevGaugeExp_neg A B Q hs ξ
  continuous_toFun := (cov.contDiff_sobolevGaugeExp A B Q hs (n := 0)).continuous.comp
    (Continuous.prodMk_right ξ)
  continuous_invFun := (cov.contDiff_sobolevGaugeExp A B Q hs (n := 0)).continuous.comp
    (Continuous.prodMk_right (-ξ))

/-- The homeomorphism of `ξ` is the exponential action of `ξ`. -/
@[simp]
theorem sobolevGaugeExpHomeomorph_apply (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) :
    cov.sobolevGaugeExpHomeomorph A B Q hs ξ a = cov.sobolevGaugeExp A B Q hs ξ a :=
  (rfl)

/-- The inverse of the homeomorphism of `ξ` is the homeomorphism of `-ξ`. -/
@[simp]
theorem sobolevGaugeExpHomeomorph_symm (ξ : A.sobolevSpace (s + 1)) :
    (cov.sobolevGaugeExpHomeomorph A B Q hs ξ).symm = cov.sobolevGaugeExpHomeomorph A B Q hs (-ξ) :=
  Homeomorph.ext fun _ ↦ (rfl)

/-- **The infinitesimal action.** The derivative of `(ξ, a) ↦ exp(ξ) · a` at `(0, a₀)` is
`(ξ, b) ↦ ∇_{a₀} ξ + b`. -/
theorem hasFDerivAt_sobolevGaugeExp_zero (a₀ : B.sobolevSpace s) :
    HasFDerivAt (fun p : A.sobolevSpace (s + 1) × B.sobolevSpace s ↦
        cov.sobolevGaugeExp A B Q hs p.1 p.2)
      ((cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
        a₀).coprod (.id ℝ (B.sobolevSpace s))) (0, a₀) := by
  rw [← sobolevCovariantDerivativeCLM_add_linearPart]
  exact ContinuousLinearMap.hasFDerivAt_affineExp_comp_zero _ (sobolevLinearPart A B Q hs) a₀

/-- **The series of the exponential**: `exp(ξ) · a - a = ∑ₙ (n + 1)!⁻¹ Q(·, ξ)ⁿ (∇_a ξ)`, with
convergence in `H^s`. -/
theorem hasSum_sobolevGaugeExp_sub_self (ξ : A.sobolevSpace (s + 1)) (a : B.sobolevSpace s) :
    HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℝ)⁻¹ •
      ((fun b ↦ B.sobolevBilinOfFinrankLtTwoMulL A B Q hs b (A.inclusion (lt_add_one s).le ξ))^[n]
        (cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
          a ξ))) (cov.sobolevGaugeExp A B Q hs ξ a - a) := by
  rw [← sobolevCovariantDerivativeCLM_add_linearPart]
  -- The iterated map is `sobolevLinearPart A B Q hs ξ`, unfolded.
  exact ContinuousLinearMap.hasSum_affineExp_sub_self (sobolevLinearPart A B Q hs ξ)
    (cov.sobolevCovariantDerivativeCLM A B (le_refl (s + 1)) ξ) a

/-- **The exponential on smooth sections.** Let `ξ`, `η` and `ζ` be smooth, and suppose that at each
point `x` of `M` the one-form `ζ` is given by the series of the exponential in the fibre,
`ζ x - η x = ∑ₙ (n + 1)!⁻¹ Q(·, ξ x)ⁿ (∇ ξ x + Q(η x, ξ x))`. Then `exp(ξ) · η = ζ` in `H^s`. -/
theorem sobolevGaugeExp_ofContMDiffSection_eq_of_hasSum (ξ : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯)
    {η ζ : Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯}
    (hζ : ∀ x, HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℝ)⁻¹ • ((fun b ↦ Q x b (ξ x))^[n]
      (cov.smoothCovariantDerivative ξ x + Q x (η x) (ξ x)))) (ζ x - η x)) :
    cov.sobolevGaugeExp A B Q hs (A.ofContMDiffSection (s + 1) ξ) (B.ofContMDiffSection s η) =
      B.ofContMDiffSection s ζ := by
  -- The terms of the series of `exp(ξ) · η` are the classes of the smooth one-forms
  -- `Q(·, ξ)ⁿ (∇ ξ + Q(η, ξ))`; an `H^s` limit which is also a pointwise limit is determined by it.
  have hs0 : 0 ≤ s := by
    have : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
    linarith
  set τ : ℕ → Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯ := fun n ↦
    (fun b ↦ (Q.clmApply b).clmApply ξ)^[n]
      (cov.smoothCovariantDerivative ξ + (Q.clmApply η).clmApply ξ) with hτ
  have hτs (n : ℕ) : τ (n + 1) = (Q.clmApply (τ n)).clmApply ξ :=
    Function.iterate_succ_apply' _ _ _
  have h := cov.hasSum_sobolevGaugeExp_sub_self A B Q hs (A.ofContMDiffSection (s + 1) ξ)
    (B.ofContMDiffSection s η)
  have hterm (n : ℕ) : (fun b ↦ B.sobolevBilinOfFinrankLtTwoMulL A B Q hs b
      (A.inclusion (lt_add_one s).le (A.ofContMDiffSection (s + 1) ξ)))^[n]
        (cov.sobolevCovariantDerivativeAddCLM A B B Q (le_refl (s + 1)) hs (lt_add_one s).le le_rfl
          (B.ofContMDiffSection s η) (A.ofContMDiffSection (s + 1) ξ)) =
      B.ofContMDiffSection s (τ n) := by
    induction n with
    | zero => simp [hτ]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hτs, SquareChartPartition.inclusion_ofContMDiffSection,
        SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection]
  have hpt (n : ℕ) (x : M) : τ n x = (fun b ↦ Q x b (ξ x))^[n]
      (cov.smoothCovariantDerivative ξ x + Q x (η x) (ξ x)) := by
    induction n with
    | zero => simp [hτ]
    | succ n ih => rw [Function.iterate_succ_apply', ← ih, hτs]; simp
  simp only [hterm, ← map_smul] at h
  have := B.eq_ofContMDiffSection_of_hasSum hs0 (ζ := ζ - η) h fun x ↦ by
    simpa [hpt] using hζ x
  rw [map_sub] at this
  exact sub_left_injective this

end Operators

end CovariantDerivative
