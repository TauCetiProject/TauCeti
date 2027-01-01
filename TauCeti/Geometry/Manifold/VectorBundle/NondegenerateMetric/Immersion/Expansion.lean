/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.SecondFundamentalForm
public import TauCeti.LinearAlgebra.BilinearForm.Trace.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic

/-!
# The expansion of an immersion in a normal direction

Let `f : M → N` be a map into a manifold with a nondegenerate metric `g` of any signature and a
covariant derivative `∇`, and let the form `h` induced on `T_x M` be nondegenerate. The trace
`tr_h B` of the second fundamental form is a normal vector at `f x`; it is `dim M` times the mean
curvature vector. The *expansion* of `f` at `x` in the direction of a vector `n` at `f x` is

`θ(n) = -g(tr_h B, n)`.

If `∇` is compatible with `g`, and `ν` is a field along `f` that is normal near `x` and
differentiable at `x`, then by the Weingarten equation

`θ(ν x) = tr_h (g(∇_v ν, df w)) = -tr S_ν`

for the shape operator `S_ν`. So the trace of `∇ν` along `f` depends only on the vector `ν x` and is
linear in it. In particular multiplying `ν` by a function multiplies the expansion by that function.
For a null direction of a spacelike surface of codimension two this is the null expansion.

## Main definitions

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `traceSecondFundamentalForm`: the trace `tr_h B` of the second fundamental form.
* `normalExpansion`: the expansion `n ↦ -g(tr_h B, n)`, a continuous linear form.

## Main results

* `traceSecondFundamentalForm_of_not_nondegenerate`,
  `traceSecondFundamentalForm_of_not_contMDiffAt`: the cases in which the trace is zero by
  convention.
* `traceSecondFundamentalForm_eq_sum_inv_smul`: the trace in an orthogonal basis.
* `traceSecondFundamentalForm_mem`: the trace is a normal vector.
* `normalExpansion_eq_traceOf`, `normalExpansion_eq_neg_trace_shapeOperator`: the expansion in the
  direction of a normal field.
* `normalExpansion_eq_mul_finrank`: if `g(∇_v ν, df w) = c h(v, w)` for all `v` and `w`, then
  `θ(ν x) = c dim M`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4 (the shape tensor of a semi-Riemannian submanifold).
-/

public section

noncomputable section

open Bundle Filter CovariantDerivative Module
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := J) (M := N) k)
  (cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)) (f : M → N) (x : M)

/-! ### The trace of the second fundamental form -/

open scoped Classical in
/-- The **trace of the second fundamental form** of a map `f : M → N` at `x`, with respect to the
form induced on `T_x M`. It is a vector at `f x`, equal to `dim M` times the mean curvature vector.
It is zero where the induced form is degenerate or `f` is not `C²`. -/
def traceSecondFundamentalForm : TangentSpace J (f x) :=
  if h : (g.inducedForm I f x).Nondegenerate then
    (g.inducedForm I f x).traceOf h (g.secondFundamentalForm I cov f x).toLinearMap₁₂
  else 0

variable {I g cov f x}

theorem traceSecondFundamentalForm_eq_traceOf (h : (g.inducedForm I f x).Nondegenerate) :
    g.traceSecondFundamentalForm I cov f x =
      (g.inducedForm I f x).traceOf h (g.secondFundamentalForm I cov f x).toLinearMap₁₂ := by
  rw [traceSecondFundamentalForm, dite_eq_left h]

/-- The trace of the second fundamental form is zero where the induced form is degenerate. -/
theorem traceSecondFundamentalForm_of_not_nondegenerate
    (h : ¬(g.inducedForm I f x).Nondegenerate) : g.traceSecondFundamentalForm I cov f x = 0 := by
  rw [traceSecondFundamentalForm, dite_eq_right h]

/-- The trace of the second fundamental form is zero at a point where the map is not `C²`. -/
theorem traceSecondFundamentalForm_of_not_contMDiffAt (hf : ¬ContMDiffAt I J 2 f x) :
    g.traceSecondFundamentalForm I cov f x = 0 := by
  by_cases h : (g.inducedForm I f x).Nondegenerate
  · rw [traceSecondFundamentalForm_eq_traceOf h, secondFundamentalForm_of_not_contMDiffAt hf]
    simp
  · exact traceSecondFundamentalForm_of_not_nondegenerate h

/-- In an orthogonal basis `e` for the induced form `h`, the trace of the second fundamental form is
`∑ i, h(e_i, e_i)⁻¹ B(e_i, e_i)`. -/
theorem traceSecondFundamentalForm_eq_sum_inv_smul (h : (g.inducedForm I f x).Nondegenerate)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ (TangentSpace I x))
    (hb : (g.inducedForm I f x).IsOrthoᵢ b) :
    g.traceSecondFundamentalForm I cov f x =
      ∑ i, (g.inducedForm I f x (b i) (b i))⁻¹ • g.secondFundamentalForm I cov f x (b i) (b i) := by
  rw [traceSecondFundamentalForm_eq_traceOf h,
    LinearMap.BilinForm.traceOf_eq_sum_inv_smul _ h _ b hb]
  simp

variable (I g cov f x) in
/-- The trace of the second fundamental form is a normal vector. -/
theorem traceSecondFundamentalForm_mem :
    g.traceSecondFundamentalForm I cov f x ∈ g.orthogonalNormalSpace I f x := by
  by_cases h : (g.inducedForm I f x).Nondegenerate
  · rw [traceSecondFundamentalForm_eq_traceOf h,
      LinearMap.BilinForm.traceOf_eq_sum_dualBasis _ h _ (finBasis ℝ (TangentSpace I x))]
    exact Submodule.sum_mem _ fun _ _ ↦ secondFundamentalForm_mem _ _
  · rw [traceSecondFundamentalForm_of_not_nondegenerate h]
    exact Submodule.zero_mem _

/-! ### The expansion -/

variable (I g cov f x) in
/-- The **expansion** of a map `f : M → N` at `x` in the direction of a vector `n` at `f x`:
`θ(n) = -g(tr_h B, n)` for the trace of the second fundamental form `B` with respect to the induced
form `h`. For a normal field `ν` along `f` it is the trace of `(v, w) ↦ g(∇_v ν, df w)`, see
`normalExpansion_eq_traceOf`. -/
def normalExpansion : TangentSpace J (f x) →L[ℝ] ℝ :=
  -g (f x) (g.traceSecondFundamentalForm I cov f x)

theorem normalExpansion_apply (n : TangentSpace J (f x)) :
    g.normalExpansion I cov f x n = -g (f x) (g.traceSecondFundamentalForm I cov f x) n := (rfl)

section Field

variable {ν : Π y : M, TangentSpace J (f y)} (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0)
  (hf : ContMDiffAt I J 2 f x) (h : (g.inducedForm I f x).Nondegenerate)
  (hν : MDifferentiableAt I J.tangent (fun y ↦ TotalSpace.mk' F (f y) (ν y)) x)
  (hνn : ∀ᶠ y in 𝓝 x, ν y ∈ g.orthogonalNormalSpace I f y)
include hcov hk hf h hν hνn

/-- **The expansion in the direction of a normal field** `ν` is the trace, with respect to the
induced form, of the bilinear form `(v, w) ↦ g(∇_v ν, df w)`. So this trace depends only on the
vector `ν x`. -/
theorem normalExpansion_eq_traceOf :
    g.normalExpansion I cov f x (ν x) =
      (g.inducedForm I f x).traceOf h ((g (f x)).toBilinForm.comp
        (cov.alongMap I f ν x).toLinearMap (mfderiv I J f x).toLinearMap) := by
  have hx : (g.inducedFormL I f x).IsInvertible := isInvertible_inducedFormL_of_nondegenerate h
  rw [normalExpansion_apply, traceSecondFundamentalForm_eq_traceOf h]
  have hC : (g (f x)).toBilinForm.comp (cov.alongMap I f ν x).toLinearMap
      (mfderiv I J f x).toLinearMap = (g.secondFundamentalForm I cov f x).toLinearMap₁₂.compr₂
        (-(g (f x)).toBilinForm.flip (ν x)) := by
    ext v w
    simpa using apply_alongMap_mfderiv_of_eventually_mem hcov hk hf hx hν hνn v w
  rw [hC, LinearMap.BilinForm.traceOf_compr₂]
  simp

/-- The expansion in the direction of a normal field is minus the trace of its shape operator. -/
theorem normalExpansion_eq_neg_trace_shapeOperator :
    g.normalExpansion I cov f x (ν x) =
      -LinearMap.trace ℝ (TangentSpace I x) (g.shapeOperator I cov f ν x).toLinearMap := by
  have hx : (g.inducedFormL I f x).IsInvertible := isInvertible_inducedFormL_of_nondegenerate h
  rw [normalExpansion_eq_traceOf hcov hk hf h hν hνn, ← map_neg]
  refine LinearMap.BilinForm.traceOf_eq_trace _ h fun v w ↦ ?_
  simpa using apply_mfderiv_tangentialPart_left hx (cov.alongMap I f ν x v) w

/-- If the bilinear form `(v, w) ↦ g(∇_v ν, df w)` of a normal field `ν` is `c` times the induced
form, for instance if `∇_v ν = c df v`, then the expansion in the direction of `ν` is `c` times the
dimension of the source. -/
theorem normalExpansion_eq_mul_finrank {c : ℝ}
    (hc : ∀ v w, g (f x) (cov.alongMap I f ν x v) (mfderiv I J f x w) =
      c * g.inducedForm I f x v w) :
    g.normalExpansion I cov f x (ν x) = c * finrank ℝ E := by
  rw [normalExpansion_eq_traceOf hcov hk hf h hν hνn]
  have hC : (g (f x)).toBilinForm.comp (cov.alongMap I f ν x).toLinearMap
      (mfderiv I J f x).toLinearMap = c • g.inducedForm I f x := by
    ext v w
    simpa using hc v w
  rw [hC, map_smul, LinearMap.BilinForm.traceOf_self, smul_eq_mul, finrank_tangentSpace]

end Field

end TauCeti.Manifold.ContMDiffNondegenerateMetric
