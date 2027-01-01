/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
public import TauCeti.Topology.Algebra.Module.Trace
public import TauCeti.Topology.Instances.Matrix.Trace
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Topology.Algebra.Module.Alternating.Determinant
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smoothness and derivatives of the determinant

The determinant of a square matrix over a nontrivially normed field is a continuous multilinear
map of its rows. Its differential at every matrix, including singular matrices, is the sum of
row replacements, or equivalently Jacobi's adjugate formula:

`D det (A) H = trace (adjugate A * H)`.

At an invertible matrix this is `det A * trace (A⁻¹ * H)`, and at the identity it is `trace H`.
The matrix determinant is smooth, the matrix index may be empty, and none of the matrix
results require the field to be complete. The determinant of a continuous linear endomorphism
of a normed space is also smooth, and in finite dimension its derivative at an invertible `A` with
inverse `B` is `H ↦ det A * trace (B ∘ H)`; these results assume a complete field.

The multilinear proof generalizes the real determinant calculus in the
[KLS formalization](https://github.com/human-ai-mathematics/kls-lean/blob/9cde7938fc09cd017519c7c8a498bee99c12f717/formalization/FunctionalInequalities/Analysis/Matrix/DeterminantDerivative.lean).
It uses `ContinuousMultilinearMap.hasFDerivAt` and the algebraic identity
`Matrix.sum_det_updateRow_eq_trace_adjugate_mul`.

The normed structure on matrices is Mathlib's `L∞` operator norm, available through
`open scoped Matrix.Norms.Operator`.

## Main results

* `Matrix.contDiff_det`: the matrix determinant is smooth without scalar completeness.
* `ContinuousLinearMap.contDiff_det`: the determinant of a continuous linear endomorphism
  of a normed space is smooth over a complete field (it is the constant `1` in infinite
  dimension).
* `ContinuousLinearMap.contDiff_coordDet`: the determinant `ContinuousLinearMap.coordDet` of an
  operator between finite-dimensional spaces of equal rank is smooth in the operator.
* `ContinuousLinearMap.hasFDerivAt_det_one`, `ContinuousLinearMap.hasFDerivAt_det_of_comp_eq_one`:
  Jacobi's formula for the determinant of continuous endomorphisms of a finite-dimensional space.
* `ContDiff.det_fderiv`: the Jacobian determinant of a smooth family of maps is smooth, with one
  derivative fewer.
* `ContDiffAt.det_toMatrix_fderiv`: so is the determinant of the matrix of the derivative of a map
  between two spaces, in fixed bases.
* `ContDiff.mul_abs_det`: `f(w) |det D(w)|` is smooth when `D(w)` is invertible on the support
  of `f`.
* `Matrix.differentiable_det`: the determinant is differentiable at every matrix.
* `Matrix.fderiv_det_eq_sum_updateRow`: its differential is the sum of row replacements.
* `Matrix.fderiv_det_comp_eq_sum_updateRow`: the row-replacement chain rule for `det ∘ A`.
* `Matrix.fderiv_det_updateRow`: the row-replacement formula for a field with one row fixed.
* `Matrix.fderiv_det_apply_adjugate`: Jacobi's formula, including singular matrices.
* `Matrix.hasDerivAt_det_one_add_smul`: `t ↦ det (1 + t • B)` has derivative `trace B` at `0`.
* `Matrix.hasFDerivAt_det_one`: the derivative at the identity is the trace.
* `Matrix.hasFDerivAt_det`, `Matrix.fderiv_det_apply`: the inverse form at an invertible matrix.
-/

public section

open scoped Matrix Matrix.Norms.Operator ContDiff

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The determinant is smooth, including at singular matrices. -/
@[fun_prop]
theorem contDiff_det {r : ℕ∞ω} : ContDiff 𝕜 r (det : Matrix n n 𝕜 → 𝕜) := by
  have h :=
    (detRowContinuousAlternating (n := n) (R := 𝕜)).toContinuousMultilinearMap.contDiff.comp
      (ofContinuousLinearEquiv 𝕜 : (n → n → 𝕜) ≃L[𝕜] Matrix n n 𝕜).symm.contDiff (n := r)
  rwa [coe_ofContinuousLinearEquiv_symm, ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
    detRowContinuousAlternating_comp_of_symm] at h

/-- The determinant is differentiable at every matrix over a nontrivially normed field. -/
theorem differentiable_det : Differentiable 𝕜 (det : Matrix n n 𝕜 → 𝕜) :=
  contDiff_det.differentiable one_ne_zero

/-- The differential of the determinant is the sum of determinants with one row replaced. -/
theorem fderiv_det_eq_sum_updateRow (A H : Matrix n n 𝕜) :
    fderiv 𝕜 det A H = ∑ i, (A.updateRow i (H i)).det := by
  let e : (n → n → 𝕜) ≃L[𝕜] Matrix n n 𝕜 := ofContinuousLinearEquiv 𝕜
  have he : ⇑e.symm = of.symm := coe_ofContinuousLinearEquiv_symm 𝕜
  let D := (detRowContinuousAlternating (n := n) (R := 𝕜)).toContinuousMultilinearMap
  have hD : ⇑D = detRowContinuousAlternating :=
    ContinuousAlternatingMap.coe_toContinuousMultilinearMap _
  -- Differentiate the multilinear map `D` of the rows, and transport along `Matrix.of`.
  have h : HasFDerivAt (D ∘ e.symm) _ A := (D.hasFDerivAt (e.symm A)).comp A e.symm.hasFDerivAt
  rw [he, hD, detRowContinuousAlternating_comp_of_symm] at h
  have hrow (i : n) : D (Function.update (of.symm A) i (e.symm H i)) =
      (A.updateRow i (H i)).det := by
    have hupd : of (Function.update (of.symm A) i (of.symm H i)) = A.updateRow i (H i) := by
      ext j k
      simp [updateRow_apply, Function.update_apply, ite_apply]
    rw [hD, coe_detRowContinuousAlternating, Function.comp_apply, he, hupd]
  have hsum : D.linearDeriv (of.symm A) (e.symm H) = ∑ i, (A.updateRow i (H i)).det := by
    simp only [ContinuousMultilinearMap.linearDeriv_apply, hrow]
  -- `rw` cannot evaluate this composite: `e` uses the entrywise topology on matrices, and `fderiv`
  -- the one of the operator norm, which is the same only after unfolding instances.
  rw [h.fderiv]
  exact (ContinuousLinearMap.comp_apply _ _ _).trans hsum

/-- **The chain rule for the determinant, by rows.** For a matrix field `A : E → n → n → 𝕜`
whose entries are differentiable at `x`, the differential of `y ↦ det (A y)` at `x` in direction
`v` is the sum over the rows `k` of the determinants of `A x` with row `k` replaced by its
derivative. No completeness assumption is needed. -/
theorem fderiv_det_comp_eq_sum_updateRow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E → n → n → 𝕜) (x : E)
    (hA : ∀ k l, DifferentiableAt 𝕜 (fun y => A y k l) x) (v : E) :
    fderiv 𝕜 (fun y => (Matrix.of (A y)).det) x v =
      ∑ k, ((Matrix.of (A x)).updateRow k (fun l => fderiv 𝕜 (fun y => A y k l) x v)).det := by
  let D : E →L[𝕜] n → n → 𝕜 :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun l => fderiv 𝕜 (fun y => A y k l) x
  have hD : HasFDerivAt A D x :=
    hasFDerivAt_pi.mpr fun k => hasFDerivAt_pi.mpr fun l => (hA k l).hasFDerivAt
  -- Transport the Pi-norm row derivative to the matrix operator norm before composing with det.
  let rowsToMatrix : (n → n → 𝕜) →L[𝕜] Matrix n n 𝕜 :=
    (Matrix.ofContinuousLinearEquiv 𝕜).toContinuousLinearMap
  have rowsToMatrix_apply (M : n → n → 𝕜) : rowsToMatrix M = Matrix.of M :=
    congrFun (Matrix.coe_ofContinuousLinearEquiv 𝕜) M
  have hMatrix := rowsToMatrix.hasFDerivAt.comp x hD
  have hdetComp :=
    (Matrix.differentiable_det (rowsToMatrix (A x))).hasFDerivAt.comp x hMatrix
  have hd :
      fderiv 𝕜 (fun y => (Matrix.of (A y)).det) x v =
        fderiv 𝕜 Matrix.det (Matrix.of (A x)) (Matrix.of (D v)) := by
    have h := congrArg (fun L : E →L[𝕜] 𝕜 => L v) hdetComp.fderiv
    have houter := ContinuousLinearMap.comp_apply
      (fderiv 𝕜 Matrix.det (rowsToMatrix (A x))) (rowsToMatrix.comp D) v
    have hinner := ContinuousLinearMap.comp_apply rowsToMatrix D v
    have heval := h.trans (houter.trans
      (congrArg (fderiv 𝕜 Matrix.det (rowsToMatrix (A x))) hinner))
    simpa only [Function.comp_def, rowsToMatrix_apply] using heval
  -- Row `k` of `D v` is the derivative of row `k` of `A`.
  have hrow (k : n) : Matrix.of (D v) k = fun l => fderiv 𝕜 (fun y => A y k l) x v := by
    funext l
    simp only [D, Matrix.of_apply, ContinuousLinearMap.pi_apply]
  rw [hd, fderiv_det_eq_sum_updateRow]
  simp only [hrow]

/-- The determinant of a matrix field with one row fixed, whose other rows are differentiable,
has differential equal to the sum of row replacements over the other rows. No completeness
assumption is needed. -/
theorem fderiv_det_updateRow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E → n → n → 𝕜) (x : E) (j : n)
    (hA : ∀ k, k ≠ j → ∀ l, DifferentiableAt 𝕜 (fun y => A y k l) x) (c : n → 𝕜) (v : E) :
    fderiv 𝕜 (fun y => (Matrix.updateRow (A y) j c).det) x v =
      ∑ k, if k = j then 0
        else ((Matrix.updateRow (A x) j c).updateRow k
          (fun l => fderiv 𝕜 (fun y => A y k l) x v)).det := by
  -- The fixed row is constant; the other rows are those of `A`.
  let B : E → n → n → 𝕜 := fun y k l => if k = j then c l else A y k l
  have hB (k l : n) : DifferentiableAt 𝕜 (fun y => B y k l) x := by
    by_cases h : k = j
    · simp only [B, h, ite_true, differentiableAt_const]
    · simpa only [B, h, ite_false] using hA k h l
  have he : (fun y => (Matrix.updateRow (A y) j c).det) = fun y => (Matrix.of (B y)).det := by
    funext y
    congr 1
    ext k l
    exact Matrix.updateRow_apply
  have hBx : Matrix.of (B x) = Matrix.updateRow (A x) j c := by
    ext k l
    exact Matrix.updateRow_apply.symm
  rw [he, fderiv_det_comp_eq_sum_updateRow B x hB v, hBx]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k = j
  · subst k
    rw [ite_eq_left rfl]
    apply Matrix.det_eq_zero_of_row_eq_zero j
    intro l
    simp [B]
  · rw [ite_eq_right h]
    congr 2
    funext l
    simp only [B, h, ite_false]

/-- **Jacobi's adjugate formula**, valid at singular as well as invertible matrices. -/
theorem fderiv_det_apply_adjugate (A H : Matrix n n 𝕜) :
    fderiv 𝕜 det A H = trace (A.adjugate * H) := by
  rw [fderiv_det_eq_sum_updateRow, sum_det_updateRow_eq_trace_adjugate_mul]

/-- **Jacobi's inverse formula**, evaluated on a direction at an invertible matrix. -/
theorem fderiv_det_apply {A : Matrix n n 𝕜} (hA : IsUnit A.det) (H : Matrix n n 𝕜) :
    fderiv 𝕜 det A H = A.det * trace (A⁻¹ * H) := by
  rw [fderiv_det_apply_adjugate,
    adjugate_eq_det_smul_of_mul_eq_one (mul_nonsing_inv A hA),
    smul_mul_assoc, trace_smul, smul_eq_mul]

/-- The Fréchet derivative of the determinant at the identity is the trace. -/
theorem hasFDerivAt_det_one :
    HasFDerivAt (det : Matrix n n 𝕜 → 𝕜) (traceCLM n 𝕜 𝕜) 1 :=
  (differentiable_det 1).hasFDerivAt.congr_fderiv <| by
    ext H
    rw [fderiv_det_apply_adjugate, adjugate_one, one_mul]
    exact (traceCLM_apply 𝕜 H).symm

/-- The determinant along the line through the identity in the direction `B` has derivative
`trace B` at the identity. -/
theorem hasDerivAt_det_one_add_smul (B : Matrix n n 𝕜) :
    HasDerivAt (fun t : 𝕜 => det (1 + t • B)) (trace B) 0 := by
  have h := hasFDerivAt_det_one.comp_hasDerivAt_of_eq (0 : 𝕜)
    (((hasDerivAt_id (0 : 𝕜)).smul_const B).const_add 1) (by simp)
  rw [one_smul] at h
  exact h.congr_deriv (traceCLM_apply 𝕜 B)

/-- **Jacobi's inverse formula.** At a matrix with invertible determinant, the differential is
`H ↦ det A * trace (A⁻¹ * H)`. -/
theorem hasFDerivAt_det {A : Matrix n n 𝕜} (hA : IsUnit A.det) :
    HasFDerivAt (det : Matrix n n 𝕜 → 𝕜)
      (A.det • (traceCLM n 𝕜 𝕜).comp (ContinuousLinearMap.mul 𝕜 (Matrix n n 𝕜) A⁻¹)) A := by
  refine (differentiable_det A).hasFDerivAt.congr_fderiv ?_
  ext H
  -- At H, the scaled composition evaluates to A.det * trace (A⁻¹ * H).
  exact (fderiv_det_apply hA H).trans (congrArg (A.det * ·) (traceCLM_apply 𝕜 (A⁻¹ * H)).symm)

end Matrix

/-- Jacobi's inverse formula for the derivative of a matrix curve's determinant. -/
theorem HasDerivAt.matrix_det {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [NontriviallyNormedField 𝕜] {A : 𝕜 → Matrix n n 𝕜} {A' : Matrix n n 𝕜} {a : 𝕜}
    (hA : HasDerivAt A A' a) (hdet : IsUnit (A a).det) :
    HasDerivAt (fun t ↦ (A t).det) ((A a).det * ((A a)⁻¹ * A').trace) a := by
  exact ((Matrix.differentiable_det (A a)).hasFDerivAt.comp_hasDerivAt a hA).congr_deriv
    (Matrix.fderiv_det_apply hdet A')

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [CompleteSpace 𝕜]

omit [FiniteDimensional 𝕜 E] in
/-- The determinant of an endomorphism of a normed space is smooth. Over an infinite-dimensional
space it is the constant `1` by convention. -/
@[fun_prop]
theorem contDiff_det {r : ℕ∞ω} :
    ContDiff 𝕜 r (fun f : E →L[𝕜] E ↦ LinearMap.det (f : E →ₗ[𝕜] E)) := by
  by_cases hE : FiniteDimensional 𝕜 E
  swap
  · simpa [LinearMap.det_eq_one_of_not_module_finite hE] using contDiff_const
  have h := Matrix.contDiff_det (r := r).comp (toMatrixCLM (Module.finBasis 𝕜 E)).contDiff
  convert h using 2 with f
  exact (det_toMatrixCLM _ f).symm

omit [FiniteDimensional 𝕜 E] in
/-- The coordinate determinant `ContinuousLinearMap.coordDet` of operators `F₁ → F'` is a
polynomial in their matrix entries, hence smooth. -/
theorem contDiff_coordDet {F₁ F' : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [FiniteDimensional 𝕜 F₁] [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
    {r : ℕ∞ω} (h : Module.finrank 𝕜 F₁ = Module.finrank 𝕜 F') :
    ContDiff 𝕜 r fun A : F₁ →L[𝕜] F' ↦ A.coordDet h := by
  simp_rw [coordDet_eq_continuousDet]
  exact (Module.finBasis 𝕜 F').continuousDet.toContinuousMultilinearMap.contDiff.comp
    (pi fun j ↦ apply 𝕜 F' (Module.finBasis 𝕜 F₁ (Fin.cast h.symm j))).contDiff

/-- **Jacobi's formula at the identity.** The derivative of `f ↦ det f` at `1` is the trace. -/
theorem hasFDerivAt_det_one :
    HasFDerivAt (fun f : E →L[𝕜] E ↦ LinearMap.det (f : E →ₗ[𝕜] E)) (TauCeti.traceCLM 𝕜 E) 1 := by
  let b := Module.finBasis 𝕜 E
  have h1 : toMatrixCLM b 1 = 1 := by
    rw [toMatrixCLM_apply, toLinearMap_one, Module.End.one_eq_id, LinearMap.toMatrix_id]
  have hdet : HasFDerivAt Matrix.det _ (toMatrixCLM b 1) := h1 ▸ Matrix.hasFDerivAt_det_one
  refine ((hdet.comp 1 (toMatrixCLM b).hasFDerivAt)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun f ↦ (det_toMatrixCLM b f).symm))
    |>.congr_fderiv ?_
  ext H
  -- The derivative carries the operator-norm topology on matrices and `toMatrixCLM` the product
  -- topology; they are defeq but not syntactically equal, so `Matrix.traceCLM_apply` and
  -- `toMatrixCLM_apply` are applied as terms rather than by rewriting.
  refine (Matrix.traceCLM_apply 𝕜 _).trans <|
    (congrArg Matrix.trace (toMatrixCLM_apply b H)).trans ?_
  rw [TauCeti.traceCLM_apply, LinearMap.trace_eq_matrix_trace 𝕜 b]

/-- **Jacobi's formula at an invertible endomorphism.** If `A ∘ B = 1`, the derivative of
`f ↦ det f` at `A` is `H ↦ det A * trace (B ∘ H)`. -/
theorem hasFDerivAt_det_of_comp_eq_one {A B : E →L[𝕜] E} (hAB : A ∘L B = 1) :
    HasFDerivAt (fun f : E →L[𝕜] E ↦ LinearMap.det (f : E →ₗ[𝕜] E))
      (LinearMap.det (A : E →ₗ[𝕜] E) • (TauCeti.traceCLM 𝕜 E).comp (compL 𝕜 E E E B)) A := by
  -- In finite dimension a right inverse is a left inverse.
  have hBA : B ∘L A = 1 := comp_eq_one_comm.1 hAB
  have hdet : HasFDerivAt (fun f : E →L[𝕜] E ↦ LinearMap.det (f : E →ₗ[𝕜] E))
      (TauCeti.traceCLM 𝕜 E) (compL 𝕜 E E E B A) := by
    rw [compL_apply, hBA]
    exact hasFDerivAt_det_one
  have h := (hdet.comp A (compL 𝕜 E E E B).hasFDerivAt).const_mul
    (LinearMap.det (A : E →ₗ[𝕜] E))
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun f ↦ ?_)).congr_fderiv ?_
  · simp only [Function.comp_apply, compL_apply]
    rw [← LinearMap.det_comp]
    congr 1
    ext x
    simp only [LinearMap.comp_apply, coe_coe, comp_apply]
    rw [← comp_apply A B, hAB, one_apply_eq_self]
  · ext H
    simp

end ContinuousLinearMap

/-- The Jacobian determinant `x ↦ det D(f x)(g x)` of a family of maps `f x` of a normed space,
jointly `C^m` in the parameter and the point and evaluated along a `C^n` map `g` with
`n + 1 ≤ m`, is `C^n`. -/
protected theorem ContDiff.det_fderiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : F → E → E} {g : F → E} {m n : WithTop ℕ∞}
    (hf : ContDiff 𝕜 m (Function.uncurry f)) (hg : ContDiff 𝕜 n g) (hnm : n + 1 ≤ m) :
    ContDiff 𝕜 n fun x ↦ LinearMap.det (fderiv 𝕜 (f x) (g x) : E →ₗ[𝕜] E) :=
  ContinuousLinearMap.contDiff_det.comp (hf.fderiv hg hnm)

/-- **The Jacobian determinant is one degree less smooth than the map.** If `f` is `C^(m+1)` at `x`,
then the determinant of the matrix of its derivative, in fixed bases of the source and the target,
is `C^m` at `x`. -/
theorem ContDiffAt.det_toMatrix_fderiv {ι 𝕜 E F : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {m : WithTop ℕ∞}
    (hf : ContDiffAt 𝕜 (m + 1) f x) (b : Module.Basis ι 𝕜 E) (b' : Module.Basis ι 𝕜 F) :
    ContDiffAt 𝕜 m (fun y ↦ (LinearMap.toMatrix b b' (fderiv 𝕜 f y).toLinearMap).det) x := by
  have : FiniteDimensional 𝕜 F := b'.finiteDimensional_of_finite
  refine ContDiffAt.matrix_det fun i j ↦ ?_
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, ← Module.Basis.coord_apply]
  have h : ContDiffAt 𝕜 m (fun y ↦ fderiv 𝕜 f y (b j)) x :=
    (hf.fderiv_right le_rfl).clm_apply contDiffAt_const
  simpa only [Function.comp_def, LinearMap.coe_toContinuousLinearMap'] using
    ((b'.coord i).toContinuousLinearMap.contDiff.contDiffAt).comp x h

/-- The product `f(w) |det D(w)|` of a smooth function `f` with the absolute determinant of a smooth
family `D` of endomorphisms of a real normed space is smooth if `D(w)` is invertible on the support
of `f`: near the support the determinant does not vanish, and away from it the product is `0`. -/
theorem ContDiff.mul_abs_det {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : X → ℝ} {D : X → F →L[ℝ] F}
    (hf : ContDiff ℝ n f) (hD : ContDiff ℝ n D) (hfD : ∀ w ∈ tsupport f, IsUnit (D w)) :
    ContDiff ℝ n fun w ↦ f w * |LinearMap.det (D w : F →ₗ[ℝ] F)| := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  by_cases hw : w ∈ tsupport f
  · have hdet : LinearMap.det (D w : F →ₗ[ℝ] F) ≠ 0 :=
      (LinearMap.isUnit_det _ ((hfD w hw).map ContinuousLinearMap.toLinearMapRingHom)).ne_zero
    exact hf.contDiffAt.mul ((ContinuousLinearMap.contDiff_det.comp hD).contDiffAt.abs hdet)
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with y hy
    simp [hy]
