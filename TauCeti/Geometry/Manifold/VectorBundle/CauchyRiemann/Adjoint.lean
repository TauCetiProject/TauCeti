/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Connection
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.HilbertSchmidt
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint
import TauCeti.Analysis.InnerProductSpace.Dual
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Symplectic.Complex.InnerProductSpace

/-!
# The formal adjoint of a real Cauchy–Riemann operator

Let `M` be a manifold with an almost complex structure `j` and a Riemannian
metric for which `j` is orthogonal, and let `V → M` be a complex vector bundle with a Hermitian
metric, that is a real fibre metric for which multiplication by `i` is orthogonal. Let `D` be a
smooth real Cauchy–Riemann operator on `V` (`TauCeti.IsRealCauchyRiemannOperator`). The `L²`
pairing of sections uses the fibre metric and the Riemannian volume `dV`, and the pairing of
`V`-valued one-forms uses the Hilbert–Schmidt inner product
`ContinuousLinearMap.hilbertSchmidtInner`.

The **formal adjoint** `D*` of `D` (`TauCeti.IsRealCauchyRiemannOperator.formalAdjoint`) is built
from a metric connection `∇` on `V`. The operator `D` differs from the real Cauchy–Riemann operator
`(∇ξ)^{0,1}` by a zeroth-order term `a` (`TauCeti.IsRealCauchyRiemannOperator.difference`), and

`D* η = ∇* η + a* η`,

where `∇*` is the formal adjoint of `∇` for the Levi-Civita connection
(`CovariantDerivative.formalAdjoint`) and `a* η` is the fibrewise adjoint of `a` for the
Hilbert–Schmidt pairing, `⟪a* η, e⟫ = ⟪η, a e⟫_HS`. **Green's formula** (McDuff–Salamon,
Lemma C.1.9, for a surface without boundary) is

`∫ ⟪D* η, ξ⟫ dV = ∫ ⟪η, D ξ⟫_HS dV`

for a smooth compactly supported section `ξ` and a smooth `(0,1)`-form `η`. On a `(0,1)`-form the
pairings with `(∇ξ)^{0,1}` and with `∇ξ` agree, because the `(0,1)`-projection is self-adjoint for
compatible metrics
(`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.hilbertSchmidtInner_zeroOnePart_right`), so
Green's formula follows from integration by parts for `∇`
(`CovariantDerivative.IsMetricCompatible.integral_inner_formalAdjoint`).

For compatible metrics, the adjoint `D*` sends smooth `(0,1)`-forms to smooth sections, it is
characterized among smooth sections by Green's formula, and so it does not depend on the metric
connection. It is real linear and satisfies the Leibniz rule `D* (f η) = f D* η - η (grad f)`. In
real dimension two, for a `(0,1)`-form `η` the term `η (grad f)` only involves the complex linear
part `∂f` of `df` (`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_mgradient`), so `D*`
is of `∂`-type.

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.formalAdjoint`: the formal adjoint `D*`.
* `TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjoint`: the smooth `(0,1)`-forms `η` with
  `D* η = 0`.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.inner_formalAdjoint`: `⟪D* η, e⟫ = ⟪∇* η, e⟫ + ⟪η, a e⟫_HS`.
* `TauCeti.IsRealCauchyRiemannOperator.formalAdjoint_add`, `formalAdjoint_const_smul` and
  their variants: linearity of `D*`.
* `TauCeti.IsRealCauchyRiemannOperator.formalAdjoint_congr_of_eventuallyEq`: `D*` is local.
* `TauCeti.IsRealCauchyRiemannOperator.contMDiff_formalAdjoint`: for compatible metrics, `D*`
  sends smooth `(0,1)`-forms to smooth sections.
* `TauCeti.IsRealCauchyRiemannOperator.integral_inner_formalAdjoint`: Green's formula
  `∫ ⟪D* η, ξ⟫ dV = ∫ ⟪η, D ξ⟫_HS dV` for compactly supported `ξ`, and
  `TauCeti.IsRealCauchyRiemannOperator.integral_inner_formalAdjoint_of_compactSpace` on a closed
  manifold.
* `TauCeti.IsRealCauchyRiemannOperator.integral_inner_formalAdjoint_eq_sub_boundary`: Green's
  formula on a bordered surface with the outward normal boundary term.
* `TauCeti.IsRealCauchyRiemannOperator.integral_inner_formalAdjoint_of_boundaryOrthogonal`:
  the normal boundary pairing vanishes under the orthogonality condition.
* `TauCeti.IsRealCauchyRiemannOperator.eq_formalAdjoint_of_forall_integral_inner_eq`: a smooth
  section satisfying Green's formula is `D* η`, and
  `TauCeti.IsRealCauchyRiemannOperator.formalAdjoint_eq_of_isMetricCompatible`: `D*` does not
  depend on the metric connection.
* `TauCeti.IsRealCauchyRiemannOperator.formalAdjoint_smul`: the Leibniz rule
  `D* (f η) = f D* η - η (grad f)`.
* `TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_mgradient`: in real dimension two,
  `η (grad f) = df v • η v - df (j v) • i • η v` for a `(0,1)`-form `η` and a unit vector `v`, so
  the symbol of `D*` involves `∂f` and not `∂bar f`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1, Lemma C.1.9.
-/

public section

open Bundle FiberBundle MeasureTheory Set CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace TauCeti

open SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {j : SmoothAlmostComplexStructure I M}
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F j D) (cov : _root_.CovariantDerivative I F V)
  {η : Π x : M, TangentSpace I x →L[ℝ] V x}

omit [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- **The formal adjoint is of `∂`-type.** In real dimension two, for an orthogonal almost
complex structure `j`, a `(0,1)`-form `θ` at `x` and a unit tangent vector `v`, the term
`θ (grad f)` in the Leibniz rule of the formal adjoint
(`TauCeti.IsRealCauchyRiemannOperator.formalAdjoint_smul`) is
`df v • θ v - df (j v) • i • θ v`. So it only involves the complex linear part
`∂f = ½ (df - i • df ∘ j)` of `df`, where a real Cauchy–Riemann operator involves the complex
antilinear part `∂bar f`. -/
theorem SmoothAlmostComplexStructure.IsZeroOneForm.apply_mgradient {x : M}
    {θ : TangentSpace I x →L[ℝ] V x} (hθ : j.IsZeroOneForm θ)
    (hJ : ∀ u v : TangentSpace I x, ⟪j x u, j x v⟫ = ⟪u, v⟫)
    (hDim : Module.finrank ℝ (TangentSpace I x) = 2) {v : TangentSpace I x} (hv : ‖v‖ = 1)
    (f : M → ℝ) :
    θ (TauCeti.Manifold.mgradient I f x) =
      mvfderiv I f x v • θ v - mvfderiv I f x (j x v) • Complex.I • θ v := by
  have hJ' : ∀ u w, ⟪j.almostComplexStructureAt x u, j.almostComplexStructureAt x w⟫ = ⟪u, w⟫ := by
    simpa only [almostComplexStructureAt_apply] using hJ
  have hvself : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]
    norm_num
  have hcross : ⟪v, j x v⟫ = 0 := by
    simpa only [almostComplexStructureAt_apply] using
      (real_inner_comm _ _).trans ((j.almostComplexStructureAt x).inner_apply_self hJ' v)
  have hon : Orthonormal ℝ ![v, j x v] := by
    rw [orthonormal_iff_ite]
    intro i k
    fin_cases i <;> fin_cases k
    · exact hvself
    · exact hcross
    · exact (real_inner_comm _ _).trans hcross
    · exact (hJ v v).trans hvself
  have hspan := hon.linearIndependent.span_eq_top_of_card_eq_finrank
    (by simpa only [Fintype.card_fin] using hDim.symm)
  let b := OrthonormalBasis.mk hon hspan.ge
  have hb0 : b 0 = v := by simp [b]
  have hb1 : b 1 = j x v := by simp [b]
  -- Expand `grad f` in the orthonormal basis `(v, j v)`; its coefficients are `df v`, `df (j v)`.
  rw [← b.sum_repr' (TauCeti.Manifold.mgradient I f x), Fin.sum_univ_two, map_add, map_smul,
    map_smul, hb0, hb1, isZeroOneForm_iff.1 hθ v]
  simp only [TauCeti.Manifold.inner_mgradient_right]
  rw [smul_neg, sub_eq_add_neg]

namespace IsRealCauchyRiemannOperator

/-- The **formal adjoint** `D* η = ∇* η + a* η` of a real Cauchy–Riemann operator `D`, applied to
a `V`-valued one-form `η` at `x`. Here `∇*` is the formal adjoint of the connection `∇` for the
Levi-Civita connection, `a = D - (∇ ·)^{0,1}` is the zeroth-order term by which `D` differs from
the `(0,1)`-part of `∇`, and `a* η` is its fibrewise adjoint for the Hilbert–Schmidt pairing,
`⟪a* η, e⟫ = ⟪η, a e⟫_HS` (`TauCeti.IsRealCauchyRiemannOperator.inner_formalAdjoint`). For
compatible metrics and a smooth metric connection, it is the formal adjoint of `D` on smooth
`(0,1)`-forms (`TauCeti.IsRealCauchyRiemannOperator.integral_inner_formalAdjoint`), and on those
it does not depend on `∇`
(`TauCeti.IsRealCauchyRiemannOperator.formalAdjoint_eq_of_isMetricCompatible`). -/
def formalAdjoint (η : Π x : M, TangentSpace I x →L[ℝ] V x) (x : M) : V x :=
  cov.formalAdjoint (leviCivitaConnection I M) η x +
    (innerSL ℝ (E := V x)).inverse ((η x).hilbertSchmidtInnerL.comp
      (hD.difference (cov.isCovariantDerivativeOnUniv.isRealCauchyRiemannOperator_zeroOnePart j) x))

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The defining property of the formal adjoint: `⟪D* η, e⟫ = ⟪∇* η, e⟫ + ⟪η, a e⟫_HS`, where
`a = D - (∇ ·)^{0,1}` is the zeroth-order term of `D` relative to `∇`. -/
theorem inner_formalAdjoint (η : Π x : M, TangentSpace I x →L[ℝ] V x) (x : M) (e : V x) :
    ⟪hD.formalAdjoint cov η x, e⟫ = ⟪cov.formalAdjoint (leviCivitaConnection I M) η x, e⟫ +
      (η x).hilbertSchmidtInner (hD.difference
        (cov.isCovariantDerivativeOnUniv.isRealCauchyRiemannOperator_zeroOnePart j) x e) := by
  let := VectorBundle.finiteDimensional ℝ F V x
  have hinv := InnerProductSpace.isInvertible_innerSL (E := V x)
  rw [formalAdjoint, inner_add_left]
  congr 1
  rw [← innerSL_apply_apply ℝ, hinv.self_apply_inverse, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.hilbertSchmidtInnerL_apply]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- **Leibniz rule for the formal adjoint.** For a function `f` and a one-form `η` differentiable
at `x`, `D* (f η) = f D* η - η (grad f)`. So `D*` is a first-order operator whose symbol is
`-η (grad f)`. In real dimension two, on a `(0,1)`-form `η` this only involves the complex linear
part `∂f` of `df` (`TauCeti.SmoothAlmostComplexStructure.IsZeroOneForm.apply_mgradient`). -/
theorem formalAdjoint_smul {f : M → ℝ} {x : M} (hf : MDiffAt f x)
    (hη : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (η y)) x) :
    hD.formalAdjoint cov (f • η) x =
      f x • hD.formalAdjoint cov η x - η x (TauCeti.Manifold.mgradient I f x) := by
  refine ext_inner_right ℝ fun e ↦ ?_
  simp only [inner_formalAdjoint, CovariantDerivative.formalAdjoint_smul _ _ hf hη, inner_sub_left,
    real_inner_smul_left, Pi.smul_apply', ContinuousLinearMap.hilbertSchmidtInner_smul_left]
  ring

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The formal adjoint of the zero one-form is zero. -/
@[simp]
theorem formalAdjoint_zero (x : M) :
    hD.formalAdjoint cov (0 : Π x : M, TangentSpace I x →L[ℝ] V x) x = 0 :=
  ext_inner_right ℝ fun e ↦ by simp [inner_formalAdjoint]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The formal adjoint commutes with multiplication of the one-form by a constant. -/
@[simp]
theorem formalAdjoint_const_smul (c : ℝ) (η : Π x : M, TangentSpace I x →L[ℝ] V x) (x : M) :
    hD.formalAdjoint cov (c • η) x = c • hD.formalAdjoint cov η x :=
  ext_inner_right ℝ fun e ↦ by
    simp only [inner_formalAdjoint, CovariantDerivative.formalAdjoint_const_smul, Pi.smul_apply,
      ContinuousLinearMap.hilbertSchmidtInner_smul_left, real_inner_smul_left]
    ring

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The formal adjoint commutes with negation of the one-form. -/
@[simp]
theorem formalAdjoint_neg (η : Π x : M, TangentSpace I x →L[ℝ] V x) (x : M) :
    hD.formalAdjoint cov (-η) x = -hD.formalAdjoint cov η x :=
  ext_inner_right ℝ fun e ↦ by
    simp only [inner_formalAdjoint, CovariantDerivative.formalAdjoint_neg, Pi.neg_apply,
      ContinuousLinearMap.hilbertSchmidtInner_neg_left, inner_neg_left]
    ring

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The formal adjoint is additive on one-forms differentiable at the point. -/
theorem formalAdjoint_add {η η' : Π x : M, TangentSpace I x →L[ℝ] V x} {x : M}
    (hη : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (η y)) x)
    (hη' : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (η' y)) x) :
    hD.formalAdjoint cov (η + η') x = hD.formalAdjoint cov η x + hD.formalAdjoint cov η' x :=
  ext_inner_right ℝ fun e ↦ by
    simp only [inner_formalAdjoint, CovariantDerivative.formalAdjoint_add _ _ hη hη',
      Pi.add_apply, ContinuousLinearMap.hilbertSchmidtInner_add_left, inner_add_left]
    ring

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The formal adjoint commutes with differences of one-forms differentiable at the point. -/
theorem formalAdjoint_sub {η η' : Π x : M, TangentSpace I x →L[ℝ] V x} {x : M}
    (hη : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (η y)) x)
    (hη' : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (η' y)) x) :
    hD.formalAdjoint cov (η - η') x = hD.formalAdjoint cov η x - hD.formalAdjoint cov η' x :=
  ext_inner_right ℝ fun e ↦ by
    simp only [inner_formalAdjoint, CovariantDerivative.formalAdjoint_sub _ _ hη hη',
      Pi.sub_apply, ContinuousLinearMap.hilbertSchmidtInner_sub_left, inner_sub_left]
    ring

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- **The kernel of the formal adjoint**: the real subspace of smooth `(0,1)`-forms `η` with
`D* η = 0`. On a closed surface, with compatible metrics and a smooth metric connection, it is the
cokernel of `D` (McDuff–Salamon, (C.1.3)). -/
def kerFormalAdjoint : Submodule ℝ (Π x : M, TangentSpace I x →L[ℝ] V x) where
  carrier := {η | ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) x (η x)) ∧
    (∀ x, j.IsZeroOneForm (η x)) ∧ ∀ x, hD.formalAdjoint cov η x = 0}
  add_mem' := fun {η η'} ⟨hη, hη01, hDη⟩ ⟨hη', hη'01, hDη'⟩ ↦
    ⟨hη.add_section hη', fun x ↦ isZeroOneForm_iff.2 fun v ↦ by
      simp only [Pi.add_apply, add_apply, isZeroOneForm_iff.1 (hη01 x),
        isZeroOneForm_iff.1 (hη'01 x), smul_add, neg_add],
      fun x ↦ by
        rw [hD.formalAdjoint_add cov ((hη x).mdifferentiableAt (by simp))
          ((hη' x).mdifferentiableAt (by simp)), hDη, hDη', add_zero]⟩
  zero_mem' := ⟨Bundle.contMDiff_zeroSection ℝ (fun y ↦ TangentSpace I y →L[ℝ] V y),
    fun _ ↦ isZeroOneForm_iff.2 fun _ ↦ by simp, formalAdjoint_zero hD cov⟩
  smul_mem' := fun c {η} ⟨hη, hη01, hDη⟩ ↦
    ⟨contMDiff_const.smul_section hη, fun x ↦ isZeroOneForm_iff.2 fun v ↦ by
      simp only [Pi.smul_apply, smul_apply, isZeroOneForm_iff.1 (hη01 x),
        smul_neg, smul_comm c Complex.I],
      fun x ↦ by rw [formalAdjoint_const_smul, hDη, smul_zero]⟩

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- Membership in `TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjoint`: `η` is a smooth
`(0,1)`-form with `D* η = 0`. -/
theorem mem_kerFormalAdjoint :
    η ∈ hD.kerFormalAdjoint cov ↔ ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) x (η x)) ∧
        (∀ x, j.IsZeroOneForm (η x)) ∧ ∀ x, hD.formalAdjoint cov η x = 0 :=
  Iff.rfl

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- **Locality of the formal adjoint.** The formal adjoint at `x` of a one-form only depends on
the germ of the one-form at `x`. -/
theorem formalAdjoint_congr_of_eventuallyEq {η η' : Π x : M, TangentSpace I x →L[ℝ] V x} {x : M}
    (h : ∀ᶠ y in 𝓝 x, η y = η' y) :
    hD.formalAdjoint cov η x = hD.formalAdjoint cov η' x := by
  rw [formalAdjoint, formalAdjoint, h.self_of_nhds]
  congr 1
  have hT : (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y
      (η' y)) =ᶠ[𝓝 x] fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (η y) :=
    h.mono fun y hy ↦ by simp only [hy]
  by_cases hη : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (η y)) x
  · rw [CovariantDerivative.formalAdjoint_def, CovariantDerivative.formalAdjoint_def,
      ((leviCivitaConnection I M).hom cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hη
        (hη.congr_of_eventuallyEq hT) Filter.univ_mem h]
  · -- Neither one-form is differentiable at `x`, so both connection terms vanish.
    rw [CovariantDerivative.formalAdjoint_eq_zero_of_not_mdifferentiableAt _ _ hη,
      CovariantDerivative.formalAdjoint_eq_zero_of_not_mdifferentiableAt _ _
        fun hη' ↦ hη (hη'.congr_of_eventuallyEq (hT.mono fun y hy ↦ hy.symm))]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The formal adjoint is additive on finite sums of one-forms differentiable at the point. -/
theorem formalAdjoint_sum {ι : Type*} (s : Finset ι) {η : ι → Π x : M, TangentSpace I x →L[ℝ] V x}
    {x : M}
    (hη : ∀ k ∈ s, MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (η k y)) x) :
    hD.formalAdjoint cov (∑ k ∈ s, η k) x = ∑ k ∈ s, hD.formalAdjoint cov (η k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hs : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
        (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y ((∑ l ∈ s, η l) y)) x := by
      have := MDifferentiableAt.sum_section (s := s) (t := η) fun l hl ↦
        hη l (Finset.mem_insert_of_mem hl)
      simpa using this
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      hD.formalAdjoint_add cov (hη k (Finset.mem_insert_self k s)) hs,
      ih fun l hl ↦ hη l (Finset.mem_insert_of_mem hl)]

include hD in
omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- At a section differentiable at `x`, the Hilbert–Schmidt pairing of a `(0,1)`-form with the
zeroth-order term is `⟪η, D ξ⟫_HS - ⟪η, ∇ξ⟫_HS`, for compatible metrics. -/
private theorem hilbertSchmidtInner_difference {x : M} (hηx : j.IsZeroOneForm (η x))
    (hJ : ∀ u v : TangentSpace I x, ⟪j x u, j x v⟫ = ⟪u, v⟫)
    (hV : ∀ u v : V x, ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    {ξ : Π x : M, V x} (hξ : MDiffAt (T% ξ) x) :
    (η x).hilbertSchmidtInner (hD.difference
        (cov.isCovariantDerivativeOnUniv.isRealCauchyRiemannOperator_zeroOnePart j) x (ξ x)) =
      (η x).hilbertSchmidtInner (D ξ x) - (η x).hilbertSchmidtInner (cov ξ x) := by
  rw [hD.difference_apply _ hξ, ContinuousLinearMap.hilbertSchmidtInner_sub_right,
    hηx.hilbertSchmidtInner_zeroOnePart_right hJ hV]

variable [ContMDiffCovariantDerivative cov ∞]

/-- The formal adjoint of a smooth real Cauchy–Riemann operator sends smooth `(0,1)`-forms to
smooth sections, for compatible metrics and a smooth connection. -/
theorem contMDiff_formalAdjoint (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    (hJ : ∀ x (u v : TangentSpace I x), ⟪j x u, j x v⟫ = ⟪u, v⟫)
    (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) x (η x)))
    (hη01 : ∀ x, j.IsZeroOneForm (η x)) :
    CMDiff ∞ (T% (hD.formalAdjoint cov η)) := by
  -- The covector field `e ↦ ⟪η, a e⟫_HS` is smooth: on a smooth section `s` it is
  -- `⟪η, D s⟫_HS - ⟪η, ∇ s⟫_HS`.
  let ψ : Π x : M, V x →L[ℝ] Trivial M ℝ x := fun x ↦ (η x).hilbertSchmidtInnerL.comp
    (hD.difference (cov.isCovariantDerivativeOnUniv.isRealCauchyRiemannOperator_zeroOnePart j) x)
  have hψ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] Trivial M ℝ y) x (ψ x)) := by
    refine (TauCeti.Manifold.contMDiff_hom_iff ψ).2 fun s hs ↦ ?_
    refine Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, ?_⟩
    refine ((hη.hilbertSchmidtInner_bundle (hDs.contMDiff_univ (by simpa using hs))).sub
      (hη.hilbertSchmidtInner_bundle (cov.contMDiff_covariantDerivative (by simpa using hs)))).congr
      fun x ↦ ?_
    simp only [ψ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.hilbertSchmidtInnerL_apply]
    exact hilbertSchmidtInner_difference hD cov (hη01 x) (hJ x) (hV x)
      ((hs x).mdifferentiableAt (by simp))
  exact (cov.contMDiff_formalAdjoint (leviCivitaConnection I M) hη).add_section
    (IsContMDiffRiemannianBundle.contMDiff_innerSL_inverse.clm_bundle_apply hψ)

/-! ### Green's formula -/

variable [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

omit [T2Space M] [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [I.Boundaryless] in
/-- A continuous function vanishing wherever a section `ξ` with compact closed support vanishes
nearby is integrable for the Riemannian volume. -/
private theorem integrable_of_eq_zero_off {ξ : Π x : M, V x}
    (hξc : IsCompact (closure {x | ξ x ≠ 0})) {g : M → ℝ} (hg : Continuous g)
    (hg0 : ∀ y ∉ closure {x | ξ x ≠ 0}, g y = 0) : Integrable g (riemannianVolume I M) :=
  hg.integrable_of_hasCompactSupport (.intro' hξc isClosed_closure hg0)

/-- **Green's formula for a real Cauchy–Riemann operator** (McDuff–Salamon, Lemma C.1.9, without
boundary). For compatible metrics, a smooth metric connection `∇`, a smooth `(0,1)`-form `η` and
a smooth compactly supported section `ξ`, `∫ ⟪D* η, ξ⟫ dV = ∫ ⟪η, D ξ⟫_HS dV`. -/
theorem integral_inner_formalAdjoint (hcov : cov.IsMetricCompatible)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    (hJ : ∀ x (u v : TangentSpace I x), ⟪j x u, j x v⟫ = ⟪u, v⟫)
    (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) x (η x)))
    (hη01 : ∀ x, j.IsZeroOneForm (η x)) {ξ : Π x : M, V x} (hξ : CMDiff ∞ (T% ξ))
    (hξc : IsCompact (closure {x | ξ x ≠ 0})) :
    ∫ x, ⟪hD.formalAdjoint cov η x, ξ x⟫ ∂riemannianVolume I M =
      ∫ x, (η x).hilbertSchmidtInner (D ξ x) ∂riemannianVolume I M := by
  have h1 : Integrable (fun x ↦ ⟪cov.formalAdjoint (leviCivitaConnection I M) η x, ξ x⟫)
      (riemannianVolume I M) :=
    integrable_of_eq_zero_off hξc ((cov.contMDiff_formalAdjoint _ hη).inner_bundle hξ).continuous
      fun y hy ↦ by simp [Bundle.apply_eq_zero_of_notMem_closure hy]
  have h2 : Integrable (fun x ↦ (η x).hilbertSchmidtInner (D ξ x)) (riemannianVolume I M) :=
    integrable_of_eq_zero_off hξc
      (hη.hilbertSchmidtInner_bundle (hDs.contMDiff_univ (by simpa using hξ))).continuous
      fun y hy ↦ by simp [hD.apply_eq_zero_of_notMem_closure hy]
  have h3 : Integrable (fun x ↦ (η x).hilbertSchmidtInner (cov ξ x)) (riemannianVolume I M) :=
    integrable_of_eq_zero_off hξc
      (hη.hilbertSchmidtInner_bundle
        (cov.contMDiff_covariantDerivative (by simpa using hξ))).continuous
      fun y hy ↦ by simp [cov.apply_eq_zero_of_notMem_closure hy]
  have hpt : (fun x ↦ ⟪hD.formalAdjoint cov η x, ξ x⟫) = fun x ↦
      ⟪cov.formalAdjoint (leviCivitaConnection I M) η x, ξ x⟫ +
        ((η x).hilbertSchmidtInner (D ξ x) - (η x).hilbertSchmidtInner (cov ξ x)) := by
    funext x
    rw [inner_formalAdjoint, hilbertSchmidtInner_difference hD cov (hη01 x) (hJ x) (hV x)
      ((hξ x).mdifferentiableAt (by simp))]
  have h23 : Integrable (fun x ↦ (η x).hilbertSchmidtInner (D ξ x) -
      (η x).hilbertSchmidtInner (cov ξ x)) (riemannianVolume I M) := h2.sub h3
  rw [hpt, integral_add h1 h23, integral_sub h2 h3,
    hcov.integral_inner_formalAdjoint hη hξ hξc]
  ring

/-- **Green's formula on a closed manifold**: `∫ ⟪D* η, ξ⟫ dV = ∫ ⟪η, D ξ⟫_HS dV` for smooth `ξ`
and a smooth `(0,1)`-form `η`. -/
theorem integral_inner_formalAdjoint_of_compactSpace [CompactSpace M]
    (hcov : cov.IsMetricCompatible) (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    (hJ : ∀ x (u v : TangentSpace I x), ⟪j x u, j x v⟫ = ⟪u, v⟫)
    (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) x (η x)))
    (hη01 : ∀ x, j.IsZeroOneForm (η x)) {ξ : Π x : M, V x} (hξ : CMDiff ∞ (T% ξ)) :
    ∫ x, ⟪hD.formalAdjoint cov η x, ξ x⟫ ∂riemannianVolume I M =
      ∫ x, (η x).hilbertSchmidtInner (D ξ x) ∂riemannianVolume I M :=
  hD.integral_inner_formalAdjoint cov hcov hDs hJ hV hη hη01 hξ isClosed_closure.isCompact

/-- **Uniqueness of the formal adjoint.** A smooth section `s` with
`∫ ⟪s, ξ⟫ dV = ∫ ⟪η, D ξ⟫_HS dV` for every smooth compactly supported section `ξ` is `D* η`. -/
theorem eq_formalAdjoint_of_forall_integral_inner_eq (hcov : cov.IsMetricCompatible)
    (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    (hJ : ∀ x (u v : TangentSpace I x), ⟪j x u, j x v⟫ = ⟪u, v⟫)
    (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) x (η x)))
    (hη01 : ∀ x, j.IsZeroOneForm (η x)) {s : Π x : M, V x} (hs : CMDiff ∞ (T% s))
    (h : ∀ ξ : Π x : M, V x, CMDiff ∞ (T% ξ) → IsCompact (closure {x | ξ x ≠ 0}) →
      ∫ x, ⟪s x, ξ x⟫ ∂riemannianVolume I M =
        ∫ x, (η x).hilbertSchmidtInner (D ξ x) ∂riemannianVolume I M) :
    s = hD.formalAdjoint cov η := by
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hA := hD.contMDiff_formalAdjoint cov hDs hJ hV hη hη01
  let u : Cₛ^∞⟮I; F, V⟯ := ⟨s - hD.formalAdjoint cov η, hs.sub_section hA⟩
  have hu : u = 0 := by
    refine ContMDiffSection.eq_zero_of_forall_integral_inner_eq_zero
      (μ := riemannianVolume I M) fun t ht ↦ ?_
    rw [ContMDiffSection.tsupport_def] at ht
    have hint {f : Π x : M, V x} (hf : CMDiff ∞ (T% f)) :
        Integrable (fun x ↦ ⟪f x, t x⟫) (riemannianVolume I M) :=
      integrable_of_eq_zero_off ht (hf.inner_bundle t.contMDiff).continuous
        fun y hy ↦ by simp [Bundle.apply_eq_zero_of_notMem_closure hy]
    have hut (x : M) : ⟪t x, u x⟫ = ⟪s x, t x⟫ - ⟪hD.formalAdjoint cov η x, t x⟫ := by
      simp only [u, ContMDiffSection.coeFn_mk, Pi.sub_apply, inner_sub_right, real_inner_comm]
    simp only [hut]
    rw [integral_sub (hint hs) (hint hA), h t t.contMDiff ht,
      hD.integral_inner_formalAdjoint cov hcov hDs hJ hV hη hη01 t.contMDiff ht, sub_self]
  funext x
  simpa [u, sub_eq_zero] using congrArg (fun w : Cₛ^∞⟮I; F, V⟯ ↦ w x) hu

/-- On smooth `(0,1)`-forms, for compatible metrics and a smooth real Cauchy–Riemann operator, the
formal adjoint does not depend on the smooth metric connection used to build it. -/
theorem formalAdjoint_eq_of_isMetricCompatible {cov' : _root_.CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov' ∞] (hcov : cov.IsMetricCompatible)
    (hcov' : cov'.IsMetricCompatible) (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
    (hJ : ∀ x (u v : TangentSpace I x), ⟪j x u, j x v⟫ = ⟪u, v⟫)
    (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)
    (hη : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun y ↦ TangentSpace I y →L[ℝ] V y) x (η x)))
    (hη01 : ∀ x, j.IsZeroOneForm (η x)) :
    hD.formalAdjoint cov η = hD.formalAdjoint cov' η :=
  hD.eq_formalAdjoint_of_forall_integral_inner_eq cov' hcov' hDs hJ hV hη hη01
    (hD.contMDiff_formalAdjoint cov hDs hJ hV hη hη01)
    fun _ hξ hξc ↦ hD.integral_inner_formalAdjoint cov hcov hDs hJ hV hη hη01 hξ hξc

end IsRealCauchyRiemannOperator

namespace IsRealCauchyRiemannOperator

/-! ### Green's formula on a bordered surface -/

section BorderedGreen

local notation "I₂" => 𝓡∂ (1 + 1)
local notation "E₂" => EuclideanSpace ℝ (Fin (1 + 1))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace (1 + 1)) S]
  [IsManifold I₂ ∞ S] [T2Space S] [SigmaCompactSpace S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I₂ x)]
  [IsContMDiffRiemannianBundle I₂ ∞ E₂ (fun x : S ↦ TangentSpace I₂ x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : S → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)] [∀ x, ContinuousSMul ℂ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I₂]
  [IsContMDiffRiemannianBundle I₂ ∞ G W]
  {J : SmoothAlmostComplexStructure I₂ S}
  {P : (Π x : S, W x) → Π x : S, TangentSpace I₂ x →L[ℝ] W x}
  (hP : IsRealCauchyRiemannOperator G J P) {covS : _root_.CovariantDerivative I₂ G W}
  [ContMDiffCovariantDerivative covS ∞]
  {θ : Π x : S, TangentSpace I₂ x →L[ℝ] W x} {u : Π x : S, W x}

local instance : IsManifold I₂ 1 S := IsManifold.of_le (n := ∞) (by simp)
local instance : IsContMDiffRiemannianBundle I₂ 1 E₂ (fun x : S ↦ TangentSpace I₂ x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
local instance : IsContinuousRiemannianBundle E₂ (fun x : S ↦ TangentSpace I₂ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₂) (n := ∞)

/-- **Green's formula on a bordered surface.** For compatible metrics, a smooth metric
connection, a smooth `(0,1)`-form and a compactly supported smooth section, the formal-adjoint
pairing is the bulk Cauchy–Riemann pairing minus the outward normal boundary pairing. -/
theorem integral_inner_formalAdjoint_eq_sub_boundary (hcov : covS.IsMetricCompatible)
    (hPs : ContMDiffCovariantDerivativeOn G ∞ P univ)
    (hJ : ∀ x (v w : TangentSpace I₂ x), ⟪J x v, J x w⟫ = ⟪v, w⟫)
    (hW : ∀ x (v w : W x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hθ : ContMDiff I₂ ((I₂).prod 𝓘(ℝ, E₂ →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (E₂ →L[ℝ] G) (E := fun y ↦ TangentSpace I₂ y →L[ℝ] W y) x (θ x)))
    (hθ01 : ∀ x, J.IsZeroOneForm (θ x)) (hu : CMDiff ∞ (T% u))
    (huc : IsCompact (closure {x | u x ≠ 0})) :
    (∫ x, ⟪hP.formalAdjoint covS θ x, u x⟫ ∂riemannianVolume I₂ S) =
      (∫ x, (θ x).hilbertSchmidtInner (P u x) ∂riemannianVolume I₂ S) -
        ∫ q : (I₂).boundary S, ⟪θ (q : S) (outwardUnitNormal q), u q⟫
          ∂halfSpaceBoundaryVolume (n := 1) (M := S) := by
  have : IsManifold I₂ (∞ + 1) S := by simpa using (inferInstance : IsManifold I₂ ∞ S)
  have h1 : Integrable (fun x ↦ ⟪covS.formalAdjoint (leviCivitaConnection I₂ S) θ x, u x⟫)
      (riemannianVolume I₂ S) :=
    integrable_of_eq_zero_off huc ((covS.contMDiff_formalAdjoint _ hθ).inner_bundle hu).continuous
      fun y hy ↦ by simp [Bundle.apply_eq_zero_of_notMem_closure hy]
  have h2 : Integrable (fun x ↦ (θ x).hilbertSchmidtInner (P u x)) (riemannianVolume I₂ S) :=
    integrable_of_eq_zero_off huc
      (hθ.hilbertSchmidtInner_bundle (hPs.contMDiff_univ (by simpa using hu))).continuous
      fun y hy ↦ by simp [hP.apply_eq_zero_of_notMem_closure hy]
  have h3 : Integrable (fun x ↦ (θ x).hilbertSchmidtInner (covS u x)) (riemannianVolume I₂ S) :=
    integrable_of_eq_zero_off huc
      (hθ.hilbertSchmidtInner_bundle
        (covS.contMDiff_covariantDerivative (by simpa using hu))).continuous
      fun y hy ↦ by simp [covS.apply_eq_zero_of_notMem_closure hy]
  have hpt : (fun x ↦ ⟪hP.formalAdjoint covS θ x, u x⟫) = fun x ↦
      ⟪covS.formalAdjoint (leviCivitaConnection I₂ S) θ x, u x⟫ +
        ((θ x).hilbertSchmidtInner (P u x) - (θ x).hilbertSchmidtInner (covS u x)) := by
    funext x
    rw [inner_formalAdjoint, hilbertSchmidtInner_difference hP covS (hθ01 x) (hJ x) (hW x)
      ((hu x).mdifferentiableAt (by simp))]
  have h23 : Integrable (fun x ↦ (θ x).hilbertSchmidtInner (P u x) -
      (θ x).hilbertSchmidtInner (covS u x)) (riemannianVolume I₂ S) := h2.sub h3
  rw [hpt, integral_add h1 h23, integral_sub h2 h3,
    hcov.integral_inner_formalAdjoint_eq_sub_boundary hθ hu huc]
  ring

/-- Green's identity without a flux term when the normal value of the form is orthogonal to the
boundary value of the section. In particular this applies to a section with values in a boundary
subspace and a normal form value orthogonal to that subspace. -/
theorem integral_inner_formalAdjoint_of_boundaryOrthogonal (hcov : covS.IsMetricCompatible)
    (hPs : ContMDiffCovariantDerivativeOn G ∞ P univ)
    (hJ : ∀ x (v w : TangentSpace I₂ x), ⟪J x v, J x w⟫ = ⟪v, w⟫)
    (hW : ∀ x (v w : W x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hθ : ContMDiff I₂ ((I₂).prod 𝓘(ℝ, E₂ →L[ℝ] G)) ∞
      (fun x ↦ TotalSpace.mk' (E₂ →L[ℝ] G) (E := fun y ↦ TangentSpace I₂ y →L[ℝ] W y) x (θ x)))
    (hθ01 : ∀ x, J.IsZeroOneForm (θ x)) (hu : CMDiff ∞ (T% u))
    (huc : IsCompact (closure {x | u x ≠ 0}))
    (horth : ∀ q : (I₂).boundary S, ⟪θ (q : S) (outwardUnitNormal q), u q⟫ = 0) :
    ∫ x, ⟪hP.formalAdjoint covS θ x, u x⟫ ∂riemannianVolume I₂ S =
      ∫ x, (θ x).hilbertSchmidtInner (P u x) ∂riemannianVolume I₂ S := by
  rw [hP.integral_inner_formalAdjoint_eq_sub_boundary hcov hPs hJ hW hθ hθ01 hu huc]
  simp only [horth, integral_zero, sub_zero]

end BorderedGreen

end IsRealCauchyRiemannOperator

end TauCeti
