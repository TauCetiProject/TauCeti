/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.ScalarOneForm
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeTwo
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence

/-!
# The divergence of the curvature of a connection twisted by a scalar one-form

Let `∇` be a smooth connection on a vector bundle over an oriented Riemannian manifold, `J` a
smooth parallel field of endomorphisms and `θ` a real one-form. The curvature of the twisted
connection `∇' = ∇ + θ ⊗ J` is `R' = R + dθ ⊗ J`. This file proves that the divergences of the two
curvatures, taken with the Levi-Civita connection on the tangent bundle, differ by the
codifferential of `dθ`:

`∑ᵢ (∇'_{eᵢ} R')(a, eᵢ) s = ∑ᵢ (∇_{eᵢ} R)(a, eᵢ) s + (d*dθ)(a) J s`.

For a connection `A + i θ` on a Hermitian line bundle this is the change of the Yang–Mills current
`d_A^* F_A` under a change of the connection. An equation that prescribes `d*dθ`, such as the
curvature equation of the Seiberg–Witten equations in dimension four, therefore controls the
divergence of `R'`, although it gives no bound on the full derivative of `R'`.

## Main results

* `CovariantDerivative.`
  `sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_codifferential_smul`: the formula
  above.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II.
-/

public section

noncomputable section

open Bundle TauCeti Module
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]

/-- **The divergence of the twisted curvature.** Let `∇` be a smooth connection, `θ` a smooth real
one-form and `J` a smooth parallel field of endomorphisms, over an oriented Riemannian manifold
with its Levi-Civita connection. For every orthonormal basis `eᵢ` of `T_x M`, the curvatures `R` of
`∇` and `R'` of `∇' = ∇ + θ ⊗ J` satisfy
`∑ᵢ (∇'_{eᵢ} R')(a, eᵢ) s = ∑ᵢ (∇_{eᵢ} R)(a, eᵢ) s + (d*dθ)(a) J s`. -/
theorem sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_codifferential_smul
    (θ : SmoothForm I M ℝ 1) {J : Π x : M, V x →L[ℝ] V x}
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJp : ∀ x, cov.hom cov J x = 0) {m l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hkl : 1 + 1 + l = m) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (a : TangentSpace I x) (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ∑ i, (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor
        (leviCivitaConnection I M) x (b i) a (b i) s =
      ∑ i, cov.derivCurvatureTensor (leviCivitaConnection I M) x (b i) a (b i) s +
        (SmoothForm.codifferential o hkl (mextDerivₗ I 1 θ)).val x ![a] • J x s := by
  let B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ SmoothBundleForm.toBilinearSection (mextDerivₗ I 1 θ) y
  have hB (y : M) (u w : TangentSpace I y) : B y u w = (mextDerivₗ I 1 θ).val y ![u, w] :=
    SmoothBundleForm.toBilinearSection_apply_apply _ y u w
  have hswap (y : M) (u w : TangentSpace I y) : B y u w = -B y w u := by
    rw [hB, hB]
    exact ContinuousAlternatingMap.apply_vecCons_vecCons_swap _ _ _ _
  rw [SmoothForm.codifferential_apply_eq_neg_divergenceBilinearTensor o hkl _
    (fun y u w ↦ (hB y u w).symm), divergenceBilinearTensor_apply_eq_sum _ _ b,
    ← Finset.sum_neg_distrib, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul cov _ θ hJs hJp
    (B := B) (by simpa only [mextDerivₗ_apply] using hB),
    derivBilinearTensor_apply_anticomm _ hswap, neg_apply]

end CovariantDerivative
