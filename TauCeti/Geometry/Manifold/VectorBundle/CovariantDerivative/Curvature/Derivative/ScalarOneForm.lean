/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ScalarOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.HodgeStar
import TauCeti.Data.Fintype.BigOperators
import TauCeti.Geometry.Manifold.DifferentialForm.BilinearField
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.LinearAlgebra.Alternating.Basic

/-!
# The covariant derivative of the curvature of a twisted connection

Let `∇` be a smooth connection on a vector bundle `V`, let `J` be a smooth field of endomorphisms
of `V` which is parallel, `∇J = 0`, and let `θ` be a smooth real one-form. The twisted connection
`∇' = ∇ + θ ⊗ J` (`CovariantDerivative.smulRightOneForm`) has curvature
`R'(u, v) = R(u, v) + dθ(u, v) J`
(`CovariantDerivative.curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero`). For a complex
vector bundle with `J` the multiplication by `i`, `∇'` is `∇ + i θ`, and on the spinor bundle of a
`Spinᶜ` structure this is how a change `i b` of the connection on the determinant line, with
`θ = b / 2`, changes the spin connection.

This file computes the covariant derivative of the twisted curvature, with respect to a connection
`∇ᵀ` on the tangent bundle:

`(∇'_v R')(Y, Z) s = (∇_v R)(Y, Z) s + (∇ᵀ_v dθ)(Y, Z) J s`

for smooth vector fields `Y`, `Z` and every fibre vector `s`
(`CovariantDerivative.derivCurvatureTensor_addOneForm_smulRightOneForm`), where
`(∇ᵀ_v dθ)(Y, Z) = v (dθ(Y, Z)) - dθ(∇ᵀ_v Y, Z) - dθ(Y, ∇ᵀ_v Z)` is the covariant derivative of
the two-form `dθ`. Two cancellations give this form. The terms in which `θ(v)` multiplies the
curvature cancel because a parallel `J` commutes with the curvature of `∇`
(`CovariantDerivative.curvatureTensor_clm_apply_of_hom_eq_zero`), and the terms in
`θ(v) dθ(Y, Z) J² s` cancel between the derivative of the curvature and the curvature of the
derivative. So `∇'R'` depends on the twist only through the derivative of its curvature `dθ`, and
not through `θ` itself.

**The divergence in dimension four.** Read `dθ` as a field `B` of bilinear forms,
`B(u, w) = dθ(u, w)`. The scalar factor above is then its covariant derivative
(`CovariantDerivative.derivBilinearTensor`), so at every point
`(∇'_v R')(u, w) s = (∇_v R)(u, w) s + (∇ᵀ_v B)(u, w) J s`
(`CovariantDerivative.derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`), and the
divergence `∑ᵢ (∇'_{eᵢ} R')(·, eᵢ)` of the twisted curvature along an orthonormal basis `(eᵢ)` is
that of `∇` plus `∑ᵢ (∇ᵀ_{eᵢ} B)(·, eᵢ)` times `J`. Over a four-manifold, with `∇ᵀ`
metric-compatible and torsion free, such as the Levi-Civita connection, only the self-dual part of
`B` enters: if a field `Q` is `B + ⋆B` near `x` in a local frame with constant inner products, then

`∑ᵢ (∇'_{eᵢ} R')(a, eᵢ) s = ∑ᵢ (∇_{eᵢ} R)(a, eᵢ) s + (∑ᵢ (∇ᵀ_{eᵢ} Q)(a, eᵢ)) J s`

(`CovariantDerivative.IsMetricCompatible.`
`sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`).
This is `d^* dθ = d^* (dθ + ⋆dθ)`: `∇ᵀ` commutes with the Hodge star
(`CovariantDerivative.IsMetricCompatible.hom_hom_apply_eq_smul_add_smul_sum_sum_volumeForm_smul`),
and the divergence of `⋆∇B` vanishes because `∇B` satisfies the Bianchi identity, which follows
here from the second Bianchi identities of `∇'` and `∇`
(`CovariantDerivative.derivCurvatureTensor_cyclic_eq_zero`). For the large-parameter Seiberg–Witten
equations on a symplectic four-manifold, the curvature equation prescribes `Q`, so it controls the
divergence of the curvature of the spin connection, which enters the differentiated Weitzenböck
inequalities behind Taubes's gradient bound
(`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`),
although it does not control `∇dθ` itself.

## Main results

* `CovariantDerivative.derivCurvatureTensor_addOneForm_smulRightOneForm`: the covariant
  derivative of the curvature of `∇ + θ ⊗ J`, for a parallel `J`.
* `CovariantDerivative.derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`: the same, at
  a point, through the covariant derivative of the bilinear field `dθ`.
* `CovariantDerivative.IsMetricCompatible.`
  `sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul`: in dimension four, the
  divergence of the twisted curvature through the self-dual part of `dθ`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience,
  1963, Chapter II, §5 and Chapter III, §5 (the structure equation and the covariant derivative
  of the curvature).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, Section 2.1 (`d_A^* F_A^+ = d_A^* F_A^-` by the Bianchi identity).
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

noncomputable section

open Bundle FiberBundle VectorField TauCeti Filter Module
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **The covariant derivative of the curvature of a twisted connection.** Let `∇` be a smooth
connection, `θ` a smooth real one-form and `J` a smooth field of endomorphisms which is parallel,
`∇J = 0`. For smooth vector fields `Y`, `Z`, a tangent vector `v` and a fibre vector `s` at `x`,
the covariant derivative of the curvature of `∇' = ∇ + θ ⊗ J` along `v`, with respect to a
connection `∇ᵀ` on the tangent bundle, is

`(∇'_v R')(Y, Z) s = (∇_v R)(Y, Z) s + (v (dθ(Y, Z)) - dθ(∇ᵀ_v Y, Z) - dθ(Y, ∇ᵀ_v Z)) J s`

at `x`. The scalar factor is the covariant derivative `(∇ᵀ_v dθ)(Y x, Z x)` of the two-form
`dθ`. -/
theorem derivCurvatureTensor_addOneForm_smulRightOneForm (θ : SmoothForm I M ℝ 1)
    {J : Π x : M, V x →L[ℝ] V x}
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJp : ∀ x, cov.hom cov J x = 0) {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) (v : TangentSpace I x) (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor covT x v (Y x) (Z x) s =
      cov.derivCurvatureTensor covT x v (Y x) (Z x) s +
        (mvfderiv I (fun y ↦ mextDeriv θ.val y ![Y y, Z y]) x v -
          mextDeriv θ.val x ![covT Y x v, Z x] - mextDeriv θ.val x ![Y x, covT Z x v]) •
          J x s := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I F ∞ s
  set g : M → ℝ := fun y ↦ mextDeriv θ.val y ![Y y, Z y] with hg_def
  -- The coefficient `dθ(Y, Z)` of the twisted curvature is a differentiable function.
  have hg : MDifferentiableAt I 𝓘(ℝ) g x := by
    have h := (mextDerivₗ I 1 θ).mdifferentiableAt_apply_vectorField (V := ![Y, Z]) (x := x)
      fun i ↦ by
        fin_cases i
        · exact (hY x).mdifferentiableAt (by simp)
        · exact (hZ x).mdifferentiableAt (by simp)
    have hvec (y : M) : (fun i ↦ ![Y, Z] i y) = ![Y y, Z y] := by
      funext i
      fin_cases i <;> rfl
    simpa only [hvec, mextDerivₗ_apply] using h
  have hJσ : MDiffAt (T% (fun y ↦ J y (σ y))) x :=
    (hJs.clm_bundle_apply hσ).mdifferentiableAt (by simp)
  have hR : MDiffAt (T% (curvatureOperator cov Y Z σ)) x :=
    (contMDiff_curvatureOperator cov hY hZ hσ).mdifferentiableAt (by simp)
  -- `J` is parallel, so it commutes with `∇` and with the curvature of `∇`.
  have hpar (w : TangentSpace I x) : cov (fun y ↦ J y (σ y)) x w = J x (cov σ x w) :=
    covariantDerivative_clm_apply_of_hom_eq_zero cov cov ((hJs x).mdifferentiableAt (by simp))
      ((hσ x).mdifferentiableAt (by simp)) (hJp x) w
  have hcomm (u w : TangentSpace I x) (t : V x) :
      cov.curvatureTensor x u w (J x t) = J x (cov.curvatureTensor x u w t) :=
    curvatureTensor_clm_apply_of_hom_eq_zero cov cov isOpen_univ (Set.mem_univ x)
      hJs.contMDiffOn (fun y _ ↦ hJp y) u w t
  -- The twisted curvature, as a section, is `R(Y, Z) σ + dθ(Y, Z) J σ`.
  have hR' : curvatureOperator (cov.addOneForm (smulRightOneForm θ J)) Y Z σ =
      curvatureOperator cov Y Z σ + g • fun y ↦ J y (σ y) := by
    funext y
    rw [← curvatureTensor_apply _ y hY hZ hσ,
      curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero cov θ hJs y (hJp y),
      curvatureTensor_apply cov y hY hZ hσ, Pi.add_apply, Pi.smul_apply']
  rw [derivCurvatureTensor_apply _ covT x v hY hZ hσ,
    derivCurvatureTensor_apply cov covT x v hY hZ hσ, hR', addOneForm_smulRightOneForm_apply,
    addOneForm_smulRightOneForm_apply,
    cov.isCovariantDerivativeOnUniv.add hR (hg.smul_section hJσ),
    cov.isCovariantDerivativeOnUniv.leibniz hJσ hg]
  simp only [curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero cov θ hJs x (hJp x),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply',
    hpar, map_add, map_smul, hcomm, ← curvatureTensor_apply cov x hY hZ hσ, hg_def]
  module

/-- **The covariant derivative of the twisted curvature through the derivative of `dθ`.** In the
setting of `CovariantDerivative.derivCurvatureTensor_addOneForm_smulRightOneForm`, let `B` be the
field of bilinear forms `B(u, w) = dθ(u, w)`. Then at every point, for all tangent vectors `v`,
`u`, `w` and every fibre vector `s`,
`(∇'_v R')(u, w) s = (∇_v R)(u, w) s + (∇ᵀ_v B)(u, w) J s`. -/
theorem derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul (θ : SmoothForm I M ℝ 1)
    {J : Π x : M, V x →L[ℝ] V x}
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJp : ∀ x, cov.hom cov J x = 0)
    {B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ∀ y u w, B y u w = mextDeriv θ.val y ![u, w]) (x : M) (v u w : TangentSpace I x)
    (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor covT x v u w s =
      cov.derivCurvatureTensor covT x v u w s + covT.derivBilinearTensor B x u w v • J x s := by
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  -- `B` is a differentiable bilinear field, since `dθ` is smooth.
  have hBd := (mextDerivₗ I 1 θ).mdifferentiableAt_bilinearField_of_eq (B := B)
    (by simpa only [mextDerivₗ_apply] using hB) x
  have hpair ⦃σ τ : Π y : M, TangentSpace I y⦄ (hσ : MDiffAt (T% σ) x)
      (hτ : MDiffAt (T% τ) x) : MDiffAt (fun y ↦ B y (σ y) (τ y)) x :=
    hBd.clm_bundle_apply₂_trivial hσ hτ
  rw [derivCurvatureTensor_addOneForm_smulRightOneForm cov covT θ hJs hJp hY hZ x v s,
    covT.derivBilinearTensor_apply hpair ((hY x).mdifferentiableAt (by simp))
      ((hZ x).mdifferentiableAt (by simp)) v]
  simp only [hB]

section FourDimensional

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **The divergence of the twisted curvature in dimension four.** Let `∇ᵀ` be a smooth
metric-compatible torsion-free connection on the tangent bundle, such as the Levi-Civita
connection, `θ` a smooth real one-form, `J` a smooth parallel field of endomorphisms, and `B` the
field of bilinear forms `B(u, w) = dθ(u, w)`. Let `T_x M` be four-dimensional with an orientation
`o`, and let `(eₖ)` be a local frame near `x` with constant inner products and value an orthonormal
basis `(bₖ)` at `x`. If, near `x`, the field `Q` is `B + ⋆B` in this frame,
`Q(eᵢ, eⱼ) = B(eᵢ, eⱼ) + ½ ∑ₖ ∑ₗ vol(bᵢ, bⱼ, bₖ, bₗ) B(eₖ, eₗ)`, and `Q` is differentiable at `x`,
then the divergence of the curvature of `∇' = ∇ + θ ⊗ J` is

`∑ᵢ (∇'_{bᵢ} R')(a, bᵢ) s = ∑ᵢ (∇_{bᵢ} R)(a, bᵢ) s + (∑ᵢ (∇ᵀ_{bᵢ} Q)(a, bᵢ)) J s`. -/
theorem IsMetricCompatible.sum_derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul
    {covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative covT ∞]
    (hT : IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) covT) (ht : covT.torsion = 0)
    (θ : SmoothForm I M ℝ 1) {J : Π x : M, V x →L[ℝ] V x}
    (hJs : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJp : ∀ x, cov.hom cov J x = 0)
    {B Q : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hB : ∀ y u w, B y u w = mextDeriv θ.val y ![u, w]) {x : M}
    (hQd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) y (Q y)) x)
    [Fact (finrank ℝ (TangentSpace I x) = 4)] (o : Orientation ℝ (TangentSpace I x) (Fin 4))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    {e : ι → Π y : M, TangentSpace I y} (he : ∀ i, MDiffAt (T% (e i)) x) (hb : ∀ i, e i x = b i)
    (hon : ∀ i j, (fun y ↦ ⟪e i y, e j y⟫) =ᶠ[𝓝 x] fun _ ↦ ⟪b i, b j⟫)
    (hBQ : ∀ᶠ y in 𝓝 x, ∀ i j, Q y (e i y) (e j y) = B y (e i y) (e j y) +
      (2⁻¹ : ℝ) • ∑ k, ∑ l, o.volumeForm ![b i, b j, b k, b l] • B y (e k y) (e l y))
    (a : TangentSpace I x) (s : V x) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
    ∑ i, (cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor covT x (b i) a (b i) s =
      ∑ i, cov.derivCurvatureTensor covT x (b i) a (b i) s +
        (∑ i, covT.derivBilinearTensor Q x a (b i) (b i)) • J x s := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hJs
  have hBd := (mextDerivₗ I 1 θ).mdifferentiableAt_bilinearField_of_eq (B := B)
    (by simpa only [mextDerivₗ_apply] using hB) x
  -- `∇ᵀ` commutes with the Hodge star, so `∇Q = ∇B + ⋆∇B` at `x`.
  have hstar (v u w : TangentSpace I x) : covT.derivBilinearTensor Q x u w v =
      covT.derivBilinearTensor B x u w v + (2⁻¹ : ℝ) * ∑ k, ∑ l,
        o.volumeForm ![u, w, b k, b l] * covT.derivBilinearTensor B x (b k) (b l) v := by
    have h := hT.hom_hom_apply_eq_smul_add_smul_sum_sum_volumeForm_smul (trivial ℝ) o b he hb hon
      hBd hQd 1 1 (by simpa using hBQ) v u w
    simpa [← bilinear_def, bilinear_apply _ hBd, bilinear_apply _ hQd] using h
  -- The second Bianchi identities of `∇'` and `∇` give the Bianchi identity of `∇B`, after `J s`.
  have hcyc (i k l : ι) :
      covT.derivBilinearTensor B x (b k) (b l) (b i) • J x s +
        covT.derivBilinearTensor B x (b l) (b i) (b k) • J x s +
          covT.derivBilinearTensor B x (b i) (b k) (b l) • J x s = 0 := by
    have h' := congr($((cov.addOneForm (smulRightOneForm θ J)).derivCurvatureTensor_cyclic_eq_zero
      covT ht x (b i) (b k) (b l)) s)
    have h := congr($(cov.derivCurvatureTensor_cyclic_eq_zero covT ht x (b i) (b k) (b l)) s)
    simp only [LinearMap.add_apply, LinearMap.zero_apply,
      derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul cov covT θ hJs hJp hB] at h' h
    linear_combination (norm := module) h' - h
  -- Hence the divergence of `⋆∇B` vanishes.
  have hzero : ∑ i, ∑ k, ∑ l, o.volumeForm ![a, b i, b k, b l] •
      (covT.derivBilinearTensor B x (b k) (b l) (b i) • J x s) = 0 :=
    Fintype.sum_sum_sum_smul_eq_zero_of_cyclic _ _
      (fun i k l ↦ o.volumeForm.map_fin_four_cycle _ _ _ _) hcyc
  simp only [derivCurvatureTensor_addOneForm_smulRightOneForm_eq_add_smul cov covT θ hJs hJp hB,
    Finset.sum_add_distrib, hstar, Finset.sum_smul, add_smul, mul_smul, ← Finset.smul_sum]
  rw [hzero, smul_zero, add_zero]

end FourDimensional

end CovariantDerivative
