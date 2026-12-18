/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.ClosedTwoForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The Weitzenböck formula for closed two-forms

On an oriented Riemannian manifold with Levi-Civita connection `∇` and curvature `R`, the Hodge
Laplacian `Δ = d d* + d* d` of a two-form differs from its rough Laplacian `∇*∇` by an operator of
order zero built from `R`, the Weitzenböck curvature term. On a closed two-form `F`, `Δ F = d d* F`,
and this file proves the formula in that case: in every orthonormal basis `(eᵢ)` of `TₓM`,

`(d d* F)(u, v) = (∇*∇F)(u, v)`
`  - ∑ᵢ (F(R(eᵢ, u) eᵢ, v) + F(eᵢ, R(eᵢ, u) v) - F(R(eᵢ, v) eᵢ, u) - F(eᵢ, R(eᵢ, v) u))`

(`TauCeti.SmoothForm.mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub`). Here `∇*∇` is the
rough Laplacian of the connection induced on two-forms
(`CovariantDerivative.roughLaplacian`). The curvature form of a connection on a line bundle is
closed, and a curvature equation prescribes its codifferential, so this expresses `∇*∇F` through
the derivative of the prescribed codifferential and the curvature of the metric. On a
four-manifold the Seiberg–Witten curvature equation prescribes `G = F + ⋆F`, and `d*F = d*G`
because `⋆F` is coclosed, so `d d* F` may be replaced by `d d* G`
(`TauCeti.SmoothForm.mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub_of_add_hodgeStar_eq`).

The proof combines two facts.

* The codifferential is the negative divergence, `(d*F)(w) = -∑ᵢ (∇_{eᵢ} F)(eᵢ, w)`
  (`TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection`). Since the metric is
  parallel, the derivative of this metric trace is the trace of the derivative
  (`CovariantDerivative.IsMetricCompatible.mvfderiv_metricTrace_apply_eq_sum`), so the covariant
  derivative of the one-form `d*F` is `(∇_u d*F)(w) = -∑ᵢ ∇²F(u, eᵢ)(eᵢ, w)`
  (`TauCeti.SmoothForm.hom_degreeOneEquiv_codifferential_apply`). The exterior derivative of a
  one-form is the alternation of its covariant derivative, so `d d* F` is the alternation of
  `-∑ᵢ ∇²F(·, eᵢ)(eᵢ, ·)`.
* For a closed two-form and a torsion-free connection, the rough Laplacian is minus that
  alternation plus the curvature terms
  (`CovariantDerivative.roughLaplacian_continuousAlternatingMap_apply_of_mextDeriv_eq_zero`).

## Main results

* `TauCeti.SmoothForm.hom_degreeOneEquiv_codifferential_apply`: the covariant derivative of the
  codifferential of a two-form, `(∇_u d*F)(w) = -∑ᵢ ∇²F(u, eᵢ)(eᵢ, w)`.
* `TauCeti.SmoothForm.mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub`: the Weitzenböck
  formula for a closed two-form.
* `TauCeti.SmoothForm.mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub_of_add_hodgeStar_eq`:
  the same formula on a four-manifold, with `d d* F` replaced by `d d* G` for `G = F + ⋆F`.

## References

* P. Petersen, *Riemannian Geometry*, third edition, GTM 171, Springer, 2016 (the Bochner
  technique and the Weitzenböck formula for forms).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II (the Weitzenböck formula `Δ = ∇*∇ + ℛ` on the exterior bundle).
-/

public section

noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

namespace SmoothForm

/-- The field of bilinear forms `(a, c) ↦ (∇_a F)(c, W)` on the tangent spaces, for a two-form `F`
and a vector field `W`; its metric trace is minus the codifferential of `F` evaluated on `W`. -/
private def covariantDerivativeContract (F : SmoothForm I M ℝ 2)
    (W : Π y : M, TangentSpace I y) (y : M) :
    TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ) ℝ
      (ContinuousAlternatingMap.apply ℝ E ℝ (![W y] : Fin 1 → E)) ∘L
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ)
      (n := 1)).toContinuousLinearMap ∘L
      ((leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ) F.val y :
        E →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ)

omit [T2Space M] in
private theorem covariantDerivativeContract_apply (F : SmoothForm I M ℝ 2)
    (W : Π y : M, TangentSpace I y) (y : M) (a c : TangentSpace I y) :
    covariantDerivativeContract F W y a c =
      (leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ) F.val y a
        ![c, W y] :=
  -- Definitional unfolding: `ContinuousLinearMap.compL_apply` and `comp_apply` peel off the
  -- composite, `curryLeftLI` applies as `curryLeft` (`curryLeftLI_apply`),
  -- `ContinuousAlternatingMap.apply_apply` evaluates on `![W y]`, and `curryLeft_apply_apply`
  -- gives `Matrix.vecCons c ![W y]`, which is `![c, W y]`. The rewrites themselves do not fire,
  -- because `a` and `c` live in the type synonym `TangentSpace I y` rather than in `E`.
  (rfl)

/-- **The covariant derivative of the codifferential of a two-form.** On an oriented Riemannian
manifold with Levi-Civita connection `∇`, the covariant derivative of the one-form `d*F` is minus
the trace of the second covariant derivative of `F`: in every orthonormal basis `(eᵢ)` of `TₓM`,
`(∇_u d*F)(w) = -∑ᵢ ∇²F(u, eᵢ)(eᵢ, w)`. -/
theorem hom_degreeOneEquiv_codifferential_apply {m l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hkl : 1 + 1 + l = m) (F : SmoothForm I M ℝ 2) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u w : TangentSpace I x) :
    (leviCivitaConnection I M).hom (trivial ℝ) (degreeOneEquiv (codifferential o hkl F)) x u w =
      -∑ i, ((leviCivitaConnection I M).continuousAlternatingMap (Fin 2)
        (trivial ℝ)).secondCovariantDerivative (leviCivitaConnection I M) F.val x u (b i)
          ![b i, w] := by
  have hF : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (F.val y)) :=
    (isSmoothForm_def ∞ F.val).mp F.isSmoothForm
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  choose e he hex using fun i ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
  -- `d*F` evaluated on `W` is minus the metric trace of `(a, c) ↦ (∇_a F)(c, W)`.
  have htr (y : M) : degreeOneEquiv (codifferential o hkl F) y (W y) =
      -LinearMap.BilinMap.metricTrace
        (ContinuousLinearMap.toLinearMap₁₂ (covariantDerivativeContract F W y)) := by
    rw [degreeOneEquiv_apply_apply_vec, codifferential_apply_eq_neg_sum_leviCivitaConnection o hkl
      F y (stdOrthonormalBasis ℝ (TangentSpace I y)),
      LinearMap.BilinMap.metricTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y))]
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      covariantDerivativeContract_apply]
  -- The contraction pairs differentiable vector fields to differentiable functions.
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ covariantDerivativeContract F W y (σ y) (τ y)) x := by
    intro σ τ hσ hτ
    simp only [covariantDerivativeContract_apply]
    exact mdifferentiableAt_continuousAlternatingMap_apply_apply _ hF hσ hτ
      ((hW x).mdifferentiableAt (by simp))
  -- Each diagonal term of the trace of `∇_u` of the contraction.
  have hdiag (i : ι) :
      (leviCivitaConnection I M).derivBilinearTensor (covariantDerivativeContract F W) x
          (b i) (b i) u =
        ((leviCivitaConnection I M).continuousAlternatingMap (Fin 2)
          (trivial ℝ)).secondCovariantDerivative (leviCivitaConnection I M) F.val x u (b i)
            ![b i, W x] +
          (leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ) F.val x (b i)
            ![b i, leviCivitaConnection I M W x u] := by
    have hei : MDiffAt (T% (e i)) x := (he i x).mdifferentiableAt (by simp)
    have h := (leviCivitaConnection I M).derivBilinearTensor_apply hb hei hei u
    have hfun : (fun y ↦ covariantDerivativeContract F W y (e i y) (e i y)) =
        fun y ↦ ((leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ) F.val y
          (e i y) ![e i y, W y] : ℝ) :=
      funext fun y ↦ covariantDerivativeContract_apply F W y _ _
    rw [hfun, mvfderiv_continuousAlternatingMap_apply_apply (leviCivitaConnection I M) hF (he i)
      (he i) hW x u, covariantDerivativeContract_apply, covariantDerivativeContract_apply,
      hex i] at h
    rw [h]
    abel
  have hα := ((degreeOneEquiv (codifferential o hkl F)).contMDiff x).mdifferentiableAt (by simp)
  rw [hom_apply (leviCivitaConnection I M) (trivial ℝ) hα ((hW x).mdifferentiableAt (by simp)) u,
    trivial_apply, funext htr, mvfderiv_fun_neg, neg_apply,
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_metricTrace_apply_eq_sum hb b u,
    degreeOneEquiv_apply_apply_vec,
    codifferential_apply_eq_neg_sum_leviCivitaConnection o hkl F x b]
  simp only [hdiag, Finset.sum_add_distrib]
  ring

/-- **The Weitzenböck formula for a closed two-form.** On an oriented Riemannian manifold with
Levi-Civita connection `∇` and curvature `R`, let `F` be a closed smooth two-form. In every
orthonormal basis `(eᵢ)` of `TₓM`, the Hodge Laplacian `d d* F` of `F` and the rough Laplacian
`∇*∇F` for the connection induced on two-forms differ by the Weitzenböck curvature term:

`(d d* F)(u, v) = (∇*∇F)(u, v)`
`  - ∑ᵢ (F(R(eᵢ, u) eᵢ, v) + F(eᵢ, R(eᵢ, u) v) - F(R(eᵢ, v) eᵢ, u) - F(eᵢ, R(eᵢ, v) u))`. -/
theorem mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub {m l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : 1 + 1 + l = m) (F : SmoothForm I M ℝ 2)
    (hd : mextDerivₗ I 2 F = 0) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    (mextDerivₗ I 1 (codifferential o hkl F)).val x ![u, v] =
      ((leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian
          (leviCivitaConnection I M) F.val x ![u, v] -
        ∑ i, (F.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) u (b i), v] +
          F.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) u v] -
          F.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) v (b i), u] -
          F.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) v u]) := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have ht : (leviCivitaConnection I M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (isLeviCivitaConnection_leviCivitaConnection I).torsion
  have hF : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (F.val y)) :=
    (isSmoothForm_def ∞ F.val).mp F.isSmoothForm
  have hd' (y : M) : TauCeti.mextDeriv F.val y = 0 := by
    ext w
    have h := congrArg (fun G : SmoothForm I M ℝ (2 + 1) ↦ G.val y w) hd
    simpa only [mextDerivₗ_apply, SmoothBundleForm.val_zero_apply,
      zero_apply] using h
  rw [mextDerivₗ_one_apply_eq_inner_leviCivitaConnection, inner_leviCivitaConnection_metricDual,
    inner_leviCivitaConnection_metricDual, hom_degreeOneEquiv_codifferential_apply o hkl F x b,
    hom_degreeOneEquiv_codifferential_apply o hkl F x b,
    roughLaplacian_continuousAlternatingMap_apply_of_mextDeriv_eq_zero _ ht hF hd' x b]
  simp only [Finset.sum_sub_distrib]
  abel

/-- **The Weitzenböck formula for a closed two-form with prescribed self-dual part.** On an
oriented Riemannian four-manifold with Levi-Civita connection `∇` and curvature `R`, let `F` be a
closed smooth two-form with `F + ⋆F = G`. In every orthonormal basis `(eᵢ)` of `TₓM`, the rough
Laplacian of `F` is determined by the derivative of the codifferential of `G` and by `F` itself:

`(d d* G)(u, v) = (∇*∇F)(u, v)`
`  - ∑ᵢ (F(R(eᵢ, u) eᵢ, v) + F(eᵢ, R(eᵢ, u) v) - F(R(eᵢ, v) eᵢ, u) - F(eᵢ, R(eᵢ, v) u))`. -/
theorem mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub_of_add_hodgeStar_eq
    {m : ℕ} (o : Manifold.Orientation I M (Fin m)) (hkl : 1 + 1 + (1 + 1) = m)
    {F G : SmoothForm I M ℝ 2} (hd : mextDerivₗ I 2 F = 0) (hG : F + hodgeStar o hkl F = G)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    (mextDerivₗ I 1 (codifferential o hkl G)).val x ![u, v] =
      ((leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian
          (leviCivitaConnection I M) F.val x ![u, v] -
        ∑ i, (F.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) u (b i), v] +
          F.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) u v] -
          F.val x ![(leviCivitaConnection I M).curvatureTensor x (b i) v (b i), u] -
          F.val x ![b i, (leviCivitaConnection I M).curvatureTensor x (b i) v u]) := by
  rw [← codifferential_eq_of_add_hodgeStar_eq o hkl hd hG]
  exact mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub o hkl F hd x b u v

end SmoothForm

end TauCeti
