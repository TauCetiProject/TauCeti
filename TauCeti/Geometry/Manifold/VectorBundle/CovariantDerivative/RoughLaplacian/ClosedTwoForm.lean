/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The rough Laplacian of a closed two-form

Let `∇` be a smooth torsion-free connection on the tangent bundle, inducing a connection on the
bundle of two-forms with values in a fixed space `F`. A two-form `φ` is closed exactly when the
alternation of its covariant derivative vanishes,
`(∇_u φ)(v, w) - (∇_v φ)(u, w) + (∇_w φ)(u, v) = 0`
(`CovariantDerivative.mextDeriv_two_eq_zero_iff_of_torsion_eq_zero`). If this holds everywhere,
it can be differentiated once more: the second covariant derivative satisfies

`∇²φ(a, u)(v, w) - ∇²φ(a, v)(u, w) + ∇²φ(a, w)(u, v) = 0`

(`CovariantDerivative.secondCovariantDerivative_continuousAlternatingMap_apply_alternate_eq_zero`).
Taking `a = u = eᵢ` in an orthonormal basis and summing, and then commuting the two derivatives
with the Ricci identity for forms
(`CovariantDerivative.`
`secondCovariantDerivative_continuousAlternatingMap_sub_swap_apply_of_isTorsionFree`),
expresses the rough Laplacian `∇*∇φ = -∑ᵢ ∇²φ(eᵢ, eᵢ)` through the derivative of the divergence
`∑ᵢ (∇_{eᵢ} φ)(eᵢ, ·)` and the curvature `R` of `∇`:

`(∇*∇φ)(u, v) = -∑ᵢ (∇²φ(u, eᵢ)(eᵢ, v) - ∇²φ(v, eᵢ)(eᵢ, u))`
`  + ∑ᵢ (φ(R(eᵢ, u) eᵢ, v) + φ(eᵢ, R(eᵢ, u) v) - φ(R(eᵢ, v) eᵢ, u) - φ(eᵢ, R(eᵢ, v) u))`

(`CovariantDerivative.roughLaplacian_continuousAlternatingMap_apply_of_mextDeriv_eq_zero`). For the
Levi-Civita connection of an oriented Riemannian manifold and a real two-form, the first sum is
`d d* φ` (`TauCeti.SmoothForm.mextDerivₗ_codifferential_apply_eq_roughLaplacian_sub`), so this
is the Weitzenböck formula `Δ φ = ∇*∇φ + ℛ φ` for closed two-forms, on which the Hodge Laplacian
`Δ = d d* + d* d` reduces to `d d*`. It applies for instance to the curvature form of a
connection on a line bundle, which is closed by the Bianchi identity, and whose codifferential is
prescribed by a curvature equation.

## Main results

* `CovariantDerivative.secondCovariantDerivative_continuousAlternatingMap_apply_alternate_eq_zero`:
  the alternation of the second covariant derivative of a closed two-form vanishes.
* `CovariantDerivative.roughLaplacian_continuousAlternatingMap_apply_of_mextDeriv_eq_zero`: the
  Weitzenböck identity for a closed two-form.

## References

* P. Petersen, *Riemannian Geometry*, third edition, GTM 171, Springer, 2016 (the Bochner
  technique and the Weitzenböck formula for forms).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II (the Weitzenböck formula `Δ = ∇*∇ + ℛ` on the exterior bundle).
-/

public noncomputable section

open Bundle FiberBundle Function
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞] {φ : TauCeti.RoughForm I M F 2}

omit [FiniteDimensional ℝ F] in
/-- For a smooth two-form `φ` and vector fields `P`, `Q`, `R` differentiable at `x`, the function
`y ↦ (∇_{P y} φ)(Q y, R y)` is differentiable at `x`. -/
theorem mdifferentiableAt_continuousAlternatingMap_apply_apply
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)))
    {P Q R : Π y : M, TangentSpace I y} {x : M} (hP : MDiffAt (T% P) x)
    (hQ : MDiffAt (T% Q) x) (hR : MDiffAt (T% R) x) :
    MDifferentiableAt I 𝓘(ℝ, F)
      (fun y ↦ (covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (P y) ![Q y, R y] : F))
      x := by
  have hψ := (((contMDiff_continuousAlternatingMap covT (trivial F) hφ) x).mdifferentiableAt
    (by simp)).clm_bundle_apply hP
  have h := hψ.continuousAlternatingMap_bundle_apply (v := ![Q, R]) fun i ↦ by
    fin_cases i
    exacts [hQ, hR]
  convert Trivial.mdifferentiableAt_section_iff.1 h using 2 with y
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ F] in
/-- **The derivative of a two-form's covariant derivative on three vector fields.** For smooth
vector fields `P`, `Q`, `R` and a smooth two-form `φ`, the derivative along `a` of the function
`y ↦ (∇_{P y} φ)(Q y, R y)` is the second covariant derivative `∇²φ(a, P)(Q, R)` plus the three
terms in which `a` differentiates one of the vector fields. -/
theorem mvfderiv_continuousAlternatingMap_apply_apply
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)))
    {P Q R : Π y : M, TangentSpace I y} (hP : CMDiff ∞ (T% P)) (hQ : CMDiff ∞ (T% Q))
    (hR : CMDiff ∞ (T% R)) (x : M) (a : TangentSpace I x) :
    mvfderiv I
        (fun y ↦ (covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (P y) ![Q y, R y] : F))
        x a =
      (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT φ x a
          (P x) ![Q x, R x] +
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (covT P x a) ![Q x, R x] +
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (P x) ![covT Q x a, R x] +
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (P x) ![Q x, covT R x a] := by
  -- The flat connection of the trivial bundle differentiates functions (`trivial_apply`).
  suffices h : trivial F
      (fun y ↦ covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (P y) ![Q y, R y]) x a =
        (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT φ x a
            (P x) ![Q x, R x] +
          covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (covT P x a) ![Q x, R x] +
          covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (P x) ![covT Q x a, R x] +
          covT.continuousAlternatingMap (Fin 2) (trivial F) φ x (P x) ![Q x, covT R x a] by
    simpa only [trivial_apply] using h
  set cov := covT.continuousAlternatingMap (Fin 2) (trivial (I := I) F)
  -- The section `y ↦ ∇_{P y} φ` of the bundle of two-forms is smooth.
  have hψ := (contMDiff_continuousAlternatingMap covT (trivial F) hφ).clm_bundle_apply hP
  have hQR : ∀ i, MDiffAt (T% (![Q, R] i)) x := by
    intro i
    fin_cases i
    · exact (hQ x).mdifferentiableAt (by simp)
    · exact (hR x).mdifferentiableAt (by simp)
  have h := covariantDerivative_continuousAlternatingMap_apply covT (trivial F)
    ((hψ x).mdifferentiableAt (by simp)) hQR a
  have hfun : (fun y ↦ cov φ y (P y) ![Q y, R y]) =
      fun y ↦ cov φ y (P y) (fun i ↦ ![Q, R] i y) := by
    funext y
    congr 1
    funext i
    fin_cases i <;> rfl
  have hsec : cov (fun y ↦ cov φ y (P y)) x a =
      cov.secondCovariantDerivative covT φ x a (P x) + cov φ x (covT P x a) := by
    rw [secondCovariantDerivative_apply cov covT hφ x hP a]
    abel
  rw [hfun, h, hsec]
  have hx : (fun i ↦ ![Q, R] i x) = ![Q x, R x] := by
    funext i
    fin_cases i <;> rfl
  simp only [hx, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show update ![Q x, R x] 0 (covT Q x a) = ![covT Q x a, R x] by
      funext i; fin_cases i <;> rfl,
    show update ![Q x, R x] 1 (covT R x a) = ![Q x, covT R x a] by
      funext i; fin_cases i <;> rfl]
  rw [add_apply]
  abel

omit [FiniteDimensional ℝ F] in
/-- **The second covariant derivative of a closed two-form is closed in its last three slots.**
For a smooth torsion-free connection `∇` on the tangent bundle and a smooth two-form `φ` with
values in `F` which is closed everywhere, the second covariant derivative for the induced
connection satisfies `∇²φ(a, u)(v, w) - ∇²φ(a, v)(u, w) + ∇²φ(a, w)(u, v) = 0`. -/
theorem secondCovariantDerivative_continuousAlternatingMap_apply_alternate_eq_zero
    (ht : covT.IsTorsionFree)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)))
    (hd : ∀ y, TauCeti.mextDeriv φ y = 0) (x : M) (a u v w : TangentSpace I x) :
    (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT φ x a u
          ![v, w] -
        (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT φ x a v
          ![u, w] +
        (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT φ x a w
          ![u, v] = 0 := by
  have hT (y : M) : covT.torsion y = 0 := by
    rw [(isTorsionFree_iff_torsion_eq_zero covT).1 ht]
    rfl
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have k₁ := mvfderiv_continuousAlternatingMap_apply_apply covT hφ hU hV hW x a
  have k₂ := mvfderiv_continuousAlternatingMap_apply_apply covT hφ hV hU hW x a
  have k₃ := mvfderiv_continuousAlternatingMap_apply_apply covT hφ hW hU hV x a
  -- Closedness, at every point, as the vanishing of the alternation of `∇φ`.
  have hc (y : M) (p q r : TangentSpace I y) :
      covT.continuousAlternatingMap (Fin 2) (trivial F) φ y p ![q, r] -
          covT.continuousAlternatingMap (Fin 2) (trivial F) φ y q ![p, r] +
          covT.continuousAlternatingMap (Fin 2) (trivial F) φ y r ![p, q] = 0 :=
    (covT.mextDeriv_two_eq_zero_iff_of_torsion_eq_zero (hT y)
      ((hφ y).mdifferentiableAt (by simp))).1 (hd y) p q r
  -- The functions `y ↦ (∇_{P y} φ)(Q y, R y)` are differentiable.
  have hsmooth {P Q R : Π y : M, TangentSpace I y} (hP : CMDiff ∞ (T% P))
      (hQ : CMDiff ∞ (T% Q)) (hR : CMDiff ∞ (T% R)) :=
    mdifferentiableAt_continuousAlternatingMap_apply_apply covT hφ
      ((hP x).mdifferentiableAt (by simp)) ((hQ x).mdifferentiableAt (by simp))
      ((hR x).mdifferentiableAt (by simp))
  -- Differentiate the vanishing alternation along `a`.
  have hzero : (fun y ↦
      (covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (U y) ![V y, W y] -
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (V y) ![U y, W y] +
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (W y) ![U y, V y] : F)) =
      (0 : Π y : M, Trivial M F y) :=
    funext fun y ↦ hc y _ _ _
  have h0 : trivial F (fun y ↦
      (covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (U y) ![V y, W y] -
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (V y) ![U y, W y] +
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (W y) ![U y, V y] : F)) x a = 0 := by
    rw [hzero, (trivial F).zero]
    rfl
  have hsub : MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦
      (covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (U y) ![V y, W y] -
        covT.continuousAlternatingMap (Fin 2) (trivial F) φ y (V y) ![U y, W y] : F)) x :=
    (hsmooth hU hV hW).sub (hsmooth hV hU hW)
  simp only [trivial_apply] at h0
  rw [mvfderiv_fun_add hsub (hsmooth hW hU hV),
    mvfderiv_fun_sub (hsmooth hU hV hW) (hsmooth hV hU hW)] at h0
  simp only [add_apply, sub_apply, k₁, k₂, k₃] at h0
  -- The first-order terms are alternations of `∇φ` at `x`, which vanish.
  have h₁ := hc x (covT U x a) (V x) (W x)
  have h₂ := hc x (U x) (covT V x a) (W x)
  have h₃ := hc x (U x) (V x) (covT W x a)
  linear_combination (norm := module) h0 - h₁ - h₂ - h₃

/-- **The Weitzenböck identity for a closed two-form.** Let `∇` be a smooth torsion-free connection
on the tangent bundle of a Riemannian manifold, with curvature `R`, and let `φ` be a smooth
two-form with values in `F` which is closed everywhere. In every orthonormal basis `(eᵢ)` of the
tangent space at `x`, the rough Laplacian of `φ` for the induced connection on two-forms is

`(∇*∇φ)(u, v) = -∑ᵢ (∇²φ(u, eᵢ)(eᵢ, v) - ∇²φ(v, eᵢ)(eᵢ, u))`
`  + ∑ᵢ (φ(R(eᵢ, u) eᵢ, v) + φ(eᵢ, R(eᵢ, u) v) - φ(R(eᵢ, v) eᵢ, u) - φ(eᵢ, R(eᵢ, v) u))`.

The first sum is minus the alternation of the covariant derivative of the divergence
`∑ᵢ (∇_{eᵢ} φ)(eᵢ, ·)`, so for the Levi-Civita connection it is `d d* φ`. -/
theorem roughLaplacian_continuousAlternatingMap_apply_of_mextDeriv_eq_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (ht : covT.IsTorsionFree)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] F) y (φ y)))
    (hd : ∀ y, TauCeti.mextDeriv φ y = 0) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    (covT.continuousAlternatingMap (Fin 2) (trivial F)).roughLaplacian covT φ x ![u, v] =
      -∑ i, ((covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT
            φ x u (b i) ![b i, v] -
          (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT
            φ x v (b i) ![b i, u]) +
        ∑ i, (φ x ![covT.curvatureTensor x (b i) u (b i), v] +
            φ x ![b i, covT.curvatureTensor x (b i) u v] -
            φ x ![covT.curvatureTensor x (b i) v (b i), u] -
            φ x ![b i, covT.curvatureTensor x (b i) v u]) := by
  -- The Ricci identity for `φ` at `(eᵢ, w)`, with the curvature of the flat target removed.
  have hR (i : ι) (w w' : TangentSpace I x) :
      (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT φ x
          (b i) w ![b i, w'] =
        (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT φ x
            w (b i) ![b i, w'] -
          φ x ![covT.curvatureTensor x (b i) w (b i), w'] -
          φ x ![b i, covT.curvatureTensor x (b i) w w'] := by
    have h := secondCovariantDerivative_continuousAlternatingMap_sub_swap_apply_of_isTorsionFree
      covT (trivial F) covT ht hφ x (b i) w ![b i, w']
    rw [curvatureTensor_trivial, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, zero_sub, Fin.sum_univ_two] at h
    rw [show update ![b i, w'] 0 (covT.curvatureTensor x (b i) w (![b i, w'] 0)) =
        ![covT.curvatureTensor x (b i) w (b i), w'] by funext k; fin_cases k <;> rfl,
      show update ![b i, w'] 1 (covT.curvatureTensor x (b i) w (![b i, w'] 1)) =
        ![b i, covT.curvatureTensor x (b i) w w'] by funext k; fin_cases k <;> rfl] at h
    rw [← (sub_eq_iff_eq_add.mp h).symm]
    abel
  -- Closedness turns the diagonal terms `∇²φ(eᵢ, eᵢ)(u, v)` into the terms of the divergence.
  have hdiag (i : ι) :
      (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT φ x
          (b i) (b i) ![u, v] =
        ((covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT
            φ x u (b i) ![b i, v] -
          (covT.continuousAlternatingMap (Fin 2) (trivial F)).secondCovariantDerivative covT
            φ x v (b i) ![b i, u]) -
        (φ x ![covT.curvatureTensor x (b i) u (b i), v] +
            φ x ![b i, covT.curvatureTensor x (b i) u v] -
            φ x ![covT.curvatureTensor x (b i) v (b i), u] -
            φ x ![b i, covT.curvatureTensor x (b i) v u]) := by
    have h := secondCovariantDerivative_continuousAlternatingMap_apply_alternate_eq_zero covT ht
      hφ hd x (b i) (b i) u v
    rw [hR i u v, hR i v u] at h
    rw [← sub_eq_zero, ← h]
    abel
  rw [roughLaplacian_eq_sum _ _ φ x b, neg_apply, sum_apply]
  simp only [hdiag, Finset.sum_sub_distrib]
  abel

end CovariantDerivative
