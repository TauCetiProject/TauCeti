/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The codifferential through the Levi-Civita connection

On an oriented Riemannian manifold `M`, the codifferential `d* = ± ⋆ d ⋆` of smooth forms
(`TauCeti.SmoothForm.codifferential`) is the negative trace of the Levi-Civita covariant
derivative: for a smooth `(k + 1)`-form `β`, at every point `x`, in every orthonormal basis `(eᵢ)`
of `TₓM` and for all tangent vectors `v₁, …, vₖ`,

`(d*β)(v₁, …, vₖ) = -∑ᵢ (∇_{eᵢ} β)(eᵢ, v₁, …, vₖ)`

(`TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection`), where `∇β` is the
covariant derivative of `β` for the connection induced by the Levi-Civita connection on the bundle
of `(k + 1)`-forms. This is the expression `d* = -∑ᵢ ι_{eᵢ} ∇_{eᵢ}` of the codifferential of Hodge
theory in an orthonormal frame, through which the Witten Laplacian and the Bochner and Weitzenböck
formulas are expanded. On flat space it is `Orientation.codifferential_eq_neg_sum_curryLeft`.

The proof is by induction on the degree and uses no local coordinates.

* In degree one, `d*σ = -div σ♯`
  (`TauCeti.SmoothForm.codifferential_apply_eq_neg_divergence_metricDual`) and the Levi-Civita
  connection is metric, so `(∇_u σ)(w) = ⟪∇_u σ♯, w⟫`.
* Let `Y = grad f` be the gradient of a smooth function, the metric dual of the closed one-form
  `σ = df`. Applying `d* d* = 0` to the Leibniz rule `d*(f β) = f d*β - ι_Y β`
  (`TauCeti.SmoothForm.codifferential_funSMulₗ`) gives `d*(ι_Y β) = -ι_Y d*β`: the
  codifferential anticommutes with the contraction by `Y`.
* The covariant derivative of `ι_Y β` is `(∇_u β)(Y, ·) + β(∇_u Y, ·)`. Since `∇` is torsion free
  and `dσ = 0`, the endomorphism `∇Y` of `TₓM` is symmetric
  (`TauCeti.SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection`), so the trace
  `∑ᵢ β(∇_{eᵢ} Y, eᵢ, ·)` of the second term against the alternating form `β` vanishes
  (`ContinuousAlternatingMap.sum_apply_vecCons_eq_zero_of_symm`).

Every tangent vector at `x` is the value of a gradient `grad f`
(`TauCeti.exists_contMDiffMap_mvfderiv_eq`), so the formula for `β` in degree `k + 2`, evaluated
on `(Y x, v₁, …, vₖ)`, follows from the formula for the `(k + 1)`-form `ι_Y β`.

## Main results

* `TauCeti.SmoothForm.inner_leviCivitaConnection_metricDual`: the Levi-Civita derivative of the
  metric dual of a one-form `σ` is the metric dual of the covariant derivative of `σ`.
* `TauCeti.SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection`: the exterior derivative
  of a one-form is `dσ(u, w) = ⟪∇_u σ♯, w⟫ - ⟪∇_w σ♯, u⟫`.
* `TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection`: the codifferential
  of a form of any positive degree is `(d*β)(v) = -∑ᵢ (∇_{eᵢ} β)(eᵢ, v)`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press (1989),
  Chapter II (the operators `d = ∑ⱼ eⱼ ∧ ∇_{eⱼ}` and `d* = -∑ⱼ eⱼ ⌟ ∇_{eⱼ}` on the exterior
  bundle).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2 (the codifferential).
-/

public section

noncomputable section

open Bundle FiberBundle CovariantDerivative
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

namespace SmoothForm

/-- **The Levi-Civita derivative of a metric dual**: for a smooth one-form `σ` with metric dual
`σ♯`, `⟪∇_u σ♯, w⟫ = (∇_u σ)(w)`, where `∇σ` is the covariant derivative of `σ` as a section of
the cotangent bundle, for the connection induced by the Levi-Civita connection. -/
theorem inner_leviCivitaConnection_metricDual (σ : SmoothForm I M ℝ 1) (x : M)
    (u w : TangentSpace I x) :
    ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x u, w⟫ =
      (leviCivitaConnection I M).hom (trivial ℝ) (degreeOneEquiv σ) x u w := by
  have hY := σ.mdifferentiableAt_metricDual x
  have hσ : ⇑(degreeOneEquiv σ) = fun y ↦ innerSL ℝ (RoughForm.metricDual σ.val y) := by
    funext y
    ext a
    rw [innerSL_apply_apply, RoughForm.inner_metricDual, degreeOneEquiv_apply_apply_vec]
  rw [hσ, (isMetricCompatible_leviCivitaConnection I).hom_trivial_innerSL hY u,
    innerSL_apply_apply]

/-- **The exterior derivative of a one-form through the Levi-Civita connection**: for a smooth
one-form `σ` with metric dual `σ♯`, `dσ(u, w) = ⟪∇_u σ♯, w⟫ - ⟪∇_w σ♯, u⟫`. -/
theorem mextDerivₗ_one_apply_eq_inner_leviCivitaConnection (σ : SmoothForm I M ℝ 1) (x : M)
    (u w : TangentSpace I x) :
    (mextDerivₗ I 1 σ).val x ![u, w] =
      ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x u, w⟫ -
        ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x w, u⟫ := by
  set Y := RoughForm.metricDual σ.val
  have hσ : σ.val = fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ
      (0 : Fin 1) (innerSL ℝ (Y y)) :=
    funext fun y ↦ RoughForm.apply_eq_ofSubsingleton_innerSL_metricDual (α := σ.val)
  have hY : MDiffAt (T% Y) x := σ.mdifferentiableAt_metricDual x
  -- `dσ` is the alternation of `∇σ`, and `∇σ` is `u ↦ ⟪∇_u σ♯, ·⟫`.
  rw [mextDerivₗ_apply, hσ,
    (leviCivitaConnection I M).mextDeriv_ofSubsingleton_of_torsion_eq_zero
      (by rw [torsion_leviCivitaConnection_eq_zero]; rfl) (MDifferentiableAt.innerSL_bundle hY),
    (isMetricCompatible_leviCivitaConnection I).hom_trivial_innerSL hY,
    (isMetricCompatible_leviCivitaConnection I).hom_trivial_innerSL hY]
  simp only [innerSL_apply_apply]

/-- The Levi-Civita derivative of a one-form, evaluated on a vector, is the inner product with the
derivative of its metric dual: `(∇_u σ)(w) = ⟪∇_u σ♯, w⟫`. -/
private theorem leviCivitaConnection_one_apply (σ : SmoothForm I M ℝ 1) (x : M)
    (u w : TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin 1) (trivial ℝ) σ.val x u ![w] =
      ⟪leviCivitaConnection I M (RoughForm.metricDual σ.val) x u, w⟫ := by
  set W := FiberBundle.extend E w
  have hWx : W x = w := FiberBundle.extend_apply_self _ _
  have hY : MDiffAt (T% (RoughForm.metricDual σ.val)) x := σ.mdifferentiableAt_metricDual x
  have hWd : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (σ.val y)) x :=
    ((isSmoothForm_def ∞ σ.val).mp σ.isSmoothForm x).mdifferentiableAt (by simp)
  have hC := (leviCivitaConnection I M).continuousAlternatingMap_apply (trivial ℝ) hσ
    (s := ![W]) (fun i ↦ by fin_cases i; exact hWd) u
  have htuple (y : M) : (fun i ↦ ![W] i y) = ![W y] := by
    funext i; fin_cases i; rfl
  have hval (y : M) : σ.val y ![W y] = ⟪RoughForm.metricDual σ.val y, W y⟫ :=
    (RoughForm.inner_metricDual _).symm
  simp only [htuple, hval, Fin.sum_univ_one, trivial_apply, hWx, Matrix.cons_val_zero] at hC
  have hup : Function.update ![w] 0 (leviCivitaConnection I M W x u) =
      ![leviCivitaConnection I M W x u] := by
    funext i; fin_cases i; rfl
  rw [hC, hup, ← RoughForm.inner_metricDual,
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (fun _ ↦ u) hY hWd]
  beta_reduce
  rw [hWx]
  ring

/-- **The Leibniz rule for `∇(ι_(grad f) β)`**:
`(∇_u (ι_(grad f) β))(w) = (∇_u β)(grad f, w) + β(∇_u grad f, w)`. -/
private theorem leviCivitaConnection_gradInteriorₗ_apply {k : ℕ}
    (β : SmoothForm I M ℝ (k + 1)) (f : C^∞⟮I, M; ℝ⟯) (x : M) (u : TangentSpace I x)
    (w : Fin k → TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ)
        (gradInteriorₗ f k β).val x u w =
      (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) β.val x u
          (Matrix.vecCons (Manifold.mgradient I f x) w) +
        β.val x (Matrix.vecCons (leviCivitaConnection I M (Manifold.mgradient I f) x u) w) := by
  set Y := Manifold.mgradient I f
  set W : Fin k → Π y : M, TangentSpace I y := fun j ↦ FiberBundle.extend E (w j)
  have hWx : (fun j ↦ W j x) = w := funext fun j ↦ FiberBundle.extend_apply_self _ _
  have hY : MDiffAt (T% Y) x :=
    (Manifold.contMDiff_mgradient_infty f.contMDiff).mdifferentiableAt (by simp)
  have hWd (j : Fin k) : MDiffAt (T% (W j)) x := mdifferentiableAt_extend I E (w j)
  have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] ℝ) y (β.val y)) x :=
    ((isSmoothForm_def ∞ β.val).mp β.isSmoothForm x).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) y ((gradInteriorₗ f k β).val y)) x :=
    (((isSmoothForm_def ∞ _).mp (gradInteriorₗ f k β).isSmoothForm) x).mdifferentiableAt
      (by simp)
  have hs : ∀ i, MDiffAt (T% (Matrix.vecCons Y W i)) x := fun i ↦ by
    cases i using Fin.cases with
    | zero => simpa using hY
    | succ j => simpa using hWd j
  have hC₁ := (leviCivitaConnection I M).continuousAlternatingMap_apply (trivial ℝ) hι
    (s := W) hWd u
  have hC₂ := (leviCivitaConnection I M).continuousAlternatingMap_apply (trivial ℝ) hβ
    (s := Matrix.vecCons Y W) hs u
  have htuple (y : M) : (fun i ↦ Matrix.vecCons Y W i y) =
      Matrix.vecCons (Y y) (fun j ↦ W j y) := by
    funext i
    cases i using Fin.cases <;> simp
  have hfun : (fun y ↦ (gradInteriorₗ f k β).val y (fun j ↦ W j y)) =
      fun y ↦ β.val y (fun i ↦ Matrix.vecCons Y W i y) := by
    funext y
    rw [htuple, coe_gradInteriorₗ]
    exact RoughForm.interior_apply _ _ _ _
  rw [htuple, hWx] at hC₂
  rw [hWx, hfun] at hC₁
  rw [Fin.sum_univ_succ] at hC₂
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hC₂
  have hup₀ : Function.update (Matrix.vecCons (Y x) w) 0 (leviCivitaConnection I M Y x u) =
      Matrix.vecCons (leviCivitaConnection I M Y x u) w := by
    rw [Matrix.vecCons, Matrix.vecCons, Fin.update_cons_zero]
  have hup (j : Fin k) (c : TangentSpace I x) :
      Function.update (Matrix.vecCons (Y x) w) j.succ c =
        Matrix.vecCons (Y x) (Function.update w j c) := by
    rw [Matrix.vecCons, Matrix.vecCons, Fin.cons_update]
  simp only [hup₀, hup] at hC₂
  have hι' (j : Fin k) : (gradInteriorₗ f k β).val x
      (Function.update w j (leviCivitaConnection I M (W j) x u)) =
      β.val x
        (Matrix.vecCons (Y x) (Function.update w j (leviCivitaConnection I M (W j) x u))) := by
    rw [coe_gradInteriorₗ]
    exact RoughForm.interior_apply _ _ _ _
  simp only [hι'] at hC₁
  linarith

/-- **The codifferential anticommutes with the contraction by a gradient**:
`d*(ι_(grad f) β) = -ι_(grad f) (d*β)`. Apply `d* d* = 0` to the Leibniz rule
`d*(f β) = f d*β - ι_(grad f) β` (`TauCeti.SmoothForm.codifferential_funSMulₗ`). -/
private theorem codifferential_gradInteriorₗ_apply {k l m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + 1 + l = m)
    (hkl' : k + 1 + (l + 1) = m) (β : SmoothForm I M ℝ (k + 1 + 1)) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (w : Fin k → TangentSpace I x) :
    (codifferential o hkl' (gradInteriorₗ f (k + 1) β)).val x w =
      -(codifferential o hkl β).val x (Matrix.vecCons (Manifold.mgradient I f x) w) := by
  have h := codifferential_codifferential o hkl' hkl (funSMulₗ f β)
  rw [codifferential_funSMulₗ o hkl, map_sub, codifferential_funSMulₗ o hkl',
    codifferential_codifferential o hkl' hkl, map_zero, zero_sub, sub_eq_zero] at h
  rw [← h, Submodule.coe_neg, Pi.neg_apply, neg_apply, coe_gradInteriorₗ, RoughForm.interior_apply]

/-- **The codifferential is the negative trace of the covariant derivative**: on an oriented
Riemannian manifold of dimension `k + 1 + l`, for a smooth `(k + 1)`-form `β`, a point `x`, an
orthonormal basis `(eᵢ)` of `TₓM` and tangent vectors `v`,

`(d*β)(v) = -∑ᵢ (∇_{eᵢ} β)(eᵢ, v)`,

where `∇β` is the covariant derivative of `β` for the connection induced by the Levi-Civita
connection on the bundle of `(k + 1)`-forms. -/
theorem codifferential_apply_eq_neg_sum_leviCivitaConnection [T2Space M] {k l m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1))
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : Fin k → TangentSpace I x) :
    (codifferential o hkl β).val x v =
      -∑ i, (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) β.val x
        (b i) (Matrix.vecCons (b i) v) := by
  induction k generalizing l with
  | zero =>
    rw [show v = 0 from Subsingleton.elim _ _,
      codifferential_apply_eq_neg_divergence_metricDual o hkl β x,
      show (0 : Fin 0 → TangentSpace I x) = ![] from Subsingleton.elim _ _,
      Manifold.divergence_eq_sum_inner I _ x b]
    exact congrArg Neg.neg
      (Finset.sum_congr rfl fun i _ ↦ (leviCivitaConnection_one_apply β x (b i) (b i)).symm)
  | succ k ih =>
    -- The gradient `Y` of a function `f` with `Y x = v 0` is the metric dual of the closed
    -- one-form `σ = df`, so `∇Y` is symmetric at `x`.
    obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) (F := ℝ) x 0
      (innerSL ℝ (v 0) : E →L[ℝ] ℝ)
    set σ : SmoothForm I M ℝ 1 := mextDerivₗ I 0 (ofFunction f)
    have hσ : mextDerivₗ I 1 σ = 0 := LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 0) _
    have hgrad : RoughForm.metricDual σ.val = Manifold.mgradient I f := by
      rw [mextDerivₗ_apply, coe_ofFunction, RoughForm.metricDual_mextDeriv_ofFunction]
    have hY : Manifold.mgradient I f x = v 0 :=
      (Manifold.eq_mgradient_iff.mpr fun w ↦ by rw [hf, innerSL_apply_apply]).symm
    have hsymm (u w : TangentSpace I x) :
        ⟪leviCivitaConnection I M (Manifold.mgradient I f) x u, w⟫ =
          ⟪leviCivitaConnection I M (Manifold.mgradient I f) x w, u⟫ := by
      have h := mextDerivₗ_one_apply_eq_inner_leviCivitaConnection σ x u w
      rw [hσ, hgrad] at h
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, FunLike.coe_zero] at h
      linarith
    have hv : v = Matrix.vecCons (Manifold.mgradient I f x) (Fin.tail v) := by
      rw [hY]
      exact (Fin.cons_self_tail v).symm
    have h := codifferential_gradInteriorₗ_apply o hkl (by omega) β f x (Fin.tail v)
    rw [ih (by omega), neg_inj] at h
    rw [hv, ← h]
    simp only [leviCivitaConnection_gradInteriorₗ_apply, Finset.sum_add_distrib,
      (β.val x).sum_apply_vecCons_eq_zero_of_symm _ hsymm b, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa using ((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1 + 1)) (trivial ℝ)
      β.val x (b i)).map_swap
        (Matrix.vecCons (b i) (Matrix.vecCons (Manifold.mgradient I f x) (Fin.tail v)))
        (i := 0) (j := 1) Fin.zero_ne_one

end SmoothForm

end TauCeti
