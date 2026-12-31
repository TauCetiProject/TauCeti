/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Basic
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ExteriorDerivative
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
import TauCeti.Data.Fin.VecNotation
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.DifferentialForm
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Codifferential
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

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
  `σ = df`. Applying `d* d* = 0` to the Leibniz rule `d*(f β) = f d*β - ι_Y β` gives
  `d*(ι_Y β) = -ι_Y d*β` (`TauCeti.SmoothForm.codifferential_gradInteriorₗ`): the
  codifferential anticommutes with the contraction by `Y`.
* The covariant derivative of `ι_Y β` is `(∇_u β)(Y, ·) + β(∇_u Y, ·)`
  (`CovariantDerivative.continuousAlternatingMap_interior_apply`). Since `∇` is torsion free
  and `dσ = 0`, the endomorphism `∇Y` of `TₓM` is symmetric
  (`TauCeti.SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection`), so the trace
  `∑ᵢ β(∇_{eᵢ} Y, eᵢ, ·)` of the second term against the alternating form `β` vanishes
  (`ContinuousAlternatingMap.sum_apply_vecCons_eq_zero_of_symm`).

Every tangent vector at `x` is the value of a gradient `grad f`
(`TauCeti.exists_contMDiffMap_mvfderiv_eq`), so the formula for `β` in degree `k + 2`, evaluated
on `(Y x, v₁, …, vₖ)`, follows from the formula for the `(k + 1)`-form `ι_Y β`.

Read as identities of alternating forms on `TₓM`, these are `d* = -∑ᵢ ι_{eᵢ} ∇_{eᵢ}`
(`TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_curryLeft_leviCivitaConnection`) and, since
the Levi-Civita connection is torsion free, `d = ∑ᵢ eⁱ ∧ ∇_{eᵢ}`
(`TauCeti.SmoothForm.mextDerivₗ_apply_eq_sum_wedgeCovector_leviCivitaConnection`). The zeroth-order
operators `ι_(grad g)` and `df ∧ ·` satisfy the Leibniz rules
`∇_u (ι_(grad g) β) = ι_(grad g) ∇_u β + ι_{∇_u grad g} β`
(`TauCeti.SmoothForm.leviCivitaConnection_gradInteriorₗ`) and
`∇_u (df ∧ α) = (∇_u grad f)♭ ∧ α + df ∧ ∇_u α`
(`TauCeti.SmoothForm.leviCivitaConnection_extDerivWedgeₗ`). The second is proved by induction on
the degree: contracting with `grad g` and using the Koszul identity
`ι_(grad g) (df ∧ α) + df ∧ ι_(grad g) α = ⟪grad g, grad f⟫ α` reduces it to the rule for the form
`ι_(grad g) α` of lower degree. These are the inputs of Witten's frame formula for the Hessian
term of the Witten Laplacian.

## Main results

* `TauCeti.SmoothForm.inner_leviCivitaConnection_metricDual`: the Levi-Civita derivative of the
  metric dual of a one-form `σ` is the metric dual of the covariant derivative of `σ`.
* `TauCeti.SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection`: the exterior derivative
  of a one-form is `dσ(u, w) = ⟪∇_u σ♯, w⟫ - ⟪∇_w σ♯, u⟫`.
* `TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection`: the codifferential
  of a form of any positive degree is `(d*β)(v) = -∑ᵢ (∇_{eᵢ} β)(eᵢ, v)`.
* `TauCeti.SmoothForm.codifferential_apply_eq_neg_divergenceBilinearTensor`: the codifferential of a
  two-form is minus its divergence as a field of bilinear forms.
* `TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_curryLeft_leviCivitaConnection`,
  `TauCeti.SmoothForm.mextDerivₗ_apply_eq_sum_wedgeCovector_leviCivitaConnection`: the frame
  expressions `d* = -∑ᵢ ι_{eᵢ} ∇_{eᵢ}` and `d = ∑ᵢ eⁱ ∧ ∇_{eᵢ}` at a point.
* `TauCeti.SmoothForm.leviCivitaConnection_gradInteriorₗ`,
  `TauCeti.SmoothForm.leviCivitaConnection_extDerivWedgeₗ`: the Leibniz rules for `ι_(grad g)` and
  `df ∧ ·`.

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
  have hC := (leviCivitaConnection I M).continuousAlternatingMap_apply_vecCons (trivial ℝ) hσ
    (s := ![]) hWd (fun i ↦ i.elim0) u
  have hval (y : M) : σ.val y ![W y] = ⟪RoughForm.metricDual σ.val y, W y⟫ :=
    (RoughForm.inner_metricDual _).symm
  simp only [Matrix.empty_eq, hval, Fin.sum_univ_zero, sub_zero, trivial_apply, hWx] at hC
  rw [hC, ← RoughForm.inner_metricDual,
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (fun _ ↦ u) hY hWd]
  beta_reduce
  rw [hWx]
  ring

-- The induction uses global functions with prescribed derivative on a Hausdorff manifold.
private theorem codifferential_apply_eq_neg_sum_of_t2Space [T2Space M] {k l m : ℕ}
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
    have hYd : MDiffAt (T% (Manifold.mgradient I f)) x :=
      (Manifold.contMDiff_mgradient_infty f.contMDiff).mdifferentiableAt (by simp)
    -- Apply the formula in degree `k + 1` to `ι_Y β`, which anticommutes with `d*`.
    have h := congrArg (fun γ : SmoothForm I M ℝ k ↦ γ.val x (Fin.tail v))
      (codifferential_gradInteriorₗ o hkl (show k + 1 + (l + 1) = m by omega) f β)
    simp only [ih (l := l + 1) (by omega), Submodule.coe_neg, Pi.neg_apply, neg_apply,
      coe_gradInteriorₗ, RoughForm.interior_apply, neg_inj] at h
    rw [hv, ← h]
    have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ) y (β.val y)) x :=
      ((isSmoothForm_def ∞ β.val).mp β.isSmoothForm x).mdifferentiableAt (by simp)
    simp only [(leviCivitaConnection I M).continuousAlternatingMap_interior_apply hβ hYd,
      Finset.sum_add_distrib,
      (β.val x).sum_apply_vecCons_eq_zero_of_symm _ hsymm b, add_zero]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      ContinuousAlternatingMap.apply_vecCons_vecCons_swap _ _ _ _

open scoped TauCeti

/-- **The codifferential is the negative trace of the covariant derivative**: on an oriented
Riemannian manifold of dimension `k + 1 + l`, for a smooth `(k + 1)`-form `β`, a point `x`, an
orthonormal basis `(eᵢ)` of `TₓM` and tangent vectors `v`,

`(d*β)(v) = -∑ᵢ (∇_{eᵢ} β)(eᵢ, v)`,

where `∇β` is the covariant derivative of `β` for the connection induced by the Levi-Civita
connection on the bundle of `(k + 1)`-forms. -/
theorem codifferential_apply_eq_neg_sum_leviCivitaConnection {k l m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1))
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : Fin k → TangentSpace I x) :
    (codifferential o hkl β).val x v =
      -∑ i, (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) β.val x
        (b i) (Matrix.vecCons (b i) v) := by
  -- Apply the Hausdorff formula in a chart and transport the frame by the open inclusion.
  have : T2Space H := I.isClosedEmbedding.isEmbedding.t2Space
  obtain ⟨U, hx, hU⟩ := ChartedSpace.exists_opens_mem_t2Space H x
  let y : U := ⟨x, hx⟩
  let f : U → M := Subtype.val
  have hf : IsLocalRiemannianIsometry I I f := IsLocalRiemannianIsometry.subtype_val U
  obtain ⟨A, hA⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv y
  have he (z : TangentSpace I x) : mfderiv I I f y (A.symm z) = z :=
    (hA _).symm.trans (A.apply_symm_apply _)
  have hv := codifferential_apply_eq_neg_sum_of_t2Space (o.restrict U)
    hkl (mpullback f contMDiff_subtypeVal β) y (b.map A.symm) (fun i ↦ A.symm (v i))
  rw [codifferential_mpullback_subtypeVal, mpullback_apply] at hv
  have hw (z : TangentSpace I x) :
      (fun j ↦ mfderiv I I f y (Matrix.vecCons (A.symm z) (fun i ↦ A.symm (v i)) j)) =
        Matrix.vecCons z v := by
    funext j
    cases j using Fin.cases with
    | zero => exact he z
    | succ i => exact he (v i)
  dsimp only [f] at he hw hv hf
  simpa only [OrthonormalBasis.map_apply, hf.leviCivitaConnection_mpullback_form_apply,
    he, hw] using hv

/-- **The codifferential of a two-form is minus its divergence as a bilinear form.** If the smooth
two-form `S` is read as the field `b` of bilinear forms, then `(d*S)(a) = -∑ᵢ (∇_{eᵢ} b)(eᵢ, a)`
for the Levi-Civita connection. -/
theorem codifferential_apply_eq_neg_divergenceBilinearTensor [T2Space M] {m l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : 1 + 1 + l = m) (S : SmoothForm I M ℝ 2)
    {b : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hb : ∀ y (u w : TangentSpace I y), S.val y ![u, w] = b y u w)
    (x : M) (a : TangentSpace I x) :
    (codifferential o hkl S).val x ![a] =
      -(leviCivitaConnection I M).divergenceBilinearTensor b x a := by
  classical
  have hS := S.isSmoothForm.contMDiff.mdifferentiableAt (n := ∞) (by simp) (x := x)
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [codifferential_apply_eq_neg_sum_leviCivitaConnection o hkl S x e,
    divergenceBilinearTensor_apply_eq_sum _ _ e]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ ?_)
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (e i)
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
  rw [← hXx]
  have hXd : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have happ {Z W : Π y : M, TangentSpace I y} (hZ : MDiffAt (T% Z) x) (hW : MDiffAt (T% W) x) :
      ∀ j, MDiffAt (T% ((![Z, W] : Fin 2 → Π y : M, TangentSpace I y) j)) x := fun j ↦ by
    fin_cases j
    exacts [hZ, hW]
  rw [derivBilinearTensor_apply _ (fun Z W hZ hW ↦ ?_) hXd hYd]
  · -- Both sides are the Leibniz rule for the function `S(X, Y)`.
    have h := covariantDerivative_continuousAlternatingMap_apply (leviCivitaConnection I M)
      (trivial ℝ) hS (happ hXd hYd) (X x)
    simp only [Matrix.vec2_apply_apply, trivial_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.update_vec2_zero,
      Matrix.update_vec2_one, hb] at h
    rw [h]
    abel
  · have h := hS.continuousAlternatingMap_bundle_apply (happ hZ hW)
    simpa only [Matrix.vec2_apply_apply, hb] using Trivial.mdifferentiableAt_section_iff.1 h

/-- **The codifferential in an orthonormal frame**: `d*β = -∑ᵢ ι_{eᵢ} ∇_{eᵢ} β` at `x`. This is
`TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection` as an identity of
alternating forms on `TₓM`. -/
theorem codifferential_apply_eq_neg_sum_curryLeft_leviCivitaConnection {k l m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1))
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (codifferential o hkl β).val x =
      -∑ i, ((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) β.val
        x (b i)).curryLeft (b i) := by
  ext v
  rw [codifferential_apply_eq_neg_sum_leviCivitaConnection o hkl β x b v]
  simp only [neg_apply, sum_apply, ContinuousAlternatingMap.curryLeft_apply_apply]

/-- **The exterior derivative in an orthonormal frame**: `dα = ∑ᵢ eⁱ ∧ ∇_{eᵢ} α` at `x`, where
`eⁱ ∧ ·` is exterior multiplication by `⟪eᵢ, ·⟫` (`TauCeti.wedgeCovector`), since the Levi-Civita
connection is torsion free. -/
theorem mextDerivₗ_apply_eq_sum_wedgeCovector_leviCivitaConnection {k : ℕ}
    (α : SmoothForm I M ℝ k) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (mextDerivₗ I k α).val x =
      ∑ i, wedgeCovector (b i) k
        ((leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ) α.val x
          (b i)) := by
  apply (alternatingFormEquiv (TangentSpace I x) (k + 1)).symm.injective
  simp only [map_sum, wedgeCovector_apply, LinearEquiv.symm_apply_apply]
  rw [← alternatingFormEquiv_symm_alternatizeUncurryFin b]
  congr 1
  ext v
  rw [mextDerivₗ_apply, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    (leviCivitaConnection I M).mextDeriv_apply_of_torsion_eq_zero
      (by rw [torsion_leviCivitaConnection_eq_zero]; rfl) (α.mdifferentiableAt x)]

/-- **The Leibniz rule for the contraction with a gradient**:
`∇_u (ι_{grad g} β) = ι_{grad g} ∇_u β + ι_{∇_u grad g} β` at `x`. -/
theorem leviCivitaConnection_gradInteriorₗ {k : ℕ} (g : C^∞⟮I, M; ℝ⟯)
    (β : SmoothForm I M ℝ (k + 1)) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ)
        (gradInteriorₗ g k β).val x u =
      ((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) β.val x
          u).curryLeft (Manifold.mgradient I g x) +
        (β.val x).curryLeft (leviCivitaConnection I M (Manifold.mgradient I g) x u) := by
  ext w
  rw [coe_gradInteriorₗ, add_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply,
    (leviCivitaConnection I M).continuousAlternatingMap_interior_apply (β.mdifferentiableAt x)
      ((Manifold.contMDiff_mgradient_infty g.contMDiff).mdifferentiableAt (by simp)) u w]

/-- The covariant derivative of `⟪grad g, grad f⟫ α`, by the Leibniz rule and the compatibility
of the Levi-Civita connection with the metric. -/
private theorem leviCivitaConnection_inner_mgradient_smul {k : ℕ} (f g : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ k) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ)
        ((fun y ↦ ⟪Manifold.mgradient I g y, Manifold.mgradient I f y⟫) • α.val) x u =
      ⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ •
          (leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ) α.val x u +
        (⟪leviCivitaConnection I M (Manifold.mgradient I g) x u, Manifold.mgradient I f x⟫ +
          ⟪Manifold.mgradient I g x, leviCivitaConnection I M (Manifold.mgradient I f) x u⟫) •
          α.val x := by
  have hg : MDiffAt (T% (Manifold.mgradient I g)) x :=
    (Manifold.contMDiff_mgradient_infty g.contMDiff).mdifferentiableAt (by simp)
  have hf : MDiffAt (T% (Manifold.mgradient I f)) x :=
    (Manifold.contMDiff_mgradient_infty f.contMDiff).mdifferentiableAt (by simp)
  rw [((leviCivitaConnection I M).continuousAlternatingMap (Fin k)
      (trivial ℝ)).isCovariantDerivativeOnUniv.leibniz (α.mdifferentiableAt x)
      (MDifferentiableAt.inner_bundle (F := E) (E := fun y : M ↦ TangentSpace I y) hg hf),
    add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (fun _ ↦ u) hg hf]

/-- **The Leibniz rule for exterior multiplication by `df`**:
`∇_u (df ∧ α) = (∇_u grad f)♭ ∧ α + df ∧ ∇_u α` at `x`. -/
theorem leviCivitaConnection_extDerivWedgeₗ [T2Space M] {k : ℕ} (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℝ k) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ)
        (extDerivWedgeₗ f k α).val x u =
      wedgeCovector (leviCivitaConnection I M (Manifold.mgradient I f) x u) k (α.val x) +
        wedgeCovector (Manifold.mgradient I f x) k
          ((leviCivitaConnection I M).continuousAlternatingMap (Fin k) (trivial ℝ) α.val x u) := by
  -- Contracting with `grad g` reduces the rule to the form `ι_{grad g} α` of lower degree.
  revert α
  induction k with
  | zero =>
    intro α
    refine (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ)).injective
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [ContinuousAlternatingMap.curryLeftLI_apply]
    obtain ⟨g, rfl⟩ := Manifold.exists_contMDiffMap_mgradient_eq x w
    -- `ι_{grad g} (df ∧ α) = ⟪grad g, grad f⟫ α` for a function `α`.
    have hF : (gradInteriorₗ g 0 (extDerivWedgeₗ f 0 α)).val =
        (fun y ↦ ⟪Manifold.mgradient I g y, Manifold.mgradient I f y⟫) • α.val :=
      funext fun y ↦ gradInteriorₗ_extDerivWedgeₗ_zero_apply f g α y
    have hι := leviCivitaConnection_gradInteriorₗ g (extDerivWedgeₗ f 0 α) x u
    rw [hF, leviCivitaConnection_inner_mgradient_smul, extDerivWedgeₗ_apply_eq_wedgeCovector] at hι
    simp only [← ContinuousAlternatingMap.curryLeftFlipL_apply_apply, map_add,
      curryLeftFlipL_wedgeCovector_zero] at hι ⊢
    linear_combination (norm := module) -hι
  | succ k ih =>
    intro α
    refine (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ)).injective
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [ContinuousAlternatingMap.curryLeftLI_apply]
    obtain ⟨g, rfl⟩ := Manifold.exists_contMDiffMap_mgradient_eq x w
    -- The Koszul identity `ι_{grad g} (df ∧ α) + df ∧ ι_{grad g} α = ⟪grad g, grad f⟫ α`,
    -- differentiated along `u`.
    have hF : (gradInteriorₗ g (k + 1) (extDerivWedgeₗ f (k + 1) α)).val +
        (extDerivWedgeₗ f k (gradInteriorₗ g k α)).val =
        (fun y ↦ ⟪Manifold.mgradient I g y, Manifold.mgradient I f y⟫) • α.val :=
      funext fun y ↦ (add_comm _ _).trans (extDerivWedgeₗ_gradInteriorₗ_add_apply f g α y)
    have hD := congrArg (fun β ↦ (leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1))
      (trivial ℝ) β x u) hF
    rw [((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1))
        (trivial ℝ)).isCovariantDerivativeOnUniv.add
      ((gradInteriorₗ g (k + 1) (extDerivWedgeₗ f (k + 1) α)).mdifferentiableAt x)
      ((extDerivWedgeₗ f k (gradInteriorₗ g k α)).mdifferentiableAt x), add_apply, ih,
      leviCivitaConnection_inner_mgradient_smul, leviCivitaConnection_gradInteriorₗ,
      leviCivitaConnection_gradInteriorₗ, gradInteriorₗ_apply,
      extDerivWedgeₗ_apply_eq_wedgeCovector, map_add] at hD
    simp only [← ContinuousAlternatingMap.curryLeftFlipL_apply_apply, map_add] at hD ⊢
    have K₁ := curryLeftFlipL_wedgeCovector_add
      (leviCivitaConnection I M (Manifold.mgradient I g) x u) (Manifold.mgradient I f x) k (α.val x)
    have K₂ := curryLeftFlipL_wedgeCovector_add (Manifold.mgradient I g x)
      (leviCivitaConnection I M (Manifold.mgradient I f) x u) k (α.val x)
    have K₃ := curryLeftFlipL_wedgeCovector_add (Manifold.mgradient I g x)
      (Manifold.mgradient I f x) k
      ((leviCivitaConnection I M).continuousAlternatingMap (Fin (k + 1)) (trivial ℝ) α.val x u)
    linear_combination (norm := module) hD - K₁ - K₂ - K₃

end SmoothForm

end TauCeti
