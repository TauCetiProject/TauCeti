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
import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Green
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Divergence.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The codifferential of a two-form through the Levi-Civita connection

On an oriented Riemannian manifold `M`, the codifferential `d* = ± ⋆ d ⋆` of smooth forms
(`TauCeti.SmoothForm.codifferential`) is the negative trace of the Levi-Civita covariant
derivative. This file proves it for two-forms: for a smooth two-form `F`, at every point `x` and
in every orthonormal basis `(eᵢ)` of `TₓM`,

`(d*F)(v) = -∑ᵢ (∇_{eᵢ} F)(eᵢ, v)`

(`TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection`), where `∇F` is the
covariant derivative of `F` for the connection induced by the Levi-Civita connection on the bundle
of two-forms. This identifies the divergence `∑ᵢ (∇_{eᵢ} F)(·, eᵢ)`, which appears when a Bochner
or Weitzenböck formula is differentiated, with the codifferential `d*F`, an operator of Hodge
theory. On flat space it is `Orientation.codifferential_eq_neg_sum_curryLeft`.

The proof uses no local coordinates. Let `σ` be a smooth one-form with metric dual `Y`, so
`σ = ⟪Y, ·⟫`. Green's formula `d (σ ∧ ⋆F) = ⟨dσ, F⟩ vol - ⟨σ, d*F⟩ vol`
(`TauCeti.SmoothForm.mextDeriv_wedge_hodgeStar`) is evaluated in two ways.

* Pointwise `σ ∧ ⋆F = ε_Y ⋆F = -⋆(ι_Y F)` (`Orientation.wedgeCovector_formHodgeStar`), and the
  star of the one-form `ι_Y F` is the contraction `ι_Z vol` of the volume form with its metric
  dual `Z` (`TauCeti.RoughForm.hodgeStar_eq_interior_metricDual`). So the left side is
  `-(div Z) vol` (`TauCeti.mextDeriv_interior_riemannianVolumeForm_apply`).
* The Levi-Civita connection is metric and torsion free. Metric compatibility identifies the
  covariant derivative of a one-form with that of its metric dual
  (`CovariantDerivative.IsMetricCompatible.hom_trivial_innerSL`, specialized in
  `TauCeti.SmoothForm.inner_leviCivitaConnection_metricDual`). Hence
  `div Z = ∑ᵢ (∇_{eᵢ} F)(Y, eᵢ) + ∑ᵢ F(∇_{eᵢ} Y, eᵢ)` by the Leibniz rule. Torsion freeness makes
  `dσ` the alternation of `∇σ` (`CovariantDerivative.mextDeriv_ofSubsingleton_of_torsion_eq_zero`),
  so `⟨dσ, F⟩ = ∑ᵢ F(eᵢ, ∇_{eᵢ} Y)` because alternation is adjoint to the interior product
  (`TauCeti.alternatingFormInner_alternatizeUncurryFin`).

The terms in `∇Y` cancel, which leaves `(d*F)(Y) = -∑ᵢ (∇_{eᵢ} F)(eᵢ, Y)` at each point. Every
tangent vector is the value of the metric dual of a smooth one-form.

## Main results

* `TauCeti.SmoothForm.inner_leviCivitaConnection_metricDual`: the Levi-Civita derivative of the
  metric dual of a one-form `σ` is the metric dual of the covariant derivative of `σ`.
* `TauCeti.SmoothForm.codifferential_apply_eq_neg_sum_leviCivitaConnection`: the codifferential
  of a two-form is `(d*F)(v) = -∑ᵢ (∇_{eᵢ} F)(eᵢ, v)`.
* `TauCeti.SmoothForm.mextDerivₗ_one_apply_eq_inner_leviCivitaConnection`: the exterior derivative
  of a one-form is `dσ(u, w) = ⟪∇_u σ♯, w⟫ - ⟪∇_w σ♯, u⟫`.
* `TauCeti.SmoothForm.codifferential_apply_eq_neg_divergence_metricDual`: the codifferential of a
  one-form is `d*σ = -div σ♯`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press (1989),
  Chapter II (the operators `d = ∑ⱼ eⱼ ∧ ∇_{eⱼ}` and `d* = -∑ⱼ eⱼ ⌟ ∇_{eⱼ}` on the exterior
  bundle).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2 (the codifferential and Green's formula).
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

/-- The contraction `ι_{σ♯} F` of a smooth two-form `F` with the metric dual of a smooth one-form
`σ`, as a smooth one-form. -/
private noncomputable def interiorMetricDual (F : SmoothForm I M ℝ 2) (σ : SmoothForm I M ℝ 1) :
    SmoothForm I M ℝ 1 :=
  ⟨RoughForm.interior (RoughForm.metricDual σ.val) F.val,
    (F.isSmoothForm.interior σ.contMDiff_metricDual).mem_smoothBundleForms⟩

/-- The Leibniz rule for `ι_Y F`, `Y = σ♯`: `(∇_v (ι_Y F))(w) = (∇_v F)(Y, w) + F(∇_v Y, w)`. -/
private theorem covariantDerivative_interiorMetricDual (F : SmoothForm I M ℝ 2)
    (σ : SmoothForm I M ℝ 1) (x : M) (v w : TangentSpace I x) :
    (leviCivitaConnection I M).hom (trivial ℝ) (degreeOneEquiv (interiorMetricDual F σ)) x v w =
      (leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ) F.val x v
          ![RoughForm.metricDual σ.val x, w] +
        F.val x ![leviCivitaConnection I M (RoughForm.metricDual σ.val) x v, w] := by
  set Y := RoughForm.metricDual σ.val
  set W := FiberBundle.extend E w
  have hWx : W x = w := FiberBundle.extend_apply_self _ _
  have hY : MDiffAt (T% Y) x := σ.mdifferentiableAt_metricDual x
  have hWd : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hβ := ((degreeOneEquiv (interiorMetricDual F σ)).contMDiff x).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (F.val y)) x :=
    ((isSmoothForm_def ∞ F.val).mp F.isSmoothForm x).mdifferentiableAt (by simp)
  -- Differentiate `ι_Y F (W) = F(Y, W)` both as a one-form and as a two-form.
  have hS := hom_apply (leviCivitaConnection I M) (trivial ℝ) hβ hWd v
  have hC := (leviCivitaConnection I M).continuousAlternatingMap_apply (trivial ℝ) hF
    (s := ![Y, W]) (fun i ↦ by fin_cases i <;> assumption) v
  have htuple (y : M) : (fun i ↦ ![Y, W] i y) = ![Y y, W y] := by
    funext i; fin_cases i <;> rfl
  have hβy (y : M) (a : TangentSpace I y) :
      degreeOneEquiv (interiorMetricDual F σ) y a = F.val y ![Y y, a] := by
    rw [degreeOneEquiv_apply_apply_vec, interiorMetricDual, RoughForm.interior_apply]
  have h₀ (c : TangentSpace I x) : Function.update ![Y x, w] 0 c = ![c, w] := by
    funext i; fin_cases i <;> rfl
  have h₁ (c : TangentSpace I x) : Function.update ![Y x, w] 1 c = ![Y x, c] := by
    funext i; fin_cases i <;> rfl
  simp only [htuple, Fin.sum_univ_two] at hC
  rw [funext fun y ↦ hβy y (W y), hWx, hβy] at hS
  rw [hWx, h₀, h₁] at hC
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hC
  rw [hS]
  linarith

/-- Pointwise `σ ∧ ⋆F = ε_{σ♯} ⋆F = -⋆(ι_{σ♯} F)`. -/
private theorem wedge_hodgeStar_eq_neg_hodgeStar_interiorMetricDual {l : ℕ}
    (o : Manifold.Orientation I M (Fin (1 + l + 1))) (F : SmoothForm I M ℝ 2)
    (σ : SmoothForm I M ℝ 1) :
    RoughForm.wedge σ.val (hodgeStar o (add_right_comm 1 1 l) F).val =
      -RoughForm.hodgeStar o (Nat.add_comm 1 (1 + l)) (interiorMetricDual F σ).val := by
  funext y
  let := o.fact_finrank_tangentSpace y
  ext v
  have hval : ContinuousAlternatingMap.curryLeftFlipL (RoughForm.metricDual σ.val y)
      (F.val y) = (interiorMetricDual F σ).val y := by
    ext a
    rw [ContinuousAlternatingMap.curryLeftFlipL_apply_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, interiorMetricDual, RoughForm.interior_apply]
  -- `σ ∧ ⋆F` is the wedge `⟪σ♯, ·⟫ ∧ ⋆F`, that is `ε_{σ♯} ⋆F`.
  rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
    RoughForm.apply_eq_ofSubsingleton_innerSL_metricDual (α := σ.val),
    ofSubsingleton_innerSL_wedge_apply, coe_hodgeStar, RoughForm.hodgeStar_apply]
  -- `ε_{σ♯} ⋆F = -⋆(ι_{σ♯} F)`, read in degree `1 + l` rather than `l + 1`.
  rw [(o.orientationAt y).wedgeCovector_formHodgeStar _ _
      (by rw [(o.fact_finrank_tangentSpace y).out]; omega), hval, pow_one,
    _root_.smul_apply, smul_eq_mul, neg_one_mul, Orientation.formHodgeStar_apply_comp_cast,
    Pi.neg_apply, _root_.neg_apply, RoughForm.hodgeStar_apply]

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

/-- `⟨dσ, F⟩ = ∑ᵢ F(eᵢ, ∇_{eᵢ} σ♯)` in every orthonormal basis `(eᵢ)`. -/
private theorem alternatingFormInner_mextDeriv_eq_sum (σ : SmoothForm I M ℝ 1)
    (F : SmoothForm I M ℝ 2) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    alternatingFormInner (TangentSpace I x) 2 ((mextDerivₗ I 1 σ).val x) (F.val x) =
      ∑ i, F.val x ![b i, leviCivitaConnection I M (RoughForm.metricDual σ.val) x (b i)] := by
  set Y := RoughForm.metricDual σ.val
  -- The linear map `u ↦ ⟪∇_u Y, ·⟫` from vectors to one-forms.
  let f : TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ)
      (ι := Fin 1) 0).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        (innerSL ℝ (E := TangentSpace I x)) ∘L (leviCivitaConnection I M Y x)
  -- `dσ` is the alternation of `u ↦ ⟪∇_u Y, ·⟫`.
  have hd : (mextDerivₗ I 1 σ).val x = ContinuousAlternatingMap.alternatizeUncurryFin f := by
    ext v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv, mextDerivₗ_one_apply_eq_inner_leviCivitaConnection,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
    simp only [f, Y, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousAlternatingMap.ofSubsingletonLIE_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.removeNth, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_one_smul, sub_eq_add_neg, Fin.succAbove_zero, Fin.succ_zero_eq_one,
      Fin.one_succAbove_zero]
    rw [innerSL_apply_apply, innerSL_apply_apply]
  rw [hd, alternatingFormInner_alternatizeUncurryFin b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf : f (b i) = ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (innerSL ℝ (leviCivitaConnection I M Y x (b i))) := by
    simp only [f, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousAlternatingMap.ofSubsingletonLIE_apply]
  rw [hf, alternatingFormInner_ofSubsingleton_innerSL,
    ContinuousAlternatingMap.curryLeftFlipL_apply_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]

/-- The codifferential of a two-form evaluated on the metric dual of a smooth one-form. -/
private theorem codifferential_apply_metricDual {l : ℕ}
    (o : Manifold.Orientation I M (Fin (1 + l + 1))) (F : SmoothForm I M ℝ 2)
    (σ : SmoothForm I M ℝ 1) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (codifferential o (add_right_comm 1 1 l) F).val x ![RoughForm.metricDual σ.val x] =
      -∑ i, (leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ) F.val x (b i)
        ![b i, RoughForm.metricDual σ.val x] := by
  set Y := RoughForm.metricDual σ.val
  set Z := RoughForm.metricDual (interiorMetricDual F σ).val
  have hZ : MDiffAt (T% Z) x := (interiorMetricDual F σ).mdifferentiableAt_metricDual x
  -- Green's formula `d (σ ∧ ⋆F) = ⟨dσ, F⟩ vol - ⟨σ, d*F⟩ vol`, with `σ ∧ ⋆F = -ι_Z vol`.
  have hG := congrFun (mextDeriv_wedge_hodgeStar o σ F) x
  rw [wedge_hodgeStar_eq_neg_hodgeStar_interiorMetricDual,
    RoughForm.hodgeStar_eq_interior_metricDual, mextDeriv_neg, Pi.neg_apply,
    mextDeriv_interior_riemannianVolumeForm_apply o hZ, Pi.sub_apply] at hG
  obtain ⟨w, hw⟩ : ∃ w, riemannianVolumeForm o x w ≠ 0 := by
    by_contra! h
    exact riemannianVolumeForm_apply_ne_zero o x (ContinuousAlternatingMap.ext h)
  have hG' := congrArg (fun φ ↦ φ w) hG
  simp only [_root_.neg_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul] at hG'
  have hc : -Manifold.divergence I Z x =
      alternatingFormInner (TangentSpace I x) (1 + 1) ((mextDerivₗ I 1 σ).val x) (F.val x) -
        alternatingFormInner (TangentSpace I x) 1 (σ.val x)
          ((codifferential o (add_right_comm 1 1 l) F).val x) :=
    mul_right_cancel₀ hw (by linear_combination hG')
  -- Expand `div Z`, `⟨dσ, F⟩` and `⟨σ, d*F⟩` through the Levi-Civita connection.
  rw [alternatingFormInner_mextDeriv_eq_sum σ F x b,
    RoughForm.apply_eq_ofSubsingleton_innerSL_metricDual (α := σ.val),
    alternatingFormInner_ofSubsingleton_innerSL,
    Manifold.divergence_eq_sum_inner I Z x b] at hc
  simp only [Z, inner_leviCivitaConnection_metricDual, covariantDerivative_interiorMetricDual,
    Finset.sum_add_distrib] at hc
  -- Both two-forms are antisymmetric, and the terms in `∇Y` cancel.
  simp only [(F.val x).apply_vecCons_swap (b _),
    ContinuousAlternatingMap.apply_vecCons_swap _ (b _), Finset.sum_neg_distrib] at hc ⊢
  linarith

/-- **The codifferential of a two-form is the negative trace of its covariant derivative**: on an
oriented Riemannian manifold of dimension `l + 2`, for a smooth two-form `F`, a point `x`, an
orthonormal basis `(eᵢ)` of `TₓM` and a tangent vector `v`,

`(d*F)(v) = -∑ᵢ (∇_{eᵢ} F)(eᵢ, v)`,

where `∇F` is the covariant derivative of `F` for the connection induced by the Levi-Civita
connection on the bundle of two-forms. -/
theorem codifferential_apply_eq_neg_sum_leviCivitaConnection [T2Space M] {m l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : 1 + 1 + l = m) (F : SmoothForm I M ℝ 2)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) :
    (codifferential o hkl F).val x ![v] =
      -∑ i, (leviCivitaConnection I M).continuousAlternatingMap (Fin 2) (trivial ℝ) F.val x (b i)
        ![b i, v] := by
  obtain rfl : m = 1 + l + 1 := by omega
  -- Realize `v` as the metric dual at `x` of a smooth one-form.
  obtain ⟨s, hs, hsx⟩ := exists_contMDiff_section_eq I (E →L[ℝ] ℝ) (∞ : ℕ∞ω)
    (V := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) (innerSL ℝ v : TangentSpace I x →L[ℝ] ℝ)
  set σ : SmoothForm I M ℝ 1 := degreeOneEquiv.symm ⟨s, hs⟩
  have hv : RoughForm.metricDual σ.val x = v := by
    refine (RoughForm.eq_metricDual_iff.mpr fun w ↦ ?_).symm
    rw [← degreeOneEquiv_apply_apply_vec, LinearEquiv.apply_symm_apply]
    simp [hsx]
  rw [← hv]
  exact codifferential_apply_metricDual o F σ x b

/-- **The codifferential of a one-form is minus the divergence of its metric dual**: on an
oriented Riemannian manifold of dimension `l + 1`, `d*σ = -div σ♯` for a smooth one-form `σ`. -/
theorem codifferential_apply_eq_neg_divergence_metricDual {m l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 1 + l = m) (σ : SmoothForm I M ℝ 1)
    (x : M) :
    (codifferential o hkl σ).val x 0 = -Manifold.divergence I (RoughForm.metricDual σ.val) x := by
  obtain rfl : m = l + 1 := by omega
  -- `d*σ = -⋆d⋆σ = -⋆d(ι_{σ♯} vol) = -⋆((div σ♯) vol) = -div σ♯`.
  rw [codifferential_apply o hkl (by omega)]
  simp only [SetLike.val_smul, coe_hodgeStar, mextDerivₗ_apply]
  rw [RoughForm.hodgeStar_eq_interior_metricDual o (by omega),
    mextDeriv_interior_riemannianVolumeForm o fun y ↦ σ.mdifferentiableAt_metricDual y,
    RoughForm.hodgeStar_smul_riemannianVolumeForm,
    Odd.neg_one_pow (n := (l + 1) * (0 + 2) + 1) ⟨l + 1, by ring⟩]
  simp

end SmoothForm

end TauCeti
