/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.Calculus.ImplicitFunction.Data
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.LinearAlgebra.Matrix.MaximalMinor

/-!
# Implicit function charts for polynomial equations

For finitely many variables and equations over a complete nontrivially normed field,
at a zero of a polynomial family, an invertible square Jacobian minor using every equation
row gives a chart on the common zero set. The chart projects onto the coordinates outside the
selected columns.

Built from `ImplicitFunctionData.levelSetChart`, this chart provides local coordinates on
point spaces of submersive presentations. For relative presentations it solves the equations
while allowing the free coordinates, including coefficient parameters, to vary.

The coordinates of a chart can also be further polynomials `T` instead of variables: it suffices
that the Jacobian matrices of the equations and of `T` at the zero together form an invertible
linear map. The inverse of such a chart is then analytic, because the inverse of the polynomial map
`y ↦ (p(y), T(y))` is analytic wherever its derivative is invertible.

## Main results

* `TauCeti.exists_openPartialHomeomorph_zeroSet`: the chart of the zero set given by the
  coordinates outside the columns of an invertible maximal minor of the Jacobian.
* `TauCeti.exists_openPartialHomeomorph_zeroSet_eval`: the chart given by polynomials completing
  the Jacobian to an invertible map, with analytic inverse.

## References

* B. Conrad, *Weil and Grothendieck approaches to adelic points*, Enseign. Math. (2) 58 (2012),
  §4, p. 11.
* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

namespace TauCeti

open MvPolynomial

variable {K ι σ : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  (p : σ → MvPolynomial ι K) {m : σ → ι}

section Fintype

variable [Fintype ι] [Fintype σ] [Fintype ↥(Set.range m)ᶜ]

/-- The implicit function data for the equations and complementary coordinate projection. -/
private noncomputable abbrev implicitData [DecidableEq σ] (hm : Function.Injective m) (x : ι → K)
    (hJ : IsUnit (((jacobiMatrixAt p x).submatrix id m).det)) :
    ImplicitFunctionData K (ι → K) (σ → K) (↥(Set.range m)ᶜ → K) := by
  classical
  let π : (ι → K) →L[K] ↥(Set.range m)ᶜ → K := Pi.compRightL K (fun _ : ι ↦ K) Subtype.val
  have hπ : π.toLinearMap = LinearMap.funLeft K K Subtype.val := rfl
  have hD := fderiv_eval_family p x
  exact
    { leftFun := fun y j ↦ eval y (p j)
      leftDeriv := fderiv K (fun y j ↦ eval y (p j)) x
      rightFun := π
      rightDeriv := π
      pt := x
      hasStrictFDerivAt_leftFun := (analyticOnNhd_eval_family p _ trivial).hasStrictFDerivAt
      hasStrictFDerivAt_rightFun := π.hasStrictFDerivAt
      range_leftDeriv := by
        rw [hD, LinearMap.range_eq_top, Matrix.coe_mulVecLin]
        exact Matrix.mulVec_surjective_of_isUnit_det_submatrix _ hm hJ
      range_rightDeriv := by
        rw [hπ, LinearMap.range_eq_top]
        exact LinearMap.funLeft_surjective_of_injective K K _ Subtype.val_injective
      isCompl_ker := by
        rw [hD, hπ]
        exact Matrix.isCompl_ker_mulVecLin_ker_funLeft _ hm hJ }

end Fintype

/-- For finitely many variables and equations over a complete nontrivially normed field,
at a common zero of polynomial equations, an invertible square Jacobian minor using every
equation row gives a chart on the zero set, projecting onto the coordinates outside its columns. -/
theorem exists_openPartialHomeomorph_zeroSet [Finite ι] [Fintype σ] [DecidableEq σ]
    (x : {y : ι → K | (fun j ↦ eval y (p j)) = 0})
    (hJ : IsUnit (((jacobiMatrixAt p x.val).submatrix id m).det)) :
    ∃ e : OpenPartialHomeomorph {y : ι → K | (fun j ↦ eval y (p j)) = 0}
        (↥(Set.range m)ᶜ → K),
      x ∈ e.source ∧ ∀ y i, e y i = y.val i := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite ↥(Set.range m)ᶜ
  have hm : Function.Injective m := by
    intro i j hij
    by_contra hne
    exact hJ.ne_zero (Matrix.det_zero_of_column_eq hne (fun a ↦ by
      simp only [Matrix.submatrix_apply, hij]))
  let d := implicitData p hm x.val hJ
  refine ⟨d.levelSetChart x.property, d.mem_levelSetChart_source x.property, fun y i ↦ ?_⟩
  simp [d, implicitData]

open scoped ContDiff Matrix in
/-- **Analytic charts on polynomial zero sets.** At a common zero `x` of polynomial equations `p`,
let polynomials `T` complete the Jacobian of `p` to an invertible one: `v ↦ (J_p(x) v, J_T(x) v)`
is a bijection `K^ι → K^σ × K^τ`. Then the values of `T` are a chart of the zero set at `x`, and
the inverse chart is analytic at every point of its target. -/
theorem exists_openPartialHomeomorph_zeroSet_eval [Fintype ι] {τ : Type*} [Fintype τ]
    (T : τ → MvPolynomial ι K) (x : {y : ι → K | (fun j ↦ eval y (p j)) = 0})
    (hJ : Function.Bijective fun v ↦
      (jacobiMatrixAt p x.val *ᵥ v, jacobiMatrixAt T x.val *ᵥ v)) :
    ∃ e : OpenPartialHomeomorph {y : ι → K | (fun j ↦ eval y (p j)) = 0} (τ → K),
      x ∈ e.source ∧ (∀ y k, e y k = eval y.val (T k)) ∧
        ∀ w ∈ e.target, AnalyticAt K (fun w ↦ (e.symm w).val) w := by
  -- `σ` is finite, since `hJ` maps the finite-dimensional `ι → K` onto `σ → K`
  have : Finite σ := by
    classical
    have : Module.Finite K (σ → K) := .of_surjective (LinearMap.fst K (σ → K) (τ → K) ∘ₗ
        (jacobiMatrixAt p x.val).mulVecLin.prod (jacobiMatrixAt T x.val).mulVecLin)
      (Prod.fst_surjective.comp hJ.surjective)
    exact (Pi.linearIndependent_single_one σ K).finite
  let := Fintype.ofFinite σ
  -- the polynomial map `Φ y = (p(y), T(y))`, whose derivative at `x` is an isomorphism by `hJ`
  let Φ : (ι → K) → (σ → K) × (τ → K) := fun y ↦ (fun j ↦ eval y (p j), fun k ↦ eval y (T k))
  have hΦ (y : ι → K) : AnalyticAt K Φ y :=
    (analyticOnNhd_eval_family p y trivial).prod (analyticOnNhd_eval_family T y trivial)
  let L : (ι → K) ≃L[K] (σ → K) × (τ → K) :=
    (LinearEquiv.ofBijective ((jacobiMatrixAt p x.val).mulVecLin.prod
      (jacobiMatrixAt T x.val).mulVecLin) hJ).toContinuousLinearEquiv
  have hL : HasStrictFDerivAt Φ (L : (ι → K) →L[K] (σ → K) × (τ → K)) x.val := by
    refine ((analyticOnNhd_eval_family p _ trivial).hasStrictFDerivAt.prodMk
      (analyticOnNhd_eval_family T _ trivial).hasStrictFDerivAt).congr_fderiv ?_
    ext1 v
    exact Prod.ext (LinearMap.congr_fun (fderiv_eval_family p x.val) v)
      (LinearMap.congr_fun (fderiv_eval_family T x.val) v)
  let F := hL.toOpenPartialHomeomorph Φ
  have hF : ⇑F = Φ := hL.toOpenPartialHomeomorph_coe
  -- the chart is `F` restricted to the zero set, which `F` maps into the slice `{0} × K^τ`
  let e := F.subtypeCoord {y : ι → K | (fun j ↦ eval y (p j)) = 0} ⟨x⟩ (fun w ↦ (0, w))
    Prod.snd (fun {w} hw ↦ by
      have h := congrArg Prod.fst (F.right_inv hw)
      rwa [hF] at h)
    (fun {y} _ hy ↦ by rw [hF]; exact Prod.ext hy.symm rfl) (fun _ _ ↦ rfl)
    (continuous_const.prodMk continuous_id) continuous_snd.continuousOn
  have he_target {w : τ → K} (hw : w ∈ e.target) : ((0 : σ → K), w) ∈ F.target :=
    ((OpenPartialHomeomorph.subtypeCoord_target F _ _ _ _ _ _ _ _ _).subset hw :)
  refine ⟨e, (OpenPartialHomeomorph.subtypeCoord_source F _ _ _ _ _ _ _ _ _).superset
    hL.mem_toOpenPartialHomeomorph_source, fun y k ↦ ?_, fun w hw ↦ ?_⟩
  · exact (congrFun (OpenPartialHomeomorph.subtypeCoord_apply F _ _ _ _ _ _ _ _ _ y) k).trans
      (by rw [hF])
  have hw' := he_target hw
  -- the inverse of `F` is analytic, being `C^ω`
  have h := hL.contDiffAt_toOpenPartialHomeomorph_symm (n := ω) hw' (hΦ _).contDiffAt
  refine (h.analyticAt.comp (analyticAt_const.prod analyticAt_id)).congr ?_
  filter_upwards [e.open_target.mem_nhds hw] with w' hw''
  exact (F.coe_subtypeCoord_symm_apply _ _ _ _ _ _ _ _ _ (he_target hw'')).symm

end TauCeti
