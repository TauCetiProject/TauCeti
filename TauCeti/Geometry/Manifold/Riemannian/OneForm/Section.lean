/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Basic

/-!
# The metric dual of smooth one-forms, on sections

Let `M` be a manifold with a smooth Riemannian metric. The metric dual `θ ↦ θ♯` of one-forms
(`TauCeti.RoughForm.metricDual`), with `⟪θ♯, v⟫ = θ(v)`, sends smooth sections of `Λ¹ T*M` to smooth
vector fields. This file bundles it as a map linear over the smooth functions
(`TauCeti.metricDualSection`), the form in which it enters differential operators on one-forms such
as `θ ↦ div θ♯`.

Read through the metric, the Leibniz rule `d(fθ) = df ∧ θ + f dθ` for a smooth function `f` says
that the two-vector of `d(fθ)` is `grad f ∧ θ♯ + f dθ`
(`TauCeti.alternatingFormEquiv_symm_mextDerivSection_smul`).

## Main definitions

* `TauCeti.metricDualSection`: the metric dual on smooth sections.

## Main results

* `TauCeti.metricDualSection_smul_apply`: the metric dual is linear over the smooth functions,
  pointwise.
* `TauCeti.alternatingFormEquiv_symm_mextDerivSection_smul`: the Leibniz rule for `d(fθ)`, read
  as two-vectors.
-/

public section

noncomputable section

open Bundle exteriorPower
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- **The metric dual on smooth sections**, `θ ↦ θ♯`, from the smooth sections of `Λ¹ T*M` to the
smooth vector fields, linear over the smooth functions. -/
def metricDualSection :
    Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯
      →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun θ := ⟨RoughForm.metricDual fun x ↦ θ x, by
    simpa using SmoothForm.contMDiff_metricDual
      (SmoothBundleForm.ofContMDiffSection θ : SmoothForm I M ℝ 1)⟩
  map_add' θ θ' := ContMDiffSection.ext fun x ↦
    congrFun (RoughForm.metricDual_add (fun x ↦ θ x) fun x ↦ θ' x) x
  map_smul' f θ := ContMDiffSection.ext fun x ↦ by
    -- At `x` the function `f` acts through the constant `f x`.
    have h := congrFun (RoughForm.metricDual_smul (f x) fun x ↦ θ x) x
    simp only [RoughForm.metricDual_def, Pi.smul_apply] at h
    simpa only [ContMDiffSection.coeFn_mk, ContMDiffSection.smul_apply, RingHom.id_apply,
      RoughForm.metricDual_def] using h

@[simp]
theorem metricDualSection_apply
    (θ : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) : metricDualSection I M θ x = RoughForm.metricDual (fun x ↦ θ x) x :=
  (rfl)

/-- The metric dual is linear over the smooth functions: `(f θ)♯ = f θ♯` at every point. -/
theorem metricDualSection_smul_apply (f : C^∞⟮I, M; ℝ⟯)
    (θ : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) : metricDualSection I M (f • θ) x = f x • metricDualSection I M θ x := by
  rw [(metricDualSection I M).map_smul, ContMDiffSection.smul_apply]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The Leibniz rule for one-forms, read as two-vectors.** For a smooth function `f` and a smooth
one-form `θ`, the two-vector of `d(fθ)` at `x` is `grad f ∧ θ♯ + f dθ`. -/
theorem alternatingFormEquiv_symm_mextDerivSection_smul (f : C^∞⟮I, M; ℝ⟯)
    (θ : Cₛ^∞⟮I; E [⋀^Fin 1]→L[ℝ] ℝ, fun x : M ↦ TangentSpace I x [⋀^Fin 1]→L[ℝ] Trivial M ℝ x⟯)
    (x : M) :
    (alternatingFormEquiv (TangentSpace I x) 2).symm (mextDerivSection I M 1 (f • θ) x) =
      ιMulti ℝ 2 ![Riemannian.Tensor.rieszDual (I := I) x (mvfderiv I f x),
          RoughForm.metricDual (fun y ↦ θ y) x] +
        f x • (alternatingFormEquiv (TangentSpace I x) 2).symm (mextDerivSection I M 1 θ x) := by
  apply (alternatingFormEquiv (TangentSpace I x) 2).injective
  rw [LinearEquiv.apply_symm_apply, map_add, LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]
  ext w
  have hw : w ∘ Fin.cast (Nat.add_comm 1 1) = ![w 0, w 1] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [mextDerivSection_smul_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_two]
  congr 1
  rw [hw, ContinuousAlternatingMap.pairedWedge_apply_one_one]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Riemannian.Tensor.inner_rieszDual, RoughForm.inner_metricDual, ContinuousLinearMap.mul_apply',
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  ring

end TauCeti
