/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.DC
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
public import TauCeti.Geometry.Manifold.DeRham.Basic
import TauCeti.Analysis.Normed.Module.Alternating.WeilOperator
import TauCeti.Geometry.Manifold.DifferentialForm.Complexification
import TauCeti.Geometry.Manifold.DifferentialForm.TangentEndomorphism
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.AlmostComplexType
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff

/-!
# The operator `i∂∂bar` on real forms

Let `J` be a smooth almost complex structure on a manifold `M`. The operator `i∂∂bar` maps real
smooth `k`-forms to real smooth `(k + 2)`-forms: it is the real part of `i∂∂bar` applied to the
complexification of the form (`TauCeti.SmoothAlmostComplexStructure.iDelDelBar`). On a complex
manifold no information is lost by taking the real part, since `i∂∂bar = (1/2) d dᶜ` commutes with
complex conjugation (`TauCeti.SmoothAlmostComplexStructure.ofReal_iDelDelBar_ofComplexManifold`).

A real `2p`-form has type `(p,p)` when its complexification does. For a real two-form this says
that the form is invariant under `J` (`TauCeti.SmoothForm.isOfType_ofReal_one_one`), and the
powers of such a form have type `(m,m)` (`TauCeti.SmoothForm.IsOfType.ofReal_wedgePow`). On a real
form `Θ` of type `(p,p)`, the operator `i∂∂bar` is given by the real formula

`i∂∂bar Θ = (1/2) d((-J)^* dΘ)`

(`SmoothForm.IsOfType.mextDeriv_compContinuousLinearMap_neg_mextDerivₗ_eq_two_smul_iDelDelBar`),
where `((-J)^* β)(x) = β(x)(-J x ·, …, -J x ·)`: the components `∂Θ` and `∂barΘ` of `dΘ` have types
`(p+1,p)` and `(p,p+1)`, on which `(-J)^*` is multiplication by `-i` and by `i`.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.iDelDelBar`: the operator `i∂∂bar` on real smooth forms.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.ofReal_iDelDelBar_ofComplexManifold`: on a complex
  manifold, the complexification of `i∂∂bar Θ` is `i∂∂bar` of the complexification of `Θ`.
* `TauCeti.SmoothAlmostComplexStructure.iDelDelBar_mem_exactForms_ofComplexManifold`,
  `TauCeti.SmoothAlmostComplexStructure.iDelDelBar_eq_zero_of_mem_closedForms`: on a complex
  manifold, `i∂∂bar Θ` is exact, and it vanishes when `Θ` is closed.
* `SmoothForm.IsOfType.mextDeriv_compContinuousLinearMap_neg_mextDerivₗ_eq_two_smul_iDelDelBar`:
  the formula `d((-J)^* dΘ) = 2 i∂∂bar Θ` for real `Θ` of type `(p,p)`.

## References

* Daniel Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005,
  Sections 1.2 and 2.6.
-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

section AlmostComplex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

/-- The operator `i∂∂bar` on real smooth forms: the real part of `i∂∂bar` of the
complexification. -/
def SmoothAlmostComplexStructure.iDelDelBar (J : SmoothAlmostComplexStructure I M) :
    SmoothForm I M ℝ k →ₗ[ℝ] SmoothForm I M ℝ (k + 2) :=
  SmoothForm.mapCoeff reCLM ∘ₗ
    ((Complex.I • (J.del ∘ₗ J.delBar)).restrictScalars ℝ) ∘ₗ SmoothForm.mapCoeff ofRealCLM

/-- `i∂∂bar Θ` is the real part of `i∂∂bar` of the complexification of `Θ`. -/
theorem SmoothAlmostComplexStructure.iDelDelBar_apply (J : SmoothAlmostComplexStructure I M)
    (Θ : SmoothForm I M ℝ k) :
    J.iDelDelBar Θ = SmoothForm.mapCoeff reCLM
      (Complex.I • J.del (J.delBar (SmoothForm.mapCoeff ofRealCLM Θ))) :=
  (rfl)

namespace SmoothForm

variable {J : SmoothAlmostComplexStructure I M}

/-- A real two-form invariant under `J` has type `(1,1)`. -/
theorem isOfType_ofReal_one_one {α : SmoothForm I M ℝ 2}
    (hα : ∀ x (v w : TangentSpace I x), α.val x ![J x v, J x w] = α.val x ![v, w]) :
    (SmoothForm.mapCoeff ofRealCLM α).IsOfType J 1 1 := by
  refine isOfType_iff_forall.2 ⟨rfl, fun x ↦
    ContinuousAlternatingMap.isOfType_iff.2 ⟨rfl, ?_⟩⟩
  ext v
  have hJ (w : TangentSpace I x) : J x (J x w) = -w := DFunLike.congr_fun (J.square_neg x) w
  have h := hα x (v 0) (J x (v 1))
  have hneg : α.val x ![J x (v 0), -v 1] = -α.val x ![J x (v 0), v 1] := by
    have e (b c : TangentSpace I x) :
        Function.update ![J x (v 0), b] 1 c = ![J x (v 0), c] := by
      funext i
      fin_cases i <;> rfl
    have h := (α.val x).toAlternatingMap.map_update_neg ![J x (v 0), v 1] 1 (v 1)
    rw [e, e] at h
    exact h
  rw [hJ, hneg] at h
  have h₀ : Function.update v 0 (J x (v 0)) = ![J x (v 0), v 1] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : Function.update v 1 (J x (v 1)) = ![v 0, J x (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [ContinuousLinearMap.alternatingDerivation_apply, Fin.sum_univ_two, h₀, h₁]
  simp only [mapCoeff_val_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, ofRealCLM_apply, ← h]
  simp

/-- The powers of a real two-form of type `(1,1)` have type `(m,m)`. -/
theorem IsOfType.ofReal_wedgePow {α : SmoothForm I M ℝ 2}
    (hα : (SmoothForm.mapCoeff ofRealCLM α).IsOfType J 1 1) :
    ∀ m, (SmoothForm.mapCoeff ofRealCLM (α.wedgePow m)).IsOfType J m m
  | 0 => isOfType_zero_zero _ J
  | m + 1 => by
    have h := (IsOfType.ofReal_wedgePow hα m).wedgeWith (μ := ContinuousLinearMap.mul ℝ ℂ)
      (fun c a b ↦ by simp [mul_assoc]) (fun c a b ↦ by simp [mul_left_comm]) hα
    rw [mapCoeff_wedgeWith_mapCoeff] at h
    rw [wedgePow_succ, wedge_def, mapCoeff_wedgeWith_eq_postcomp]
    have hμ : (ContinuousLinearMap.postcomp ℝ ofRealCLM).comp (ContinuousLinearMap.mul ℝ ℝ) =
        (ContinuousLinearMap.mul ℝ ℂ).bilinearComp ofRealCLM ofRealCLM := by
      ext
      simp
    rw [hμ]
    exact h

/-- On the exterior derivative of a real form `Θ` of type `(p,p)`, precomposition with `-J` is
`dᶜ` of the complexification of `Θ`, as soon as `d = ∂ + ∂bar` on it. -/
theorem IsOfType.ofReal_compContinuousLinearMap_neg_mextDerivₗ_eq_dC {p : ℕ}
    {Θ : SmoothForm I M ℝ k}
    (hΘ : (SmoothForm.mapCoeff ofRealCLM Θ).IsOfType J p p)
    (hd : mextDerivₗ I k (SmoothForm.mapCoeff ofRealCLM Θ) =
      J.del (SmoothForm.mapCoeff ofRealCLM Θ) + J.delBar (SmoothForm.mapCoeff ofRealCLM Θ))
    (x : M) :
    ofRealCLM.compContinuousAlternatingMap
        (((mextDerivₗ I k Θ).val x).compContinuousLinearMap (-J.toEndomorphism x)) =
      (J.dC (SmoothForm.mapCoeff ofRealCLM Θ)).val x := by
  have hJ (v : TangentSpace I x) : J.toEndomorphism x (J.toEndomorphism x v) = -v :=
    DFunLike.congr_fun (J.square_neg x) v
  have hx : ofRealCLM.compContinuousAlternatingMap ((mextDerivₗ I k Θ).val x) =
      (J.del (SmoothForm.mapCoeff ofRealCLM Θ)).val x +
        (J.delBar (SmoothForm.mapCoeff ofRealCLM Θ)).val x := by
    rw [← SmoothForm.mapCoeff_val_apply, ← mextDerivₗ_mapCoeff, hd, SmoothForm.add_toRoughForm,
      Pi.add_apply]
  -- The tangent space at `x` is the model space `E`, whose norm the pointwise statement uses.
  have h := ContinuousAlternatingMap.IsOfType.add_compContinuousLinearMap_neg_eq_I_smul_sub (V := E)
    (J := J.toEndomorphism x) hJ (hΘ.del.apply x) (hΘ.delBar.apply x)
  rw [SmoothAlmostComplexStructure.dC_apply]
  refine Eq.trans ?_ h
  exact congrArg (fun η : E [⋀^Fin (k + 1)]→L[ℝ] ℂ ↦
    η.compContinuousLinearMap (-J.toEndomorphism x)) hx

end SmoothForm

end AlmostComplex

section ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {k : ℕ}

open SmoothAlmostComplexStructure

/-- On a complex manifold, `i∂∂bar Θ` is half the exterior derivative of the real form
underlying `dᶜ Θ`. -/
theorem SmoothAlmostComplexStructure.iDelDelBar_eq_inv_two_smul_mextDerivₗ_re_dC_ofComplexManifold
    (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    (ofComplexManifold E M).iDelDelBar Θ = (2⁻¹ : ℝ) • mextDerivₗ 𝓘(ℝ, E) (k + 1)
      (SmoothForm.mapCoeff reCLM
        ((ofComplexManifold E M).dC (SmoothForm.mapCoeff ofRealCLM Θ))) := by
  rw [SmoothForm.mextDerivₗ_mapCoeff, mextDerivₗ_dC_ofComplexManifold, ← map_smul,
    iDelDelBar_apply]
  congr 1
  rw [mul_smul, ← algebraMap_smul ℂ (2⁻¹ : ℝ), smul_smul]
  simp

/-- On a complex manifold, `i∂∂bar` of a real form is exact. -/
theorem SmoothAlmostComplexStructure.iDelDelBar_mem_exactForms_ofComplexManifold
    (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    (ofComplexManifold E M).iDelDelBar Θ ∈ exactForms 𝓘(ℝ, E) M (k + 2) := by
  rw [iDelDelBar_eq_inv_two_smul_mextDerivₗ_re_dC_ofComplexManifold, exactForms_succ]
  exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)

/-- On a complex manifold, the complexification of `i∂∂bar Θ` is `i∂∂bar` of the complexification
of the real form `Θ`: the latter is already real. -/
theorem SmoothAlmostComplexStructure.ofReal_iDelDelBar_ofComplexManifold
    (Θ : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    SmoothForm.mapCoeff ofRealCLM ((ofComplexManifold E M).iDelDelBar Θ) =
      Complex.I • (ofComplexManifold E M).del
        ((ofComplexManifold E M).delBar (SmoothForm.mapCoeff ofRealCLM Θ)) := by
  set J := ofComplexManifold E M
  set Θ' := SmoothForm.mapCoeff ofRealCLM Θ
  -- `dᶜ` of the complexification is invariant under conjugation, so it is its own real part.
  have hconj : SmoothForm.mapCoeff (conjCLE : ℂ →L[ℝ] ℂ) (J.dC Θ') = J.dC Θ' := by
    rw [mapCoeff_conj_dC, SmoothForm.mapCoeff_conj_mapCoeff_ofRealCLM]
  have hre : SmoothForm.mapCoeff ofRealCLM (SmoothForm.mapCoeff reCLM (J.dC Θ')) = J.dC Θ' := by
    refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    have h := congrArg (fun φ : SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) ↦ φ.val x v) hconj
    simp only [SmoothForm.mapCoeff_val_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply] at h ⊢
    exact conj_eq_iff_re.1 h
  rw [iDelDelBar_eq_inv_two_smul_mextDerivₗ_re_dC_ofComplexManifold, map_smul,
    ← SmoothForm.mextDerivₗ_mapCoeff, hre, mextDerivₗ_dC_ofComplexManifold, mul_smul,
    ← algebraMap_smul ℂ (2⁻¹ : ℝ), smul_smul]
  simp [J]

/-- On a complex manifold, `i∂∂bar Θ` vanishes for closed `Θ`. -/
theorem SmoothAlmostComplexStructure.iDelDelBar_eq_zero_of_mem_closedForms
    {Θ : SmoothForm 𝓘(ℝ, E) M ℝ k} (hΘ : Θ ∈ closedForms 𝓘(ℝ, E) M k) :
    (ofComplexManifold E M).iDelDelBar Θ = 0 := by
  have h : mextDerivₗ 𝓘(ℝ, E) k Θ = 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero _ Θ).1 hΘ
  have hd := dC_mextDerivₗ_ofComplexManifold (SmoothForm.mapCoeff ofRealCLM Θ)
  rw [SmoothForm.mextDerivₗ_mapCoeff, h, map_zero, map_zero, eq_comm, neg_eq_zero] at hd
  rw [iDelDelBar_eq_inv_two_smul_mextDerivₗ_re_dC_ofComplexManifold,
    SmoothForm.mextDerivₗ_mapCoeff, hd,
    map_zero, smul_zero]

/-- **The real formula for `i∂∂bar` in type `(p,p)`.** On a complex manifold, a real form `Θ` of
type `(p,p)` satisfies `d((-J)^* dΘ) = 2 i∂∂bar Θ`. -/
theorem SmoothForm.IsOfType.mextDeriv_compContinuousLinearMap_neg_mextDerivₗ_eq_two_smul_iDelDelBar
    {p : ℕ} {Θ : SmoothForm 𝓘(ℝ, E) M ℝ k}
    (hΘ : (SmoothForm.mapCoeff ofRealCLM Θ).IsOfType (ofComplexManifold E M) p p) :
    mextDeriv (fun x ↦ ((mextDerivₗ 𝓘(ℝ, E) k Θ).val x).compContinuousLinearMap
        (-(ofComplexManifold E M).toEndomorphism x)) =
      (2 : ℝ) • ((ofComplexManifold E M).iDelDelBar Θ).val := by
  set J := ofComplexManifold E M
  have hβ : (fun x ↦ ((mextDerivₗ 𝓘(ℝ, E) k Θ).val x).compContinuousLinearMap
      (-J.toEndomorphism x)) =
        (SmoothForm.mapCoeff reCLM (J.dC (SmoothForm.mapCoeff ofRealCLM Θ))).val := by
    funext x
    have h := hΘ.ofReal_compContinuousLinearMap_neg_mextDerivₗ_eq_dC
      (mextDerivₗ_eq_del_add_delBar_ofComplexManifold _) x
    refine ContinuousAlternatingMap.ext fun v ↦ ?_
    rw [SmoothForm.mapCoeff_val_apply, ← h]
    simp
  rw [hβ, iDelDelBar_eq_inv_two_smul_mextDerivₗ_re_dC_ofComplexManifold]
  refine Eq.trans ?_ (smul_inv_smul₀ (two_ne_zero' ℝ) _).symm
  exact (mextDerivₗ_apply _ _ _).symm

end ComplexManifold

end TauCeti
