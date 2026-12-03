/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Complement
public import TauCeti.LinearAlgebra.Determinant.Complex.LinearMap
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# The complex orientation of a determinant line read through a complement of the range

Let `f` be a complex-linear map. Its real determinant line `det (ker f) ⊗ (det (coker f))^*`
carries the complex orientation `LinearMap.IsComplexPositiveDetLine`. A complement `H` of the
range of `f` identifies the cokernel with `H`, and the determinant line with
`det (ker f) ⊗ (det H)^*` (`LinearMap.detLineEquivOfIsCompl`). This is how determinant lines of
elliptic operators are oriented through harmonic forms: on a closed manifold the cokernel of the
deformation operator of a four-manifold is represented by the harmonic forms `H⁰ ⊕ H⁺`.

If `H` is stable under multiplication by `i`, the complex orientation is the one given by complex
orientations of the kernel and of `H`: an element of the determinant line is complex positive
exactly when its image in `det (ker f) ⊗ (det H)^*` is a complex positive element tensored with a
complex positive functional
(`LinearMap.isComplexPositiveDetLine_iff_of_isCompl`). The kernel and `H` are read in arbitrary
complex coordinates `K` and `K'`, real isomorphisms commuting with `i`.

## Main results

* `LinearMap.isComplexPositiveDetLine_iff_of_isCompl`: the complex orientation of the determinant
  line of a complex-linear map, read through a complement of its range stable under `i`, is the
  complex orientation of the kernel tensored with the dual of that of the complement.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* S. K. Donaldson, P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §7.1.6 (orientations of determinant lines through harmonic forms).
-/

public section

noncomputable section

open Complex Module TensorProduct TauCeti

namespace LinearMap

variable {M N K K' : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
  [AddCommGroup N] [Module ℂ N] [Module ℝ N] [IsScalarTower ℝ ℂ N]
  [AddCommGroup K] [Module ℂ K] [Module ℝ K] [IsScalarTower ℝ ℂ K]
  [AddCommGroup K'] [Module ℂ K'] [Module ℝ K'] [IsScalarTower ℝ ℂ K']
  {f : M →ₗ[ℂ] N} {H : Submodule ℝ N}

/-- The projection of `N ⧸ range f` onto a complement `H` of the range stable under `i` commutes
with `i`. -/
private theorem quotientEquivOfIsCompl_I_smul (hH : IsCompl (range (f.restrictScalars ℝ)) H)
    (hHI : ∀ y ∈ H, I • y ∈ H) (y : N) :
    ((Submodule.quotientEquivOfIsCompl _ H hH (Submodule.Quotient.mk (I • y)) : H) : N) =
      I • (Submodule.quotientEquivOfIsCompl _ H hH (Submodule.Quotient.mk y) : N) := by
  set q := Submodule.quotientEquivOfIsCompl _ H hH
  set p : H := q (Submodule.Quotient.mk y)
  -- `y - p` lies in the range of `f`, hence so does `i • y - i • p`.
  have hyp : y - p ∈ range (f.restrictScalars ℝ) := by
    rw [← Submodule.Quotient.eq]
    exact (Submodule.mk_quotientEquivOfIsCompl_apply hH _).symm
  have hIyp : I • y - I • (p : N) ∈ range (f.restrictScalars ℝ) := by
    obtain ⟨m, hm⟩ := hyp
    exact ⟨I • m, by rw [restrictScalars_apply, map_smul, ← restrictScalars_apply ℝ, hm,
      smul_sub]⟩
  have hmk : (Submodule.Quotient.mk (I • y) : N ⧸ range (f.restrictScalars ℝ)) =
      Submodule.Quotient.mk ((⟨I • (p : N), hHI _ p.property⟩ : H) : N) :=
    Submodule.Quotient.eq _ |>.2 hIyp
  rw [hmk, Submodule.quotientEquivOfIsCompl_apply_mk_right]

/-- **The complex orientation read through a complement of the range.** Let `f` be complex
linear, `H` a complement of the range of `f` stable under multiplication by `i`, and let `eK` and
`eH` be real isomorphisms from the kernel of `f` and from `H` to complex vector spaces `K` and `K'`
which commute with `i`. Then an element of the determinant line of `f` is complex positive exactly
when its image in `det K ⊗ (det K')^*`, through `LinearMap.detLineEquivOfIsCompl` and `eK`, `eH`,
is complex positive: the complex orientation of `f` is the complex orientation of its kernel
tensored with the dual of the complex orientation of `H`. -/
theorem isComplexPositiveDetLine_iff_of_isCompl (hH : IsCompl (range (f.restrictScalars ℝ)) H)
    (hHI : ∀ y ∈ H, I • y ∈ H) (eK : ker (f.restrictScalars ℝ) ≃ₗ[ℝ] K) (eH : H ≃ₗ[ℝ] K')
    (hK : ∀ v w : ker (f.restrictScalars ℝ), (w : M) = I • (v : M) → eK w = I • eK v)
    (hHe : ∀ v w : H, (w : N) = I • (v : N) → eH w = I • eH v)
    (z : (f.restrictScalars ℝ).detLine) :
    f.IsComplexPositiveDetLine z ↔
      IsComplexPositiveTMulDual (TensorProduct.congr eK.detLineCongr eH.detLineCongr.symm.dualMap
        ((f.restrictScalars ℝ).detLineEquivOfIsCompl hH z)) := by
  -- The complex isomorphisms of the complex kernel and cokernel with `K` and `K'`.
  let e₁ : ker f ≃ₗ[ℝ] K := (f.kerRestrictScalarsEquiv ℝ).trans eK
  have he₁ (v : ker f) : e₁ (I • v) = I • e₁ v :=
    hK _ _ ((f.coe_kerRestrictScalarsEquiv_apply ℝ (I • v)).trans ((Submodule.coe_smul I v).trans
      (congrArg (I • ·) (f.coe_kerRestrictScalarsEquiv_apply ℝ v).symm)))
  let e₂ : (N ⧸ range f) ≃ₗ[ℝ] K' := (f.cokerRestrictScalarsEquiv ℝ).symm.trans
    ((Submodule.quotientEquivOfIsCompl _ H hH).trans eH)
  have he₂ (y : N ⧸ range f) : e₂ (I • y) = I • e₂ y := by
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      simp only [e₂, ← Submodule.Quotient.mk_smul, LinearEquiv.trans_apply,
        cokerRestrictScalarsEquiv_symm_mk]
      exact hHe _ _ (quotientEquivOfIsCompl_I_smul hH hHI y)
  let E₁ : ker f ≃ₗ[ℂ] K := .ofBijective (e₁.toLinearMap.complexOfMapISmul he₁)
    (by simpa using e₁.bijective)
  let E₂ : (N ⧸ range f) ≃ₗ[ℂ] K' := .ofBijective (e₂.toLinearMap.complexOfMapISmul he₂)
    (by simpa using e₂.bijective)
  have hE₁ : E₁.restrictScalars ℝ = e₁ := LinearEquiv.ext fun _ ↦ by simp [E₁]
  have hE₂ : E₂.symm.restrictScalars ℝ = e₂.symm := by
    rw [← LinearEquiv.symm_restrictScalars]
    exact congrArg LinearEquiv.symm (LinearEquiv.ext fun _ ↦ by simp [E₂])
  rw [isComplexPositiveDetLine_iff, ← isComplexPositiveTMulDual_congr_detLineCongr_iff E₁ E₂,
    hE₁, hE₂]
  -- Both sides transport `z` along the same isomorphisms of the kernel and the cokernel.
  refine iff_of_eq (congrArg _ ?_)
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x φ =>
    rw [detLineRestrictScalarsEquiv_tmul, detLineEquivOfIsCompl_tmul, TensorProduct.congr_tmul,
      TensorProduct.congr_tmul]
    congr 1
    · rw [← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans]
      congr 2
      exact LinearEquiv.ext fun _ ↦ by
        simp only [e₁, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    · refine LinearMap.ext fun w ↦ ?_
      simp only [LinearEquiv.dualMap_apply, comp_apply, LinearEquiv.coe_toLinearMap]
      congr 1
      rw [← LinearEquiv.trans_apply, ← LinearEquiv.trans_apply, LinearEquiv.detLineCongr_symm,
        LinearEquiv.detLineCongr_symm, ← LinearEquiv.detLineCongr_trans,
        ← LinearEquiv.detLineCongr_trans]
      congr 2
      exact LinearEquiv.ext fun _ ↦ by
        simp only [e₂, LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply]

end LinearMap
