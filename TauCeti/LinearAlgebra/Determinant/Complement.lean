/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projection
public import TauCeti.LinearAlgebra.Determinant.Line

/-!
# Determinant lines through a complement of the range

The determinant line of a linear map `f : M → N` is `det (ker f) ⊗ (det (N ⧸ range f))^*`
(`LinearMap.detLine`). When a submodule `H` of `N` is a complement of `range f`, the projection
along `range f` identifies the cokernel `N ⧸ range f` with `H`
(`Submodule.quotientEquivOfIsCompl`), and hence the determinant line of `f` with
`det (ker f) ⊗ (det H)^*` (`LinearMap.detLineEquivOfIsCompl`). For an elliptic operator on a closed
manifold, `H` is the space of harmonic sections of the target, the kernel of the formal adjoint, and
this is the identification of the determinant line with the determinant of its harmonic model,
through which a homology orientation orients the determinant line.

Transport of determinant lines along a commuting square `g ∘ e₁ = e₂ ∘ f`
(`LinearMap.detLineCongr`) is read through complements `H` of `range f` and `H'` of `range g` with
`e₂ (H) = H'` as the transport of the kernel line by `e₁` tensored with the dual of the inverse
transport of `det H` by the restriction of `e₂`
(`LinearMap.detLineEquivOfIsCompl_detLineCongr`). In particular, when `e₂` is an automorphism of
`N` preserving `H`, the cokernel factor is multiplied by `det (e₂|_H)⁻¹`
(`LinearMap.detLineEquivOfIsCompl_detLineCongr_of_map_eq_self`): the transport preserves the
orientations induced by orientations of the kernel and of `H` exactly when that determinant is
positive.

## Main definitions

* `LinearMap.detLineEquivOfIsCompl`: `f.detLine ≃ det (ker f) ⊗ (det H)^*` for a complement `H` of
  `range f`.

## Main results

* `LinearMap.detLineEquivOfIsCompl_detLineCongr`: transport along a commuting square, read through
  complements of the ranges matched by the target isomorphism.
* `LinearMap.detLineEquivOfIsCompl_detLineCongr_of_map_eq_self`: an automorphism of the target
  preserving the complement acts on the cokernel factor by the inverse of its determinant there.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Section A.2 (determinant line bundles).
* S. K. Donaldson, P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §7.1.6 (orientations of determinant lines through harmonic forms).
-/

public section

noncomputable section

open Module TensorProduct

namespace LinearMap

variable {R : Type*} [CommRing R] {M N M' N' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
  {f : M →ₗ[R] N} {H : Submodule R N}

/-- The **determinant line of `f` through a complement `H` of its range**: the identification
`f.detLine ≃ det (ker f) ⊗ (det H)^*` induced by the isomorphism `N ⧸ range f ≃ H` of the projection
along `range f` (`Submodule.quotientEquivOfIsCompl`). It is the identity on the kernel factor. -/
def detLineEquivOfIsCompl (hH : IsCompl (range f) H) :
    f.detLine ≃ₗ[R] TauCeti.detLine R (ker f) ⊗[R] Dual R (TauCeti.detLine R H) :=
  TensorProduct.congr (LinearEquiv.refl R _)
    (LinearEquiv.detLineCongr (Submodule.quotientEquivOfIsCompl _ _ hH)).symm.dualMap

@[simp]
theorem detLineEquivOfIsCompl_tmul (hH : IsCompl (range f) H) (x : TauCeti.detLine R (ker f))
    (φ : Dual R (TauCeti.detLine R (N ⧸ range f))) :
    detLineEquivOfIsCompl hH (x ⊗ₜ φ) =
      x ⊗ₜ (φ ∘ₗ (LinearEquiv.detLineCongr
        (Submodule.quotientEquivOfIsCompl _ _ hH)).symm.toLinearMap) :=
  (rfl)

@[simp]
theorem detLineEquivOfIsCompl_symm_tmul (hH : IsCompl (range f) H)
    (x : TauCeti.detLine R (ker f)) (ψ : Dual R (TauCeti.detLine R H)) :
    (detLineEquivOfIsCompl hH).symm (x ⊗ₜ ψ) =
      x ⊗ₜ (ψ ∘ₗ (LinearEquiv.detLineCongr
        (Submodule.quotientEquivOfIsCompl _ _ hH)).toLinearMap) := by
  rw [LinearEquiv.symm_apply_eq, detLineEquivOfIsCompl_tmul, comp_assoc, ← LinearEquiv.coe_trans,
    LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, comp_id]

/-- The map of cokernels induced by `e₂`, read through complements `H` of `range f` and `H'` of
`range g` with `e₂ (H) = H'`, is the restriction of `e₂` to `H`. -/
private theorem quotientEquiv_trans_quotientEquivOfIsCompl {g : M' →ₗ[R] N'}
    {H' : Submodule R N'} (e₂ : N ≃ₗ[R] N') (hR : (range f).map (e₂ : N →ₗ[R] N') = range g)
    (hH : IsCompl (range f) H) (hH' : IsCompl (range g) H')
    (hHH' : H.map (e₂ : N →ₗ[R] N') = H') :
    (Submodule.Quotient.equiv _ _ e₂ hR).trans (Submodule.quotientEquivOfIsCompl _ _ hH') =
      (Submodule.quotientEquivOfIsCompl _ _ hH).trans (e₂.ofSubmodules H H' hHH') := by
  ext x
  obtain ⟨y, rfl⟩ := (Submodule.quotientEquivOfIsCompl _ _ hH).symm.surjective x
  simp only [LinearEquiv.trans_apply, Submodule.quotientEquivOfIsCompl_symm_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply, LinearEquiv.coe_coe]
  rw [← LinearEquiv.ofSubmodules_apply (h := hHH'),
    Submodule.quotientEquivOfIsCompl_apply_mk_right,
    Submodule.quotientEquivOfIsCompl_apply_mk_right]

/-- **Transport of determinant lines through complements of the ranges.** Let `g ∘ e₁ = e₂ ∘ f`
with `e₁`, `e₂` linear isomorphisms, and let `H` and `H'` be complements of `range f` and
`range g` with `e₂ (H) = H'`. Read through `H` and `H'`, transport of determinant lines along the
square is the transport of the kernel line by the restriction of `e₁` tensored with the dual of the
inverse transport of `det H` by the restriction of `e₂`. -/
theorem detLineEquivOfIsCompl_detLineCongr {g : M' →ₗ[R] N'} {H' : Submodule R N'}
    (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
    (hH : IsCompl (range f) H) (hH' : IsCompl (range g) H')
    (hHH' : H.map (e₂ : N →ₗ[R] N') = H') (z : f.detLine) :
    detLineEquivOfIsCompl hH' (f.detLineCongr e₁ e₂ h z) =
      TensorProduct.congr
        (LinearEquiv.detLineCongr
          (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h)))
        (LinearEquiv.detLineCongr (e₂.ofSubmodules H H' hHH')).symm.dualMap
        (detLineEquivOfIsCompl hH z) := by
  have key := congrArg (fun e ↦ (LinearEquiv.detLineCongr (R := R) e).symm.toLinearMap)
    (quotientEquiv_trans_quotientEquivOfIsCompl e₂
      (f.map_range_eq_range_of_comp_eq e₁.surjective h) hH hH' hHH')
  simp only [LinearEquiv.detLineCongr_trans, LinearEquiv.trans_symm, LinearEquiv.coe_trans] at key
  induction z using TensorProduct.inductionOn with
  | tmul x φ =>
    rw [detLineCongr_tmul, detLineEquivOfIsCompl_tmul, detLineEquivOfIsCompl_tmul,
      TensorProduct.congr_tmul]
    congr 1
    rw [comp_assoc, key]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **An automorphism of the target preserving the complement.** If `g ∘ e₁ = e₂ ∘ f` for an
automorphism `e₂` of `N` with `e₂ (H) = H`, where `H` is a complement of both `range f` and
`range g`, then, read through `H`, transport of determinant lines along the square is the transport
of the kernel line by the restriction of `e₁` multiplied by `det (e₂|_H)⁻¹`. -/
theorem detLineEquivOfIsCompl_detLineCongr_of_map_eq_self [Module.Free R H] {g : M' →ₗ[R] N}
    (e₁ : M ≃ₗ[R] M') {e₂ : N ≃ₗ[R] N} (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f)
    (hH : IsCompl (range f) H) (hH' : IsCompl (range g) H) (hHH : H.map (e₂ : N →ₗ[R] N) = H)
    (z : f.detLine) :
    detLineEquivOfIsCompl hH' (f.detLineCongr e₁ e₂ h z) =
      LinearMap.det ((e₂.ofSubmodules H H hHH).symm : H →ₗ[R] H) •
        (LinearEquiv.detLineCongr
          (e₁.ofSubmodules _ _ (f.map_ker_eq_ker_of_comp_eq e₁.surjective e₂.injective h))).rTensor
          _ (detLineEquivOfIsCompl hH z) := by
  rw [detLineEquivOfIsCompl_detLineCongr e₁ e₂ h hH hH' hHH, ← map_smul,
    ← LinearEquiv.lTensor_detLineCongr_symm_dualMap_apply]
  induction detLineEquivOfIsCompl hH z using TensorProduct.inductionOn with
  | tmul x φ => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end LinearMap
