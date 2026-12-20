/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The symmetric algebra of the cokernel of a dual map

Let `d : N → P` be a map of finite projective modules over a commutative ring `B`, and let `M` be
the cokernel of the dual map `P^∨ → N^∨`. This file proves that the symmetric algebra of `M`
represents the functor `T ↦ ker (d ⊗ T)` on commutative `B`-algebras.

The example to have in mind is the cotangent complex `d : I ⧸ I ^ 2 → B ⊗ Ω` of a quotient `B` of a
polynomial ring by a regular ideal `I`. It has `I ⧸ I ^ 2` in degree `-1`. Then `M` is the first
cohomology of the dual complex, and the spectrum of the symmetric algebra of `M` is the relative
singularity scheme of `B`. Its points in `T` are the degree `-1` cohomology classes of the cotangent
complex with coefficients in `T`.

## Main definitions

* `TauCeti.tensorEquivDualHom`: for a finite projective module `N`, the isomorphism between `N ⊗ T`
  and the linear maps `N^∨ → T`.
* `TauCeti.kerRTensorEquivHomDualCokernel`: the kernel of `d ⊗ T` is the module of linear maps
  `M → T`.
* `TauCeti.symmetricAlgebraDualCokernelPointsEquiv`: the points of the symmetric algebra of `M`.

## Main results

* `TauCeti.subsingleton_symmetricAlgebra_dualCokernel_points`: if `d` has a left inverse, then the
  symmetric algebra of `M` has one point in each algebra.
* `TauCeti.symmetricAlgebraDualCokernelPointsEquiv_comp`: the points are natural in the algebra.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.6](https://arxiv.org/abs/2102.13459)
* D. Arinkin, D. Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
  conjecture*, Selecta Math. 21 (2015), Section 2.3
-/

public section

open Module TensorProduct

namespace TauCeti

variable {B N P : Type*} (T : Type*) [CommRing B]
  [AddCommGroup N] [Module B N] [Module.Finite B N] [Projective B N]
  [AddCommGroup P] [Module B P] [Module.Finite B P] [Projective B P]

section Module

variable [AddCommGroup T] [Module B T]

variable (B N) in
/-- For a finite projective module `N`, the tensor product `N ⊗ T` is the module of linear maps from
the dual of `N` to `T`. The tensor `n ⊗ t` is the map `φ ↦ φ n • t`. -/
noncomputable def tensorEquivDualHom : N ⊗[B] T ≃ₗ[B] (Dual B N →ₗ[B] T) :=
  (TensorProduct.congr (evalEquiv B N) (LinearEquiv.refl B T)).trans
    (dualTensorHomEquiv B (Dual B N) T)

@[simp]
theorem tensorEquivDualHom_tmul (n : N) (t : T) (φ : Dual B N) :
    tensorEquivDualHom B N T (n ⊗ₜ t) φ = φ n • t := by
  simp [tensorEquivDualHom]

/-- The isomorphism `tensorEquivDualHom` is natural in the finite projective module. -/
theorem tensorEquivDualHom_rTensor (d : N →ₗ[B] P) (x : N ⊗[B] T) :
    tensorEquivDualHom B P T (d.rTensor T x) = tensorEquivDualHom B N T x ∘ₗ d.dualMap := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, LinearMap.add_comp]
  | tmul n t => ext φ; simp

omit [Module.Finite B P] [Projective B P] in
/-- The isomorphism `tensorEquivDualHom` is natural in the coefficient module. -/
theorem tensorEquivDualHom_lTensor {T' : Type*} [AddCommGroup T'] [Module B T'] (g : T →ₗ[B] T')
    (x : N ⊗[B] T) :
    tensorEquivDualHom B N T' (g.lTensor N x) = g ∘ₗ tensorEquivDualHom B N T x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, LinearMap.comp_add]
  | tmul n t => ext φ; simp

variable (d : N →ₗ[B] P)

/-- An element of `N ⊗ T` is in the kernel of `d ⊗ T` exactly when the linear map on the dual of `N`
kills the image of the dual map of `d`. -/
theorem mem_ker_rTensor_iff_range_dualMap_le (x : N ⊗[B] T) :
    x ∈ LinearMap.ker (d.rTensor T) ↔
      LinearMap.range d.dualMap ≤ LinearMap.ker (tensorEquivDualHom B N T x) := by
  rw [LinearMap.mem_ker, ← (tensorEquivDualHom B P T).map_eq_zero_iff, tensorEquivDualHom_rTensor,
    LinearMap.range_le_ker_iff]

/-- The kernel of `d ⊗ T` is the module of linear maps to `T` from the cokernel of the dual map of
`d`. -/
noncomputable def kerRTensorEquivHomDualCokernel :
    LinearMap.ker (d.rTensor T) ≃ₗ[B] (Dual B N ⧸ LinearMap.range d.dualMap →ₗ[B] T) where
  toFun x := (LinearMap.range d.dualMap).liftQ (tensorEquivDualHom B N T x)
    ((mem_ker_rTensor_iff_range_dualMap_le T d x).mp x.property)
  map_add' x y := by ext φ; simp
  map_smul' b x := by ext φ; simp
  invFun f := ⟨(tensorEquivDualHom B N T).symm (f ∘ₗ (LinearMap.range d.dualMap).mkQ),
    (mem_ker_rTensor_iff_range_dualMap_le T d _).mpr (by
      rw [LinearEquiv.apply_symm_apply]
      exact (Submodule.ker_mkQ _).ge.trans (LinearMap.ker_le_ker_comp _ f))⟩
  left_inv x := Subtype.ext (by simp [Submodule.liftQ_mkQ])
  right_inv f := by ext φ; simp

@[simp]
theorem kerRTensorEquivHomDualCokernel_apply_mk (x : LinearMap.ker (d.rTensor T)) (φ : Dual B N) :
    kerRTensorEquivHomDualCokernel T d x (Submodule.Quotient.mk φ) =
      tensorEquivDualHom B N T x φ :=
  (rfl)

end Module

section Algebra

variable [CommRing T] [Algebra B T] (d : N →ₗ[B] P)

/-- **The functor of points.** The symmetric algebra of the cokernel of the dual map of `d`
represents the functor `T ↦ ker (d ⊗ T)`. -/
noncomputable def symmetricAlgebraDualCokernelPointsEquiv :
    (SymmetricAlgebra B (Dual B N ⧸ LinearMap.range d.dualMap) →ₐ[B] T) ≃
      LinearMap.ker (d.rTensor T) :=
  SymmetricAlgebra.lift.symm.trans (kerRTensorEquivHomDualCokernel T d).symm.toEquiv

@[simp]
theorem symmetricAlgebraDualCokernelPointsEquiv_symm_apply_ι_mk (x : LinearMap.ker (d.rTensor T))
    (φ : Dual B N) :
    (symmetricAlgebraDualCokernelPointsEquiv T d).symm x
        (SymmetricAlgebra.ι B _ (Submodule.Quotient.mk φ)) = tensorEquivDualHom B N T x φ := by
  simp [symmetricAlgebraDualCokernelPointsEquiv]

/-- The kernel element of a point, as a linear map on the dual of `N`, is the value of the point on
the generators. -/
@[simp]
theorem tensorEquivDualHom_symmetricAlgebraDualCokernelPointsEquiv
    (f : SymmetricAlgebra B (Dual B N ⧸ LinearMap.range d.dualMap) →ₐ[B] T) (φ : Dual B N) :
    tensorEquivDualHom B N T (symmetricAlgebraDualCokernelPointsEquiv T d f) φ =
      f (SymmetricAlgebra.ι B _ (Submodule.Quotient.mk φ)) := by
  rw [← symmetricAlgebraDualCokernelPointsEquiv_symm_apply_ι_mk, Equiv.symm_apply_apply]

/-- The points of the symmetric algebra are natural in the algebra. -/
theorem symmetricAlgebraDualCokernelPointsEquiv_comp {T' : Type*} [CommRing T'] [Algebra B T']
    (g : T →ₐ[B] T')
    (f : SymmetricAlgebra B (Dual B N ⧸ LinearMap.range d.dualMap) →ₐ[B] T) :
    (symmetricAlgebraDualCokernelPointsEquiv T' d (g.comp f) : N ⊗[B] T') =
      g.toLinearMap.lTensor N (symmetricAlgebraDualCokernelPointsEquiv T d f) := by
  refine (tensorEquivDualHom B N T').injective (LinearMap.ext fun φ ↦ ?_)
  simp [tensorEquivDualHom_lTensor]

/-- If `d` has a left inverse, then the symmetric algebra has only one point in each algebra. For a
cotangent complex, this is the case of a smooth algebra. -/
theorem subsingleton_symmetricAlgebra_dualCokernel_points {r : P →ₗ[B] N}
    (hr : r ∘ₗ d = LinearMap.id) :
    Subsingleton (SymmetricAlgebra B (Dual B N ⧸ LinearMap.range d.dualMap) →ₐ[B] T) := by
  have h : LinearMap.ker (d.rTensor T) = ⊥ := LinearMap.ker_eq_bot.mpr <|
    LinearMap.injective_of_comp_eq_id _ (r.rTensor T) (by
      rw [← LinearMap.rTensor_comp, hr, LinearMap.rTensor_id])
  have : Subsingleton (LinearMap.ker (d.rTensor T)) := h ▸ inferInstance
  exact (symmetricAlgebraDualCokernelPointsEquiv T d).subsingleton

end Algebra

end TauCeti
