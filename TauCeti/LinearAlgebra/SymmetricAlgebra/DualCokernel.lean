/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Dual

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

* `TauCeti.symmetricAlgebraDualCokernelPointsEquiv`: the points of the symmetric algebra of `M`.

## Main results

* `TauCeti.subsingleton_symmetricAlgebra_dualCokernel_points`: if `d` has a left inverse, then the
  symmetric algebra of `M` has at most one point in each algebra. (The point that kills `M` always
  exists.)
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

section Algebra

variable {B N P : Type*} (T : Type*) [CommRing B]
  [AddCommGroup N] [Module B N] [Module.Finite B N] [Projective B N]
  [AddCommGroup P] [Module B P] [Module.Finite B P] [Projective B P]
  [CommRing T] [Algebra B T] (d : N →ₗ[B] P)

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

end Algebra

/-- If `d` has a left inverse, then the symmetric algebra has at most one point in each algebra. The
modules need not be finite or projective. For a cotangent complex, this is the case of a smooth
algebra. -/
theorem subsingleton_symmetricAlgebra_dualCokernel_points {B N P : Type*} (T : Type*)
    [CommRing B] [AddCommGroup N] [Module B N] [AddCommGroup P] [Module B P] [CommRing T]
    [Algebra B T] {d : N →ₗ[B] P} {r : P →ₗ[B] N} (hr : r ∘ₗ d = LinearMap.id) :
    Subsingleton (SymmetricAlgebra B (Dual B N ⧸ LinearMap.range d.dualMap) →ₐ[B] T) := by
  have hd : LinearMap.range d.dualMap = ⊤ := LinearMap.range_eq_top.mpr fun φ ↦
    ⟨r.dualMap φ, by
      rw [LinearMap.dualMap_apply', LinearMap.dualMap_apply', LinearMap.comp_assoc, hr,
        LinearMap.comp_id]⟩
  have : Subsingleton (Dual B N ⧸ LinearMap.range d.dualMap) :=
    Submodule.Quotient.subsingleton_iff.mpr hd
  exact SymmetricAlgebra.lift.symm.subsingleton

end TauCeti
