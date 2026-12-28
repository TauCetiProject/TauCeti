/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.Projective.Basic
import TauCeti.LinearAlgebra.Charpoly.Projective

/-!
# Determinants on finite projective modules and semilinear equivalences

A semilinear equivalence `M ≃ M'` over a ring isomorphism `σ : R ≃ R'` carries the determinant
`LinearMap.projectiveDet` over `R` to the determinant over `R'`. This is the value at `1` of the
corresponding statement for reversed characteristic polynomials,
`LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq`.

For instance, over a commutative ring the determinant does not depend on whether a module is
regarded as a left or as a right module. In particular a square matrix acting on columns, as a map
of right modules, has the determinant of the matrix.

## Main results

* `LinearMap.projectiveDet_eq_map_of_comp_eq`: the determinant is compatible with semilinear
  equivalences over a ring isomorphism.
* `LinearMap.projectiveDet_mulVecBilin`: the determinant of a square matrix acting on columns, as a
  map of right modules.
-/

public section

namespace LinearMap

/-- **The determinant and change of coefficients along a ring isomorphism.** Let `σ : R ≃ R'` and
let `e : M ≃ M'` be a `σ`-semilinear equivalence between a finite projective `R`-module and a finite
projective `R'`-module. If `e` intertwines the endomorphisms `f` and `g`, then `det g = σ (det f)`.
The conjugate `g` of `f` by a linear equivalence is the case `σ = id`
(`LinearMap.projectiveDet_conj`). -/
theorem projectiveDet_eq_map_of_comp_eq {R R' M M' : Type*} [CommRing R] [CommRing R']
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup M'] [Module R' M'] [Module.Finite R' M'] [Module.Projective R' M']
    {σ : R →+* R'} {σ' : R' →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (e : M ≃ₛₗ[σ] M') (f : Module.End R M) (g : Module.End R' M')
    (h : ∀ x, g (e x) = e (f x)) : projectiveDet g = σ (projectiveDet f) := by
  -- `det f` is the value at `1` of the reversed characteristic polynomial of `1 - f`
  have hrev := projectiveCharpolyRev_eq_map_of_comp_eq e (f := 1 - f) (g := 1 - g) (by simp [h])
  simpa only [Polynomial.eval_one_map, eval_one_projectiveCharpolyRev, sub_sub_cancel] using
    congr(Polynomial.eval 1 $hrev)

/-- The determinant of the action of a square matrix on columns, as a map of right modules. A right
module over `R` is a module over `Rᵐᵒᵖ`, so the determinant is an element of `Rᵐᵒᵖ`. This
is not a `simp` lemma: if `ι → R` is known to be free, `simp` turns `projectiveDet` into `det`. -/
theorem projectiveDet_mulVecBilin {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Module.Finite Rᵐᵒᵖ (ι → R)] [Module.Projective Rᵐᵒᵖ (ι → R)] (u : Matrix ι ι R) :
    projectiveDet (Matrix.mulVecBilin R Rᵐᵒᵖ u) = .op u.det := by
  let := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
  let := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
  -- the identity of `ι → R`, from left modules to right modules
  let e : (ι → R) ≃ₛₗ[(RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ)] (ι → R) :=
    { AddEquiv.refl (ι → R) with map_smul' := fun r v ↦ funext fun i ↦ mul_comm r (v i) }
  have he (v : ι → R) : e v = v := rfl
  have h := projectiveDet_eq_map_of_comp_eq e u.mulVecLin (Matrix.mulVecBilin R Rᵐᵒᵖ u)
    fun v ↦ by rw [he, he, Matrix.mulVecBilin_apply, Matrix.mulVecLin_apply]
  rw [h, projectiveDet_eq_det, Matrix.det_mulVecLin, RingHom.coe_coe, RingEquiv.toOpposite_apply]

end LinearMap
