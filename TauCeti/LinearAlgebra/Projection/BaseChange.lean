/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Scalar extension of a decomposition into complementary submodules

Let `A` be an `R`-algebra and let `M = p ⊕ q` be a decomposition of an `R`-module into
complementary submodules. Write `N_A = A ⊗[R] N`. Extending scalars along the inclusions and the
projections (Mathlib's `Submodule.projectionOnto`) gives the decomposition `M_A = p_A ⊕ q_A`: the
base change of the projection onto `p` is the identity on `p_A` and zero on `q_A`, and every
`x ∈ M_A` is the sum of its two projections. For bases `u₁` of `p` and `u₂` of `q`, the point of
`M_A` with coordinates `(a, z)` in the base change of the basis `(u₁, u₂)` of `M` is the sum of the
points of `p_A` and `q_A` with coordinates `a` and `z`.

## Main results

* `Submodule.baseChange_projectionOnto_baseChange_subtype_add_eq_left`,
  `Submodule.baseChange_projectionOnto_baseChange_subtype_add_eq_right`: the two projections of
  `M_A` on a sum of points of `p_A` and `q_A`.
* `Submodule.baseChange_subtype_projectionOnto_add_eq_self`: every point of `M_A` is the sum of its
  projections to `p_A` and `q_A`.
* `Module.Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim`: points of `M_A`
  in the coordinates of a basis adapted to `M = p ⊕ q`.
-/

public section

open Module TensorProduct

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {p q : Submodule R M}

namespace Submodule

/-- The base change of the projection onto `p` along `q` is the identity on `p_A` and zero on
`q_A`. -/
theorem baseChange_projectionOnto_baseChange_subtype_add_eq_left (h : IsCompl p q)
    (a : A ⊗[R] p) (z : A ⊗[R] q) :
    (p.projectionOnto q h).baseChange A (p.subtype.baseChange A a + q.subtype.baseChange A z) =
      a := by
  have h₁ := LinearMap.congr_fun
    (congrArg (LinearMap.baseChange A) (projectionOnto_comp_subtype h)) a
  have h₂ := LinearMap.congr_fun
    (congrArg (LinearMap.baseChange A) (projectionOnto_comp_subtype_eq_zero h)) z
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id, LinearMap.comp_apply] at h₁
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_zero, LinearMap.comp_apply] at h₂
  rw [map_add, h₁, h₂, LinearMap.id_apply, LinearMap.zero_apply, add_zero]

/-- The base change of the projection onto `q` along `p` is zero on `p_A` and the identity on
`q_A`. -/
theorem baseChange_projectionOnto_baseChange_subtype_add_eq_right (h : IsCompl p q)
    (a : A ⊗[R] p) (z : A ⊗[R] q) :
    (q.projectionOnto p h.symm).baseChange A
      (p.subtype.baseChange A a + q.subtype.baseChange A z) = z := by
  rw [add_comm]
  exact baseChange_projectionOnto_baseChange_subtype_add_eq_left h.symm z a

/-- Every point of `M_A` is the sum of its projections to `p_A` along `q_A` and to `q_A` along
`p_A`. -/
theorem baseChange_subtype_projectionOnto_add_eq_self (h : IsCompl p q) (x : A ⊗[R] M) :
    p.subtype.baseChange A ((p.projectionOnto q h).baseChange A x) +
      q.subtype.baseChange A ((q.projectionOnto p h.symm).baseChange A x) = x := by
  have := congrArg (LinearMap.baseChange A) (subtype_comp_projectionOnto_add_eq_id h)
  rw [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp,
    LinearMap.baseChange_id] at this
  exact LinearMap.congr_fun this x

end Submodule

namespace Module.Basis

/-- For bases `u₁` of `p` and `u₂` of `q`, the point of `M_A` with coordinates `(a, z)` in the base
change of the basis `(u₁, u₂)` of `M = p ⊕ q` is the sum of the points of `p_A` and `q_A` with
coordinates `a` and `z`. -/
theorem prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim {ι κ : Type*} [Finite ι]
    [Finite κ] (h : IsCompl p q) (u₁ : Basis ι R p) (u₂ : Basis κ R q) (a : ι → A) (z : κ → A) :
    (((u₁.prod u₂).map (p.prodEquivOfIsCompl q h)).baseChange A).equivFun.symm (Sum.elim a z) =
      p.subtype.baseChange A ((u₁.baseChange A).equivFun.symm a) +
        q.subtype.baseChange A ((u₂.baseChange A).equivFun.symm z) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  simp [Basis.equivFun_symm_apply, map_sum, map_smul, LinearMap.baseChange_tmul]

end Module.Basis
