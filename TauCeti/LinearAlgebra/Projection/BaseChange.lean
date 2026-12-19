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

For an idempotent endomorphism `e` of a module over a commutative semiring, scalar extension of the
range of `e` is the range of the scalar extension of `e`. This needs neither flatness nor finite
generation.

## Main definitions

* `LinearMap.idempotentRangeBaseChangeEquiv`: the equivalence
  `B ⊗[A] range e ≃ₗ[B] range (e.baseChange B)` for an idempotent `e`.

## Main results

* `LinearMap.idempotentRangeBaseChangeEquiv_apply` and
  `LinearMap.idempotentRangeBaseChangeEquiv_symm_apply`: the two maps of that equivalence are the
  scalar extensions of the inclusion of `range e` and of `e.rangeRestrict`.
* `Submodule.baseChange_projectionOnto_baseChange_subtype`,
  `Submodule.baseChange_projectionOnto_baseChange_subtype_eq_zero`: the base change of the
  projection onto `p` along `q` is the identity on `p_A` and zero on `q_A` (simp lemmas, the base
  changes of Mathlib's `projectionOnto_apply_left` and `projectionOnto_apply_right`).
* `Submodule.baseChange_subtype_projectionOnto_add_eq_self`: every point of `M_A` is the sum of its
  projections to `p_A` and `q_A`.
* `Module.Basis.prod_map_prodEquivOfIsCompl_baseChange_equivFun_symm_sumElim`: points of `M_A`
  in the coordinates of a basis adapted to `M = p ⊕ q`.
-/

public section

namespace LinearMap

open scoped TensorProduct

variable {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]
  (e : M →ₗ[A] M) (B : Type*) [Semiring B] [Algebra A B]

/-- For an idempotent endomorphism `e`, scalar extension to an `A`-algebra `B` gives the
`B`-linear equivalence `B ⊗[A] range e ≃ₗ[B] range (e.baseChange B)`. The forward map is
induced by the inclusion of `range e`. The inverse map is induced by `e.rangeRestrict`. -/
def idempotentRangeBaseChangeEquiv (he : IsIdempotentElem e) :
    B ⊗[A] range e ≃ₗ[B] range (e.baseChange B) := by
  have hid : e.rangeRestrict ∘ₗ (range e).subtype = id :=
    ext fun y ↦ Subtype.ext (((isProj_range_iff_isIdempotentElem e).2 he).map_id y y.property)
  have hincl (x : B ⊗[A] M) :
      (range e).subtype.baseChange B (e.rangeRestrict.baseChange B x) = e.baseChange B x := by
    rw [← comp_apply, ← baseChange_comp, subtype_comp_rangeRestrict]
  have hproj (x : B ⊗[A] range e) :
      e.rangeRestrict.baseChange B ((range e).subtype.baseChange B x) = x := by
    rw [← comp_apply, ← baseChange_comp, hid, baseChange_id, id_apply]
  have hbase : IsIdempotentElem (e.baseChange B) := by
    rw [IsIdempotentElem, ← baseChange_mul, he.eq]
  refine LinearEquiv.ofLinearMap
    (((range e).subtype.baseChange B).codRestrict (range (e.baseChange B)) fun x ↦
      ⟨(range e).subtype.baseChange B x, by rw [← hincl, hproj]⟩)
    (e.rangeRestrict.baseChange B ∘ₗ (range (e.baseChange B)).subtype) ?_ ?_
  · refine ext fun y ↦ Subtype.ext ?_
    exact (hincl y).trans (((isProj_range_iff_isIdempotentElem _).2 hbase).map_id y y.property)
  · exact ext hproj

/-- The forward map of `LinearMap.idempotentRangeBaseChangeEquiv` is the scalar extension of the
inclusion of `range e`. -/
@[simp]
theorem idempotentRangeBaseChangeEquiv_apply (he : IsIdempotentElem e) (x : B ⊗[A] range e) :
    (idempotentRangeBaseChangeEquiv e B he x : B ⊗[A] M) = (range e).subtype.baseChange B x :=
  (rfl)

/-- The forward map of `LinearMap.idempotentRangeBaseChangeEquiv` sends `b ⊗ₜ y` to
`b ⊗ₜ (y : M)`. -/
theorem idempotentRangeBaseChangeEquiv_apply_tmul (he : IsIdempotentElem e) (b : B)
    (y : range e) :
    (idempotentRangeBaseChangeEquiv e B he (b ⊗ₜ[A] y) : B ⊗[A] M) = b ⊗ₜ[A] (y : M) := by
  simp

/-- The inverse map of `LinearMap.idempotentRangeBaseChangeEquiv` is the scalar extension of
`e.rangeRestrict`. -/
@[simp]
theorem idempotentRangeBaseChangeEquiv_symm_apply (he : IsIdempotentElem e)
    (x : range (e.baseChange B)) :
    (idempotentRangeBaseChangeEquiv e B he).symm x = e.rangeRestrict.baseChange B x :=
  (rfl)

end LinearMap

open Module TensorProduct

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M] [Module R M]
  {p q : Submodule R M}

namespace Submodule

/-- The base change of the projection onto `p` along `q` is the identity on `p_A`. -/
@[simp]
theorem baseChange_projectionOnto_baseChange_subtype (h : IsCompl p q) (a : A ⊗[R] p) :
    (p.projectionOnto q h).baseChange A (p.subtype.baseChange A a) = a := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, projectionOnto_comp_subtype,
    LinearMap.baseChange_id, LinearMap.id_apply]

/-- The base change of the projection onto `p` along `q` is zero on `q_A`. -/
@[simp]
theorem baseChange_projectionOnto_baseChange_subtype_eq_zero (h : IsCompl p q) (z : A ⊗[R] q) :
    (p.projectionOnto q h).baseChange A (q.subtype.baseChange A z) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, projectionOnto_comp_subtype_eq_zero,
    LinearMap.baseChange_zero, LinearMap.zero_apply]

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
