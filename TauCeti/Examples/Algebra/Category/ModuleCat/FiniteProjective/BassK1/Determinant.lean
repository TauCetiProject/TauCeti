/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.BassK1.Determinant

/-!
# The determinant of the transfer along a projection `k × l → k`

For commutative rings `k` and `l`, the projection `k × l → k` makes `k` a finitely generated
projective module over `k × l`, which is not free if `k` and `l` are nontrivial: it has rank `1` on
`Spec k` and rank `0` on `Spec l`. The norm of `x : k` is `(x, 1)`, so the transfer
`f_* : K₁(k) → K₁(k × l)` satisfies `det (f_* x) = (det x, 1)`. Mathlib's norm
`Algebra.norm (k × l)` is defined through bases and is the constant `1` for a module without a
finite basis, so it does not compute this determinant.
-/

public section

namespace TauCeti

universe u

variable (k l : Type u) [CommRing k] [CommRing l]

/-- `k` as an algebra over `k × l` through the first projection. -/
local instance algebraProdFst : Algebra (k × l) k := (RingHom.fst k l).toAlgebra

/-- The inclusion `x ↦ (x, 0)` of the module `k` over `k × l` as a direct summand of `k × l`. -/
private def inlProd : k →ₗ[k × l] k × l where
  toFun x := (x, 0)
  map_add' x y := by simp
  map_smul' r x := by ext <;> simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

private theorem algebraLinearMap_comp_inlProd :
    Algebra.linearMap (k × l) k ∘ₗ inlProd k l = LinearMap.id := by
  ext x
  simp [inlProd, RingHom.algebraMap_toAlgebra]

local instance finite_prod_fst : Module.Finite (k × l) k :=
  .of_surjective (Algebra.linearMap (k × l) k) Prod.fst_surjective

local instance projective_prod_fst : Module.Projective (k × l) k :=
  .of_split (inlProd k l) (Algebra.linearMap (k × l) k) (algebraLinearMap_comp_inlProd k l)

/-- The norm of `x : k` for the projection `k × l → k` is `(x, 1)`. -/
theorem projectiveNorm_fst (x : k) : Algebra.projectiveNorm (k × l) x = (x, 1) := by
  rw [Algebra.projectiveNorm_apply,
    LinearMap.projectiveDet_eq_det_of_comp_eq_id _ _ (algebraLinearMap_comp_inlProd k l),
    LinearMap.det_ring]
  ext <;> simp [inlProd, RingHom.algebraMap_toAlgebra]

/-- **The determinant of the transfer along `k × l → k`** is `(det x, 1)`. -/
theorem det_algebraicK1Transfer_fst (x : AlgebraicK1 k) :
    (AlgebraicK1.det (k × l) ((algebraMap (k × l) k).algebraicK1Transfer
      (finite_op_algebraMap_iff.2 inferInstance) (projective_op_algebraMap_iff.2 inferInstance) x) :
        k × l) = ((AlgebraicK1.det k x : k), 1) := by
  rw [RingHom.det_algebraicK1Transfer, Units.coe_map]
  exact projectiveNorm_fst k l _

end TauCeti
