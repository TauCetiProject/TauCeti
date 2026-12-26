/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Base change of the quotient by a submodule over an algebra

Let `B` be an algebra over a commutative ring `R`, not necessarily commutative, and let `N` be a
`B`-submodule of a `B`-module `M`. Let `S` be a commutative `R`-algebra, `C` an `S`-algebra, `M'` a
`C`-module and `e : S ⊗_R M ≃ M'` an `S`-linear isomorphism. If `e` carries the scalar extension of
`N` onto a `C`-submodule `N'` of `M'`, then `S ⊗_R (M ⧸ N) ≃ M' ⧸ N'`.

The rings `B` and `C` only enter through the submodules: `e` need not be compatible with their
actions.

## Main definitions

* `Submodule.baseChangeQuotientEquiv`: the isomorphism `S ⊗_R (M ⧸ N) ≃ M' ⧸ N'`.
-/

public section

open TensorProduct

namespace Submodule

variable {R S B C M M' : Type*} [CommRing R] [CommRing S] [Algebra R S] [Ring B] [Algebra R B]
  [Ring C] [Algebra S C] [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
  [AddCommGroup M'] [Module S M'] [Module C M'] [IsScalarTower S C M']

variable (S) in
/-- The range of `S ⊗ N → S ⊗ M`, for a submodule `N` over an `R`-algebra `B`, is the scalar
extension of `N` as an `R`-submodule. -/
theorem range_lTensor_subtype_restrictScalars (N : Submodule B M) :
    LinearMap.range (AlgebraTensorModule.lTensor S S (N.subtype.restrictScalars R)) =
      (N.restrictScalars R).baseChange S :=
  -- `Submodule.baseChange` is defined as the range of `id ⊗ N.subtype`, and so is the left side:
  -- `N` and `N.restrictScalars R` have the same elements and the same inclusion.
  rfl

variable (N : Submodule B M) (e : S ⊗[R] M ≃ₗ[S] M') {N' : Submodule C M'}

/-- If `e : S ⊗_R M ≃ M'` carries the scalar extension of the `B`-submodule `N` of `M` onto the
`C`-submodule `N'` of `M'`, then `S ⊗_R (M ⧸ N) ≃ M' ⧸ N'`. -/
noncomputable def baseChangeQuotientEquiv
    (h : ((N.restrictScalars R).baseChange S).map e.toLinearMap = N'.restrictScalars S) :
    S ⊗[R] (M ⧸ N) ≃ₗ[S] M' ⧸ N' :=
  (AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (Submodule.Quotient.restrictScalarsEquiv R N).symm).trans <|
    (AlgebraTensorModule.tensorQuotientEquiv S R S (N.restrictScalars R)).trans <|
      (Submodule.Quotient.equiv _ _ e
        (by rw [range_lTensor_subtype_restrictScalars, restrictScalars_self]; exact h)).trans
        (Submodule.Quotient.restrictScalarsEquiv S N')

/-- The isomorphism sends `s ⊗` the class of `x` to the class of `e (s ⊗ x)`. -/
@[simp]
theorem baseChangeQuotientEquiv_tmul_mk
    (h : ((N.restrictScalars R).baseChange S).map e.toLinearMap = N'.restrictScalars S)
    (s : S) (x : M) :
    N.baseChangeQuotientEquiv e h (s ⊗ₜ Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (e (s ⊗ₜ x)) := by
  rw [baseChangeQuotientEquiv, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, Submodule.Quotient.restrictScalarsEquiv_symm_mk,
    LinearEquiv.trans_apply, AlgebraTensorModule.tensorQuotientEquiv_apply_tmul,
    LinearEquiv.trans_apply, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_toLinearMap, Submodule.Quotient.restrictScalarsEquiv_mk]

/-- The inverse sends the class of `y` to the image of `e.symm y` under `S ⊗ M → S ⊗ (M ⧸ N)`. -/
@[simp]
theorem baseChangeQuotientEquiv_symm_mk
    (h : ((N.restrictScalars R).baseChange S).map e.toLinearMap = N'.restrictScalars S) (y : M') :
    (N.baseChangeQuotientEquiv e h).symm (Submodule.Quotient.mk y) =
      (N.mkQ.restrictScalars R).baseChange S (e.symm y) := by
  rw [LinearEquiv.symm_apply_eq]
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [LinearEquiv.symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    rw [LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply, mkQ_apply,
      baseChangeQuotientEquiv_tmul_mk]
  | add z z' hz hz' => rw [map_add, map_add, map_add, Submodule.Quotient.mk_add, hz, hz']

end Submodule
