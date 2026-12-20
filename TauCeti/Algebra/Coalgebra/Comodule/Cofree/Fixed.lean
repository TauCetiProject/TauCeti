/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Functor

/-!
# Coinvariants of cofree comodules over a bialgebra

For a bialgebra `H` over a commutative semiring `R` and an `R`-module `N`, the fixed subcomodule
`TauCeti.Comodule.fixedSubcomodule R H (N ⊗[R] H)` of the cofree right `H`-comodule
`TauCeti.Comodule.cofree R H N` consists of those tensors recovered from their counit contraction by
tensoring with `1 : H`. Sending `n : N` to `n ⊗ 1` therefore gives a canonical `R`-linear
equivalence `N ≃ₗ[R] Comodule.fixedSubcomodule R H (N ⊗[R] H)`.

## Main declarations

* `TauCeti.Comodule.mem_fixedSubcomodule_cofree_iff`: characterization of coinvariant tensors in
  `N ⊗[R] H` via `Coalgebra.counit`.
* `TauCeti.Comodule.cofreeFixedEquiv`: the canonical `R`-linear isomorphism
  `N ≃ₗ[R] Comodule.fixedSubcomodule R H (N ⊗[R] H)` sending `n` to `n ⊗ 1`, with inverse given by
  contracting the `H` factor against `Coalgebra.counit`.
* `TauCeti.ComoduleCat.fixedFunctorObjCofreeIso`: the bundled module isomorphism identifying
  the invariants of a cofree comodule with its coefficient module over a commutative ring.

## References

* M. E. Sweedler, *Hopf Algebras*, W. A. Benjamin, 1969, Chapter 2 and Theorem 4.1.1.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics 82, 1993, Section 1.9.
-/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w

variable (R : Type u) (H : Type v) (N : Type w)
variable [CommSemiring R] [Semiring H] [Bialgebra R H] [AddCommMonoid N] [Module R N]

attribute [local instance] cofree

variable {R H N} in
/-- Membership in the fixed subcomodule of the cofree comodule `N ⊗[R] H`: a tensor is coinvariant
if and only if it is obtained from its counit contraction by tensoring with `1`. -/
theorem mem_fixedSubcomodule_cofree_iff (z : N ⊗[R] H) :
    z ∈ fixedSubcomodule R H (N ⊗[R] H) ↔
      (TensorProduct.rid R N (LinearMap.lTensor N (Coalgebra.counit (R := R)) z)) ⊗ₜ[R] (1 : H) =
        z := by
  rw [mem_fixedSubcomodule]
  constructor
  · intro hz
    have h := congrArg
      (((TensorProduct.rid R N).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := H)).lTensor N).rTensor H) hz
    have hid := LinearMap.congr_fun
      (rTensor_cofreeCounit_comp_cofreeCoact (R := R) (C := H) (M := N)) z
    simpa only [cofreeCounit_def, cofree_coact, ← cofreeCoact_def, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap] using (hid.symm.trans h).symm
  · intro hz
    rw [← hz, cofree_coact_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.assoc_symm_tmul]

/-- The fixed subcomodule of the cofree right `H`-comodule `N ⊗[R] H` is canonically `N`, via
`n ↦ n ⊗ 1`. -/
def cofreeFixedEquiv : N ≃ₗ[R] fixedSubcomodule R H (N ⊗[R] H) where
  toFun n := ⟨n ⊗ₜ[R] (1 : H), (mem_fixedSubcomodule_cofree_iff _).mpr (by simp)⟩
  map_add' n₁ n₂ := Subtype.ext (TensorProduct.add_tmul n₁ n₂ 1)
  map_smul' r n := Subtype.ext (TensorProduct.smul_tmul' r n 1)
  invFun z :=
    TensorProduct.rid R N (LinearMap.lTensor N (Coalgebra.counit (R := R)) (z : N ⊗[R] H))
  left_inv n := by simp
  right_inv z := Subtype.ext ((mem_fixedSubcomodule_cofree_iff z.val).mp z.property)

variable {R H N}

/-- `cofreeFixedEquiv` embeds `n : N` as `n ⊗ 1`. -/
@[simp]
theorem cofreeFixedEquiv_apply (n : N) :
    (cofreeFixedEquiv R H N n : N ⊗[R] H) = n ⊗ₜ[R] (1 : H) := (rfl)

/-- The inverse of `cofreeFixedEquiv` applies the counit to the `H` factor. -/
@[simp]
theorem cofreeFixedEquiv_symm_apply (z : fixedSubcomodule R H (N ⊗[R] H)) :
    (cofreeFixedEquiv R H N).symm z =
      TensorProduct.rid R N (LinearMap.lTensor N (Coalgebra.counit (R := R)) (z : N ⊗[R] H)) :=
  (rfl)

end TauCeti.Comodule

namespace TauCeti.ComoduleCat

universe u v w

variable (R : Type u) [CommRing R] (H : Type v) [Semiring H] [Bialgebra R H]

/-- The invariants of the cofree comodule `N ⊗ H` are `N`, embedded as `n ↦ n ⊗ 1`
(`TauCeti.Comodule.cofreeFixedEquiv`). -/
noncomputable def fixedFunctorObjCofreeIso (N : Type (max v w)) [AddCommGroup N] [Module R N] :
    ModuleCat.of R N ≅ (fixedFunctor R H).obj (cofree R H N) :=
  LinearEquiv.toModuleIso
    (Comodule.cofreeFixedEquiv R H N : N ≃ₗ[R] (fixedFunctor R H).obj (cofree R H N))

/-- The identification of the invariants of a cofree comodule sends `n` to `n ⊗ 1`. -/
@[simp]
theorem coe_fixedFunctorObjCofreeIso_hom_apply (N : Type (max v w)) [AddCommGroup N]
    [Module R N] (n : N) :
    Subtype.val ((fixedFunctorObjCofreeIso R H N).hom.hom n) = n ⊗ₜ[R] (1 : H) :=
  -- The isomorphism is `ModuleCat.ofHom` of `cofreeFixedEquiv` by definition.
  Comodule.cofreeFixedEquiv_apply n

/-- The inverse identification applies the counit to the last factor. -/
@[simp]
theorem fixedFunctorObjCofreeIso_inv_apply (N : Type (max v w)) [AddCommGroup N]
    [Module R N] (z : (fixedFunctor R H).obj (cofree R H N)) :
    (fixedFunctorObjCofreeIso R H N).inv.hom z =
      TensorProduct.rid R N (LinearMap.lTensor N (Coalgebra.counit (R := R))
        (z.val : N ⊗[R] H)) :=
  Comodule.cofreeFixedEquiv_symm_apply z

end TauCeti.ComoduleCat

namespace TauCeti.Comodule.Hom

open TauCeti TauCeti.Comodule

open scoped TensorProduct

variable {R H P N : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
variable [AddCommMonoid P] [Module R P] [Comodule R H P] [AddCommMonoid N] [Module R N]

/-- On a fixed vector the cofree lift tensors the image with the unit. -/
theorem cofreeLift_apply_of_mem_fixedSubcomodule (g : P →ₗ[R] N) {m : P}
    (hm : m ∈ fixedSubcomodule R H P) :
    Hom.cofreeLift (C := H) g m = g m ⊗ₜ[R] (1 : H) := by
  rw [Hom.cofreeLift_apply, Comodule.mem_fixedSubcomodule.mp hm, LinearMap.rTensor_tmul]

end TauCeti.Comodule.Hom
