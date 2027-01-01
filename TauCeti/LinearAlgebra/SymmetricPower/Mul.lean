/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.LinearAlgebra.SymmetricPower.Semilinear
public import TauCeti.LinearAlgebra.SymmetricPower.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.SumSplit

/-!
# Products of symmetric powers

Transport the graded multiplication of the symmetric algebra along
`SymmetricPower.equivHomogeneous` to Mathlib's permutation quotients. The product
concatenates words and commutes with pairing tensor factors slot by slot.
This lets one transpose multiplication against pairings with invariant tensors.
The graded product uses `DirectSum.gMulLHom` as in `ModuleCat.symmetricPower.mul`,
transported here to the quotient over a commutative semiring.
-/

public noncomputable section

open scoped TensorProduct
open TensorPower

namespace SymmetricPower

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] {a b : ℕ}

variable (R M) in
/-- The product of two symmetric powers, with values in the sum of the degrees. -/
def mul (a b : ℕ) : Sym[R]^a M ⊗[R] Sym[R]^b M →ₗ[R] Sym[R]^(a + b) M :=
  (equivHomogeneous (a + b)).symm.toLinearMap ∘ₗ
    TensorProduct.lift (DirectSum.gMulLHom R
      (fun n ↦ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n)) ∘ₗ
    TensorProduct.map (equivHomogeneous a).toLinearMap (equivHomogeneous b).toLinearMap

/-- The product agrees with multiplication in the symmetric algebra. -/
@[simp]
theorem toSymmetricAlgebra_mul (x : Sym[R]^a M) (y : Sym[R]^b M) :
    toSymmetricAlgebra R M (a + b) (mul R M a b (x ⊗ₜ y)) =
      toSymmetricAlgebra R M a x * toSymmetricAlgebra R M b y := by
  rw [← coe_equivHomogeneous_apply, mul, LinearMap.comp_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  rw [← coe_equivHomogeneous_apply, ← coe_equivHomogeneous_apply (M := M) b]
  simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, LinearEquiv.coe_toLinearMap]

/-- Multiplication concatenates pure symmetric tensors. -/
@[simp]
theorem mul_tprod_tmul_tprod (x : Fin a → M) (y : Fin b → M) :
    mul R M a b ((⨂ₛ[R] i, x i) ⊗ₜ (⨂ₛ[R] i, y i)) = ⨂ₛ[R] i, Fin.append x y i := by
  apply toSymmetricAlgebra_injective
  simp only [toSymmetricAlgebra_mul, toSymmetricAlgebra_tprod, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right]

/-- The empty product is a right identity: `Sym⁰ M` is spanned by it, and `a + 0` is `a`. -/
@[simp]
theorem mul_tmul_tprod_zero (x : Sym[R]^a M) (v : Fin 0 → M) :
    mul R M a 0 (x ⊗ₜ (⨂ₛ[R] i, v i)) = x :=
  toSymmetricAlgebra_injective a <| (toSymmetricAlgebra_mul (b := 0) x _).trans <| by
    rw [toSymmetricAlgebra_tprod, Fin.prod_univ_zero, _root_.mul_one]

/-- The product of tensor classes is the class of their concatenation. -/
@[simp]
theorem mul_mk_tmul_mk (x : ⨂[R]^a M) (y : ⨂[R]^b M) :
    mul R M a b (mk R (Fin a) M x ⊗ₜ mk R (Fin b) M y) =
      mk R (Fin (a + b)) M (mulEquiv (x ⊗ₜ y)) := by
  have h : mul R M a b ∘ₗ TensorProduct.map (mk R (Fin a) M) (mk R (Fin b) M) =
      mk R (Fin (a + b)) M ∘ₗ mulEquiv.toLinearMap := by
    refine TauCeti.PiTensorProduct.ext_tprod_tmul_tprod fun u v ↦ ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
      ← gMul_def, tprod_mul_tprod]
    exact mul_tprod_tmul_tprod u v
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap] using
    LinearMap.congr_fun h (x ⊗ₜ y)

/-- A linear map acts multiplicatively on the symmetric powers. -/
@[simp]
theorem map_mul (f : M →ₗ[R] N) (x : Sym[R]^a M) (y : Sym[R]^b M) :
    map f (mul R M a b (x ⊗ₜ y)) = mul R N a b (map f x ⊗ₜ map f y) := by
  apply toSymmetricAlgebra_injective
  simp only [toSymmetricAlgebra_map, toSymmetricAlgebra_mul, _root_.map_mul]

/-- A semilinear map acts multiplicatively on the symmetric powers. -/
@[simp]
theorem mapₛₗ_mul {R' M' : Type*} [CommSemiring R'] [AddCommMonoid M'] [Module R' M']
    {φ : R →+* R'} (f : M →ₛₗ[φ] M') (x : Sym[R]^a M) (y : Sym[R]^b M) :
    mapₛₗ (a + b) f (mul R M a b (x ⊗ₜ y)) = mul R' M' a b (mapₛₗ a f x ⊗ₜ mapₛₗ b f y) :=
  toSymmetricAlgebra_injective _ <| by simp

/-- Pairing two concatenations slotwise gives the product of the two block pairings. -/
theorem tmulTensorPower_mulEquiv_tmul_mulEquiv
    (x : ⨂[R]^a M) (y : ⨂[R]^b M) (u : ⨂[R]^a N) (v : ⨂[R]^b N) :
    tmulTensorPower R (Fin (a + b)) M N (mulEquiv (x ⊗ₜ y) ⊗ₜ mulEquiv (u ⊗ₜ v)) =
      mul R (M ⊗[R] N) a b
        (tmulTensorPower R (Fin a) M N (x ⊗ₜ u) ⊗ₜ tmulTensorPower R (Fin b) M N (y ⊗ₜ v)) := by
  have h : tmulTensorPower R (Fin (a + b)) M N ∘ₗ
        TensorProduct.map (mulEquiv (n := a) (m := b)).toLinearMap
          (mulEquiv (n := a) (m := b)).toLinearMap =
      mul R (M ⊗[R] N) a b ∘ₗ TensorProduct.map (tmulTensorPower R (Fin a) M N)
        (tmulTensorPower R (Fin b) M N) ∘ₗ
          (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap := by
    apply TensorProduct.ext
    refine TauCeti.PiTensorProduct.ext_tprod_tmul_tprod fun f g ↦ ?_
    refine TauCeti.PiTensorProduct.ext_tprod_tmul_tprod fun p q ↦ ?_
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
      LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.tensorTensorTensorComm_tmul, ← gMul_def,
      tprod_mul_tprod, tmulTensorPower_tprod_tmul_tprod, mul_tprod_tmul_tprod]
    congr 1
    funext i
    cases i using Fin.addCases <;> simp
  simpa only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.tensorTensorTensorComm_tmul] using LinearMap.congr_fun h ((x ⊗ₜ y) ⊗ₜ (u ⊗ₜ v))

/-- On a free line, multiplication identifies the tensor product of two symmetric
powers with the symmetric power in the sum of the degrees. -/
theorem mul_bijective_of_equiv (e : M ≃ₗ[R] R) (a b : ℕ) :
    Function.Bijective (mul R M a b) := by
  let c := (Module.Basis.singleton Unit R).map e.symm
  let B := (c.symmetricPower a).tensorProduct (c.symmetricPower b)
  let _ : Unique (Sym Unit a × Sym Unit b) := uniqueOfSubsingleton (default, default)
  let σ : Sym Unit a × Sym Unit b ≃ Sym Unit (a + b) := Equiv.ofUnique _ _
  have h : mul R M a b = (B.equiv (c.symmetricPower (a + b)) σ).toLinearMap := by
    apply B.ext
    rintro ⟨s, t⟩
    obtain ⟨u, rfl⟩ := Sym.ofFn_surjective s
    obtain ⟨v, rfl⟩ := Sym.ofFn_surjective t
    rw [LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply,
      Subsingleton.elim (σ _) (Sym.ofFn (Fin.append u v))]
    simp only [B, Module.Basis.tensorProduct_apply, Module.Basis.symmetricPower_apply,
      tprodOfSym_ofFn, mul_tprod_tmul_tprod]
    congr 1
    exact (Fin.comp_append c u v).symm
  rw [h, LinearEquiv.coe_toLinearMap]
  exact LinearEquiv.bijective _

end SymmetricPower
