/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Complex

/-!
# Hochschild cochains with the coefficients last

Let `H` be a bialgebra over a commutative ring `R` and `M` a right `H`-comodule. The Hochschild
cochains of `M` are `M ⊗ H ⊗ ⋯ ⊗ H`, with the coefficient module first. Functions on the
powers of an affine group scheme with values in `M` are more often written with the
coefficients last, as `(H ⊗ ⋯ ⊗ H) ⊗ M`. This file moves the coefficients to the last place
without changing the order of the factors `H`, and computes the Hochschild cofaces and
differential in these coordinates.

The cochains with the coefficients last are `M` in degree zero and `(H ⊗ ⋯ ⊗ H) ⊗ M`, with
`n + 1` factors `H`, in degree `n + 1`. The tensor power `H ⊗ ⋯ ⊗ H` with `n + 1` factors is
the module of Hochschild `n`-cochains of `H`, so that adding a factor `H` on the right raises
the degree by one. The tensor permutation sends `m ⊗ h₁ ⊗ ⋯ ⊗ hₙ` to `(h₁ ⊗ ⋯ ⊗ hₙ) ⊗ m`. No
factor `R` is introduced in degree zero, so that `R`, `H` and `M` lie in the same universes as
for the Hochschild complex. As the tensor powers of `H` are modules of cochains, `H` is taken to
be a ring: a bialgebra over the commutative ring `R` always has a negation.

In the coefficient-last coordinates only the coface `0` involves the coaction of `M`: it sends
`(h₁ ⊗ ⋯ ⊗ hₙ) ⊗ m` to the sum of the `(m₁ ⊗ h₁ ⊗ ⋯ ⊗ hₙ) ⊗ m₀`, where the coaction of `m` is
the sum of the `m₀ ⊗ m₁`. In a positive degree the coface `j + 1` is the coface `j` of the
regular comodule `H`, tensored with `M`. The cofaces keep their numbering, so the alternating
sum has the same signs and the tensor permutation is an isomorphism of cochain complexes. No
flatness or finiteness is assumed.

## Main declarations

* `TauCeti.Comodule.hochschildCoefficientLastCochains`: the cochains with the coefficients
  last.
* `TauCeti.Comodule.hochschildCoefficientLastEquiv`: the tensor permutation, in each degree.
* `TauCeti.Comodule.hochschildCoefficientLastCoface`: the cofaces with the coefficients last.
* `TauCeti.Comodule.hochschildCoefficientLastEquiv_comp_hochschildCoface`: the tensor
  permutation commutes with every coface.
* `TauCeti.Comodule.hochschildCoefficientLastDifferential`: the alternating sum of the
  cofaces with the coefficients last.
* `TauCeti.Comodule.hochschildCoefficientLastDifferential_succ_tmul`: in a positive degree
  this differential is the coface `0` minus the differential of the regular comodule `H`,
  tensored with `M`.
* `TauCeti.Comodule.hochschildCoefficientLastComplex`: the Hochschild complex with the
  coefficients last.
* `TauCeti.Comodule.hochschildComplexIsoCoefficientLast`: the tensor permutation as an
  isomorphism of cochain complexes.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, Part I, §§4.14–4.16.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.Comodule

universe u v w

variable (R : Type u) (H : Type v) (M : Type (max v w))
variable [CommRing R] [AddCommGroup M] [Module R M]

section Cochains

variable [AddCommGroup H] [Module R H]

/-- The module of Hochschild `n`-cochains of `M` with the coefficients last: `M` in degree
zero, and `(H ⊗ ⋯ ⊗ H) ⊗ M` with `n + 1` factors `H` in degree `n + 1`. The tensor power
`H ⊗ ⋯ ⊗ H` with `n + 1` factors is the module of Hochschild `n`-cochains of `H`. -/
-- Exposed and reducible so that the cochains unfold to `M` and to a tensor product with `M`
-- in the types of the tensor permutation and of the cofaces. The universe of the tensor
-- powers is given explicitly: the expected type does not determine it.
@[expose, reducible] noncomputable def hochschildCoefficientLastCochains :
    ℕ → ModuleCat.{max v w} R
  | 0 => ModuleCat.of R M
  | n + 1 => ModuleCat.of R (hochschildCochains.{u, v, v} R H H n ⊗[R] M)

/-- The Hochschild cochains of degree zero with the coefficients last are the coefficient
module. -/
theorem hochschildCoefficientLastCochains_zero :
    hochschildCoefficientLastCochains R H M 0 = ModuleCat.of R M :=
  (rfl)

/-- The Hochschild cochains of degree `n + 1` with the coefficients last are the tensor power
of `H` with `n + 1` factors, tensored with `M`. -/
theorem hochschildCoefficientLastCochains_succ (n : ℕ) :
    hochschildCoefficientLastCochains R H M (n + 1) =
      ModuleCat.of R (hochschildCochains R H H n ⊗[R] M) :=
  (rfl)

/-- The tensor permutation moving the coefficients of a Hochschild cochain to the last place.
It sends `m ⊗ h₁ ⊗ ⋯ ⊗ hₙ` to `(h₁ ⊗ ⋯ ⊗ hₙ) ⊗ m`, keeping the factors `H` in their order,
and is the identity of `M` in degree zero. -/
noncomputable def hochschildCoefficientLastEquiv :
    ∀ n, hochschildCochains R H M n ≃ₗ[R] hochschildCoefficientLastCochains R H M n
  | 0 => LinearEquiv.refl R M
  | 1 => TensorProduct.comm R M H
  | n + 2 => (hochschildCoefficientLastEquiv (n + 1)).rTensor H ≪≫ₗ
      TensorProduct.rightComm R (hochschildCochains.{u, v, v} R H H n) M H

/-- In degree zero the tensor permutation is the identity of `M`. -/
@[simp]
theorem hochschildCoefficientLastEquiv_zero_apply (m : M) :
    hochschildCoefficientLastEquiv R H M 0 m = m :=
  (rfl)

/-- In degree zero the inverse of the tensor permutation is the identity of `M`. -/
@[simp]
theorem hochschildCoefficientLastEquiv_zero_symm_apply (m : M) :
    (hochschildCoefficientLastEquiv R H M 0).symm m = m :=
  (rfl)

/-- In degree one the tensor permutation is the exchange of `M` with the factor `H`. -/
theorem hochschildCoefficientLastEquiv_one :
    hochschildCoefficientLastEquiv R H M 1 = TensorProduct.comm R M H :=
  (rfl)

/-- In degree one the tensor permutation sends `m ⊗ h` to `h ⊗ m`. -/
@[simp]
theorem hochschildCoefficientLastEquiv_one_tmul (m : M) (h : H) :
    hochschildCoefficientLastEquiv R H M 1 (m ⊗ₜ[R] h) = h ⊗ₜ[R] m :=
  (rfl)

/-- In degree one the inverse of the tensor permutation sends `h ⊗ m` to `m ⊗ h`. -/
@[simp]
theorem hochschildCoefficientLastEquiv_one_symm_tmul (h : H) (m : M) :
    (hochschildCoefficientLastEquiv R H M 1).symm (h ⊗ₜ[R] m) = m ⊗ₜ[R] h :=
  (rfl)

/-- The tensor permutation in a degree at least two is the tensor permutation one degree
lower on the factors before the last `H`, followed by the exchange of `M` with that last
factor. -/
theorem hochschildCoefficientLastEquiv_succ_succ (n : ℕ) :
    hochschildCoefficientLastEquiv R H M (n + 2) =
      (hochschildCoefficientLastEquiv R H M (n + 1)).rTensor H ≪≫ₗ
        TensorProduct.rightComm R (hochschildCochains R H H n) M H :=
  (rfl)

/-- The tensor permutation of `x ⊗ h` moves the coefficients of `x` to the last place and
then past `h`. -/
@[simp]
theorem hochschildCoefficientLastEquiv_succ_succ_tmul (n : ℕ)
    (x : hochschildCochains R H M (n + 1)) (h : H) :
    hochschildCoefficientLastEquiv R H M (n + 2) (x ⊗ₜ[R] h) =
      TensorProduct.rightComm R (hochschildCochains R H H n) M H
        (hochschildCoefficientLastEquiv R H M (n + 1) x ⊗ₜ[R] h) :=
  (rfl)

/-- The inverse of the tensor permutation sends `(t ⊗ h) ⊗ m` to the inverse image of
`t ⊗ m` one degree lower, tensored with `h`. -/
@[simp]
theorem hochschildCoefficientLastEquiv_succ_succ_symm_tmul (n : ℕ)
    (t : hochschildCochains R H H n) (h : H) (m : M) :
    (hochschildCoefficientLastEquiv R H M (n + 2)).symm ((t ⊗ₜ[R] h) ⊗ₜ[R] m) =
      (hochschildCoefficientLastEquiv R H M (n + 1)).symm (t ⊗ₜ[R] m) ⊗ₜ[R] h :=
  (rfl)

end Cochains

variable [Ring H] [Bialgebra R H] [Comodule R H M]

/-- The cofaces of the Hochschild cochains with the coefficients last. The coface `0` applies
the coaction of `M` and places the resulting factor `H` before the first factor `H`: out of
degree zero it sends `m` to the sum of the `m₁ ⊗ m₀`, and out of degree `n + 1` it sends
`t ⊗ m` to the sum of the `t' ⊗ m₀`, where the coaction of `m` is the sum of the `m₀ ⊗ m₁` and
`t'` is `m₁ ⊗ t`, rearranged by the inverse of the tensor permutation of `H`. The last coface
out of degree zero sends `m` to `1 ⊗ m`. The coface `j + 1` out of degree `n + 1` is the coface
`j` of the regular comodule `H`, tensored with `M`: it applies the comultiplication to one of
the factors `H`, or appends the unit of `H` after the last one. -/
noncomputable def hochschildCoefficientLastCoface : ∀ n, Fin (n + 2) →
    (hochschildCoefficientLastCochains R H M n →ₗ[R]
      hochschildCoefficientLastCochains R H M (n + 1))
  | 0, i => Fin.lastCases (TensorProduct.mk R H M 1)
      (fun _ ↦ (TensorProduct.comm R M H).toLinearMap ∘ₗ coact (R := R) (C := H) (M := M)) i
  | n + 1, i => Fin.cases
      ((hochschildCoefficientLastEquiv.{u, v, v} R H H (n + 1)).symm.toLinearMap.rTensor M ∘ₗ
        (TensorProduct.assoc R (hochschildCochains.{u, v, v} R H H n) H M).symm.toLinearMap ∘ₗ
        ((TensorProduct.comm R M H).toLinearMap ∘ₗ coact (R := R) (C := H) (M := M)).lTensor
          (hochschildCochains.{u, v, v} R H H n))
      (fun j ↦ (hochschildCoface.{u, v, v} R H H n j).rTensor M) i

/-- Out of degree zero, the coface with the coefficients last other than the last is the
coaction of `M` followed by the exchange of the two factors. -/
theorem hochschildCoefficientLastCoface_zero_castSucc (i : Fin 1) :
    hochschildCoefficientLastCoface R H M 0 i.castSucc =
      (TensorProduct.comm R M H).toLinearMap ∘ₗ coact (R := R) (C := H) (M := M) := by
  rw [hochschildCoefficientLastCoface, Fin.lastCases_castSucc]

/-- Out of degree zero, the last coface with the coefficients last sends `m` to `1 ⊗ m`. -/
@[simp]
theorem hochschildCoefficientLastCoface_zero_last_apply (m : M) :
    hochschildCoefficientLastCoface R H M 0 (Fin.last 1) m = (1 : H) ⊗ₜ[R] m := by
  rw [hochschildCoefficientLastCoface, Fin.lastCases_last, TensorProduct.mk_apply]

/-- Out of a positive degree, the coface `0` with the coefficients last applies the coaction
of `M` and places the resulting factor `H` before the first one. -/
theorem hochschildCoefficientLastCoface_succ_zero (n : ℕ) :
    hochschildCoefficientLastCoface R H M (n + 1) 0 =
      (hochschildCoefficientLastEquiv R H H (n + 1)).symm.toLinearMap.rTensor M ∘ₗ
        (TensorProduct.assoc R (hochschildCochains R H H n) H M).symm.toLinearMap ∘ₗ
        ((TensorProduct.comm R M H).toLinearMap ∘ₗ coact (R := R) (C := H) (M := M)).lTensor
          (hochschildCochains R H H n) :=
  (rfl)

/-- Out of a positive degree, the coface `0` with the coefficients last, on a pure tensor. -/
theorem hochschildCoefficientLastCoface_succ_zero_tmul (n : ℕ)
    (t : hochschildCochains R H H n) (m : M) :
    hochschildCoefficientLastCoface R H M (n + 1) 0 (t ⊗ₜ[R] m) =
      (hochschildCoefficientLastEquiv R H H (n + 1)).symm.toLinearMap.rTensor M
        ((TensorProduct.assoc R (hochschildCochains R H H n) H M).symm
          (t ⊗ₜ[R] TensorProduct.comm R M H (coact (R := R) (C := H) (M := M) m))) :=
  (rfl)

/-- Out of a positive degree, the coface `j + 1` with the coefficients last is the coface `j`
of the regular comodule `H`, tensored with `M`. -/
theorem hochschildCoefficientLastCoface_succ_succ (n : ℕ) (j : Fin (n + 2)) :
    hochschildCoefficientLastCoface R H M (n + 1) j.succ =
      (hochschildCoface R H H n j).rTensor M :=
  (rfl)

/-- Out of a positive degree, the last coface with the coefficients last appends the unit of
`H` after the last factor `H`. -/
@[simp]
theorem hochschildCoefficientLastCoface_succ_last_tmul (n : ℕ)
    (t : hochschildCochains R H H n) (m : M) :
    hochschildCoefficientLastCoface R H M (n + 1) (Fin.last (n + 2)) (t ⊗ₜ[R] m) =
      (t ⊗ₜ[R] (1 : H)) ⊗ₜ[R] m := by
  rw [← Fin.succ_last, hochschildCoefficientLastCoface_succ_succ, LinearMap.rTensor_tmul,
    hochschildCoface_last_apply]

/-! ### The tensor permutation commutes with the cofaces -/

-- In the proofs below the lemmas about cochains are rewritten one at a time: `simp` does not
-- find them, because it unfolds the cochain modules to tensor products before it looks the
-- lemmas up.

/-- The last coface, which appends the unit of `H`, commutes with the inverse of the tensor
permutation. -/
private theorem hochschildCoface_last_comp_symm (n : ℕ) :
    hochschildCoface R H M (n + 1) (Fin.last (n + 2)) ∘ₗ
        (hochschildCoefficientLastEquiv R H M (n + 1)).symm.toLinearMap =
      (hochschildCoefficientLastEquiv R H M (n + 2)).symm.toLinearMap ∘ₗ
        (hochschildCoface R H H n (Fin.last (n + 1))).rTensor M := by
  refine TensorProduct.ext' fun t m ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul]
  rw [hochschildCoface_last_apply, hochschildCoface_last_apply,
    hochschildCoefficientLastEquiv_succ_succ_symm_tmul]

omit [Comodule R H M] in
/-- The comultiplication of the only factor `H` commutes with the inverse of the tensor
permutation. -/
private theorem cofreeCoact_comp_symm_one :
    cofreeCoact R H M ∘ₗ (hochschildCoefficientLastEquiv R H M 1).symm.toLinearMap =
      (hochschildCoefficientLastEquiv R H M 2).symm.toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) (A := H)).rTensor M := by
  refine TensorProduct.ext' fun h m ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul]
  rw [hochschildCoefficientLastEquiv_one_symm_tmul, cofreeCoact_tmul]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.assoc_symm_tmul, hochschildCoefficientLastEquiv_succ_succ_symm_tmul,
      hochschildCoefficientLastEquiv_one_symm_tmul]
  | add y z hy hz => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hz]

omit [Comodule R H M] in
/-- The comultiplication of the last of several factors `H` commutes with the inverse of the
tensor permutation. -/
private theorem cofreeCoact_comp_symm_succ (n : ℕ) :
    cofreeCoact R H (hochschildCochains R H M (n + 1)) ∘ₗ
        (hochschildCoefficientLastEquiv R H M (n + 2)).symm.toLinearMap =
      (hochschildCoefficientLastEquiv R H M (n + 3)).symm.toLinearMap ∘ₗ
        (cofreeCoact R H (hochschildCochains R H H n)).rTensor M := by
  refine TensorProduct.ext_threefold fun t h m ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul]
  rw [hochschildCoefficientLastEquiv_succ_succ_symm_tmul, cofreeCoact_tmul, cofreeCoact_tmul]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
      hochschildCoefficientLastEquiv_succ_succ_symm_tmul,
      hochschildCoefficientLastEquiv_succ_succ_symm_tmul]
  | add y z hy hz => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hz]

/-- Out of a positive degree, the cofaces other than the coface `0` commute with the inverse
of the tensor permutation: with the coefficients last, the coface `j + 1` is the coface `j` of
the regular comodule `H` tensored with `M`. -/
private theorem hochschildCoface_succ_comp_symm :
    ∀ (n : ℕ) (j : Fin (n + 2)),
      hochschildCoface R H M (n + 1) j.succ ∘ₗ
          (hochschildCoefficientLastEquiv R H M (n + 1)).symm.toLinearMap =
        (hochschildCoefficientLastEquiv R H M (n + 2)).symm.toLinearMap ∘ₗ
          (hochschildCoface R H H n j).rTensor M := by
  intro n
  induction n with
  | zero =>
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last]
      exact hochschildCoface_last_comp_symm R H M 0
    | cast j =>
      -- The coface `1` is the comultiplication of the only factor `H`, which is the coface
      -- `0` of the regular comodule `H`.
      rw [Subsingleton.elim j (Fin.last 0), Fin.succ_castSucc, Fin.succ_last,
        hochschildCoface_succ_castSucc_last, hochschildCoface_zero_castSucc, instSelf_coact]
      exact cofreeCoact_comp_symm_one R H M
  | succ n ih =>
    intro j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last]
      exact hochschildCoface_last_comp_symm R H M (n + 1)
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        -- The second to last coface is the comultiplication of the last factor `H`.
        rw [Fin.succ_castSucc, Fin.succ_last, hochschildCoface_succ_castSucc_last,
          hochschildCoface_succ_castSucc_last]
        exact cofreeCoact_comp_symm_succ R H M n
      | cast j =>
        -- The earlier cofaces are the cofaces one degree lower, tensored with `H`.
        have key (t : hochschildCochains R H H n) (m : M) :=
          congr($(ih j.castSucc) (t ⊗ₜ[R] m))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.rTensor_tmul] at key
        rw [Fin.succ_castSucc, Fin.succ_castSucc, hochschildCoface_succ_castSucc_castSucc,
          hochschildCoface_succ_castSucc_castSucc, ← Fin.succ_castSucc]
        refine TensorProduct.ext_threefold fun t h m ↦ ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul]
        rw [hochschildCoefficientLastEquiv_succ_succ_symm_tmul, LinearMap.rTensor_tmul, key,
          hochschildCoefficientLastEquiv_succ_succ_symm_tmul]

/-- Out of a positive degree, the coface `0` commutes with the inverse of the tensor
permutation. -/
private theorem hochschildCoface_zero_comp_symm :
    ∀ n : ℕ,
      hochschildCoface R H M (n + 1) 0 ∘ₗ
          (hochschildCoefficientLastEquiv R H M (n + 1)).symm.toLinearMap =
        (hochschildCoefficientLastEquiv R H M (n + 2)).symm.toLinearMap ∘ₗ
          hochschildCoefficientLastCoface R H M (n + 1) 0
  | 0 => by
    -- Out of degree one the coface `0` is the coaction of `M`, tensored with `H`.
    have h0 : hochschildCoface R H M 1 0 = (coact (R := R) (C := H) (M := M)).rTensor H :=
      (hochschildCoface_succ_castSucc_castSucc R H M 0 0).trans
        (congrArg _ (hochschildCoface_zero_castSucc R H M 0))
    refine TensorProduct.ext' fun h m ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hochschildCoefficientLastEquiv_one_symm_tmul, h0, LinearMap.rTensor_tmul,
      hochschildCoefficientLastCoface_succ_zero_tmul]
    induction coact (R := R) (C := H) (M := M) m using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
        LinearEquiv.coe_toLinearMap]
      rw [hochschildCoefficientLastEquiv_one_symm_tmul,
        hochschildCoefficientLastEquiv_succ_succ_symm_tmul,
        hochschildCoefficientLastEquiv_one_symm_tmul]
    | add y z hy hz => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hz]
  | n + 1 => by
    -- Out of a higher degree the coface `0` is the coface `0` one degree lower, tensored
    -- with `H`.
    have h0 : hochschildCoface R H M (n + 2) 0 =
        (hochschildCoface R H M (n + 1) 0).rTensor H :=
      hochschildCoface_succ_castSucc_castSucc R H M (n + 1) 0
    have key (t : hochschildCochains R H H n) (m : M) :=
      congr($(hochschildCoface_zero_comp_symm n) (t ⊗ₜ[R] m))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at key
    refine TensorProduct.ext_threefold fun t h m ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hochschildCoefficientLastEquiv_succ_succ_symm_tmul, h0, LinearMap.rTensor_tmul, key,
      hochschildCoefficientLastCoface_succ_zero_tmul,
      hochschildCoefficientLastCoface_succ_zero_tmul]
    induction coact (R := R) (C := H) (M := M) m using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
        LinearEquiv.coe_toLinearMap]
      rw [hochschildCoefficientLastEquiv_succ_succ_symm_tmul R H H,
        hochschildCoefficientLastEquiv_succ_succ_symm_tmul R H M]
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hz]

/-- The tensor permutation commutes with the cofaces: it carries each Hochschild coface to
the coface with the coefficients last of the same index. -/
theorem hochschildCoefficientLastEquiv_comp_hochschildCoface (n : ℕ) (i : Fin (n + 2)) :
    (hochschildCoefficientLastEquiv R H M (n + 1)).toLinearMap ∘ₗ hochschildCoface R H M n i =
      hochschildCoefficientLastCoface R H M n i ∘ₗ
        (hochschildCoefficientLastEquiv R H M n).toLinearMap := by
  cases n with
  | zero =>
    -- Out of degree zero the two cofaces are the coaction of `M` and the map appending the
    -- unit of `H`, and the tensor permutation exchanges the two factors.
    refine LinearMap.ext fun m ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    induction i using Fin.lastCases with
    | last =>
      rw [hochschildCoface_last_apply, hochschildCoefficientLastEquiv_one_tmul,
        hochschildCoefficientLastEquiv_zero_apply,
        hochschildCoefficientLastCoface_zero_last_apply]
    | cast i =>
      rw [hochschildCoface_zero_castSucc, hochschildCoefficientLastEquiv_one,
        hochschildCoefficientLastEquiv_zero_apply,
        hochschildCoefficientLastCoface_zero_castSucc, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
  | succ n =>
    have key : hochschildCoface R H M (n + 1) i ∘ₗ
          (hochschildCoefficientLastEquiv R H M (n + 1)).symm.toLinearMap =
        (hochschildCoefficientLastEquiv R H M (n + 2)).symm.toLinearMap ∘ₗ
          hochschildCoefficientLastCoface R H M (n + 1) i := by
      induction i using Fin.cases with
      | zero => exact hochschildCoface_zero_comp_symm R H M n
      | succ j => exact hochschildCoface_succ_comp_symm R H M n j
    exact (LinearEquiv.eq_toLinearMap_symm_comp _ _).mp
      ((LinearEquiv.comp_toLinearMap_symm_eq _ _).mp key)

/-- The tensor permutation of a coface of a cochain is the coface with the coefficients last
of its tensor permutation. -/
@[simp]
theorem hochschildCoefficientLastEquiv_hochschildCoface (n : ℕ) (i : Fin (n + 2))
    (x : hochschildCochains R H M n) :
    hochschildCoefficientLastEquiv R H M (n + 1) (hochschildCoface R H M n i x) =
      hochschildCoefficientLastCoface R H M n i (hochschildCoefficientLastEquiv R H M n x) :=
  congr($(hochschildCoefficientLastEquiv_comp_hochschildCoface R H M n i) x)

/-! ### The differential and the complex -/

/-- The Hochschild differential with the coefficients last: the alternating sum of the
`n + 2` cofaces with the coefficients last. -/
noncomputable def hochschildCoefficientLastDifferential (n : ℕ) :
    hochschildCoefficientLastCochains R H M n →ₗ[R]
      hochschildCoefficientLastCochains R H M (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildCoefficientLastCoface R H M n i

/-- The Hochschild differential with the coefficients last of a cochain is the alternating
sum of its cofaces. -/
theorem hochschildCoefficientLastDifferential_apply (n : ℕ)
    (z : hochschildCoefficientLastCochains R H M n) :
    hochschildCoefficientLastDifferential R H M n z =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildCoefficientLastCoface R H M n i z := by
  rw [hochschildCoefficientLastDifferential, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ LinearMap.smul_apply _ _ _

/-- With the coefficients last, the Hochschild differential of `M` out of a positive degree
is the coface `0` minus the Hochschild differential of the regular comodule `H`, tensored
with `M`. -/
theorem hochschildCoefficientLastDifferential_succ_tmul (n : ℕ)
    (t : hochschildCochains R H H n) (m : M) :
    hochschildCoefficientLastDifferential R H M (n + 1) (t ⊗ₜ[R] m) =
      hochschildCoefficientLastCoface R H M (n + 1) 0 (t ⊗ₜ[R] m) -
        hochschildDifferential R H H n t ⊗ₜ[R] m := by
  rw [hochschildCoefficientLastDifferential_apply, hochschildDifferential_apply,
    Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
    neg_smul, Finset.sum_neg_distrib, hochschildCoefficientLastCoface_succ_succ,
    LinearMap.rTensor_tmul, TensorProduct.sum_tmul, TensorProduct.smul_tmul', sub_eq_add_neg]

/-- The tensor permutation commutes with the Hochschild differentials. -/
theorem hochschildCoefficientLastEquiv_comp_hochschildDifferential (n : ℕ) :
    (hochschildCoefficientLastEquiv R H M (n + 1)).toLinearMap ∘ₗ hochschildDifferential R H M n =
      hochschildCoefficientLastDifferential R H M n ∘ₗ
        (hochschildCoefficientLastEquiv R H M n).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hochschildDifferential_apply, map_sum, hochschildCoefficientLastDifferential_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_zsmul, hochschildCoefficientLastEquiv_hochschildCoface]

/-- The tensor permutation of the Hochschild differential of a cochain is the differential
with the coefficients last of its tensor permutation. -/
@[simp]
theorem hochschildCoefficientLastEquiv_hochschildDifferential (n : ℕ)
    (x : hochschildCochains R H M n) :
    hochschildCoefficientLastEquiv R H M (n + 1) (hochschildDifferential R H M n x) =
      hochschildCoefficientLastDifferential R H M n (hochschildCoefficientLastEquiv R H M n x) :=
  congr($(hochschildCoefficientLastEquiv_comp_hochschildDifferential R H M n) x)

/-- The Hochschild differential with the coefficients last squares to zero. -/
@[simp]
theorem hochschildCoefficientLastDifferential_comp_hochschildCoefficientLastDifferential
    (n : ℕ) :
    hochschildCoefficientLastDifferential R H M (n + 1) ∘ₗ
      hochschildCoefficientLastDifferential R H M n = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := (hochschildCoefficientLastEquiv R H M n).surjective z
  rw [LinearMap.comp_apply, ← hochschildCoefficientLastEquiv_hochschildDifferential,
    ← hochschildCoefficientLastEquiv_hochschildDifferential, ← LinearMap.comp_apply,
    hochschildDifferential_comp_hochschildDifferential, LinearMap.zero_apply, map_zero,
    LinearMap.zero_apply]

/-- With the coefficients last, the Hochschild differential in degree zero sends `m` to the
sum of the `m₁ ⊗ m₀` minus `1 ⊗ m`, where the coaction of `m` is the sum of the `m₀ ⊗ m₁`. -/
theorem hochschildCoefficientLastDifferential_zero_apply (m : M) :
    hochschildCoefficientLastDifferential R H M 0 m =
      TensorProduct.comm R M H (coact (R := R) (C := H) (M := M) m) - (1 : H) ⊗ₜ[R] m := by
  rw [hochschildCoefficientLastDifferential_apply, Fin.sum_univ_castSucc, Fin.sum_univ_one,
    hochschildCoefficientLastCoface_zero_castSucc,
    hochschildCoefficientLastCoface_zero_last_apply]
  simp [sub_eq_add_neg]

/-- With the coefficients last, the Hochschild differential in degree zero sends a vector `m`
of weight `g`, one with coaction `m ↦ m ⊗ g`, to `(g - 1) ⊗ m`. -/
theorem hochschildCoefficientLastDifferential_zero_apply_of_coact_eq_tmul {m : M} {g : H}
    (h : coact (R := R) (C := H) (M := M) m = m ⊗ₜ[R] g) :
    hochschildCoefficientLastDifferential R H M 0 m = (g - 1) ⊗ₜ[R] m := by
  rw [hochschildCoefficientLastDifferential_zero_apply, h, TensorProduct.comm_tmul,
    ← TensorProduct.sub_tmul]

/-- The Hochschild complex of a comodule `M` with the coefficients last: its term of degree
zero is `M`, its term of degree `n + 1` is `(H ⊗ ⋯ ⊗ H) ⊗ M` with `n + 1` factors `H`, and its
differential is the alternating sum of the cofaces with the coefficients last. -/
-- Exposed so that its terms unfold to the cochain modules in the statements below.
@[expose] noncomputable def hochschildCoefficientLastComplex :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  -- The universe of the cochains is given explicitly: the expected type determines it only
  -- up to `max v`.
  CochainComplex.of (hochschildCoefficientLastCochains.{u, v, w} R H M)
    (fun n ↦ ModuleCat.ofHom (hochschildCoefficientLastDifferential R H M n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp,
        hochschildCoefficientLastDifferential_comp_hochschildCoefficientLastDifferential,
        ModuleCat.ofHom_zero]

/-- The term of degree `n` of the Hochschild complex with the coefficients last. -/
@[simp]
theorem hochschildCoefficientLastComplex_X (n : ℕ) :
    (hochschildCoefficientLastComplex R H M).X n = hochschildCoefficientLastCochains R H M n :=
  (rfl)

/-- The differential of the Hochschild complex with the coefficients last is the Hochschild
differential with the coefficients last. -/
@[simp]
theorem hochschildCoefficientLastComplex_d (n : ℕ) :
    (hochschildCoefficientLastComplex R H M).d n (n + 1) =
      ModuleCat.ofHom (hochschildCoefficientLastDifferential R H M n) := by
  simp [hochschildCoefficientLastComplex]

/-- The tensor permutation is an isomorphism from the Hochschild complex of `M` onto the
Hochschild complex with the coefficients last. -/
noncomputable def hochschildComplexIsoCoefficientLast :
    hochschildComplex R H M ≅ hochschildCoefficientLastComplex R H M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (hochschildCoefficientLastEquiv R H M n).toModuleIso) fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [hochschildComplex_d, hochschildCoefficientLastComplex_d]
      exact ModuleCat.hom_ext
        (hochschildCoefficientLastEquiv_comp_hochschildDifferential R H M i).symm

/-- In each degree the isomorphism of complexes is the tensor permutation. -/
@[simp]
theorem hochschildComplexIsoCoefficientLast_hom_f (n : ℕ) :
    (hochschildComplexIsoCoefficientLast R H M).hom.f n =
      ModuleCat.ofHom (hochschildCoefficientLastEquiv R H M n).toLinearMap :=
  (rfl)

/-- In each degree the inverse of the isomorphism of complexes is the inverse of the tensor
permutation. -/
@[simp]
theorem hochschildComplexIsoCoefficientLast_inv_f (n : ℕ) :
    (hochschildComplexIsoCoefficientLast R H M).inv.f n =
      ModuleCat.ofHom (hochschildCoefficientLastEquiv R H M n).symm.toLinearMap :=
  (rfl)

end TauCeti.Comodule
