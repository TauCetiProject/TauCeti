/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Hochschild.Complex
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-!
# Hochschild cochains with the coefficients last

Let `H` be a bialgebra over a commutative ring `R` and `M` a right `H`-comodule. The Hochschild
cochains of `M` are `M ⊗ H ⊗ ⋯ ⊗ H`, with the coefficient module first. Functions on the
powers of an affine group scheme with values in `M` are more often written with the
coefficients last, as `(H ⊗ ⋯ ⊗ H) ⊗ M`. This file moves the coefficients to the last place
without changing the order of the factors `H`, and computes the Hochschild cofaces and
differential in these coordinates.

The tensor powers of `H` are the Hochschild cochains `R ⊗ H ⊗ ⋯ ⊗ H` of `R`, so that the
power of degree zero is `R` and that of degree `n + 1` is the power of degree `n` tensored
with `H`. This is why `R` is taken in the universe of the cochains. The tensor permutation
`M ⊗ H ⊗ ⋯ ⊗ H ≃ (R ⊗ H ⊗ ⋯ ⊗ H) ⊗ M` sends `m ⊗ h₁ ⊗ ⋯ ⊗ hₙ` to `(1 ⊗ h₁ ⊗ ⋯ ⊗ hₙ) ⊗ m`.

In the coefficient-last coordinates only the coface `0` involves `M`: it sends
`(r ⊗ h₁ ⊗ ⋯ ⊗ hₙ) ⊗ m` to the sum of the `(r ⊗ m₁ ⊗ h₁ ⊗ ⋯ ⊗ hₙ) ⊗ m₀`, where the coaction of
`m` is the sum of the `m₀ ⊗ m₁`. The other cofaces are those of the trivial comodule `R`,
tensored with `M`. The cofaces keep their numbering, so the alternating sum has the same signs
and the tensor permutation is an isomorphism of cochain complexes. No flatness or finiteness
is assumed.

## Main declarations

* `TauCeti.Comodule.hochschildInsertFirst`: insertion of a factor `H` in the first Hopf
  position of the Hochschild cochains of a module.
* `TauCeti.Comodule.hochschildCoefficientLastEquiv`: the tensor permutation, in each degree.
* `TauCeti.Comodule.hochschildCoefficientLastCoface`: the cofaces with the coefficients last.
* `TauCeti.Comodule.hochschildCoefficientLastEquiv_comp_hochschildCoface`: the tensor
  permutation commutes with every coface.
* `TauCeti.Comodule.hochschildCoefficientLastDifferential`: the alternating sum of the
  cofaces with the coefficients last.
* `TauCeti.Comodule.hochschildCoefficientLastDifferential_tmul`: this differential differs
  from that of the trivial comodule `R`, tensored with `M`, only in the coface `0`.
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

section InsertFirst

variable (R : Type u) (H : Type v) (P : Type (max v w))
variable [CommRing R] [AddCommGroup P] [Module R P] [AddCommMonoid H] [Module R H]

/-- Insertion of a factor `H` in the first Hopf position of the Hochschild cochains of a
module `P`: the map `(P ⊗ H ⊗ ⋯ ⊗ H) ⊗ H → P ⊗ H ⊗ H ⊗ ⋯ ⊗ H` sending
`(p ⊗ h₁ ⊗ ⋯ ⊗ hₙ) ⊗ h` to `p ⊗ h ⊗ h₁ ⊗ ⋯ ⊗ hₙ`. -/
noncomputable def hochschildInsertFirst :
    ∀ n, hochschildCochains R H P n ⊗[R] H →ₗ[R] hochschildCochains R H P (n + 1)
  | 0 => LinearMap.id
  | n + 1 => (hochschildInsertFirst n).rTensor H ∘ₗ
      (TensorProduct.rightComm R (hochschildCochains R H P n) H H).toLinearMap

/-- In degree zero there is only one Hopf position, and the insertion is the identity. -/
@[simp]
theorem hochschildInsertFirst_zero : hochschildInsertFirst R H P 0 = LinearMap.id :=
  (rfl)

/-- The insertion in a positive degree is the insertion one degree lower, applied before the
last factor `H`. -/
@[simp]
theorem hochschildInsertFirst_succ_tmul (n : ℕ) (x : hochschildCochains R H P n) (h h' : H) :
    hochschildInsertFirst R H P (n + 1) ((x ⊗ₜ[R] h) ⊗ₜ[R] h') =
      hochschildInsertFirst R H P n (x ⊗ₜ[R] h') ⊗ₜ[R] h :=
  (rfl)

end InsertFirst

variable (R : Type (max v w)) (H : Type v) (M : Type (max v w))
variable [CommRing R] [AddCommGroup M] [Module R M]

section Equiv

variable [AddCommMonoid H] [Module R H]

/-- The tensor permutation `M ⊗ H ⊗ ⋯ ⊗ H ≃ (R ⊗ H ⊗ ⋯ ⊗ H) ⊗ M` moving the coefficients of
a Hochschild cochain to the last place. It sends `m ⊗ h₁ ⊗ ⋯ ⊗ hₙ` to
`(1 ⊗ h₁ ⊗ ⋯ ⊗ hₙ) ⊗ m`, keeping the factors `H` in their order. -/
noncomputable def hochschildCoefficientLastEquiv :
    ∀ n, hochschildCochains R H M n ≃ₗ[R] hochschildCochains R H R n ⊗[R] M
  | 0 => (TensorProduct.lid R M).symm
  | n + 1 => (hochschildCoefficientLastEquiv n).rTensor H ≪≫ₗ
      TensorProduct.rightComm R (hochschildCochains R H R n) M H

/-- In degree zero the tensor permutation sends `m` to `1 ⊗ m`. -/
@[simp]
theorem hochschildCoefficientLastEquiv_zero_apply (m : M) :
    hochschildCoefficientLastEquiv R H M 0 m = (1 : R) ⊗ₜ[R] m :=
  (rfl)

/-- In degree zero the inverse of the tensor permutation sends `r ⊗ m` to `r • m`. -/
@[simp]
theorem hochschildCoefficientLastEquiv_zero_symm_tmul (r : R) (m : M) :
    (hochschildCoefficientLastEquiv R H M 0).symm (r ⊗ₜ[R] m) = r • m :=
  (rfl)

/-- The tensor permutation in a positive degree is the tensor permutation one degree lower
on the factors before the last `H`, followed by the exchange of `M` with that last factor. -/
theorem hochschildCoefficientLastEquiv_succ (n : ℕ) :
    hochschildCoefficientLastEquiv R H M (n + 1) =
      (hochschildCoefficientLastEquiv R H M n).rTensor H ≪≫ₗ
        TensorProduct.rightComm R (hochschildCochains R H R n) M H :=
  (rfl)

/-- The tensor permutation of `x ⊗ h` moves the coefficients of `x` to the last place and
then past `h`. -/
@[simp]
theorem hochschildCoefficientLastEquiv_succ_tmul (n : ℕ) (x : hochschildCochains R H M n)
    (h : H) :
    hochschildCoefficientLastEquiv R H M (n + 1) (x ⊗ₜ[R] h) =
      TensorProduct.rightComm R (hochschildCochains R H R n) M H
        (hochschildCoefficientLastEquiv R H M n x ⊗ₜ[R] h) :=
  (rfl)

/-- The inverse of the tensor permutation sends `(t ⊗ h) ⊗ m` to the inverse image of
`t ⊗ m` one degree lower, tensored with `h`. -/
@[simp]
theorem hochschildCoefficientLastEquiv_succ_symm_tmul (n : ℕ)
    (t : hochschildCochains R H R n) (h : H) (m : M) :
    (hochschildCoefficientLastEquiv R H M (n + 1)).symm ((t ⊗ₜ[R] h) ⊗ₜ[R] m) =
      (hochschildCoefficientLastEquiv R H M n).symm (t ⊗ₜ[R] m) ⊗ₜ[R] h :=
  (rfl)

end Equiv

variable [Semiring H] [Bialgebra R H] [Comodule R H M]

/-- The cofaces of the Hochschild cochains with the coefficients last. Out of degree `n`, the
coface `0` sends `t ⊗ m` to the sum of the `t' ⊗ m₀`, where the coaction of `m` is the sum of
the `m₀ ⊗ m₁` and `t'` is `t` with `m₁` inserted in the first Hopf position. The other
cofaces are the cofaces of the trivial comodule `R`, tensored with `M`: they apply the
comultiplication to one of the factors `H`, or append the unit of `H` after the last one. -/
noncomputable def hochschildCoefficientLastCoface (n : ℕ) : Fin (n + 2) →
    (hochschildCochains R H R n ⊗[R] M →ₗ[R] hochschildCochains R H R (n + 1) ⊗[R] M) :=
  letI : Comodule R H R := Comodule.trivial
  Fin.cases
    ((hochschildInsertFirst R H R n).rTensor M ∘ₗ
      (TensorProduct.assoc R (hochschildCochains R H R n) H M).symm.toLinearMap ∘ₗ
      ((TensorProduct.comm R M H).toLinearMap ∘ₗ coact (R := R) (C := H) (M := M)).lTensor
        (hochschildCochains R H R n))
    fun j ↦ (hochschildCoface R H R n j.succ).rTensor M

/-- The coface `0` with the coefficients last applies the coaction of `M`, and inserts the
resulting factor `H` in the first Hopf position. -/
theorem hochschildCoefficientLastCoface_zero (n : ℕ) :
    hochschildCoefficientLastCoface R H M n 0 =
      (hochschildInsertFirst R H R n).rTensor M ∘ₗ
        (TensorProduct.assoc R (hochschildCochains R H R n) H M).symm.toLinearMap ∘ₗ
        ((TensorProduct.comm R M H).toLinearMap ∘ₗ coact (R := R) (C := H) (M := M)).lTensor
          (hochschildCochains R H R n) :=
  (rfl)

/-- The coface `0` with the coefficients last, on a pure tensor. -/
theorem hochschildCoefficientLastCoface_zero_tmul (n : ℕ) (t : hochschildCochains R H R n)
    (m : M) :
    hochschildCoefficientLastCoface R H M n 0 (t ⊗ₜ[R] m) =
      (hochschildInsertFirst R H R n).rTensor M
        ((TensorProduct.assoc R (hochschildCochains R H R n) H M).symm
          (t ⊗ₜ[R] TensorProduct.comm R M H (coact (R := R) (C := H) (M := M) m))) :=
  (rfl)

/-- The cofaces with the coefficients last other than the coface `0` are the cofaces of the
trivial comodule `R`, tensored with `M`. -/
theorem hochschildCoefficientLastCoface_succ (n : ℕ) (j : Fin (n + 1)) :
    letI : Comodule R H R := Comodule.trivial
    hochschildCoefficientLastCoface R H M n j.succ =
      (hochschildCoface R H R n j.succ).rTensor M :=
  (rfl)

/-- The last coface with the coefficients last appends the unit of `H` after the last
factor `H`. -/
@[simp]
theorem hochschildCoefficientLastCoface_last_tmul (n : ℕ) (t : hochschildCochains R H R n)
    (m : M) :
    hochschildCoefficientLastCoface R H M n (Fin.last (n + 1)) (t ⊗ₜ[R] m) =
      (t ⊗ₜ[R] (1 : H)) ⊗ₜ[R] m := by
  let : Comodule R H R := Comodule.trivial
  rw [← Fin.succ_last, hochschildCoefficientLastCoface_succ, LinearMap.rTensor_tmul,
    Fin.succ_last, hochschildCoface_last_apply]

/-! ### The tensor permutation commutes with the cofaces -/

-- In the proofs below the steps are rewritten one at a time: `simp` does not find the lemmas
-- about cochains, because it unfolds the cochain modules to tensor products before it looks
-- the lemmas up.

/-- The last coface, which appends the unit of `H`, commutes with the inverse of the tensor
permutation. -/
private theorem hochschildCoface_last_comp_symm (n : ℕ) :
    letI : Comodule R H R := Comodule.trivial
    hochschildCoface R H M n (Fin.last (n + 1)) ∘ₗ
        (hochschildCoefficientLastEquiv R H M n).symm.toLinearMap =
      (hochschildCoefficientLastEquiv R H M (n + 1)).symm.toLinearMap ∘ₗ
        (hochschildCoface R H R n (Fin.last (n + 1))).rTensor M := by
  let : Comodule R H R := Comodule.trivial
  refine TensorProduct.ext' fun t m ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul, hochschildCoface_last_apply,
    hochschildCoface_last_apply, hochschildCoefficientLastEquiv_succ_symm_tmul]

omit [Comodule R H M] in
/-- The comultiplication of the last factor `H` commutes with the inverse of the tensor
permutation. -/
private theorem cofreeCoact_comp_symm (n : ℕ) :
    cofreeCoact R H (hochschildCochains R H M n) ∘ₗ
        (hochschildCoefficientLastEquiv R H M (n + 1)).symm.toLinearMap =
      (hochschildCoefficientLastEquiv R H M (n + 2)).symm.toLinearMap ∘ₗ
        (cofreeCoact R H (hochschildCochains R H R n)).rTensor M := by
  refine TensorProduct.ext_threefold fun t h m ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul,
    hochschildCoefficientLastEquiv_succ_symm_tmul, cofreeCoact_tmul, cofreeCoact_tmul]
  induction Coalgebra.comul (R := R) h using TensorProduct.inductionOn with
  | tmul a b =>
    rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
      hochschildCoefficientLastEquiv_succ_symm_tmul,
      hochschildCoefficientLastEquiv_succ_symm_tmul]
  | add y z hy hz => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hz]

/-- The cofaces other than the coface `0` commute with the inverse of the tensor permutation:
with the coefficients last they are the cofaces of the trivial comodule `R` tensored with
`M`. -/
private theorem hochschildCoface_comp_symm_of_ne_zero :
    ∀ (n : ℕ) (i : Fin (n + 2)), i ≠ 0 →
      letI : Comodule R H R := Comodule.trivial
      hochschildCoface R H M n i ∘ₗ (hochschildCoefficientLastEquiv R H M n).symm.toLinearMap =
        (hochschildCoefficientLastEquiv R H M (n + 1)).symm.toLinearMap ∘ₗ
          (hochschildCoface R H R n i).rTensor M := by
  let : Comodule R H R := Comodule.trivial
  intro n
  induction n with
  | zero =>
    intro i hi
    induction i using Fin.lastCases with
    | last => exact hochschildCoface_last_comp_symm R H M 0
    | cast i => exact absurd (by rw [Fin.eq_zero i, Fin.castSucc_zero]) hi
  | succ n ih =>
    intro i hi
    induction i using Fin.lastCases with
    | last => exact hochschildCoface_last_comp_symm R H M (n + 1)
    | cast i =>
      induction i using Fin.lastCases with
      | last =>
        -- The second to last coface is the comultiplication of the last factor `H`.
        rw [hochschildCoface_succ_castSucc_last, hochschildCoface_succ_castSucc_last]
        exact cofreeCoact_comp_symm R H M n
      | cast i =>
        -- The earlier cofaces are the cofaces one degree lower, tensored with `H`.
        have hi' : i.castSucc ≠ 0 := fun h ↦ hi (by rw [h, Fin.castSucc_zero])
        have key (t : hochschildCochains R H R n) (m : M) := congr($(ih _ hi') (t ⊗ₜ[R] m))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearMap.rTensor_tmul] at key
        rw [hochschildCoface_succ_castSucc_castSucc, hochschildCoface_succ_castSucc_castSucc]
        refine TensorProduct.ext_threefold fun t h m ↦ ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.coe_toLinearMap, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          hochschildCoefficientLastEquiv_succ_symm_tmul, LinearMap.rTensor_tmul, key,
          hochschildCoefficientLastEquiv_succ_symm_tmul]

/-- The coface `0` commutes with the inverse of the tensor permutation. -/
private theorem hochschildCoface_zero_comp_symm :
    ∀ n : ℕ,
      hochschildCoface R H M n 0 ∘ₗ (hochschildCoefficientLastEquiv R H M n).symm.toLinearMap =
        (hochschildCoefficientLastEquiv R H M (n + 1)).symm.toLinearMap ∘ₗ
          hochschildCoefficientLastCoface R H M n 0
  | 0 => by
    -- In degree zero the coface `0` is the coaction of `M`.
    have h0 : hochschildCoface R H M 0 0 = coact (R := R) (C := H) (M := M) :=
      hochschildCoface_zero_castSucc R H M 0
    refine TensorProduct.ext' fun r m ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, hochschildCoefficientLastEquiv_zero_symm_tmul, h0, map_smul,
      hochschildCoefficientLastCoface_zero_tmul, hochschildInsertFirst_zero,
      LinearMap.rTensor_id, LinearMap.id_apply]
    induction coact (R := R) (C := H) (M := M) m using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
        hochschildCoefficientLastEquiv_succ_symm_tmul,
        hochschildCoefficientLastEquiv_zero_symm_tmul, TensorProduct.smul_tmul']
    | add y z hy hz => simp only [smul_add, TensorProduct.tmul_add, map_add, hy, hz]
  | n + 1 => by
    -- In a positive degree the coface `0` is the coface `0` one degree lower, tensored
    -- with `H`.
    have h0 : hochschildCoface R H M (n + 1) 0 = (hochschildCoface R H M n 0).rTensor H :=
      hochschildCoface_succ_castSucc_castSucc R H M n 0
    have key (t : hochschildCochains R H R n) (m : M) :=
      congr($(hochschildCoface_zero_comp_symm n) (t ⊗ₜ[R] m))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at key
    refine TensorProduct.ext_threefold fun t h m ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, hochschildCoefficientLastEquiv_succ_symm_tmul, h0,
      LinearMap.rTensor_tmul, key,
      hochschildCoefficientLastCoface_zero_tmul, hochschildCoefficientLastCoface_zero_tmul]
    induction coact (R := R) (C := H) (M := M) m using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
        TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        hochschildInsertFirst_succ_tmul, hochschildCoefficientLastEquiv_succ_symm_tmul]
    | add y z hy hz =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hy, hz]

/-- The tensor permutation commutes with the cofaces: it carries each Hochschild coface to
the coface with the coefficients last of the same index. -/
theorem hochschildCoefficientLastEquiv_comp_hochschildCoface (n : ℕ) (i : Fin (n + 2)) :
    (hochschildCoefficientLastEquiv R H M (n + 1)).toLinearMap ∘ₗ hochschildCoface R H M n i =
      hochschildCoefficientLastCoface R H M n i ∘ₗ
        (hochschildCoefficientLastEquiv R H M n).toLinearMap := by
  have key : hochschildCoface R H M n i ∘ₗ
        (hochschildCoefficientLastEquiv R H M n).symm.toLinearMap =
      (hochschildCoefficientLastEquiv R H M (n + 1)).symm.toLinearMap ∘ₗ
        hochschildCoefficientLastCoface R H M n i := by
    induction i using Fin.cases with
    | zero => exact hochschildCoface_zero_comp_symm R H M n
    | succ j => exact hochschildCoface_comp_symm_of_ne_zero R H M n j.succ (Fin.succ_ne_zero j)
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
    hochschildCochains R H R n ⊗[R] M →ₗ[R] hochschildCochains R H R (n + 1) ⊗[R] M :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildCoefficientLastCoface R H M n i

/-- The Hochschild differential with the coefficients last of a cochain is the alternating
sum of its cofaces. -/
theorem hochschildCoefficientLastDifferential_apply (n : ℕ)
    (z : hochschildCochains R H R n ⊗[R] M) :
    hochschildCoefficientLastDifferential R H M n z =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildCoefficientLastCoface R H M n i z := by
  rw [hochschildCoefficientLastDifferential, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ LinearMap.smul_apply _ _ _

/-- With the coefficients last, the Hochschild differential of `M` differs from that of the
trivial comodule `R`, tensored with `M`, only in the coface `0`. -/
theorem hochschildCoefficientLastDifferential_tmul (n : ℕ) (t : hochschildCochains R H R n)
    (m : M) :
    letI : Comodule R H R := Comodule.trivial
    hochschildCoefficientLastDifferential R H M n (t ⊗ₜ[R] m) =
      hochschildCoefficientLastCoface R H M n 0 (t ⊗ₜ[R] m) -
        hochschildCoface R H R n 0 t ⊗ₜ[R] m + hochschildDifferential R H R n t ⊗ₜ[R] m := by
  let : Comodule R H R := Comodule.trivial
  rw [hochschildCoefficientLastDifferential_apply, hochschildDifferential_apply,
    Fin.sum_univ_succ,
    Fin.sum_univ_succ (fun i ↦ (-1 : ℤ) ^ (i : ℕ) • hochschildCoface R H R n i t)]
  simp only [Fin.val_zero, pow_zero, one_smul, hochschildCoefficientLastCoface_succ,
    LinearMap.rTensor_tmul, TensorProduct.add_tmul, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul']
  abel

/-- The tensor permutation commutes with the Hochschild differentials. -/
theorem hochschildCoefficientLastEquiv_comp_hochschildDifferential (n : ℕ) :
    (hochschildCoefficientLastEquiv R H M (n + 1)).toLinearMap ∘ₗ hochschildDifferential R H M n =
      hochschildCoefficientLastDifferential R H M n ∘ₗ
        (hochschildCoefficientLastEquiv R H M n).toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, hochschildDifferential_apply, map_sum,
    hochschildCoefficientLastDifferential_apply]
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

/-- With the coefficients last, the Hochschild differential in degree zero sends `r ⊗ m` to
the sum of the `(r ⊗ m₁) ⊗ m₀` minus `(r ⊗ 1) ⊗ m`, where the coaction of `m` is the sum of
the `m₀ ⊗ m₁`. -/
theorem hochschildCoefficientLastDifferential_zero_tmul (r : R) (m : M) :
    hochschildCoefficientLastDifferential R H M 0 (r ⊗ₜ[R] m) =
      (TensorProduct.assoc R R H M).symm
          (r ⊗ₜ[R] TensorProduct.comm R M H (coact (R := R) (C := H) (M := M) m)) -
        (r ⊗ₜ[R] (1 : H)) ⊗ₜ[R] m := by
  let : Comodule R H R := Comodule.trivial
  rw [hochschildCoefficientLastDifferential_apply, Fin.sum_univ_castSucc, Fin.sum_univ_one,
    hochschildCoefficientLastCoface_last_tmul, Fin.castSucc_zero,
    hochschildCoefficientLastCoface_zero_tmul, hochschildInsertFirst_zero,
    LinearMap.rTensor_id, LinearMap.id_apply]
  simp [sub_eq_add_neg]

/-- With the coefficients last, the Hochschild differential in degree zero sends `r ⊗ m` to
`(r ⊗ (g - 1)) ⊗ m` on a vector `m` of weight `g`, one with coaction `m ↦ m ⊗ g`. -/
theorem hochschildCoefficientLastDifferential_zero_tmul_of_coact_eq_tmul (H : Type v) [Ring H]
    [Bialgebra R H] [Comodule R H M] (r : R) {m : M} {g : H}
    (h : coact (R := R) (C := H) (M := M) m = m ⊗ₜ[R] g) :
    hochschildCoefficientLastDifferential R H M 0 (r ⊗ₜ[R] m) =
      (r ⊗ₜ[R] (g - 1)) ⊗ₜ[R] m := by
  rw [hochschildCoefficientLastDifferential_zero_tmul, h, TensorProduct.comm_tmul,
    TensorProduct.assoc_symm_tmul, ← TensorProduct.sub_tmul, ← TensorProduct.tmul_sub]

/-- The Hochschild complex of a comodule `M` with the coefficients last: its term of degree
`n` is `(R ⊗ H ⊗ ⋯ ⊗ H) ⊗ M` with `n` factors `H`, and its differential is the alternating
sum of the cofaces with the coefficients last. -/
-- Exposed so that its terms unfold to the cochain modules in the statements below.
@[expose] noncomputable def hochschildCoefficientLastComplex :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  -- The universe of the tensor powers is given explicitly: the expected type determines it
  -- only up to `max v`.
  CochainComplex.of (fun n ↦ ModuleCat.of R (hochschildCochains.{max v w, v, w} R H R n ⊗[R] M))
    (fun n ↦ ModuleCat.ofHom (hochschildCoefficientLastDifferential R H M n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp,
        hochschildCoefficientLastDifferential_comp_hochschildCoefficientLastDifferential]
      rfl

/-- The term of degree `n` of the Hochschild complex with the coefficients last. -/
@[simp]
theorem hochschildCoefficientLastComplex_X (n : ℕ) :
    (hochschildCoefficientLastComplex R H M).X n =
      ModuleCat.of R (hochschildCochains R H R n ⊗[R] M) :=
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
