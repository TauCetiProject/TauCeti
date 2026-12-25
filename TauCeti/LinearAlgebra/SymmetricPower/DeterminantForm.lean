/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.TensorPower.DeterminantPairing
public import TauCeti.LinearAlgebra.TensorPower.Symmetric.Comparison
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# The determinant form on the symmetric powers of a plane

Let `M` be a free module of rank two over a commutative ring `R`. If all the binomial coefficients
`n.choose i` are units in `R`, then `Sym[R]^n M` is in duality with itself, with values in the
`n`-th symmetric power of the determinant line `⋀[R]^2 M`: there is a linear equivalence
`SymmetricPower.determinantForm` from `Sym[R]^n M` to the linear maps
`Sym[R]^n M →ₗ[R] Sym[R]^n (⋀[R]^2 M)`.

Write `B` for the form. Then `B (u ^ n) (v₁ ⋯ vₙ) = ∏ i, u ∧ vᵢ`, and in general
`n! • B (u₁ ⋯ uₙ) (v₁ ⋯ vₙ) = ∑ σ, ∏ i, uᵢ ∧ v_{σ i}`. For any `x, y` in `M` the form pairs
`x ^ (n - i) * y ^ i` with `x ^ i * y ^ (n - i)` to `(-1) ^ i / n.choose i` times `(x ∧ y) ^ n`, and
all other pairs of monomials in `x, y` to zero. The condition on the binomial coefficients can hold
when `n!` is not a unit, as for `n = 3` in characteristic two. It cannot be dropped: for `n = 2`
over `ℤ` the formula with `n!` would make `(x ∧ y) ^ 2` divisible by two.

The form comes from the determinant pairing `TensorPower.symmetricDeterminantPairing` between
symmetric tensors and the symmetric power, which is perfect over every ring. Under the condition
above the symmetric tensors are the symmetric power.

Exchanging the two arguments multiplies the form by `(-1) ^ n`. For odd `n` the form is alternating,
also when `2` is a zero divisor in `R`. A linear map `f : M → N` between free modules of rank two
carries the form of `M` to that of `N` through `⋀² f`. For an endomorphism this is the factor
`(det f) ^ n`.

For the module of binary forms of degree `n`, with values in `R`, the corresponding pairing is
`TauCeti.binaryFormDetPairing`.

## Main declarations

* `SymmetricPower.determinantForm`: the form, as a linear equivalence.
* `SymmetricPower.determinantForm_tprod_const`: its value on an `n`-th power and a pure tensor.
* `SymmetricPower.factorial_smul_determinantForm_tprod_tprod`: `n!` times its value on two pure
  tensors.
* `SymmetricPower.determinantForm_tprodOfSym`: its values on the monomials in two vectors.
* `SymmetricPower.determinantForm_swap`: its symmetry, with sign `(-1) ^ n`.
* `SymmetricPower.determinantForm_self_of_odd`: for odd `n` it is alternating.
* `SymmetricPower.determinantForm_map_map`: compatibility with linear maps.
* `SymmetricPower.determinantForm_map_map_self`: an endomorphism `f` scales the form by
  `(det f) ^ n`.
-/

public section

open Module
open TensorPower hiding mul_assoc
open scoped TensorProduct

namespace SymmetricPower

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {n : ℕ}

/-- **The determinant form.** For a free module `M` of rank two, `Sym[R]^n M` is in duality with
itself, with values in the `n`-th symmetric power of the determinant line, when all the binomial
coefficients `n.choose i` are units. -/
noncomputable def determinantForm (h : Nonempty (Basis (Fin 2) R M))
    (hn : ∀ i ≤ n, IsUnit (n.choose i : R)) :
    Sym[R]^n M ≃ₗ[R] (Sym[R]^n M →ₗ[R] Sym[R]^n (⋀[R]^2 M)) :=
  (LinearEquiv.ofBijective (symmetricTensorsToSymmetricPower R M n)
    ((symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose h.some).2 hn)).symm ≪≫ₗ
    symmetricDeterminantPairingEquiv h

variable (hM : Nonempty (Basis (Fin 2) R M)) (hN : Nonempty (Basis (Fin 2) R N))
  (hn : ∀ i ≤ n, IsUnit (n.choose i : R))

/-- On the class of a symmetric tensor the form is the determinant pairing with this tensor. -/
@[simp]
theorem determinantForm_symmetricTensorsToSymmetricPower (x : symmetricTensors R M n) :
    determinantForm hM hn (symmetricTensorsToSymmetricPower R M n x) =
      symmetricDeterminantPairing x := by
  rw [determinantForm, LinearEquiv.trans_apply, LinearEquiv.ofBijective_symm_apply_apply,
    symmetricDeterminantPairingEquiv_apply]

/-- The determinant pairing with a symmetric tensor is represented by the class of this tensor. -/
@[simp]
theorem determinantForm_symm_symmetricDeterminantPairing (x : symmetricTensors R M n) :
    (determinantForm hM hn).symm (symmetricDeterminantPairing x) =
      symmetricTensorsToSymmetricPower R M n x := by
  rw [LinearEquiv.symm_apply_eq, determinantForm_symmetricTensorsToSymmetricPower]

/-! ### Pure tensors -/

/-- **The form on a power**: the `n`-th power of `u` pairs with `v₁ ⋯ vₙ` to the product of the
wedges `u ∧ vᵢ`. -/
@[simp]
theorem determinantForm_tprod_const (u : M) (v : Fin n → M) :
    determinantForm hM hn (⨂ₛ[R] _, u) (⨂ₛ[R] i, v i) =
      ⨂ₛ[R] i, exteriorPower.ιMulti R 2 ![u, v i] := by
  rw [← symmetricDeterminantPairing_tprod_const,
    ← determinantForm_symmetricTensorsToSymmetricPower hM hn,
    symmetricTensorsToSymmetricPower_apply, mk_tprod]

/-- **The form on pure tensors**: `n!` times the form is the sum over all matchings of the factors
of the products of their wedges. -/
theorem factorial_smul_determinantForm_tprod_tprod (u v : Fin n → M) :
    n.factorial • determinantForm hM hn (⨂ₛ[R] i, u i) (⨂ₛ[R] i, v i) =
      ∑ σ : Equiv.Perm (Fin n), ⨂ₛ[R] i, exteriorPower.ιMulti R 2 ![u i, v (σ i)] := by
  rw [← LinearMap.smul_apply, ← map_nsmul,
    ← symmetricTensorsToSymmetricPower_symmetricPowerToSymmetricTensors,
    determinantForm_symmetricTensorsToSymmetricPower, ← mk_tprod (m := v),
    symmetricDeterminantPairing_mk, coe_symmetricPowerToSymmetricTensors_apply,
    toTensorPower_tprod]
  simp only [TensorProduct.sum_tmul, map_sum, tmulTensorPower_tprod_tmul_tprod, map_tprod,
    exteriorPower.wedgeTwo_tmul]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun σ ↦ ?_
  simpa using (tprod_equiv (R := R) σ⁻¹
    fun i ↦ exteriorPower.ιMulti R 2 ![u (σ i), v i]).symm

/-! ### Linear maps -/

/-- **Compatibility with linear maps.** A linear map `f : M → N` between free modules of rank two
carries the form of `M` to that of `N` through the map `⋀² f` of determinant lines. -/
theorem determinantForm_map_map (f : M →ₗ[R] N) (u v : Sym[R]^n M) :
    determinantForm hN hn (map f u) (map f v) =
      map (exteriorPower.map 2 f) (determinantForm hM hn u v) := by
  obtain ⟨x, rfl⟩ :=
    ((symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose hM.some).2 hn).surjective u
  rw [← symmetricTensorsToSymmetricPower_mapSymmetricTensors,
    determinantForm_symmetricTensorsToSymmetricPower,
    determinantForm_symmetricTensorsToSymmetricPower, symmetricDeterminantPairing_map]

/-- An endomorphism `f` scales the form by `(det f) ^ n`. -/
@[simp]
theorem determinantForm_map_map_self (f : M →ₗ[R] M) (u v : Sym[R]^n M) :
    determinantForm hM hn (map f u) (map f v) =
      LinearMap.det f ^ n • determinantForm hM hn u v := by
  rw [determinantForm_map_map hM hM, hM.some.map_exteriorPower_top_eq_det_smul,
    map_smul_eq_pow_smul, map_id, Fintype.card_fin, LinearMap.smul_apply, LinearMap.id_apply]

/-! ### Monomials -/

/-- The case of `determinantForm_tprodOfSym` where the two vectors form a basis. -/
private theorem determinantForm_tprodOfSym_basis (b : Basis (Fin 2) R M) (i j : Fin (n + 1)) :
    determinantForm hM hn (tprodOfSym R b ((TauCeti.symFinTwoEquiv n).symm i))
        (tprodOfSym R b ((TauCeti.symFinTwoEquiv n).symm j)) =
      if i = j.rev then ((-1 : R) ^ (j : ℕ) * Ring.inverse (n.choose j : R)) •
        ⨂ₛ[R] (_ : Fin n), exteriorPower.ιMulti R 2 ![b 0, b 1]
      else 0 := by
  have hj := hn j (Nat.lt_succ_iff.1 j.isLt)
  obtain ⟨x, hx⟩ :=
    ((symmetricTensorsToSymmetricPower_bijective_iff_isUnit_choose hM.some).2 hn).surjective
      (b.symmetricPower n ((TauCeti.symFinTwoEquiv n).symm i))
  -- Write the second monomial as the complement of a word `w`, and read off the coordinate of `x`.
  obtain ⟨w, hw⟩ := Sym.ofFn_surjective ((TauCeti.symFinTwoEquiv n).symm j.rev)
  have hrev : Sym.ofFn (fun k ↦ (w k).rev) = (TauCeti.symFinTwoEquiv n).symm j := by
    rw [← Function.comp_def, ← Sym.map_ofFn, hw, TauCeti.map_rev_symFinTwoEquiv_symm, Fin.rev_rev]
  have hcoord : (Basis.piTensorProduct fun _ ↦ b).repr (x : ⨂[R]^n M) w =
      if i = j.rev then Ring.inverse (n.choose j : R) else 0 := by
    have h := b.symmetricPower_repr_symmetricTensorsToSymmetricPower x w
    rw [hx, hw, Basis.repr_self, Finsupp.single_apply, TauCeti.countPerms_symFinTwoEquiv_symm,
      Fin.val_rev, Nat.add_sub_add_right, Nat.choose_symm (Nat.lt_succ_iff.1 j.isLt),
      nsmul_eq_mul] at h
    apply hj.mul_left_cancel
    simp [← h, Ring.mul_inverse_cancel _ hj, eq_comm (a := i)]
  -- The word `w` has `j` letters `1`, and each of them contributes a sign.
  have hsign : ∏ k, (-1 : R) ^ (w k : ℕ) = (-1) ^ (j : ℕ) := by
    have h := congrArg (fun s : Sym (Fin 2) n ↦
      ((s : Multiset (Fin 2)).map fun a : Fin 2 ↦ (-1 : R) ^ (a : ℕ)).prod) hw
    simpa [Multiset.map_replicate, List.prod_ofFn, List.map_ofFn,
      Nat.sub_sub_self (Nat.lt_succ_iff.1 j.isLt)] using h
  rw [← b.symmetricPower_apply, ← hx, determinantForm_symmetricTensorsToSymmetricPower, ← hrev,
    tprodOfSym_ofFn, symmetricDeterminantPairing_tprod_basis_rev, hcoord]
  split_ifs
  · simp only [exteriorPower.ιMulti_two_rev]
    rw [(tprod R).map_smul_univ, smul_smul, mul_comm]
    simp only [RingHom.id_apply, hsign]
  · rw [zero_smul]

/-- **The form on monomials.** For `x = v 0` and `y = v 1` in `M`, the form pairs
`x ^ (n - j) * y ^ j` with `x ^ j * y ^ (n - j)` to `(-1) ^ j / n.choose j` times `(x ∧ y) ^ n`, and
all other pairs of monomials in `x, y` to zero. The monomial with `j` factors `x` is
`tprodOfSym R v` at `(TauCeti.symFinTwoEquiv n).symm j`. -/
@[simp]
theorem determinantForm_tprodOfSym (v : Fin 2 → M) (i j : Fin (n + 1)) :
    determinantForm hM hn (tprodOfSym R v ((TauCeti.symFinTwoEquiv n).symm i))
        (tprodOfSym R v ((TauCeti.symFinTwoEquiv n).symm j)) =
      if i = j.rev then ((-1 : R) ^ (j : ℕ) * Ring.inverse (n.choose j : R)) •
        ⨂ₛ[R] (_ : Fin n), exteriorPower.ιMulti R 2 ![v 0, v 1]
      else 0 := by
  -- The monomials in `v` are the images of those in a basis `b` under the map taking `b` to `v`.
  let b := hM.some
  let f := b.constr R v
  have hfb (k : Fin 2) : f (b k) = v k := b.constr_basis R v k
  have hf (s : Sym (Fin 2) n) : tprodOfSym R v s = map f (tprodOfSym R b s) := by
    simp only [map_tprodOfSym, hfb]
  rw [hf, hf, determinantForm_map_map hM hM, determinantForm_tprodOfSym_basis, apply_ite (map _),
    LinearMap.map_smul, LinearMap.map_zero, map_tprod]
  simp only [exteriorPower.map_apply_ιMulti_two, hfb]

/-- Exchanging the two arguments multiplies the form by `(-1) ^ n`. -/
theorem determinantForm_swap (u v : Sym[R]^n M) :
    determinantForm hM hn v u = (-1 : R) ^ n • determinantForm hM hn u v := by
  let b := (hM.some.symmetricPower n).reindex (TauCeti.symFinTwoEquiv n)
  have h : (determinantForm hM hn).toLinearMap.flip =
      (-1 : R) ^ n • (determinantForm hM hn).toLinearMap := by
    refine LinearMap.ext_basis b b fun i j ↦ ?_
    simp only [b, Basis.reindex_apply, LinearMap.flip_apply, LinearMap.smul_apply,
      LinearEquiv.coe_toLinearMap, Basis.symmetricPower_apply, determinantForm_tprodOfSym]
    by_cases hij : i = j.rev
    · subst hij
      have hsign : (-1 : R) ^ (j.rev : ℕ) = (-1) ^ n * (-1) ^ (j : ℕ) := by
        rw [← pow_add]
        exact neg_one_pow_congr (by simp only [Fin.val_rev, Nat.even_iff]; omega)
      have hchoose : n.choose (j.rev : ℕ) = n.choose j :=
        Nat.choose_symm_of_eq_add (by rw [Fin.val_rev]; omega)
      rw [ite_eq_left (Fin.rev_rev j).symm, ite_eq_left rfl, smul_smul, hsign, hchoose, mul_assoc]
    · rw [ite_eq_right hij, ite_eq_right fun h ↦ hij (by rw [h, Fin.rev_rev]), smul_zero]
  exact LinearMap.congr_fun₂ h u v

/-- **For odd `n` the form is alternating.** Nothing is assumed about `2`, so this is stronger than
`determinantForm_swap` at `v = u`, which only says that the value is its own negative. -/
@[simp]
theorem determinantForm_self_of_odd (h : Odd n) (u : Sym[R]^n M) :
    determinantForm hM hn u u = 0 := by
  let b := (hM.some.symmetricPower n).reindex (TauCeti.symFinTwoEquiv n)
  have hB : (determinantForm hM hn).toLinearMap.IsAlt := by
    refine LinearMap.IsAlt.of_add_eq_zero_of_span_eq_top b.span_eq (fun x y ↦ ?_) ?_
    · rw [LinearEquiv.coe_toLinearMap, determinantForm_swap hM hn x y, h.neg_one_pow]
      simpa using (add_smul (1 : R) (-1) (determinantForm hM hn x y)).symm
    · rintro _ ⟨i, rfl⟩
      simp [b, Fin.ne_rev_of_even i h.add_one]
  exact hB u

end SymmetricPower
