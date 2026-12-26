/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Determinant
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Smooth
public import TauCeti.Algebra.Coalgebra.Comodule.CodRestrictOfInjective
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.TensorProduct
import TauCeti.Algebra.Coalgebra.Subcomodule.Multiplication
import TauCeti.LinearAlgebra.LinearMap.Coprod

/-!
# The Clebsch–Gordan sequence of the binary forms

Let `R` be a commutative ring and let `R_d` be the representation of `SL₂` on the binary forms of
degree `d` over `R` (`TauCeti.SpecialLinear.binaryForms`). This file constructs, for all `a` and
`b`, a short exact sequence of representations

```text
0 → R_a ⊗ R_b → R_(a+1) ⊗ R_(b+1) → R_(a+b+2) → 0
```

The second map is multiplication of polynomials. The first is multiplication by the invariant
determinant `x ⊗ y - y ⊗ x`
(`TauCeti.SpecialLinear.X_zero_tmul_X_one_sub_mem_fixedSubcomodule`), which is
`p ⊗ q ↦ xp ⊗ yq - yp ⊗ xq`.

Iterating it filters `R_a ⊗ R_b` with subquotients `R_(a+b)`, `R_(a+b-2)`, …, `R_|a-b|`, each once.
Over a field of characteristic zero, where `SL₂` is linearly reductive, the filtration splits and
gives the Clebsch–Gordan rule. In characteristic `p` the sequence need not split: for `a = b = 0`
and `p = 2` the middle term is the indecomposable tilting module of highest weight `2`.

As a sequence of `R`-modules it splits. Modulo the image of the first map,
`xp ⊗ yq` equals `yp ⊗ xq`, so every tensor of monomials is congruent to one of the
`a + b + 3` tensors in which the first monomial is `x ^ (a + 1)` or the second is `y ^ (b + 1)`.
Multiplication sends these to the monomials of degree `a + b + 2`. This gives surjectivity and
exactness in the middle, and injectivity follows by comparing ranks:
`(a + 1)(b + 1) + (a + b + 3) = (a + 2)(b + 2)`.

## Main declarations

* `TauCeti.SpecialLinear.binaryFormsMulHom`: multiplication `R_a ⊗ R_b → R_(a+b)`.
* `TauCeti.SpecialLinear.binaryFormsDetMulHom`: multiplication by the determinant,
  `R_a ⊗ R_b → R_(a+1) ⊗ R_(b+1)`.
* `TauCeti.SpecialLinear.binaryFormsMulHom_monomial`,
  `TauCeti.SpecialLinear.binaryFormsDetMulHom_monomial`: the two maps on monomials.
* `TauCeti.SpecialLinear.binaryFormsMulHom_surjective`,
  `TauCeti.SpecialLinear.binaryFormsDetMulHom_injective` and
  `TauCeti.SpecialLinear.exact_binaryFormsDetMulHom_binaryFormsMulHom`: the sequence is exact.
* `TauCeti.SpecialLinear.binaryFormsMulHom_bijective`: multiplication `R_a ⊗ R_b → R_(a+b)` is
  bijective if `a = 0` or `b = 0`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), II.2.16 and II.4.21.
-/

public section

open scoped TensorProduct
open MvPolynomial (X)

namespace TauCeti

namespace SpecialLinear

universe u

variable {R : Type u} [CommRing R] {a b : ℕ}

attribute [local instance] polynomialComodule Comodule.tensor

/-! ### The two maps -/

/-- The inclusion `R_a ⊗ R_b → R[x, y] ⊗ R[x, y]`. -/
private noncomputable abbrev tensorIncl (a b : ℕ) :
    Comodule.Hom R (coordinateHopfAlgebra R 2) (binaryForms R a ⊗[R] binaryForms R b)
      (MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R) :=
  Comodule.Hom.tensorMap (Subcomodule.subtype _) (Subcomodule.subtype _)

private theorem tensorIncl_injective : Function.Injective (tensorIncl (R := R) a b) := by
  rw [tensorIncl, ← Comodule.Hom.coe_toLinearMap, Comodule.Hom.tensorMap_toLinearMap]
  refine TensorProduct.map_injective_of_flat_flat _ _ ?_ ?_
  · rw [Comodule.Hom.coe_toLinearMap]
    exact Subcomodule.subtype_injective _
  · rw [Comodule.Hom.coe_toLinearMap]
    exact Subcomodule.subtype_injective _

variable (R) in
/-- The determinant `x ⊗ y - y ⊗ x`. -/
private noncomputable abbrev detTensor : MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R :=
  X 0 ⊗ₜ[R] X 1 - X 1 ⊗ₜ[R] X 0

/-- Multiplication by the determinant, as a morphism of representations of `SL₂`. -/
private noncomputable def polynomialDetMul :
    Comodule.Hom R (coordinateHopfAlgebra R 2)
      (MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R)
      (MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R) :=
  letI := polynomialComoduleAlgebra R 2
  letI := ComoduleAlgebra.tensor R (coordinateHopfAlgebra R 2) (MvPolynomial (Fin 2) R)
    (MvPolynomial (Fin 2) R)
  ComoduleAlgebra.mulLeftHom (detTensor R) (ComoduleAlgebra.mem_coinvariants.mpr
    (Comodule.mem_fixedSubcomodule.mp (X_zero_tmul_X_one_sub_mem_fixedSubcomodule R)))

private theorem polynomialDetMul_apply
    (t : MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R) :
    polynomialDetMul t = detTensor R * t :=
  letI := polynomialComoduleAlgebra R 2
  letI := ComoduleAlgebra.tensor R (coordinateHopfAlgebra R 2) (MvPolynomial (Fin 2) R)
    (MvPolynomial (Fin 2) R)
  ComoduleAlgebra.mulLeftHom_apply (R := R) (H := coordinateHopfAlgebra R 2) _ _ t

private theorem polynomialDetMul_tensorIncl_tmul (p : binaryForms R a) (q : binaryForms R b) :
    polynomialDetMul (tensorIncl a b (p ⊗ₜ[R] q)) =
      (X 0 * (p : MvPolynomial (Fin 2) R)) ⊗ₜ[R] (X 1 * (q : MvPolynomial (Fin 2) R)) -
        (X 1 * (p : MvPolynomial (Fin 2) R)) ⊗ₜ[R] (X 0 * (q : MvPolynomial (Fin 2) R)) := by
  rw [polynomialDetMul_apply, Comodule.Hom.tensorMap_tmul, Subcomodule.subtype_apply,
    Subcomodule.subtype_apply, sub_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- The product of a coordinate function and a binary form of degree `d`, as a binary form of
degree `d + 1`. -/
private noncomputable def coordMul (i : Fin 2) {d : ℕ} (p : binaryForms R d) :
    binaryForms R (d + 1) :=
  ⟨X i * (p : MvPolynomial (Fin 2) R), mem_binaryForms.mpr
    (add_comm 1 d ▸ (MvPolynomial.isHomogeneous_X R i).mul (mem_binaryForms.mp p.property))⟩

private theorem coe_coordMul (i : Fin 2) {d : ℕ} (p : binaryForms R d) :
    (coordMul i p : MvPolynomial (Fin 2) R) = X i * (p : MvPolynomial (Fin 2) R) := rfl

private theorem tensorIncl_coordMul (i j : Fin 2) (p : binaryForms R a) (q : binaryForms R b) :
    tensorIncl (a + 1) (b + 1) (coordMul i p ⊗ₜ[R] coordMul j q) =
      (X i * (p : MvPolynomial (Fin 2) R)) ⊗ₜ[R] (X j * (q : MvPolynomial (Fin 2) R)) := by
  rw [Comodule.Hom.tensorMap_tmul, Subcomodule.subtype_apply, Subcomodule.subtype_apply,
    coe_coordMul, coe_coordMul]

variable (R a b) in
/-- **Multiplication of binary forms**, `R_a ⊗ R_b → R_(a+b)`, as a morphism of representations of
`SL₂`. -/
noncomputable def binaryFormsMulHom :
    Comodule.Hom R (coordinateHopfAlgebra R 2) (binaryForms R a ⊗[R] binaryForms R b)
      (binaryForms R (a + b)) :=
  letI := polynomialComoduleAlgebra R 2
  Subcomodule.mulHom (binaryForms R a) (binaryForms R b) (binaryForms R (a + b)) fun p q ↦
    mem_binaryForms.mpr ((mem_binaryForms.mp p.property).mul (mem_binaryForms.mp q.property))

/-- Multiplication of binary forms is multiplication of polynomials. -/
@[simp]
theorem coe_binaryFormsMulHom_tmul (p : binaryForms R a) (q : binaryForms R b) :
    (binaryFormsMulHom R a b (p ⊗ₜ[R] q) : MvPolynomial (Fin 2) R) = p * q :=
  letI := polynomialComoduleAlgebra R 2
  Subcomodule.mulHom_tmul (binaryForms R a) (binaryForms R b) (binaryForms R (a + b)) _ p q

private theorem coe_binaryFormsMulHom (t : binaryForms R a ⊗[R] binaryForms R b) :
    (binaryFormsMulHom R a b t : MvPolynomial (Fin 2) R) =
      Algebra.TensorProduct.lmul' R (tensorIncl a b t) := by
  let _ := polynomialComoduleAlgebra R 2
  have h := congrArg Subtype.val (LinearMap.congr_fun (Subcomodule.mulHom_toLinearMap
    (binaryForms R a) (binaryForms R b) (binaryForms R (a + b)) fun p q ↦ mem_binaryForms.mpr
      ((mem_binaryForms.mp p.property).mul (mem_binaryForms.mp q.property))) t)
  rw [Comodule.Hom.tensorMap_apply, Subcomodule.subtype_toLinearMap,
    Subcomodule.subtype_toLinearMap]
  -- `Algebra.TensorProduct.lmul'` and `TensorProduct.mapIncl` are by definition the multiplication
  -- and the tensor product of the two inclusions.
  exact h.trans (LinearMap.congr_fun (Submodule.mulMap_eq_mul'_comp_mapIncl
    (binaryForms R a).toSubmodule (binaryForms R b).toSubmodule) t)

variable (R a b) in
/-- **Multiplication by the determinant** `x ⊗ y - y ⊗ x`, as a morphism of representations
`R_a ⊗ R_b → R_(a+1) ⊗ R_(b+1)` of `SL₂`. It sends `p ⊗ q` to `xp ⊗ yq - yp ⊗ xq`
(`TauCeti.SpecialLinear.tensorMap_subtype_binaryFormsDetMulHom_tmul`). -/
noncomputable def binaryFormsDetMulHom :
    Comodule.Hom R (coordinateHopfAlgebra R 2) (binaryForms R a ⊗[R] binaryForms R b)
      (binaryForms R (a + 1) ⊗[R] binaryForms R (b + 1)) :=
  (polynomialDetMul.comp (tensorIncl a b)).codRestrictOfInjective (tensorIncl (a + 1) (b + 1))
    tensorIncl_injective fun t ↦ by
      induction t with
      | add s t hs ht => rw [map_add]; exact add_mem hs ht
      | tmul p q =>
        refine ⟨coordMul 0 p ⊗ₜ[R] coordMul 1 q - coordMul 1 p ⊗ₜ[R] coordMul 0 q, ?_⟩
        refine (map_sub (tensorIncl (R := R) (a + 1) (b + 1)).toLinearMap _ _).trans ?_
        exact (congrArg₂ _ (tensorIncl_coordMul 0 1 p q) (tensorIncl_coordMul 1 0 p q)).trans
          (polynomialDetMul_tensorIncl_tmul p q).symm

/-- In `R[x, y] ⊗ R[x, y]`, the map `TauCeti.SpecialLinear.binaryFormsDetMulHom` is multiplication
by the determinant `x ⊗ y - y ⊗ x`. -/
theorem tensorMap_subtype_binaryFormsDetMulHom (t : binaryForms R a ⊗[R] binaryForms R b) :
    Comodule.Hom.tensorMap (Subcomodule.subtype (binaryForms R (a + 1)))
        (Subcomodule.subtype (binaryForms R (b + 1))) (binaryFormsDetMulHom R a b t) =
      ((X 0 : MvPolynomial (Fin 2) R) ⊗ₜ[R] (X 1 : MvPolynomial (Fin 2) R) - X 1 ⊗ₜ[R] X 0) *
        Comodule.Hom.tensorMap (Subcomodule.subtype (binaryForms R a))
          (Subcomodule.subtype (binaryForms R b)) t := by
  rw [binaryFormsDetMulHom, Comodule.Hom.codRestrictOfInjective_comp_apply, Comodule.Hom.comp_apply,
    polynomialDetMul_apply]

/-- In `R[x, y] ⊗ R[x, y]`, the map `TauCeti.SpecialLinear.binaryFormsDetMulHom` sends `p ⊗ q` to
`xp ⊗ yq - yp ⊗ xq`. -/
theorem tensorMap_subtype_binaryFormsDetMulHom_tmul (p : binaryForms R a) (q : binaryForms R b) :
    Comodule.Hom.tensorMap (Subcomodule.subtype (binaryForms R (a + 1)))
        (Subcomodule.subtype (binaryForms R (b + 1))) (binaryFormsDetMulHom R a b (p ⊗ₜ[R] q)) =
      (X 0 * (p : MvPolynomial (Fin 2) R)) ⊗ₜ[R] (X 1 * (q : MvPolynomial (Fin 2) R)) -
        (X 1 * (p : MvPolynomial (Fin 2) R)) ⊗ₜ[R] (X 0 * (q : MvPolynomial (Fin 2) R)) := by
  rw [tensorMap_subtype_binaryFormsDetMulHom, ← polynomialDetMul_apply,
    polynomialDetMul_tensorIncl_tmul]

/-- The rule `TauCeti.SpecialLinear.tensorMap_subtype_binaryFormsDetMulHom_tmul`, with the left side
in the form to which `simp` reduces it. -/
@[simp]
theorem map_subtype_binaryFormsDetMulHom_tmul (p : binaryForms R a) (q : binaryForms R b) :
    TensorProduct.map (SMulMemClass.subtype (binaryForms R (a + 1)))
        (SMulMemClass.subtype (binaryForms R (b + 1))) (binaryFormsDetMulHom R a b (p ⊗ₜ[R] q)) =
      (X 0 * (p : MvPolynomial (Fin 2) R)) ⊗ₜ[R] (X 1 * (q : MvPolynomial (Fin 2) R)) -
        (X 1 * (p : MvPolynomial (Fin 2) R)) ⊗ₜ[R] (X 0 * (q : MvPolynomial (Fin 2) R)) := by
  have h := tensorMap_subtype_binaryFormsDetMulHom_tmul p q
  rwa [Comodule.Hom.tensorMap_apply, Subcomodule.subtype_toLinearMap,
    Subcomodule.subtype_toLinearMap] at h

/-! ### The maps on monomials -/

/-- Multiplication sends `xᵃ⁻ⁱ yⁱ ⊗ xᵇ⁻ʲ yʲ` to `xᵃ⁺ᵇ⁻ⁱ⁻ʲ yⁱ⁺ʲ`. -/
theorem binaryFormsMulHom_monomial {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    binaryFormsMulHom R a b (binaryFormsMonomial R a i ⊗ₜ[R] binaryFormsMonomial R b j) =
      binaryFormsMonomial R (a + b) (i + j) := by
  refine Subtype.ext ?_
  rw [coe_binaryFormsMulHom_tmul, coe_binaryFormsMonomial, coe_binaryFormsMonomial,
    coe_binaryFormsMonomial, polynomialMonomial_of_le hi, polynomialMonomial_of_le hj,
    polynomialMonomial_of_le (add_le_add hi hj), show a + b - (i + j) = (a - i) + (b - j) by omega]
  ring

private theorem coordMul_zero_monomial {i : ℕ} (hi : i ≤ a) :
    coordMul 0 (binaryFormsMonomial R a i) = binaryFormsMonomial R (a + 1) i := by
  refine Subtype.ext ?_
  rw [coe_coordMul, coe_binaryFormsMonomial, coe_binaryFormsMonomial, polynomialMonomial_of_le hi,
    polynomialMonomial_of_le (hi.trans a.le_succ), show a + 1 - i = a - i + 1 by omega]
  ring

private theorem coordMul_one_monomial {i : ℕ} (hi : i ≤ a) :
    coordMul 1 (binaryFormsMonomial R a i) = binaryFormsMonomial R (a + 1) (i + 1) := by
  refine Subtype.ext ?_
  rw [coe_coordMul, coe_binaryFormsMonomial, coe_binaryFormsMonomial, polynomialMonomial_of_le hi,
    polynomialMonomial_of_le (Nat.add_le_add_right hi 1), show a + 1 - (i + 1) = a - i by omega]
  ring

private theorem binaryFormsDetMulHom_monomial_add {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    binaryFormsDetMulHom R a b (binaryFormsMonomial R a i ⊗ₜ[R] binaryFormsMonomial R b j) +
        binaryFormsMonomial R (a + 1) (i + 1) ⊗ₜ[R] binaryFormsMonomial R (b + 1) j =
      binaryFormsMonomial R (a + 1) i ⊗ₜ[R] binaryFormsMonomial R (b + 1) (j + 1) := by
  apply tensorIncl_injective (R := R)
  rw [map_add, tensorMap_subtype_binaryFormsDetMulHom_tmul, ← coordMul_zero_monomial hi,
    ← coordMul_one_monomial hj, ← coordMul_one_monomial hi, ← coordMul_zero_monomial hj,
    tensorIncl_coordMul, tensorIncl_coordMul, sub_add_cancel]

/-- Multiplication by the determinant, on tensors of monomials: it sends `xᵃ⁻ⁱ yⁱ ⊗ xᵇ⁻ʲ yʲ` to
`xᵃ⁺¹⁻ⁱ yⁱ ⊗ xᵇ⁻ʲ yʲ⁺¹ - xᵃ⁻ⁱ yⁱ⁺¹ ⊗ xᵇ⁺¹⁻ʲ yʲ`. -/
theorem binaryFormsDetMulHom_monomial {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    binaryFormsDetMulHom R a b (binaryFormsMonomial R a i ⊗ₜ[R] binaryFormsMonomial R b j) =
      binaryFormsMonomial R (a + 1) i ⊗ₜ[R] binaryFormsMonomial R (b + 1) (j + 1) -
        binaryFormsMonomial R (a + 1) (i + 1) ⊗ₜ[R] binaryFormsMonomial R (b + 1) j :=
  eq_sub_of_add_eq (binaryFormsDetMulHom_monomial_add hi hj)

/-- For `m ≤ a + b`, the tensor of monomials of degrees `a` and `b` whose product is
`x ^ (a + b - m) * y ^ m` and in which the first is `x ^ a` or the second is `y ^ b`. For
`a + b < m` it is zero. -/
private noncomputable def standardTensor (a b m : ℕ) : binaryForms R a ⊗[R] binaryForms R b :=
  binaryFormsMonomial R a (m - b) ⊗ₜ[R] binaryFormsMonomial R b (min m b)

variable (R a b) in
/-- The linear section of the multiplication `R_a ⊗ R_b → R_(a+b)` with values the tensors
`standardTensor a b m`. -/
private noncomputable def mulSection :
    binaryForms R (a + b) →ₗ[R] binaryForms R a ⊗[R] binaryForms R b :=
  (binaryFormsMonomialBasis R (a + b)).constr R fun i ↦ standardTensor a b (a + b - i)

private theorem mulSection_monomial {m : ℕ} (hm : m ≤ a + b) :
    mulSection R a b (binaryFormsMonomial R (a + b) m) = standardTensor a b m := by
  have h := (binaryFormsMonomialBasis R (a + b)).constr_basis R
    (fun i ↦ standardTensor (R := R) a b (a + b - i)) ⟨a + b - m, by omega⟩
  rwa [binaryFormsMonomialBasis_apply, Nat.sub_sub_self hm] at h

private theorem binaryFormsMulHom_mulSection (f : binaryForms R (a + b)) :
    binaryFormsMulHom R a b (mulSection R a b f) = f := by
  have h : (binaryFormsMulHom R a b).toLinearMap ∘ₗ mulSection R a b = LinearMap.id := by
    refine LinearMap.ext_on (span_binaryFormsMonomial R (a + b)) ?_
    rintro _ ⟨m, hm, rfl⟩
    have hm' : m ≤ a + b := hm
    rw [LinearMap.comp_apply, mulSection_monomial hm']
    refine (binaryFormsMulHom_monomial (by omega) (min_le_right _ _)).trans ?_
    rw [show m - b + min m b = m by omega, LinearMap.id_apply]
  exact LinearMap.congr_fun h f

/-! ### Exactness -/

/-- Multiplication of binary forms is surjective: a monomial of degree `a + b` is a product of
monomials of degrees `a` and `b`. -/
theorem binaryFormsMulHom_surjective : Function.Surjective (binaryFormsMulHom R a b) :=
  fun f ↦ ⟨mulSection R a b f, binaryFormsMulHom_mulSection f⟩

/-- When one of the degrees is zero, multiplication of binary forms is bijective, so it is an
isomorphism of representations `R_a ⊗ R_b ≅ R_(a+b)`. -/
theorem binaryFormsMulHom_bijective (h : a = 0 ∨ b = 0) :
    Function.Bijective (binaryFormsMulHom R a b) := by
  nontriviality R
  rw [← Comodule.Hom.coe_toLinearMap]
  refine OrzechProperty.bijective_of_surjective_of_finrank_le _
    (by rw [Comodule.Hom.coe_toLinearMap]; exact binaryFormsMulHom_surjective) (Eq.le ?_)
  rw [Module.finrank_tensorProduct, finrank_binaryForms, finrank_binaryForms, finrank_binaryForms]
  rcases h with rfl | rfl <;> simp

/-- The determinant vanishes on the diagonal, so the composite of the two maps is zero. -/
@[simp]
theorem binaryFormsMulHom_binaryFormsDetMulHom_apply_eq_zero
    (t : binaryForms R a ⊗[R] binaryForms R b) :
    binaryFormsMulHom R (a + 1) (b + 1) (binaryFormsDetMulHom R a b t) = 0 := by
  refine Subtype.ext ?_
  rw [coe_binaryFormsMulHom, tensorMap_subtype_binaryFormsDetMulHom, map_mul, map_sub,
    Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul, mul_comm (X 1),
    sub_self, zero_mul]
  exact (ZeroMemClass.coe_zero _).symm

/-- Modulo multiples of the determinant, a tensor of monomials depends only on their product. -/
private theorem exists_add_standardTensor_eq (i : ℕ) : ∀ j, i ≤ a + 1 → j ≤ b + 1 →
    ∃ s, binaryFormsDetMulHom R a b s + standardTensor (a + 1) (b + 1) (i + j) =
      binaryFormsMonomial R (a + 1) i ⊗ₜ[R] binaryFormsMonomial R (b + 1) j := by
  induction i with
  | zero =>
    intro j _ hj
    refine ⟨0, ?_⟩
    rw [map_zero, zero_add, standardTensor, zero_add, Nat.sub_eq_zero_of_le hj, min_eq_left hj]
  | succ i ih =>
    intro j hi hj
    rcases hj.eq_or_lt with rfl | hj
    · refine ⟨0, ?_⟩
      rw [map_zero, zero_add, standardTensor, Nat.add_sub_cancel,
        min_eq_right (Nat.le_add_left _ _)]
    · have hi' : i ≤ a := Nat.le_of_succ_le_succ hi
      have hj' : j ≤ b := Nat.lt_succ_iff.mp hj
      obtain ⟨s, hs⟩ := ih (j + 1) (hi'.trans a.le_succ) hj
      rw [← binaryFormsDetMulHom_monomial_add hi' hj', show i + (j + 1) = i + 1 + j by omega] at hs
      -- Subtract the multiple of the determinant that exchanges `x` and `y`.
      refine ⟨s - binaryFormsMonomial R a i ⊗ₜ[R] binaryFormsMonomial R b j, ?_⟩
      rw [map_sub, sub_add_eq_add_sub]
      exact sub_eq_of_eq_add' hs

/-- Modulo multiples of the determinant, a tensor of binary forms is determined by its product. -/
private theorem exists_add_mulSection_eq (t : binaryForms R (a + 1) ⊗[R] binaryForms R (b + 1)) :
    ∃ s, binaryFormsDetMulHom R a b s +
      mulSection R (a + 1) (b + 1) (binaryFormsMulHom R (a + 1) (b + 1) t) = t := by
  -- The multiples of the determinant and the values of the section span everything, because their
  -- span contains the tensors of monomials.
  have h : LinearMap.range ((binaryFormsDetMulHom R a b).toLinearMap.coprod
      (mulSection R (a + 1) (b + 1))) = ⊤ := by
    refine (Submodule.eq_top_iff_forall_basis_mem
      ((binaryFormsMonomialBasis R (a + 1)).tensorProduct
        (binaryFormsMonomialBasis R (b + 1)))).mpr fun ⟨i, j⟩ ↦ ?_
    have hi : a + 1 - (i : ℕ) ≤ a + 1 := Nat.sub_le _ _
    have hj : b + 1 - (j : ℕ) ≤ b + 1 := Nat.sub_le _ _
    obtain ⟨s, hs⟩ := exists_add_standardTensor_eq (R := R) _ _ hi hj
    refine ⟨(s, binaryFormsMonomial R _ (a + 1 - i + (b + 1 - j))), ?_⟩
    rw [LinearMap.coprod_apply, Comodule.Hom.coe_toLinearMap,
      mulSection_monomial (add_le_add hi hj), hs, Module.Basis.tensorProduct_apply,
      binaryFormsMonomialBasis_apply, binaryFormsMonomialBasis_apply]
  obtain ⟨⟨s, f⟩, hs⟩ := LinearMap.range_eq_top.mp h t
  rw [LinearMap.coprod_apply, Comodule.Hom.coe_toLinearMap] at hs
  refine ⟨s, ?_⟩
  rw [← hs, map_add, binaryFormsMulHom_binaryFormsDetMulHom_apply_eq_zero, zero_add,
    binaryFormsMulHom_mulSection]

/-- **The Clebsch–Gordan sequence is exact in the middle.** Over every commutative ring, the kernel
of the multiplication `R_(a+1) ⊗ R_(b+1) → R_(a+b+2)` of binary forms is the image of `R_a ⊗ R_b`
under multiplication by the determinant `x ⊗ y - y ⊗ x`. With
`TauCeti.SpecialLinear.binaryFormsDetMulHom_injective` and
`TauCeti.SpecialLinear.binaryFormsMulHom_surjective` this is a short exact sequence of
representations of `SL₂`. -/
theorem exact_binaryFormsDetMulHom_binaryFormsMulHom :
    Function.Exact (binaryFormsDetMulHom R a b) (binaryFormsMulHom R (a + 1) (b + 1)) := by
  intro t
  constructor
  · intro ht
    obtain ⟨s, hs⟩ := exists_add_mulSection_eq t
    rw [ht, map_zero, add_zero] at hs
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    exact binaryFormsMulHom_binaryFormsDetMulHom_apply_eq_zero s

/-- Multiplication by the determinant is injective, over every commutative ring. -/
theorem binaryFormsDetMulHom_injective : Function.Injective (binaryFormsDetMulHom R a b) := by
  nontriviality R
  -- The map and the section of the multiplication together are a surjection of free modules of the
  -- same rank.
  let φ := (binaryFormsDetMulHom R a b).toLinearMap.coprod (mulSection R (a + 1) (b + 1))
  have hs : Function.Surjective φ := fun t ↦ by
    obtain ⟨s, hs⟩ := exists_add_mulSection_eq t
    refine ⟨(s, binaryFormsMulHom R (a + 1) (b + 1) t), ?_⟩
    rw [LinearMap.coprod_apply, Comodule.Hom.coe_toLinearMap, hs]
  have hφ : Function.Bijective φ := by
    refine OrzechProperty.bijective_of_surjective_of_finrank_le φ hs (Eq.le ?_)
    rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      finrank_binaryForms, finrank_binaryForms, finrank_binaryForms, finrank_binaryForms,
      finrank_binaryForms]
    ring
  have h := (LinearMap.bijective_coprod_iff (M₁ := binaryForms R a ⊗[R] binaryForms R b)
    (M₂ := binaryForms R (a + 1 + (b + 1)))
    (M := binaryForms R (a + 1) ⊗[R] binaryForms R (b + 1))
    (f := (binaryFormsDetMulHom R a b).toLinearMap) (g := mulSection R (a + 1) (b + 1))).mp hφ |>.1
  rwa [Comodule.Hom.coe_toLinearMap] at h

end SpecialLinear

end TauCeti
