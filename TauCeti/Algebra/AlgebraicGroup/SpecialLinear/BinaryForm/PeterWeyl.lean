/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Simple.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.PeterWeyl
import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Decomposition
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.BinaryForm.Frobenius
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Characteristic

/-!
# The algebraic Peter–Weyl theorem for `SL₂`

Let `k` be a field. The simple rational representations of `SL₂` over `k` are the socles `L(d)`
of the binary forms of degree `d` (`TauCeti.SpecialLinear.binaryFormsSocle`), one for each
natural number `d`, that is, for each dominant weight of `SL₂`
(`TauCeti.SpecialLinear.existsUnique_hom_binaryFormsSocle_bijective_of_isSimpleOrder`). A linear
functional `φ` on `L(d)` and a vector `v` of `L(d)` have a matrix coefficient, the regular
function `g ↦ φ(g v)` on `SL₂`, and the matrix coefficients of all the `L(d)` assemble into one
linear map

```text
⨁_{d ≥ 0} L(d)* ⊗ L(d) → O(SL₂).
```

This file proves the following about it.

* Over every field, in every characteristic, the map is injective
  (`TauCeti.SpecialLinear.directSumMatrixCoefficientTensor_binaryFormsSocle_injective`): the
  coefficient spaces of the `L(d)` are independent, and the coefficient space of `L(d)` is
  `L(d)* ⊗ L(d)`. The field need not be algebraically closed, because the endomorphisms of each
  `L(d)` are scalars.
* Over a field of characteristic zero, where `SL₂` is linearly reductive, the map is an
  isomorphism (`TauCeti.SpecialLinear.peterWeylEquiv`): the coordinate ring of `SL₂` is the direct
  sum of the `L(d)* ⊗ L(d)` over the dominant weights `d`. In characteristic zero `L(d)` is all of
  the binary forms `R_d` of degree `d`
  (`TauCeti.SpecialLinear.binaryFormsSocle_eq_binaryForms_iff`), so this is the decomposition of
  the regular functions on `SL₂` into the spaces `R_d* ⊗ R_d`.
* The isomorphism is an isomorphism of representations of `SL₂ × SL₂`
  (`TauCeti.SpecialLinear.biregularCoact_peterWeylEquiv`), for the action
  `((a, b) · f)(g) = f(a⁻¹ g b)` on functions, the first factor acting on the `L(d)*` and the
  second on the `L(d)`.
* The map is surjective exactly when the field has characteristic zero: this is
  `TauCeti.SpecialLinear.directSumMatrixCoefficientTensor_binaryFormsSocle_surjective_iff_charZero`.
  Over every field its range is the sum of the coefficient spaces of all simple representations
  of `SL₂` (`TauCeti.SpecialLinear.iSup_matrixCoefficientSubmodule_binaryFormsSocle`), which
  contains the matrix coefficients of a representation exactly when that representation is
  completely reducible. The binary forms `R_d` are completely reducible only when they are simple
  (`TauCeti.SpecialLinear.isCompletelyReducible_binaryForms_iff`). So in characteristic `p` the
  matrix coefficients of the binary forms of degree `p * m`, `m > 0`, are regular functions on
  `SL₂` which are not all sums of matrix coefficients of simple representations
  (`TauCeti.SpecialLinear.not_matrixCoefficientSubmodule_binaryForms_mul_char_le_iSup`); the
  binary quadratic forms in characteristic two are the first example.

## Main declarations

* `TauCeti.SpecialLinear.directSumMatrixCoefficientTensor_binaryFormsSocle_injective`: the
  coefficient map of the simple representations of `SL₂` is injective over every field.
* `TauCeti.SpecialLinear.isCompletelyReducible_binaryForms_iff`: the binary forms of degree `d`
  are completely reducible exactly when they are simple.
* `TauCeti.SpecialLinear.matrixCoefficientSubmodule_binaryForms_le_iSup_iff`: the matrix
  coefficients of the binary forms of degree `d` are sums of matrix coefficients of simple
  representations exactly when the binary forms of degree `d` are simple.
* `TauCeti.SpecialLinear.directSumMatrixCoefficientTensor_binaryFormsSocle_surjective_iff_charZero`:
  the coefficient map is surjective exactly in characteristic zero.
* `TauCeti.SpecialLinear.peterWeylEquiv`: the algebraic Peter–Weyl isomorphism of `SL₂` in
  characteristic zero, indexed by the dominant weights.
* `TauCeti.SpecialLinear.peterWeylEquiv_symm_matrixCoefficient`: its inverse on a matrix
  coefficient.
* `TauCeti.SpecialLinear.biregularCoact_peterWeylEquiv`: its two-sided equivariance.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.7 and II.2.16.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 12 and Chapter 22.
-/

public noncomputable section

open scoped TensorProduct DirectSum

namespace TauCeti.SpecialLinear

universe u

variable (k : Type u) [Field k]

attribute [local instance] GeneralLinear.standardComodule standardComodule polynomialComodule

/-- **The matrix coefficients of the simple representations of `SL₂` are independent.** Over
every field, the coefficient map `⨁ L(d)* ⊗ L(d) → O(SL₂)` of the socles `L(d)` of the binary
forms, sending `φ ⊗ v` in the summand of `L(d)` to the function `g ↦ φ(g v)`, is injective. -/
theorem directSumMatrixCoefficientTensor_binaryFormsSocle_injective :
    Function.Injective (Comodule.directSumMatrixCoefficientTensor (R := k)
      (C := coordinateHopfAlgebra k 2) fun d : ℕ ↦ ↥(binaryFormsSocle k d)) :=
  Comodule.directSumMatrixCoefficientTensor_injective_of_forall_exists_eq_smul_id _
    (fun _ _ hde g ↦ hom_binaryFormsSocle_eq_zero_of_ne hde g)
    fun _ g ↦ exists_eq_smul_id_of_hom_binaryFormsSocle g

/-- Every simple right coideal of the coordinate ring of `SL₂` has a nonzero morphism to the
socle of the binary forms of some degree, to which it is isomorphic. -/
private theorem exists_hom_binaryFormsSocle_ne_zero_of_isAtom
    {S : Subcomodule k (coordinateHopfAlgebra k 2) (coordinateHopfAlgebra k 2)} (hS : IsAtom S) :
    ∃ d : ℕ, ∃ f : Comodule.Hom k (coordinateHopfAlgebra k 2) S (binaryFormsSocle k d), f ≠ 0 := by
  have := Subcomodule.isSimpleOrder_of_isAtom hS
  have := Comodule.nontrivial_of_isSimpleOrder k (coordinateHopfAlgebra k 2) S
  obtain ⟨d, g, hg⟩ := exists_hom_binaryFormsSocle_bijective_of_isSimpleOrder (k := k) (L := S)
  exact ⟨d, g, Comodule.Hom.ne_zero_of_injective hg.1⟩

/-! ### Complete reducibility and the sum of the simple coefficient spaces -/

variable {k} in
/-- **The binary forms of degree `d` are completely reducible exactly when they are simple,**
that is, exactly when they are equal to their socle. By
`TauCeti.SpecialLinear.binaryFormsSocle_eq_binaryForms_iff` this holds exactly when no binomial
coefficient `d choose n`, `n ≤ d`, vanishes in `k`. -/
theorem isCompletelyReducible_binaryForms_iff {d : ℕ} :
    Comodule.IsCompletelyReducible k (coordinateHopfAlgebra k 2) (binaryForms k d) ↔
      binaryFormsSocle k d = binaryForms k d := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subcomodule.isCompletelyReducible_of_isAtom
    (h ▸ isAtom_binaryFormsSocle)⟩
  -- A complement of the socle inside the binary forms is zero, as they are indecomposable.
  obtain ⟨Q, hQ, hdisjoint, hsup⟩ := h.exists_complement_of_le binaryFormsSocle_le_binaryForms
  rcases eq_bot_or_eq_bot_of_le_binaryForms_of_disjoint binaryFormsSocle_le_binaryForms hQ
    hdisjoint with h₀ | h₀
  · exact absurd h₀ binaryFormsSocle_ne_bot
  · rw [← hsup, h₀, sup_bot_eq]

/-- **The simple coefficient spaces of `SL₂`.** Over every field, the sum of the coefficient
spaces of all simple representations of `SL₂` is the sum of the coefficient spaces of the socles
`L(d)` of the binary forms. -/
theorem iSup_matrixCoefficientSubmodule_binaryFormsSocle :
    ⨆ d : ℕ, Comodule.matrixCoefficientSubmodule (R := k) (C := coordinateHopfAlgebra k 2)
        (M := binaryFormsSocle k d) =
      sSup (Comodule.simpleCoefficientSubmodules k (coordinateHopfAlgebra k 2)) := by
  refine le_antisymm (iSup_le fun d ↦ le_sSup
    Comodule.matrixCoefficientSubmodule_mem_simpleCoefficientSubmodules) (sSup_le fun P hP ↦ ?_)
  obtain ⟨M, hM, rfl⟩ := Comodule.mem_simpleCoefficientSubmodules.mp hP
  have := hM
  have := Comodule.nontrivial_of_isSimpleOrder k (coordinateHopfAlgebra k 2) M
  obtain ⟨d, g, hg⟩ := exists_hom_binaryFormsSocle_bijective_of_isSimpleOrder (k := k) (L := M)
  rw [Comodule.matrixCoefficientSubmodule_eq_of_ne_zero (Comodule.Hom.ne_zero_of_injective hg.1)]
  exact le_iSup (fun d : ℕ ↦ Comodule.matrixCoefficientSubmodule (R := k)
    (C := coordinateHopfAlgebra k 2) (M := binaryFormsSocle k d)) d

variable {k} in
/-- **The matrix coefficients of the binary forms of degree `d` lie in the sum of the coefficient
spaces of the simple representations of `SL₂` exactly when the binary forms of degree `d` are
simple,** that is, exactly when they are equal to their socle. -/
theorem matrixCoefficientSubmodule_binaryForms_le_iSup_iff {d : ℕ} :
    Comodule.matrixCoefficientSubmodule (R := k) (C := coordinateHopfAlgebra k 2)
        (M := binaryForms k d) ≤
      ⨆ e : ℕ, Comodule.matrixCoefficientSubmodule (R := k) (C := coordinateHopfAlgebra k 2)
        (M := binaryFormsSocle k e) ↔
      binaryFormsSocle k d = binaryForms k d := by
  rw [iSup_matrixCoefficientSubmodule_binaryFormsSocle,
    ← Comodule.isCompletelyReducible_iff_matrixCoefficientSubmodule_le_sSup,
    isCompletelyReducible_binaryForms_iff]

/-- **In characteristic `p`, the matrix coefficients of the binary forms of degree `p * m`,
`m > 0`, do not lie in the sum of the coefficient spaces of the simple representations of
`SL₂`.** For `p = 2` and `m = 1` these are the binary quadratic forms in characteristic two. -/
theorem not_matrixCoefficientSubmodule_binaryForms_mul_char_le_iSup (p : ℕ) [Fact p.Prime]
    [CharP k p] {m : ℕ} (hm : 0 < m) :
    ¬ Comodule.matrixCoefficientSubmodule (R := k) (C := coordinateHopfAlgebra k 2)
        (M := binaryForms k (p * m)) ≤
      ⨆ e : ℕ, Comodule.matrixCoefficientSubmodule (R := k) (C := coordinateHopfAlgebra k 2)
        (M := binaryFormsSocle k e) := fun h ↦
  not_isAtom_binaryForms_mul_char k p hm
    (matrixCoefficientSubmodule_binaryForms_le_iSup_iff.mp h ▸ isAtom_binaryFormsSocle)

/-- **The simple coefficient spaces exhaust the coordinate ring of `SL₂` exactly in
characteristic zero.** The coefficient map `⨁ L(d)* ⊗ L(d) → O(SL₂)` of the simple
representations of `SL₂` over a field `k` is surjective if and only if `k` has characteristic
zero. -/
theorem directSumMatrixCoefficientTensor_binaryFormsSocle_surjective_iff_charZero :
    Function.Surjective (Comodule.directSumMatrixCoefficientTensor (R := k)
      (C := coordinateHopfAlgebra k 2) fun d : ℕ ↦ ↥(binaryFormsSocle k d)) ↔ CharZero k := by
  rw [← LinearMap.range_eq_top, Comodule.range_directSumMatrixCoefficientTensor,
    iSup_matrixCoefficientSubmodule_binaryFormsSocle,
    ← Coalgebra.isLinearlyReductive_iff_sSup_simpleCoefficientSubmodules_eq_top,
    ← linearlyReductiveCommHopfAlgProperty_iff,
    linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra_iff k 2 le_rfl]

variable [CharZero k]

/-- **The algebraic Peter–Weyl theorem for `SL₂`.** Over a field of characteristic zero, the
coordinate ring of `SL₂` is the direct sum, over the dominant weights `d : ℕ`, of the spaces
`L(d)* ⊗ L(d)`, where `L(d)` is the simple representation of highest weight `d`: the socle of the
binary forms of degree `d`, which in characteristic zero is all of them. The isomorphism sends
`φ ⊗ v` in the summand of `L(d)` to the matrix coefficient `g ↦ φ(g v)`. The field need not be
algebraically closed. -/
def peterWeylEquiv :
    (⨁ d : ℕ, Module.Dual k (binaryFormsSocle k d) ⊗[k] binaryFormsSocle k d) ≃ₗ[k]
      coordinateHopfAlgebra k 2 :=
  Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId _
    ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
      (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k 2))
    (fun _ _ hde g ↦ hom_binaryFormsSocle_eq_zero_of_ne hde g)
    (fun _ g ↦ exists_eq_smul_id_of_hom_binaryFormsSocle g)
    fun _ hS ↦ exists_hom_binaryFormsSocle_ne_zero_of_isAtom k hS

/-- The Peter–Weyl isomorphism of `SL₂` is the assembled coefficient map of the simple
representations. -/
@[simp]
theorem coe_peterWeylEquiv :
    ⇑(peterWeylEquiv k) = Comodule.directSumMatrixCoefficientTensor (R := k)
      (C := coordinateHopfAlgebra k 2) fun d : ℕ ↦ ↥(binaryFormsSocle k d) :=
  Coalgebra.IsLinearlyReductive.coe_peterWeylEquivOfForallExistsEqSmulId ..

variable {k} in
/-- The inverse Peter–Weyl isomorphism of `SL₂` sends the matrix coefficient of a functional `φ`
on `L(d)` and a vector `v` of `L(d)` to `φ ⊗ v` in the summand of `L(d)`. -/
@[simp]
theorem peterWeylEquiv_symm_matrixCoefficient (d : ℕ)
    (φ : Module.Dual k (binaryFormsSocle k d)) (v : binaryFormsSocle k d) :
    (peterWeylEquiv k).symm
        (Comodule.matrixCoefficient (C := coordinateHopfAlgebra k 2) φ v) =
      DirectSum.lof k ℕ
        (fun d ↦ Module.Dual k (binaryFormsSocle k d) ⊗[k] binaryFormsSocle k d) d (φ ⊗ₜ v) :=
  Coalgebra.IsLinearlyReductive.peterWeylEquivOfForallExistsEqSmulId_symm_matrixCoefficient ..

variable {k} in
/-- **Two-sided equivariance of the Peter–Weyl isomorphism of `SL₂`.** In characteristic zero,
the isomorphism `⨁ L(d)* ⊗ L(d) ≃ O(SL₂)` intertwines the direct sum of the external coactions of
the dual representations `L(d)*` and the `L(d)` with the two-sided regular coaction. So it is an
isomorphism of representations of `SL₂ × SL₂`, where `(a, b)` acts on a function `f` by
`((a, b) · f)(g) = f(a⁻¹ g b)`, the first factor acts on the `L(d)*` and the second on the
`L(d)`. -/
theorem biregularCoact_peterWeylEquiv
    (x : ⨁ d : ℕ, Module.Dual k (binaryFormsSocle k d) ⊗[k] binaryFormsSocle k d) :
    letI : ∀ d : ℕ, Comodule k (coordinateHopfAlgebra k 2 ⊗[k] coordinateHopfAlgebra k 2)
        (Module.Dual k (binaryFormsSocle k d) ⊗[k] binaryFormsSocle k d) := fun d ↦
      letI := Comodule.dual k (coordinateHopfAlgebra k 2) (binaryFormsSocle k d)
      Comodule.externalTensor
    Comodule.biregularCoact k (coordinateHopfAlgebra k 2) (peterWeylEquiv k x) =
      (peterWeylEquiv k).toLinearMap.rTensor
        (coordinateHopfAlgebra k 2 ⊗[k] coordinateHopfAlgebra k 2)
        (Comodule.directSumCoact (R := k)
          (C := coordinateHopfAlgebra k 2 ⊗[k] coordinateHopfAlgebra k 2)
          (fun d : ℕ ↦ Module.Dual k (binaryFormsSocle k d) ⊗[k] binaryFormsSocle k d) x) :=
  Coalgebra.IsLinearlyReductive.biregularCoact_peterWeylEquivOfForallExistsEqSmulId ..

end TauCeti.SpecialLinear
