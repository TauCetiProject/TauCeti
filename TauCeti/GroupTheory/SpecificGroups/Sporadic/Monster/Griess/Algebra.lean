/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Sporadic.Monster.Griess.Even
public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.DiagonalExtension.Representation
public import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Commutant
import TauCeti.LinearAlgebra.Matrix.Dual.Basic

/-!
# The Griess algebra

Conway's construction of the Monster realizes the centralizer `G_x0` of an involution, of shape
`2^{1+24}.Co₁`, on the rational space `300_x ⊕ 98280_x ⊕ 98304_x` of dimension `196884`, which
carries the Griess algebra, a commutative nonassociative algebra with an invariant form. The
sum `300_x ⊕ 98280_x` of the first two summands is the even part
`TauCeti.BinaryGolay.GriessEven` of the algebra, with its product
`TauCeti.BinaryGolay.griessEvenMul` and its form `TauCeti.BinaryGolay.griessEvenForm`. This file
adds the summand `98304_x`, on which the central involution `x_{-1}` of `G_x0` acts by `-1`,
and constructs the whole algebra, following Conway: its product, its invariant form and its
identity.

The summand `98304_x` is the tensor product `4096_x ⊗ 24_x` of the space `4096_x` of the rational
functions on the Golay code, which carries the faithful irreducible representation `ρ` of Conway's
group `Q_x` (`TauCeti.BinaryCode.CodeLoop.DiagonalExtension.representation`), with the rational
space `24_x` of the Leech lattice `Λ`. Its form `TauCeti.BinaryGolay.griessOddForm` is the tensor
product of the standard form of `4096_x` with the form `B` of the lattice:
`(t ⊗ ℓ, t' ⊗ ℓ') = (t, t') B(ℓ, ℓ')`.

An element `r` of `Q_x` has the operator `ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))` on `98304_x`
(`TauCeti.BinaryGolay.griessOddOperator`), where `λ_r ⊗ λ_r` is the operator
`TauCeti.BinaryGolay.shortOperator` of `r`: the endomorphism `x ↦ B(λ_r, x) λ_r` for a minimal
vector `λ_r` of the Leech lattice below `r` when `r` is short, and zero otherwise. For a short
element `r` this operator is self-adjoint, and the operators of `r` and `x_{-1} r` are opposite.

The product `TauCeti.BinaryGolay.griessMul` extends the product of the even part. A vector of the
even part multiplies `98304_x` by the operator `TauCeti.BinaryGolay.griessEvenOddMul`, with

* `A * (t ⊗ ℓ) = t ⊗ (A ℓ + 1 / 8 tr(A) ℓ)` for a self-adjoint endomorphism `A`;
* `X_r * F = 1 / 8 (ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))) F` for Conway's vector `X_r` of a short
  element `r`.

The product `TauCeti.BinaryGolay.griessOddMul` of two vectors `F` and `G` of `98304_x` lies in
the even part. Its component in `300_x` is, for `F = t ⊗ ℓ` and `G = t' ⊗ ℓ'`, the operator
`(t, t') (1 / 2 (ℓ ⊗ ℓ' + ℓ' ⊗ ℓ) + 1 / 8 B(ℓ, ℓ'))`, where `ℓ ⊗ ℓ'` is the endomorphism
`x ↦ B(ℓ, x) ℓ'`, and its component in `98280_x` is the function with the value
`1 / 8 (F, (ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))) G)` at a short element `r`. This product is the adjoint
of the previous one: `(F * G, c) = (F, c * G)` for every vector `c` of the even part
(`TauCeti.BinaryGolay.griessEvenForm_griessOddMul`).

The form `TauCeti.BinaryGolay.griessForm` is the orthogonal sum of the forms of the even part and
of `98304_x`. It is symmetric and invariant, `(x * y, z) = (x, y * z)`
(`TauCeti.BinaryGolay.griessForm_griessMul`), the product is commutative
(`TauCeti.BinaryGolay.griessMul_comm`), and the identity of the even part is an identity of the
whole algebra (`TauCeti.BinaryGolay.griessMul_griessOne_left`).

The axis `v = 1 / 2 (λ_r ⊗ λ_r) - 2 X_r` of a short element `r`
(`TauCeti.BinaryGolay.griessAxis`) multiplies `98304_x` by
`1 / 4 (1 - ρ(r) ⊗ 1) + 1 / 2 (1 + ρ(r) ⊗ 1) (1 ⊗ (λ_r ⊗ λ_r))`
(`TauCeti.BinaryGolay.griessEvenOddMul_griessAxis`). So `v` has the eigenvalue `1 / 2` on the
vectors `F` with `(ρ(r) ⊗ 1) F = -F`, and on the vectors fixed by `ρ(r) ⊗ 1` it acts by
`1 ⊗ (λ_r ⊗ λ_r)`, an operator with the eigenvalues `4` and `0`, as the square of `λ_r ⊗ λ_r` is
four times `λ_r ⊗ λ_r`. As `v * v = 16 v`, these are the eigenvalues `1 / 32`, `1 / 4` and `0` of
the idempotent `v / 16`.

## Main definitions

* `TauCeti.BinaryGolay.GriessOdd`: the space `98304_x`.
* `TauCeti.BinaryGolay.griessOddForm`: its form.
* `TauCeti.BinaryGolay.griessOddOperator`: the operator `ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))`.
* `TauCeti.BinaryGolay.griessEvenOddMul`: the product of the even part with `98304_x`.
* `TauCeti.BinaryGolay.griessOddMul`: the product of two vectors of `98304_x`.
* `TauCeti.BinaryGolay.Griess`: the space `300_x ⊕ 98280_x ⊕ 98304_x`.
* `TauCeti.BinaryGolay.griessMul`: the product of the Griess algebra.
* `TauCeti.BinaryGolay.griessForm`: the invariant form.
* `TauCeti.BinaryGolay.griessOne`: the identity.

## Main results

* `TauCeti.BinaryGolay.finrank_griessOdd`, `TauCeti.BinaryGolay.finrank_griess`: the summand
  `98304_x` has dimension `98304`, and the Griess algebra has dimension `196884`.
* `TauCeti.BinaryGolay.griessMul_comm`: the product is commutative.
* `TauCeti.BinaryGolay.griessForm_griessMul`: the form is invariant.
* `TauCeti.BinaryGolay.isSymm_griessForm`: the form is symmetric.
* `TauCeti.BinaryGolay.griessMul_griessOne_left`: the identity.
* `TauCeti.BinaryGolay.isSelfAdjoint_griessOddOperator`: the operator of a short element on
  `98304_x` is self-adjoint.
* `TauCeti.BinaryGolay.griessOddForm_griessEvenOddMul`: the vectors of the even part act on
  `98304_x` by self-adjoint operators.
* `TauCeti.BinaryGolay.griessOddMul_comm`: the product of two vectors of `98304_x` is
  commutative.
* `TauCeti.BinaryGolay.griessEvenForm_griessOddMul`: the product of two vectors of `98304_x` is
  the adjoint of the action of the even part.
* `TauCeti.BinaryGolay.griessEvenOddMul_griessAxis`,
  `TauCeti.BinaryGolay.griessEvenOddMul_griessAxis_of_rTensor_eq_neg`,
  `TauCeti.BinaryGolay.griessEvenOddMul_griessAxis_of_rTensor_eq`: the action of an axis on
  `98304_x` and its eigenvalues.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math.
  **79** (1985), 513–540, §12.
* G. Höhn and M. Seysen, *The order of the Monster finite simple group*, arXiv:2508.01037,
  §2.1, Definition 2.3 and Lemma 2.4.
-/

public section

noncomputable section

namespace TauCeti.BinaryGolay

open BinaryCode CodeLoop Sporadic
open scoped TensorProduct

variable {θ : LoopFactorSet code}

/-! ### The summand `98304_x` -/

/-- **The summand `98304_x` of the Griess algebra**: the tensor product of the space `4096_x` of
the rational functions on the Golay code with the rational space of the Leech lattice. -/
abbrev GriessOdd : Type :=
  (code → ℚ) ⊗[ℚ] (Fin 24 → ℚ)

/-- **The form of the summand `98304_x` of the Griess algebra**: the tensor product of the
standard form on the functions on the Golay code with the form `B` of the Leech lattice, so that
`(t ⊗ ℓ, t' ⊗ ℓ') = (t, t') B(ℓ, ℓ')`. -/
def griessOddForm : LinearMap.BilinForm ℚ GriessOdd :=
  letI := Fintype.ofFinite code
  LinearMap.BilinForm.tmul (dotProductBilin ℚ ℚ) leechLattice.form

/-- The form of `98304_x` on pure tensors: `(t ⊗ ℓ, t' ⊗ ℓ') = (t, t') B(ℓ, ℓ')`. -/
@[simp]
theorem griessOddForm_tmul (t t' : code → ℚ) (ℓ ℓ' : Fin 24 → ℚ) :
    letI := Fintype.ofFinite code
    griessOddForm (t ⊗ₜ ℓ) (t' ⊗ₜ ℓ') = t ⬝ᵥ t' * leechLattice.form ℓ ℓ' :=
  LinearMap.BilinForm.tmul_apply_tmul _ _ _ _ _ _

/-- The form of the summand `98304_x` of the Griess algebra is symmetric. -/
theorem isSymm_griessOddForm : griessOddForm.IsSymm :=
  letI := Fintype.ofFinite code
  LinearMap.BilinForm.isSymm_iff.mpr <| LinearMap.IsSymm.tmul
    (LinearMap.BilinForm.isSymm_iff.mp isSymm_dotProductBilin)
    (LinearMap.BilinForm.isSymm_iff.mp leechLattice.isSymm)

/-- **The summand `98304_x` of the Griess algebra has dimension `98304 = 4096 * 24`.** -/
theorem finrank_griessOdd : Module.finrank ℚ GriessOdd = 98304 := by
  have := Fintype.ofFinite code
  rw [Module.finrank_tensorProduct, Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun,
    ← Nat.card_eq_fintype_card, natCard_code]

variable (θ) in
/-- **The operator of an element `r` of Conway's group `Q_x` on the summand `98304_x`**: the
tensor product `ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))` of the operator of `r` in the representation `4096_x`
with an endomorphism of the rational space of the Leech lattice. Conway's vector `X_r` of a short
element `r` multiplies `98304_x` by one eighth of this operator. -/
def griessOddOperator (x : DiagonalExtension θ) : Module.End ℚ GriessOdd :=
  TensorProduct.map (DiagonalExtension.representation ℚ θ x)
    (1 - (2 : ℚ) • (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)))

/-- The operator of an element `r` of `Q_x` on a pure tensor of `98304_x`:
`t ⊗ ℓ ↦ ρ(r) t ⊗ (ℓ - 2 (λ_r ⊗ λ_r) ℓ)`. -/
@[simp]
theorem griessOddOperator_tmul (x : DiagonalExtension θ) (t : code → ℚ) (ℓ : Fin 24 → ℚ) :
    griessOddOperator θ x (t ⊗ₜ ℓ) = DiagonalExtension.representation ℚ θ x t ⊗ₜ
      (ℓ - (2 : ℚ) • (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) ℓ) := by
  simp only [griessOddOperator, TensorProduct.map_tmul, LinearMap.sub_apply,
    one_apply_eq_self, LinearMap.smul_apply]

/-- The elements `r` and `x_{-1} r` of `Q_x` have opposite operators on `98304_x`. -/
@[simp]
theorem griessOddOperator_ofLoop_neg_one_mul (x : DiagonalExtension θ) :
    griessOddOperator θ (DiagonalExtension.ofLoop (-1) * x) = -griessOddOperator θ x := by
  refine TensorProduct.ext' fun t ℓ ↦ ?_
  simp only [griessOddOperator_tmul, map_mul, mul_apply_eq_comp,
    DiagonalExtension.representation_ofLoop_neg_one, shortOperator_ofLoop_neg_one_mul,
    TensorProduct.neg_tmul, LinearMap.neg_apply]

/-- **The operator of a short element of `Q_x` on `98304_x` is self-adjoint**: a short element
`r` is an involution, so that the isometry `ρ(r)` of `4096_x` is self-adjoint. -/
theorem isSelfAdjoint_griessOddOperator {x : DiagonalExtension θ} (hx : x ∈ shortElements θ) :
    griessOddForm.IsSelfAdjoint (griessOddOperator θ x) := by
  let _ : Fintype code := Fintype.ofFinite code
  have hρ : LinearMap.IsAdjointPair (dotProductBilin ℚ ℚ) (dotProductBilin ℚ ℚ)
      (DiagonalExtension.representation ℚ θ x) (DiagonalExtension.representation ℚ θ x) :=
    fun t t' ↦ by
      rw [(DiagonalExtension.isInvariantForm_representation_dotProductBilin ℚ θ).apply_left,
        inv_eq_of_mul_eq_one_left (mul_self_eq_one_of_mem_shortElements hx)]
  have hP : 1 - (2 : ℚ) • (shortOperator θ x : Module.End ℚ (Fin 24 → ℚ)) ∈
      leechLattice.form.selfAdjointSubmodule :=
    sub_mem LinearMap.isAdjointPair_one (Submodule.smul_mem _ _ (shortOperator θ x).property)
  exact hρ.tmul ((LinearMap.mem_selfAdjointSubmodule _).mp hP)

/-! ### The product of the even part with `98304_x` -/

variable (θ) in
/-- **The product of the even part of the Griess algebra with the summand `98304_x`**, as the
linear map sending a vector of the even part to its multiplication operator. A self-adjoint
endomorphism `A` acts by `t ⊗ ℓ ↦ t ⊗ (A ℓ + 1 / 8 tr(A) ℓ)`, and Conway's vector `X_r` of a
short element `r` acts by one eighth of the operator `ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))`. -/
def griessEvenOddMul : GriessEven θ →ₗ[ℚ] Module.End ℚ GriessOdd :=
  letI := Fintype.ofFinite (DiagonalExtension θ)
  (LinearMap.lTensorHom (code → ℚ) ∘ₗ
      (LinearMap.id + (1 / 8 : ℚ) • (LinearMap.trace ℚ (Fin 24 → ℚ)).smulRight 1) ∘ₗ
        leechLattice.form.selfAdjointSubmodule.subtype) ∘ₗ LinearMap.fst ℚ _ _ +
    ((1 / 16 : ℚ) • (Fintype.linearCombination ℚ (griessOddOperator θ) ∘ₗ
      (shortModule ℚ θ).subtype)) ∘ₗ LinearMap.snd ℚ _ _

/-- The product of a vector `a = (A, f)` of the even part of the Griess algebra with a vector `F`
of `98304_x` is `(1 ⊗ A) F + 1 / 8 tr(A) F + 1 / 16 ∑ f(r) (ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))) F`, the
sum over the elements `r` of `Q_x`. -/
theorem griessEvenOddMul_apply [Fintype (DiagonalExtension θ)] (a : GriessEven θ)
    (F : GriessOdd) :
    griessEvenOddMul θ a F = (a.1 : Module.End ℚ (Fin 24 → ℚ)).lTensor (code → ℚ) F +
      (1 / 8 * LinearMap.trace ℚ (Fin 24 → ℚ) a.1) • F +
        (1 / 16 : ℚ) • ∑ x, (a.2 : DiagonalExtension θ → ℚ) x • griessOddOperator θ x F := by
  obtain rfl : ‹Fintype (DiagonalExtension θ)› = Fintype.ofFinite _ := Subsingleton.elim _ _
  simp [griessEvenOddMul, Fintype.linearCombination_apply, mul_smul, Module.End.one_eq_id]

/-- The product of a self-adjoint endomorphism `A` with a pure tensor of `98304_x` is
`A * (t ⊗ ℓ) = t ⊗ (A ℓ + 1 / 8 tr(A) ℓ)`. -/
theorem griessEvenOddMul_operator_tmul (A : leechLattice.form.selfAdjointSubmodule)
    (t : code → ℚ) (ℓ : Fin 24 → ℚ) :
    griessEvenOddMul θ (A, 0) (t ⊗ₜ ℓ) =
      t ⊗ₜ ((A : Module.End ℚ (Fin 24 → ℚ)) ℓ +
        (1 / 8 * LinearMap.trace ℚ (Fin 24 → ℚ) A) • ℓ) := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  rw [griessEvenOddMul_apply]
  simp [TensorProduct.tmul_add, TensorProduct.tmul_smul]

/-- The product of Conway's vector `X_r` of a short element `r` with a vector `F` of `98304_x` is
`X_r * F = 1 / 8 (ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))) F`. -/
theorem griessEvenOddMul_shortVector (r : shortElements θ) (F : GriessOdd) :
    griessEvenOddMul θ (0, shortVector ℚ θ r) F =
      (1 / 8 : ℚ) • griessOddOperator θ r F := by
  classical
  have := Fintype.ofFinite (DiagonalExtension θ)
  have hsum := sum_oddSingle_smul (DiagonalExtension.ofLoop (-1) * ·) (r : DiagonalExtension θ)
    (1 : ℚ) fun x ↦ griessOddOperator θ x F
  rw [griessEvenOddMul_apply, coe_shortVector, hsum]
  simp only [ZeroMemClass.coe_zero, LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero,
    mul_zero, zero_smul, zero_add, griessOddOperator_ofLoop_neg_one_mul, LinearMap.neg_apply]
  module

/-- **The vectors of the even part of the Griess algebra act on `98304_x` by self-adjoint
operators**: `(a * F, G) = (F, a * G)`. -/
theorem griessOddForm_griessEvenOddMul (a : GriessEven θ) (F G : GriessOdd) :
    griessOddForm (griessEvenOddMul θ a F) G = griessOddForm F (griessEvenOddMul θ a G) := by
  let _ : Fintype code := Fintype.ofFinite code
  have := Fintype.ofFinite (DiagonalExtension θ)
  have h₁ : griessOddForm ((a.1 : Module.End ℚ (Fin 24 → ℚ)).lTensor (code → ℚ) F) G =
      griessOddForm F ((a.1 : Module.End ℚ (Fin 24 → ℚ)).lTensor (code → ℚ) G) :=
    (LinearMap.isAdjointPair_one (B := dotProductBilin ℚ ℚ)).tmul
      ((LinearMap.mem_selfAdjointSubmodule _).mp a.1.property) F G
  have h₂ (x : DiagonalExtension θ) :
      (a.2 : DiagonalExtension θ → ℚ) x * griessOddForm (griessOddOperator θ x F) G =
        (a.2 : DiagonalExtension θ → ℚ) x * griessOddForm F (griessOddOperator θ x G) := by
    by_cases hx : x ∈ shortElements θ
    · rw [isSelfAdjoint_griessOddOperator hx F G]
    · rw [apply_eq_zero_of_mem_oddSupported a.2.property hx, zero_mul, zero_mul]
  simp only [griessEvenOddMul_apply, map_add, map_smul, map_sum, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, h₁, h₂]

/-! ### The product of two vectors of `98304_x` -/

/-- The bilinear map sending two vectors `ℓ` and `ℓ'` of the rational space of the Leech lattice
to the endomorphism `1 / 2 (ℓ ⊗ ℓ' + ℓ' ⊗ ℓ) + 1 / 8 B(ℓ, ℓ')`, where `ℓ ⊗ ℓ'` is
`x ↦ B(ℓ, x) ℓ'`. -/
private def oddMulOperatorAmbient :
    (Fin 24 → ℚ) →ₗ[ℚ] (Fin 24 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 24 → ℚ) :=
  (1 / 2 : ℚ) • (LinearMap.smulRightₗ ∘ₗ leechLattice.form +
      (LinearMap.smulRightₗ ∘ₗ leechLattice.form).flip) +
    (1 / 8 : ℚ) • leechLattice.form.compr₂ (LinearMap.toSpanSingleton ℚ _ 1)

private theorem oddMulOperatorAmbient_apply (ℓ ℓ' : Fin 24 → ℚ) :
    oddMulOperatorAmbient ℓ ℓ' =
      (1 / 2 : ℚ) • ((leechLattice.form ℓ).smulRight ℓ' + (leechLattice.form ℓ').smulRight ℓ) +
        (1 / 8 * leechLattice.form ℓ ℓ') • 1 := by
  simp only [oddMulOperatorAmbient, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smulRightₗ_apply,
    LinearMap.compr₂_apply, LinearMap.toSpanSingleton_apply, mul_smul]

private theorem oddMulOperatorAmbient_mem (ℓ ℓ' : Fin 24 → ℚ) :
    oddMulOperatorAmbient ℓ ℓ' ∈
      LinearMap.range leechLattice.form.selfAdjointSubmodule.subtype := by
  rw [Submodule.range_subtype, oddMulOperatorAmbient_apply]
  exact add_mem
    (Submodule.smul_mem _ _ (leechLattice.isSymm.isSelfAdjoint_smulRight_add_smulRight ℓ ℓ'))
    (Submodule.smul_mem _ _ LinearMap.isAdjointPair_one)

/-- The component in `300_x` of the product of two vectors of `98304_x`: the tensor product of
the standard form on the functions on the Golay code with the bilinear map
`(ℓ, ℓ') ↦ 1 / 2 (ℓ ⊗ ℓ' + ℓ' ⊗ ℓ) + 1 / 8 B(ℓ, ℓ')`. -/
private def oddMulOperator :
    GriessOdd →ₗ[ℚ] GriessOdd →ₗ[ℚ] leechLattice.form.selfAdjointSubmodule :=
  letI := Fintype.ofFinite code
  (LinearMap.BilinMap.tmul (dotProductBilin ℚ ℚ)
    (LinearMap.codRestrict₂ oddMulOperatorAmbient leechLattice.form.selfAdjointSubmodule.subtype
      (Submodule.injective_subtype _) oddMulOperatorAmbient_mem)).compr₂
    (TensorProduct.lid ℚ _).toLinearMap

private theorem coe_oddMulOperator_tmul (t t' : code → ℚ) (ℓ ℓ' : Fin 24 → ℚ) :
    letI := Fintype.ofFinite code
    (oddMulOperator (t ⊗ₜ ℓ) (t' ⊗ₜ ℓ') : Module.End ℚ (Fin 24 → ℚ)) =
      (t ⬝ᵥ t') • oddMulOperatorAmbient ℓ ℓ' := by
  simp only [oddMulOperator, LinearMap.compr₂_apply, LinearMap.BilinMap.tensorDistrib_tmul,
    LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, Submodule.coe_smul,
    dotProductBilin_apply_apply]
  rw [← Submodule.subtype_apply, LinearMap.codRestrict₂_apply]

variable (θ) in
/-- The component in `98280_x` of the product of two vectors `F` and `G` of `98304_x`: the
function on `Q_x` with the value `1 / 8 (F, (ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))) G)` at a short element
`r`, and zero at the other elements. -/
private def oddMulFunction : GriessOdd →ₗ[ℚ] GriessOdd →ₗ[ℚ] DiagonalExtension θ → ℚ :=
  (TensorProduct.mk ℚ GriessOdd GriessOdd).compr₂ (LinearMap.pi fun x ↦
    TensorProduct.lift ((1 / 8 : ℚ) • (shortElements θ).indicator
      (fun x ↦ griessOddForm.compl₂ (griessOddOperator θ x)) x))

private theorem oddMulFunction_apply (F G : GriessOdd) (x : DiagonalExtension θ) :
    oddMulFunction θ F G x = 1 / 8 * (shortElements θ).indicator
      (fun x ↦ griessOddForm F (griessOddOperator θ x G)) x := by
  by_cases hx : x ∈ shortElements θ <;> simp [oddMulFunction, hx]

private theorem oddMulFunction_mem (F G : GriessOdd) :
    oddMulFunction θ F G ∈ LinearMap.range (shortModule ℚ θ).subtype := by
  rw [Submodule.range_subtype]
  refine mem_oddSupported_iff.mpr ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ shortElements θ
    · simp [oddMulFunction_apply, hx, ofLoop_neg_one_mul_mem_shortElements_iff.mpr hx]
    · simp [oddMulFunction_apply, hx, ofLoop_neg_one_mul_mem_shortElements_iff.not.mpr hx]
  · simp [oddMulFunction_apply, hx]

variable (θ) in
/-- **The product of two vectors of the summand `98304_x` of the Griess algebra**, a vector of
the even part `300_x ⊕ 98280_x`, as a bilinear map. For `F = t ⊗ ℓ` and `G = t' ⊗ ℓ'` its
component in `300_x` is `(t, t') (1 / 2 (ℓ ⊗ ℓ' + ℓ' ⊗ ℓ) + 1 / 8 B(ℓ, ℓ'))`, where `ℓ ⊗ ℓ'` is
the endomorphism `x ↦ B(ℓ, x) ℓ'`, and its component in `98280_x` is the function with the value
`1 / 8 (F, (ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))) G)` at a short element `r`. -/
def griessOddMul : GriessOdd →ₗ[ℚ] GriessOdd →ₗ[ℚ] GriessEven θ :=
  oddMulOperator.compr₂ (LinearMap.inl ℚ _ _) +
    (LinearMap.codRestrict₂ (oddMulFunction θ) (shortModule ℚ θ).subtype
      (Submodule.injective_subtype _) oddMulFunction_mem).compr₂ (LinearMap.inr ℚ _ _)

/-- The component in `300_x` of the product of two pure tensors of `98304_x`:
`(t, t') (1 / 2 (ℓ ⊗ ℓ' + ℓ' ⊗ ℓ) + 1 / 8 B(ℓ, ℓ'))`, where `ℓ ⊗ ℓ'` is the endomorphism
`x ↦ B(ℓ, x) ℓ'`. -/
theorem coe_fst_griessOddMul_tmul (t t' : code → ℚ) (ℓ ℓ' : Fin 24 → ℚ) :
    letI := Fintype.ofFinite code
    ((griessOddMul θ (t ⊗ₜ ℓ) (t' ⊗ₜ ℓ')).1 : Module.End ℚ (Fin 24 → ℚ)) =
      (t ⬝ᵥ t') • ((1 / 2 : ℚ) • ((leechLattice.form ℓ).smulRight ℓ' +
        (leechLattice.form ℓ').smulRight ℓ) + (1 / 8 * leechLattice.form ℓ ℓ') • 1) := by
  rw [← oddMulOperatorAmbient_apply, ← coe_oddMulOperator_tmul]
  simp [griessOddMul]

/-- The component in `98280_x` of the product of two vectors `F` and `G` of `98304_x`: its value
at a short element `r` is `1 / 8 (F, (ρ(r) ⊗ (1 - 2 (λ_r ⊗ λ_r))) G)`. -/
theorem snd_griessOddMul_apply (F G : GriessOdd) (x : DiagonalExtension θ) :
    ((griessOddMul θ F G).2 : DiagonalExtension θ → ℚ) x = 1 / 8 * (shortElements θ).indicator
      (fun x ↦ griessOddForm F (griessOddOperator θ x G)) x := by
  have h := LinearMap.codRestrict₂_apply (oddMulFunction θ) (shortModule ℚ θ).subtype
    (Submodule.injective_subtype _) oddMulFunction_mem F G
  rw [← oddMulFunction_apply, ← h, Submodule.subtype_apply]
  simp [griessOddMul]

/-- **The product of two vectors of `98304_x` is commutative.** -/
theorem griessOddMul_comm (F G : GriessOdd) : griessOddMul θ F G = griessOddMul θ G F := by
  let _ : Fintype code := Fintype.ofFinite code
  suffices h : griessOddMul θ = (griessOddMul θ).flip from congr($h F G)
  refine TensorProduct.ext' fun t ℓ ↦ TensorProduct.ext' fun t' ℓ' ↦ ?_
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun x ↦ ?_))
  · simp only [LinearMap.flip_apply, coe_fst_griessOddMul_tmul, dotProduct_comm t' t,
      leechLattice.isSymm.eq ℓ' ℓ, add_comm ((leechLattice.form ℓ').smulRight ℓ)]
  · rw [LinearMap.flip_apply, snd_griessOddMul_apply, snd_griessOddMul_apply]
    by_cases hx : x ∈ shortElements θ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ← isSelfAdjoint_griessOddOperator hx, isSymm_griessOddForm.eq]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- **The product of two vectors of `98304_x` is the adjoint of the action of the even part of
the Griess algebra**: `(F * G, c) = (F, c * G)` for vectors `F` and `G` of `98304_x` and a vector
`c` of the even part. -/
theorem griessEvenForm_griessOddMul (F G : GriessOdd) (c : GriessEven θ) :
    griessEvenForm θ (griessOddMul θ F G) c = griessOddForm F (griessEvenOddMul θ c G) := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  rw [(isSymm_griessEvenForm θ).eq]
  suffices h : (griessOddMul θ).compr₂ (griessEvenForm θ c) =
      griessOddForm.compl₂ (griessEvenOddMul θ c) from congr($h F G)
  refine TensorProduct.ext' fun t ℓ ↦ TensorProduct.ext' fun t' ℓ' ↦ ?_
  have hc := (LinearMap.mem_selfAdjointSubmodule _).mp c.1.property
  -- The component in `300_x`: the trace of `C (ℓ' ⊗ ℓ)` is `B(ℓ', C ℓ) = B(ℓ, C ℓ')`.
  have hop : leechLattice.form ℓ' ((c.1 : Module.End ℚ (Fin 24 → ℚ)) ℓ) =
      leechLattice.form ℓ ((c.1 : Module.End ℚ (Fin 24 → ℚ)) ℓ') :=
    (leechLattice.isSymm.eq _ _).trans (hc ℓ ℓ')
  -- The component in `98280_x`: the function `c.2` vanishes off the short elements.
  have hfun (x : DiagonalExtension θ) : (c.2 : DiagonalExtension θ → ℚ) x *
      ((griessOddMul θ (t ⊗ₜ ℓ) (t' ⊗ₜ ℓ')).2 : DiagonalExtension θ → ℚ) x =
        1 / 8 * ((c.2 : DiagonalExtension θ → ℚ) x * griessOddForm (t ⊗ₜ ℓ)
          (griessOddOperator θ x (t' ⊗ₜ ℓ'))) := by
    rw [snd_griessOddMul_apply]
    by_cases hx : x ∈ shortElements θ
    · rw [Set.indicator_of_mem hx, mul_left_comm]
    · rw [apply_eq_zero_of_mem_oddSupported c.2.property hx, zero_mul, zero_mul, mul_zero]
  simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, griessEvenForm_apply,
    griessEvenOddMul_apply, coe_fst_griessOddMul_tmul, hfun, mul_add, mul_smul_comm, map_add,
    map_smul, LinearMap.trace_mul_smulRight, hop, mul_one, map_sum, LinearMap.lTensor_tmul,
    griessOddForm_tmul, smul_eq_mul, ← Finset.mul_sum]
  ring

/-! ### The Griess algebra -/

variable (θ) in
/-- **The Griess algebra**: the rational space `300_x ⊕ 98280_x ⊕ 98304_x` of dimension
`196884`, the sum of the even part `300_x ⊕ 98280_x` and of the summand `98304_x`. -/
abbrev Griess : Type :=
  GriessEven θ × GriessOdd

variable (θ) in
/-- **The Griess algebra has dimension `196884 = 300 + 98280 + 98304`.** -/
theorem finrank_griess : Module.finrank ℚ (Griess θ) = 196884 := by
  -- Instance synthesis does not find the additive group structure of the submodule.
  have : Module.Free ℚ leechLattice.form.selfAdjointSubmodule :=
    @Module.Free.of_divisionRing ℚ _ _ (Submodule.addCommGroup _) _
  rw [Module.finrank_prod, Module.finrank_prod, Co0.finrank_selfAdjointSubmodule,
    finrank_shortModule, finrank_griessOdd]

variable (θ) in
/-- **The product of the Griess algebra**, as a bilinear map: for vectors `a`, `b` of the even
part and `F`, `G` of `98304_x`, the product of `(a, F)` and `(b, G)` is
`(a * b + F * G, a * G + b * F)`. -/
def griessMul : Griess θ →ₗ[ℚ] Griess θ →ₗ[ℚ] Griess θ :=
  ((griessEvenMul θ).compl₁₂ (LinearMap.fst ℚ _ _) (LinearMap.fst ℚ _ _) +
      (griessOddMul θ).compl₁₂ (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _)).compr₂
        (LinearMap.inl ℚ _ _) +
    ((griessEvenOddMul θ).compl₁₂ (LinearMap.fst ℚ _ _) (LinearMap.snd ℚ _ _) +
      ((griessEvenOddMul θ).compl₁₂ (LinearMap.fst ℚ _ _) (LinearMap.snd ℚ _ _)).flip).compr₂
        (LinearMap.inr ℚ _ _)

/-- The product of the Griess algebra: the product of `(a, F)` and `(b, G)` is
`(a * b + F * G, a * G + b * F)`. -/
theorem griessMul_apply (x y : Griess θ) :
    griessMul θ x y = (griessEvenMul θ x.1 y.1 + griessOddMul θ x.2 y.2,
      griessEvenOddMul θ x.1 y.2 + griessEvenOddMul θ y.1 x.2) := by
  simp [griessMul]

/-- **The product of the Griess algebra is commutative.** -/
theorem griessMul_comm (x y : Griess θ) : griessMul θ x y = griessMul θ y x := by
  rw [griessMul_apply, griessMul_apply, griessEvenMul_comm, griessOddMul_comm, add_comm
    (griessEvenOddMul θ x.1 y.2)]

variable (θ) in
/-- **The invariant form of the Griess algebra**: the orthogonal sum of the form of the even part
`300_x ⊕ 98280_x` and of the form of `98304_x`. -/
def griessForm : LinearMap.BilinForm ℚ (Griess θ) :=
  (griessEvenForm θ).compl₁₂ (LinearMap.fst ℚ _ _) (LinearMap.fst ℚ _ _) +
    griessOddForm.compl₁₂ (LinearMap.snd ℚ _ _) (LinearMap.snd ℚ _ _)

/-- The invariant form of the Griess algebra: the form of `(a, F)` and `(b, G)` is
`(a, b) + (F, G)`. -/
theorem griessForm_apply (x y : Griess θ) :
    griessForm θ x y = griessEvenForm θ x.1 y.1 + griessOddForm x.2 y.2 := by
  simp [griessForm]

variable (θ) in
/-- The invariant form of the Griess algebra is symmetric. -/
theorem isSymm_griessForm : (griessForm θ).IsSymm :=
  ⟨fun x y ↦ by
    rw [griessForm_apply, griessForm_apply, (isSymm_griessEvenForm θ).eq,
      isSymm_griessOddForm.eq]⟩

/-- **The form of the Griess algebra is invariant**: `(x * y, z) = (x, y * z)`, so that the
multiplication by a vector is a self-adjoint operator. -/
theorem griessForm_griessMul (x y z : Griess θ) :
    griessForm θ (griessMul θ x y) z = griessForm θ x (griessMul θ y z) := by
  have h : griessOddForm (griessEvenOddMul θ x.1 y.2) z.2 =
      griessEvenForm θ x.1 (griessOddMul θ y.2 z.2) := by
    rw [(isSymm_griessEvenForm θ).eq, griessEvenForm_griessOddMul, griessOddForm_griessEvenOddMul,
      isSymm_griessOddForm.eq]
  simp only [griessForm_apply, griessMul_apply, map_add, LinearMap.add_apply,
    griessEvenForm_griessEvenMul, griessEvenForm_griessOddMul, griessOddForm_griessEvenOddMul, h]
  ring

variable (θ) in
/-- **The identity of the Griess algebra**, as a vector of `300_x ⊕ 98280_x ⊕ 98304_x`: the
identity `TauCeti.BinaryGolay.griessEvenOne` of the even part. -/
def griessOne : Griess θ :=
  (griessEvenOne θ, 0)

/-- The component in the even part of the identity of the Griess algebra. -/
@[simp]
theorem fst_griessOne : (griessOne θ).1 = griessEvenOne θ :=
  (rfl)

/-- The component in `98304_x` of the identity of the Griess algebra is zero. -/
@[simp]
theorem snd_griessOne : (griessOne θ).2 = 0 :=
  (rfl)

/-- The identity of the Griess algebra acts on `98304_x` as the identity: the identity
endomorphism has trace `24`, and `1 / 4 + 24 / 32 = 1`. -/
@[simp]
theorem griessEvenOddMul_griessEvenOne (F : GriessOdd) :
    griessEvenOddMul θ (griessEvenOne θ) F = F := by
  have := Fintype.ofFinite (DiagonalExtension θ)
  rw [griessEvenOddMul_apply]
  simp only [coe_fst_griessEvenOne, snd_griessEvenOne, Module.End.one_eq_id,
    LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    map_smul, LinearMap.trace_id, Module.finrank_fin_fun, smul_eq_mul, ZeroMemClass.coe_zero,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, smul_zero, add_zero]
  module

/-- **The vector `TauCeti.BinaryGolay.griessOne` is an identity** for the product of the Griess
algebra. -/
@[simp]
theorem griessMul_griessOne_left (x : Griess θ) : griessMul θ (griessOne θ) x = x := by
  simp [griessMul_apply]

/-- The vector `TauCeti.BinaryGolay.griessOne` is an identity for the product of the Griess
algebra, on the right. -/
@[simp]
theorem griessMul_griessOne_right (x : Griess θ) : griessMul θ x (griessOne θ) = x := by
  rw [griessMul_comm, griessMul_griessOne_left]

/-! ### The axes on `98304_x` -/

/-- **The action of an axis on the summand `98304_x`**: the axis
`v = 1 / 2 (λ_r ⊗ λ_r) - 2 X_r` of a short element `r` multiplies a vector `F` by
`1 / 4 (F - (ρ(r) ⊗ 1) F) + 1 / 2 (1 ⊗ (λ_r ⊗ λ_r)) (F + (ρ(r) ⊗ 1) F)`. -/
theorem griessEvenOddMul_griessAxis (r : shortElements θ) (F : GriessOdd) :
    griessEvenOddMul θ (griessAxis θ r) F =
      (1 / 4 : ℚ) • (F - (DiagonalExtension.representation ℚ θ r).rTensor (Fin 24 → ℚ) F) +
        (1 / 2 : ℚ) • (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)).lTensor (code → ℚ)
          (F + (DiagonalExtension.representation ℚ θ r).rTensor (Fin 24 → ℚ) F) := by
  have h₁ : griessEvenOddMul θ (shortOperator θ r, 0) =
      (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)).lTensor (code → ℚ) + (1 / 2 : ℚ) • 1 := by
    refine TensorProduct.ext' fun t ℓ ↦ ?_
    simp only [griessEvenOddMul_operator_tmul, trace_shortOperator r.property,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, LinearMap.add_apply,
      LinearMap.lTensor_tmul, LinearMap.smul_apply, one_apply_eq_self]
    norm_num
  have h₂ : griessOddOperator θ r = (DiagonalExtension.representation ℚ θ r).rTensor _ -
      (2 : ℚ) • (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)).lTensor (code → ℚ) ∘ₗ
        (DiagonalExtension.representation ℚ θ r).rTensor _ :=
    TensorProduct.ext' fun t ℓ ↦ by
      simp [TensorProduct.tmul_sub, TensorProduct.tmul_smul]
  rw [griessAxis_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h₁,
    griessEvenOddMul_shortVector, h₂, LinearMap.sub_apply, LinearMap.comp_apply,
    one_apply_eq_self]
  module

/-- **An axis has the eigenvalue `1 / 2` on the vectors of `98304_x` negated by `ρ(r) ⊗ 1`**:
if `(ρ(r) ⊗ 1) F = -F`, the axis `v` of the short element `r` satisfies `v * F = 1 / 2 F`. As
`v * v = 16 v`, this is the eigenvalue `1 / 32` of the idempotent `v / 16`. -/
theorem griessEvenOddMul_griessAxis_of_rTensor_eq_neg {r : shortElements θ} {F : GriessOdd}
    (hF : (DiagonalExtension.representation ℚ θ r).rTensor (Fin 24 → ℚ) F = -F) :
    griessEvenOddMul θ (griessAxis θ r) F = (1 / 2 : ℚ) • F := by
  rw [griessEvenOddMul_griessAxis, hF, add_neg_cancel, map_zero]
  module

/-- **An axis acts by `1 ⊗ (λ_r ⊗ λ_r)` on the vectors of `98304_x` fixed by `ρ(r) ⊗ 1`**: if
`(ρ(r) ⊗ 1) F = F`, the axis `v` of the short element `r` satisfies
`v * F = (1 ⊗ (λ_r ⊗ λ_r)) F`. The square of the operator `λ_r ⊗ λ_r` is four times the operator
(`TauCeti.BinaryGolay.shortOperator_mul_self`), so its eigenvalues are `4` and `0`: these are the
eigenvalues `1 / 4` and `0` of the idempotent `v / 16`. -/
theorem griessEvenOddMul_griessAxis_of_rTensor_eq {r : shortElements θ} {F : GriessOdd}
    (hF : (DiagonalExtension.representation ℚ θ r).rTensor (Fin 24 → ℚ) F = F) :
    griessEvenOddMul θ (griessAxis θ r) F =
      (shortOperator θ r : Module.End ℚ (Fin 24 → ℚ)).lTensor (code → ℚ) F := by
  rw [griessEvenOddMul_griessAxis, hF, ← two_smul ℚ F, map_smul]
  module

end TauCeti.BinaryGolay
