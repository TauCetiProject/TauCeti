/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.NumberTheory.Modular.SpecialLinearPresentation
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Homomorphisms out of `SL(2, ℤ)` in the coordinates `S`, `T`

Write `S = (0 -1; 1 0)` and `T = (1 1; 0 1)`. A monoid homomorphism `ρ` out of `SL(2, ℤ)` is
determined by the pair `A = ρ S`, `B = ρ T`, and a pair `(A, B)` in a monoid `M` arises in this
way exactly when

`A⁴ = 1` and `(A B)³ = A²`.

These are the relations `S⁴ = 1` and `S² = R³` of the amalgam presentation
`TauCeti.ModularGroup.slPresentation`, rewritten in terms of `T = S⁻¹ R`. The two equations
already force `A` and `B` to be invertible, so no invertibility witness is needed, and the target
may be any monoid: a group, the endomorphisms `Module.End k V` of a module (so that the
homomorphism is a `Representation k SL(2, ℤ) V`), or a matrix ring. The order of the product
matters: the relation is about `A B`, the image of `R = S T`, not `B A`.

A word in `S^{±1}`, `T^{±1}`, encoded as an element of `FreeGroup (Fin 2)` with `0 ↦ S` and
`1 ↦ T`, is sent by `ρ` to the same word evaluated in `A^{±1}`, `B^{±1}`, in the same order; every
element of `SL(2, ℤ)` is such a word.

Projective data are corrected by scalars: if `A⁴ = a • 1` and `(A B)³ = b • A²` for scalars `a`,
`b` of a commutative monoid `k` acting on `M`, then any `λ`, `μ` with `λ⁴ a = 1` and `λ μ³ b = 1`
make `(λ • A, μ • B)` satisfy the exact relations. The central element `-1 = S²` is then sent to
`λ² • A²`, so different choices of `λ` can change the sign by which `-1` acts.

## Main declarations

* `TauCeti.ModularGroup.monoidHom_ext`: homomorphisms out of `SL(2, ℤ)` agreeing on `S` and `T`
  are equal.
* `TauCeti.ModularGroup.slLiftST`: the homomorphism `SL(2, ℤ) →* M` with `S ↦ A` and `T ↦ B`,
  for `A⁴ = 1` and `(A B)³ = A²` in a monoid `M`.
* `TauCeti.ModularGroup.monoidHomEquiv`: homomorphisms `SL(2, ℤ) →* M` correspond to pairs
  `(A, B)` satisfying these two relations.
* `TauCeti.ModularGroup.slLiftST_freeGroupLift`: evaluation of words in `S^{±1}`, `T^{±1}`.
* `TauCeti.ModularGroup.slLiftSMul`: the homomorphism attached to scalar corrections
  `(λ • A, μ • B)` of a projective pair.

## References

* K. Conrad, *SL₂(ℤ)*, expository notes, Theorem 1.1 and Appendix C, for the generators `S`, `T`
  and the relations `S⁴ = 1`, `S² = (S T)³`.
-/

public section

open scoped MatrixGroups
open ModularGroup

namespace TauCeti.ModularGroup

section Monoid

variable {M : Type*} [Monoid M]

/-- Two monoid homomorphisms out of `SL(2, ℤ)` that agree on `S` and on `T` are equal, since `S`
and `T` generate `SL(2, ℤ)`. -/
@[ext]
theorem monoidHom_ext {f g : SL(2, ℤ) →* M} (hS : f S = g S) (hT : f T = g T) : f = g :=
  MonoidHom.eq_of_eqOn_dense SpecialLinearGroup.SL2Z_generators <| by
    rintro _ (rfl | rfl) <;> assumption

/-- The image of `S` under a homomorphism out of `SL(2, ℤ)` has order dividing `4`. -/
theorem map_S_pow_four (f : SL(2, ℤ) →* M) : f S ^ 4 = 1 := by
  rw [← map_pow, S_pow_four, map_one]

/-- The images `A = f S` and `B = f T` of the generators under a homomorphism out of `SL(2, ℤ)`
satisfy `(A B)³ = A²`: both sides are the image of `-1`. -/
theorem map_S_mul_map_T_pow_three (f : SL(2, ℤ) →* M) : (f S * f T) ^ 3 = f S ^ 2 := by
  rw [← map_mul, ← R_def, ← map_pow, ← map_pow, R_pow_three, S_sq]

variable {a b : M}

variable (a b) in
/-- **Generator certificate for `SL(2, ℤ)` in the coordinates `S`, `T`.** Elements `a`, `b` of a
monoid with `a⁴ = 1` and `(a b)³ = a²` define the homomorphism `SL(2, ℤ) →* M` sending `S` to `a`
and `T` to `b` (`slLiftST_S`, `slLiftST_T`); it is unique by `monoidHom_ext`. For
`M = Module.End k V` this is a representation of `SL(2, ℤ)` on `V`. -/
noncomputable def slLiftST (h4 : a ^ 4 = 1) (h3 : (a * b) ^ 3 = a ^ 2) : SL(2, ℤ) →* M :=
  (Units.coeHom M).comp <|
    slLift (Units.ofPowEqOne a 4 h4 four_ne_zero)
      ((isUnit_pow_iff three_ne_zero).mp <| h3 ▸ (IsUnit.of_pow_eq_one h4 four_ne_zero).pow 2).unit
      (Units.pow_ofPowEqOne h4 four_ne_zero) (Units.ext <| by simp [h3])

variable (h4 : a ^ 4 = 1) (h3 : (a * b) ^ 3 = a ^ 2)

/-- The homomorphism `slLiftST a b h4 h3` sends `S` to `a`. -/
@[simp]
theorem slLiftST_S : slLiftST a b h4 h3 S = a := by
  simp [slLiftST]

/-- The homomorphism `slLiftST a b h4 h3` sends `R = S T` to `a b`. -/
@[simp]
theorem slLiftST_R : slLiftST a b h4 h3 R = a * b := by
  simp [slLiftST]

/-- The homomorphism `slLiftST a b h4 h3` sends `T` to `b`. -/
@[simp]
theorem slLiftST_T : slLiftST a b h4 h3 T = b :=
  (IsUnit.of_pow_eq_one h4 four_ne_zero).mul_left_cancel <| by
    simpa [R_def] using slLiftST_R h4 h3

/-- The homomorphism `slLiftST a b h4 h3` sends the central element `-1 = S²` to `a²`. -/
@[simp]
theorem slLiftST_neg_one : slLiftST a b h4 h3 (-1) = a ^ 2 := by
  rw [← S_sq, map_pow, slLiftST_S]

/-- **Existence and uniqueness for a generator certificate.** If `a⁴ = 1` and `(a b)³ = a²`,
there is exactly one homomorphism `SL(2, ℤ) →* M` sending `S` to `a` and `T` to `b`. -/
theorem existsUnique_monoidHom_S_T (h4 : a ^ 4 = 1) (h3 : (a * b) ^ 3 = a ^ 2) :
    ∃! f : SL(2, ℤ) →* M, f S = a ∧ f T = b :=
  ⟨slLiftST a b h4 h3, ⟨slLiftST_S h4 h3, slLiftST_T h4 h3⟩, fun _ hf ↦
    monoidHom_ext (by rw [hf.1, slLiftST_S]) (by rw [hf.2, slLiftST_T])⟩

/-- `slLiftST` is natural in the target: composing with a monoid homomorphism `φ : M →* N`
gives the homomorphism attached to `(φ a, φ b)`. In particular a certificate with entries in a
ring `K` is carried to one with entries in any ring receiving `K`, and a matrix certificate in
a basis is carried to the corresponding linear maps. -/
theorem comp_slLiftST {N : Type*} [Monoid N] (φ : M →* N) :
    φ.comp (slLiftST a b h4 h3) =
      slLiftST (φ a) (φ b) (by rw [← map_pow, h4, map_one])
        (by rw [← map_mul, ← map_pow, ← map_pow, h3]) :=
  monoidHom_ext (by simp) (by simp)

end Monoid

section Equiv

variable {M : Type*} [Monoid M]

/-- **Homomorphisms out of `SL(2, ℤ)` are generator certificates.** A homomorphism
`f : SL(2, ℤ) →* M` corresponds to the pair `(f S, f T)`, and the pairs that arise are exactly
those `(A, B)` with `A⁴ = 1` and `(A B)³ = A²`. -/
noncomputable def monoidHomEquiv :
    (SL(2, ℤ) →* M) ≃ {p : M × M // p.1 ^ 4 = 1 ∧ (p.1 * p.2) ^ 3 = p.1 ^ 2} where
  toFun f := ⟨(f S, f T), map_S_pow_four f, map_S_mul_map_T_pow_three f⟩
  invFun p := slLiftST p.val.1 p.val.2 p.property.1 p.property.2
  left_inv f := monoidHom_ext (by simp) (by simp)
  right_inv p := by ext <;> simp

/-- The pair attached to `f` by `monoidHomEquiv` is `(f S, f T)`. -/
@[simp]
theorem monoidHomEquiv_apply_coe (f : SL(2, ℤ) →* M) :
    (monoidHomEquiv f : M × M) = (f S, f T) :=
  (rfl)

/-- The homomorphism attached to a pair by `monoidHomEquiv.symm` is `slLiftST`. -/
@[simp]
theorem monoidHomEquiv_symm_apply (p : {p : M × M // p.1 ^ 4 = 1 ∧ (p.1 * p.2) ^ 3 = p.1 ^ 2}) :
    monoidHomEquiv.symm p = slLiftST p.val.1 p.val.2 p.property.1 p.property.2 :=
  (rfl)

end Equiv

section Words

/-- Every element of `SL(2, ℤ)` is a word in `S^{±1}` and `T^{±1}`: evaluating words of the free
group on `Fin 2` at `0 ↦ S`, `1 ↦ T` is surjective. -/
theorem freeGroupLift_S_T_surjective :
    Function.Surjective (FreeGroup.lift ![S, T]) := by
  rw [FreeGroup.lift_surjective_iff_closure_range_eq_top, Matrix.range_cons_cons_empty,
    ← SpecialLinearGroup.SL2Z_generators]

variable {M : Type*} [Monoid M]

/-- **Exact word evaluation.** Let `u`, `v` be units of a monoid with `u⁴ = 1` and `(u v)³ = u²`.
A word in `S^{±1}`, `T^{±1}` is sent by `slLiftST u v` to the same word evaluated in
`u^{±1}`, `v^{±1}`, with the factors in the same order. -/
theorem slLiftST_freeGroupLift (u v : Mˣ) (h4 : (u : M) ^ 4 = 1)
    (h3 : ((u : M) * v) ^ 3 = (u : M) ^ 2) (w : FreeGroup (Fin 2)) :
    slLiftST (u : M) v h4 h3 (FreeGroup.lift ![S, T] w) = (FreeGroup.lift ![u, v] w : Mˣ) := by
  have : (slLiftST (u : M) v h4 h3).toHomUnits.comp (FreeGroup.lift ![S, T]) =
      FreeGroup.lift ![u, v] :=
    FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> ext <;> simp
  rw [← this, MonoidHom.comp_apply, MonoidHom.coe_toHomUnits]

end Words

section ScalarLift

variable {k M : Type*} [CommMonoid k] [Monoid M] [MulAction k M] [IsScalarTower k M M]
  [SMulCommClass k M M] {A B : M} {a b : k} (lam mu : k)

/-- If `A⁴ = a • 1` and `λ⁴ a = 1`, then `(λ • A)⁴ = 1`. -/
private theorem smul_pow_four_eq_one (h4 : A ^ 4 = a • 1) (hc4 : lam ^ 4 * a = 1) :
    (lam • A) ^ 4 = 1 := by
  rw [smul_pow, h4, smul_smul, hc4, one_smul]

/-- If `(A B)³ = b • A²` and `λ μ³ b = 1`, then `(λ • A) (μ • B)` cubes to `(λ • A)²`. -/
private theorem smul_mul_smul_pow_three_eq_sq (h3 : (A * B) ^ 3 = b • A ^ 2)
    (hc3 : lam * mu ^ 3 * b = 1) :
    (lam • A * mu • B) ^ 3 = (lam • A) ^ 2 := by
  have : (lam * mu) ^ 3 * b = lam ^ 2 * (lam * mu ^ 3 * b) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_left_comm]
  rw [smul_mul_smul_comm, smul_pow, h3, smul_smul, this, hc3, mul_one, smul_pow]

/-- **Scalar lift of a projective generator pair.** If `A⁴ = a • 1` and `(A B)³ = b • A²`, and
the scalars `λ`, `μ` satisfy `λ⁴ a = 1` and `λ μ³ b = 1`, then `(λ • A, μ • B)` is a generator
certificate; this is the homomorphism `SL(2, ℤ) →* M` sending `S` to `λ • A` and `T` to `μ • B`.
The choice of `λ`, `μ` is part of the data: it can change the image `λ² • A²` of `-1`. -/
noncomputable def slLiftSMul (h4 : A ^ 4 = a • 1) (h3 : (A * B) ^ 3 = b • A ^ 2)
    (hc4 : lam ^ 4 * a = 1) (hc3 : lam * mu ^ 3 * b = 1) : SL(2, ℤ) →* M :=
  slLiftST (lam • A) (mu • B) (smul_pow_four_eq_one lam h4 hc4)
    (smul_mul_smul_pow_three_eq_sq lam mu h3 hc3)

variable (h4 : A ^ 4 = a • 1) (h3 : (A * B) ^ 3 = b • A ^ 2) (hc4 : lam ^ 4 * a = 1)
  (hc3 : lam * mu ^ 3 * b = 1)

/-- The scalar lift `slLiftSMul` sends `S` to `λ • A`. -/
@[simp]
theorem slLiftSMul_S : slLiftSMul lam mu h4 h3 hc4 hc3 S = lam • A :=
  slLiftST_S ..

/-- The scalar lift `slLiftSMul` sends `T` to `μ • B`. -/
@[simp]
theorem slLiftSMul_T : slLiftSMul lam mu h4 h3 hc4 hc3 T = mu • B :=
  slLiftST_T ..

/-- The scalar lift `slLiftSMul` sends the central element `-1` to `λ² • A²`. -/
@[simp]
theorem slLiftSMul_neg_one : slLiftSMul lam mu h4 h3 hc4 hc3 (-1) = lam ^ 2 • A ^ 2 := by
  rw [slLiftSMul, slLiftST_neg_one, smul_pow]

end ScalarLift

end TauCeti.ModularGroup
