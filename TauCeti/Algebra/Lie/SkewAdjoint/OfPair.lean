/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Symplectic.Transvection
public import TauCeti.LinearAlgebra.BilinearForm.QuarterTurn

/-!
# The skew-adjoint operator of a pair of vectors

Let `B` be a bilinear form on a module `V` with `B y x = ε * B x y`, such as a symmetric form
(`ε = 1`) or an alternating one (`ε = -1`). Two vectors `a` and `b` give the endomorphism

`S(a, b) : x ↦ B x b • a - (ε * B x a) • b`,

which is skew-adjoint for `B` and bilinear in `a` and `b`. It is thus defined for the orthogonal and
the symplectic Lie algebras alike. For alternating `B` it is the polarization of the logarithms of
the symplectic transvections, and for symmetric `B` it is a quarter turn.

## Main definitions

* `LinearMap.BilinForm.skewAdjointOfPair`: the operator `S(a, b)`, as a bilinear map to
  `skewAdjointLieSubalgebra B`.

## Main results

* `LinearMap.BilinForm.skewAdjointOfPair_swap`: `S(b, a) = -ε S(a, b)`.
* `LinearMap.BilinForm.coe_skewAdjointOfPair_eq_transvectionPolar`: for alternating `B`, `S(a, b)`
  is `transvectionPolar B a b`.
* `LinearMap.BilinForm.coe_skewAdjointOfPair_eq_quarterTurn`: for symmetric `B`, `S(a, b)` is
  `quarterTurn B b a`.
* `LinearMap.BilinForm.lie_skewAdjointOfPair`: the equivariance
  `⁅X, S(a, b)⁆ = S(X a, b) + S(a, X b)` for skew-adjoint `X`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : BilinForm R V}

/-- A symmetric or alternating form satisfies `B y x = ε * B x y` for a scalar `ε`, namely `1` or
`-1`. This is the hypothesis of `LinearMap.BilinForm.skewAdjointOfPair`. -/
theorem exists_forall_apply_swap_eq_mul (hB : B.IsSymm ∨ B.IsAlt) :
    ∃ ε : R, ∀ x y, B y x = ε * B x y := by
  rcases hB with hB | hB
  · exact ⟨1, fun x y ↦ by rw [one_mul, hB.eq]⟩
  · exact ⟨-1, fun x y ↦ by rw [neg_one_mul, hB.neg_eq]⟩

/-- **The skew-adjoint operator `S(a, b)` of a pair of vectors.** For a form with
`B y x = ε * B x y`, such as a symmetric form (`ε = 1`) or an alternating one (`ε = -1`), the
endomorphism `S(a, b) : x ↦ B x b • a - (ε * B x a) • b` is skew-adjoint. It is bilinear in `a` and
`b`. -/
def skewAdjointOfPair {ε : R} (hB : ∀ x y, B y x = ε * B x y) :
    V →ₗ[R] V →ₗ[R] skewAdjointLieSubalgebra B :=
  LinearMap.mk₂ R
    (fun a b ↦ ⟨(B.flip b).smulRight a - ε • (B.flip a).smulRight b, by
      refine (mem_skewAdjointSubmodule _).mpr fun x y ↦ ?_
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smulRight_apply, flip_apply, map_sub,
        map_smul, smul_eq_mul, Pi.neg_apply, map_neg]
      linear_combination B x b * hB y a + B x a * hB b y⟩)
    (fun a a' b ↦ by ext x; simp; module)
    (fun c a b ↦ by ext x; simp; module)
    (fun a b b' ↦ by ext x; simp; module)
    (fun c a b ↦ by ext x; simp; module)

variable {ε : R} (hB : ∀ x y, B y x = ε * B x y)

/-- The underlying endomorphism of `S(a, b)`, as a combination of two rank-one operators. -/
@[simp] theorem coe_skewAdjointOfPair (a b : V) : (skewAdjointOfPair hB a b : Module.End R V) =
    (B.flip b).smulRight a - ε • (B.flip a).smulRight b := (rfl)

-- Not `@[simp]`: the `simpNF` linter then reaches the maximal recursion depth.
/-- The action of `S(a, b)` on a vector. -/
theorem skewAdjointOfPair_lie (a b x : V) :
    ⁅skewAdjointOfPair hB a b, x⁆ = B x b • a - (ε * B x a) • b := by
  simp [LieSubalgebra.coe_bracket_of_module, smul_smul]

/-- Exchanging the two vectors multiplies `S(a, b)` by `-ε`: it is antisymmetric in `a` and `b` for
symmetric `B`, and symmetric for alternating `B`. -/
theorem skewAdjointOfPair_swap (a b : V) :
    skewAdjointOfPair hB b a = -(ε • skewAdjointOfPair hB a b) := by
  ext x
  have h : B x a • b = (ε * (ε * B x a)) • b := by rw [← hB x a, ← hB a x]
  simp only [coe_skewAdjointOfPair, NegMemClass.coe_neg, SetLike.val_smul, LinearMap.sub_apply,
    LinearMap.neg_apply, LinearMap.smul_apply, smulRight_apply, flip_apply]
  linear_combination (norm := module) h

/-- For an alternating form, `S(a, b)` is the polarization of the transvection generators. -/
theorem coe_skewAdjointOfPair_eq_transvectionPolar (hB : ∀ x y, B y x = -1 * B x y) (a b : V) :
    (skewAdjointOfPair hB a b : Module.End R V) = transvectionPolar B a b := by
  ext x
  simp

/-- For a symmetric form, `S(a, b)` is the quarter turn of the pair `(b, a)`. -/
theorem coe_skewAdjointOfPair_eq_quarterTurn (hB : ∀ x y, B y x = 1 * B x y) (a b : V) :
    (skewAdjointOfPair hB a b : Module.End R V) = quarterTurn B b a := by
  ext x
  simp [hB x]

/-- **Equivariance of `S(a, b)`.** A skew-adjoint endomorphism `X` acts on `S(a, b)` as a
derivation: `⁅X, S(a, b)⁆ = S(X a, b) + S(a, X b)`. -/
theorem lie_skewAdjointOfPair (X : skewAdjointLieSubalgebra B) (a b : V) :
    ⁅X, skewAdjointOfPair hB a b⁆ =
      skewAdjointOfPair hB ⁅X, a⁆ b + skewAdjointOfPair hB a ⁅X, b⁆ := by
  apply Subtype.ext
  simp only [LieSubalgebra.coe_bracket, AddMemClass.coe_add, coe_skewAdjointOfPair, lie_sub,
    lie_smul, B.lie_smulRight_flip_of_mem_skewAdjointSubmodule X.val X.property,
    LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply]
  module

end LinearMap.BilinForm
