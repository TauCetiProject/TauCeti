/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import TauCeti.Algebra.Coalgebra.Basic

/-!
# Weak bialgebras

A weak bialgebra over a commutative semiring `R` is an `R`-algebra `A` with a coalgebra structure
whose comultiplication `Δ` is multiplicative, but where neither `Δ` nor the counit `ε` need be
unital or multiplicative respectively. They are replaced by the weak counit axioms
`ε(abc) = ε(ab₁) ε(b₂c) = ε(ab₂) ε(b₁c)` and the weak unit axioms
`Δ²(1) = (Δ(1) ⊗ 1)(1 ⊗ Δ(1)) = (1 ⊗ Δ(1))(Δ(1) ⊗ 1)`.
Finite-dimensional weak Hopf algebras over a field are the algebraic models of finite multitensor
categories equipped with a fibre functor to bimodules over a separable algebra, rather than to
vector spaces (EGNO §7.23).

## Main definitions

* `TauCeti.WeakBialgebra R A`: the structure of a weak bialgebra on the `R`-algebra `A`.
* `TauCeti.WeakBialgebra.targetCounit`, `TauCeti.WeakBialgebra.sourceCounit`: the target and
  source counital maps `ε_t(a) = ε(1₁ a) 1₂` and `ε_s(a) = 1₁ ε(a 1₂)`.
* `TauCeti.WeakBialgebra.toBialgebra`: a weak bialgebra with unital comultiplication and counit
  is a bialgebra.

## Main results

* `TauCeti.WeakBialgebra.ofBialgebra`: every bialgebra is a weak bialgebra.
* `TauCeti.WeakBialgebra.comul_one_eq_one_iff_counit_mul`: the comultiplication is unital if and
  only if the counit is multiplicative.
* `TauCeti.WeakBialgebra.targetCounit_targetCounit`,
  `TauCeti.WeakBialgebra.sourceCounit_sourceCounit`: the counital maps are idempotent.
* `TauCeti.WeakBialgebra.lTensor_targetCounit_comul_one`,
  `TauCeti.WeakBialgebra.rTensor_sourceCounit_comul_one`: `1₁ ⊗ ε_t(1₂) = Δ(1) = ε_s(1₁) ⊗ 1₂`.
* `TauCeti.WeakBialgebra.targetCounit_eq_algebraMap_counit`,
  `TauCeti.WeakBialgebra.sourceCounit_eq_algebraMap_counit`: in a bialgebra, both counital maps
  are `a ↦ ε(a) 1`.

## Implementation notes

Products in `A ⊗[R] A` and `A ⊗[R] (A ⊗[R] A)` are those of `Algebra.TensorProduct`. The iterated
comultiplication `Δ²(1)` is `comul.lTensor A (comul 1)`, and `Δ(1) ⊗ 1` is moved into
`A ⊗[R] (A ⊗[R] A)` by `TensorProduct.assoc`. Expressions such as `ε(ab₁) ε(b₂c)` are written as
`LinearMap.mul' R R` applied to the image of `Δ(b)` under a tensor product of linear functionals.

## References

* [P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Definition 7.23.1]
* [G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), Definition 2.1 and §2.2]
-/

public section

universe u v

open Coalgebra TensorProduct

namespace TauCeti

/-- A weak bialgebra over a commutative semiring `R` is an `R`-algebra and an `R`-coalgebra whose
comultiplication is multiplicative, and which satisfies the weak counit axioms
`ε(abc) = ε(ab₁) ε(b₂c) = ε(ab₂) ε(b₁c)` and the weak unit axioms
`Δ²(1) = (Δ(1) ⊗ 1)(1 ⊗ Δ(1)) = (1 ⊗ Δ(1))(Δ(1) ⊗ 1)`. -/
class WeakBialgebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] extends
    Algebra R A, Coalgebra R A where
  /-- The comultiplication is multiplicative: `Δ(ab) = Δ(a) Δ(b)`. -/
  comul_mul (a b : A) : comul (a * b) = comul a * comul b
  /-- The weak counit axiom `ε(abc) = ε(ab₁) ε(b₂c)`. -/
  counit_mul_mul (a b c : A) : counit (a * b * c) =
    LinearMap.mul' R R (map (counit ∘ₗ LinearMap.mulLeft R a) (counit ∘ₗ LinearMap.mulRight R c)
      (comul b))
  /-- The weak counit axiom `ε(abc) = ε(ab₂) ε(b₁c)`. -/
  counit_mul_mul_swap (a b c : A) : counit (a * b * c) =
    LinearMap.mul' R R (map (counit ∘ₗ LinearMap.mulRight R c) (counit ∘ₗ LinearMap.mulLeft R a)
      (comul b))
  /-- The weak unit axiom `Δ²(1) = (Δ(1) ⊗ 1)(1 ⊗ Δ(1))`. -/
  lTensor_comul_comul_one : comul.lTensor A (comul 1) =
    TensorProduct.assoc R A A A (comul 1 ⊗ₜ 1) * (1 ⊗ₜ comul 1)
  /-- The weak unit axiom `Δ²(1) = (1 ⊗ Δ(1))(Δ(1) ⊗ 1)`. -/
  lTensor_comul_comul_one_swap : comul.lTensor A (comul 1) =
    (1 ⊗ₜ comul 1) * TensorProduct.assoc R A A A (comul 1 ⊗ₜ 1)

namespace WeakBialgebra

attribute [simp] comul_mul

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A]

section Bialgebra

variable [Bialgebra R A]

/-- Every bialgebra is a weak bialgebra. -/
instance (priority := 100) ofBialgebra : WeakBialgebra R A where
  comul_mul := Bialgebra.comul_mul
  counit_mul_mul a b c := by
    rw [mul'_map_counit_comp_comul (s := counit a) (t := counit c)
      (LinearMap.ext fun x ↦ Bialgebra.counit_mul a x)
      (LinearMap.ext fun x ↦ (Bialgebra.counit_mul x c).trans (mul_comm _ _)),
      Bialgebra.counit_mul, Bialgebra.counit_mul]
    ring
  counit_mul_mul_swap a b c := by
    rw [mul'_map_counit_comp_comul (s := counit c) (t := counit a)
      (LinearMap.ext fun x ↦ (Bialgebra.counit_mul x c).trans (mul_comm _ _))
      (LinearMap.ext fun x ↦ Bialgebra.counit_mul a x),
      Bialgebra.counit_mul, Bialgebra.counit_mul]
    ring
  lTensor_comul_comul_one := by
    simp [Algebra.TensorProduct.one_def]
  lTensor_comul_comul_one_swap := by
    simp [Algebra.TensorProduct.one_def]

end Bialgebra

section WeakBialgebra

variable [WeakBialgebra R A]

variable (R) in
/-- The target counital map `ε_t(a) = ε(1₁ a) 1₂` of a weak bialgebra. -/
def targetCounit : A →ₗ[R] A :=
  TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit) ∘ₗ
    LinearMap.mulLeft R (comul (R := R) (1 : A)) ∘ₗ (TensorProduct.mk R A A).flip 1

variable (R) in
/-- The source counital map `ε_s(a) = 1₁ ε(a 1₂)` of a weak bialgebra. -/
def sourceCounit : A →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ counit.lTensor A ∘ₗ
    LinearMap.mulRight R (comul (R := R) (1 : A)) ∘ₗ TensorProduct.mk R A A 1

theorem targetCounit_apply (a : A) :
    targetCounit R a =
      TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit) (comul (R := R) 1 * (a ⊗ₜ[R] 1)) :=
  (rfl)

theorem sourceCounit_apply (a : A) :
    sourceCounit R a =
      TensorProduct.rid R A (counit.lTensor A ((1 ⊗ₜ[R] a) * comul (R := R) 1)) :=
  (rfl)

/-- The target counital map is unital: `ε_t(1) = 1`. -/
@[simp]
theorem targetCounit_one : targetCounit R (1 : A) = 1 := by
  rw [targetCounit_apply, ← Algebra.TensorProduct.one_def, mul_one, ← LinearMap.comp_apply,
    lift_lsmul_comp_counit_comp_comul, LinearMap.id_apply]

/-- The source counital map is unital: `ε_s(1) = 1`. -/
@[simp]
theorem sourceCounit_one : sourceCounit R (1 : A) = 1 := by
  rw [sourceCounit_apply, ← Algebra.TensorProduct.one_def, one_mul, lTensor_counit_comul]
  simp

/-- The counit is invariant under the target counital map: `ε(ε_t(a)) = ε(a)`. -/
@[simp]
theorem counit_targetCounit (a : A) : counit (R := R) (targetCounit R a) = counit a := by
  have h (x : A ⊗[R] A) : counit (R := R) (TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit)
      (x * (a ⊗ₜ[R] 1))) = LinearMap.mul' R R (map (counit ∘ₗ LinearMap.mulRight R a)
        (counit ∘ₗ LinearMap.mulLeft R 1) x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp [mul_comm]
    | add x y hx hy => simp [add_mul, hx, hy]
  rw [targetCounit_apply, h, ← counit_mul_mul_swap, one_mul, one_mul]

/-- The counit is invariant under the source counital map: `ε(ε_s(a)) = ε(a)`. -/
@[simp]
theorem counit_sourceCounit (a : A) : counit (R := R) (sourceCounit R a) = counit a := by
  have h (x : A ⊗[R] A) : counit (R := R) (TensorProduct.rid R A (counit.lTensor A
      ((1 ⊗ₜ[R] a) * x))) = LinearMap.mul' R R (map (counit ∘ₗ LinearMap.mulRight R 1)
        (counit ∘ₗ LinearMap.mulLeft R a) x) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp [mul_comm]
    | add x y hx hy => simp [mul_add, hx, hy]
  rw [sourceCounit_apply, h, ← counit_mul_mul_swap, mul_one, mul_one]

/-- A target projection at the right end of a product disappears under the counit. -/
@[simp]
theorem counit_mul_targetCounit (a b : A) :
    counit (R := R) (a * targetCounit R b) = counit (a * b) := by
  simpa [targetCounit_apply, ← (ℛ R (1 : A)).eq, map_sum, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm] using (counit_mul_mul_swap (R := R) a 1 b).symm

/-- A source projection at the left end of a product disappears under the counit. -/
@[simp]
theorem counit_sourceCounit_mul (a b : A) :
    counit (R := R) (sourceCounit R a * b) = counit (a * b) := by
  simpa [sourceCounit_apply, ← (ℛ R (1 : A)).eq, map_sum, Finset.mul_sum, Finset.sum_mul,
    smul_mul_assoc, mul_comm] using (counit_mul_mul_swap (R := R) a 1 b).symm

/-- The target projection defines the action on the target base. -/
@[simp]
theorem targetCounit_mul_targetCounit (a b : A) :
    targetCounit R (a * targetCounit R b) = targetCounit R (a * b) := by
  rw [targetCounit_apply, targetCounit_apply (a * b)]
  simp [← (ℛ R (1 : A)).eq, Finset.sum_mul, ← mul_assoc]

/-- The source projection defines the right action on the source base. -/
@[simp]
theorem sourceCounit_sourceCounit_mul (a b : A) :
    sourceCounit R (sourceCounit R a * b) = sourceCounit R (a * b) := by
  rw [sourceCounit_apply, sourceCounit_apply (a * b)]
  simp [← (ℛ R (1 : A)).eq, Finset.mul_sum, mul_assoc]

/-- The second tensor factor of `Δ(1)` lies in the image of the target counital map:
`1₁ ⊗ ε_t(1₂) = 1₁ ⊗ 1₂`. -/
theorem lTensor_targetCounit_comul_one :
    (targetCounit R).lTensor A (comul (R := R) (1 : A)) = comul 1 := by
  have h (u : A ⊗[R] A) : (TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit)).lTensor A
      ((1 ⊗ₜ[R] comul (R := R) (1 : A)) * TensorProduct.assoc R A A A (u ⊗ₜ[R] 1)) =
      (targetCounit R).lTensor A u := by
    induction u using TensorProduct.inductionOn with
    | tmul x y => simp [targetCounit_apply]
    | add x y hx hy => simp only [add_tmul, map_add, mul_add, hx, hy]
  conv_rhs => rw [comul_eq_lTensor_lift_lTensor_comul, lTensor_comul_comul_one_swap, h]

/-- The first tensor factor of `Δ(1)` lies in the image of the source counital map:
`ε_s(1₁) ⊗ 1₂ = 1₁ ⊗ 1₂`. -/
theorem rTensor_sourceCounit_comul_one :
    (sourceCounit R).rTensor A (comul (R := R) (1 : A)) = comul 1 := by
  have h (v : A ⊗[R] A) : (TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit)).lTensor A
      ((1 ⊗ₜ[R] v) * TensorProduct.assoc R A A A (comul (R := R) (1 : A) ⊗ₜ[R] 1)) =
      (sourceCounit R).rTensor A v := by
    induction v using TensorProduct.inductionOn with
    | tmul x' y' =>
      rw [LinearMap.rTensor_tmul, sourceCounit_apply]
      induction comul (R := R) (1 : A) using TensorProduct.inductionOn with
      | tmul x y => simp [smul_tmul']
      | add x y hx hy => simp only [add_tmul, map_add, mul_add, hx, hy]
    | add x y hx hy => simp only [tmul_add, map_add, add_mul, hx, hy]
  conv_rhs => rw [comul_eq_lTensor_lift_lTensor_comul, lTensor_comul_comul_one_swap, h]

/-- The target counital map is idempotent. -/
@[simp]
theorem targetCounit_targetCounit (a : A) :
    targetCounit R (targetCounit R a) = targetCounit R a := by
  have h (x : A ⊗[R] A) : targetCounit R (TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit)
      (x * (a ⊗ₜ[R] 1))) = TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit)
        ((targetCounit R).lTensor A x * (a ⊗ₜ[R] 1)) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  calc targetCounit R (targetCounit R a)
      = TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit)
          ((targetCounit R).lTensor A (comul (R := R) 1) * (a ⊗ₜ[R] 1)) := by
        rw [targetCounit_apply a, h]
    _ = targetCounit R a := by rw [lTensor_targetCounit_comul_one, targetCounit_apply]

/-- The source counital map is idempotent. -/
@[simp]
theorem sourceCounit_sourceCounit (a : A) :
    sourceCounit R (sourceCounit R a) = sourceCounit R a := by
  have h (x : A ⊗[R] A) : sourceCounit R (TensorProduct.rid R A (counit.lTensor A
      ((1 ⊗ₜ[R] a) * x))) = TensorProduct.rid R A (counit.lTensor A
        ((1 ⊗ₜ[R] a) * (sourceCounit R).rTensor A x)) := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  calc sourceCounit R (sourceCounit R a)
      = TensorProduct.rid R A (counit.lTensor A
          ((1 ⊗ₜ[R] a) * (sourceCounit R).rTensor A (comul (R := R) 1))) := by
        rw [sourceCounit_apply a, h]
    _ = sourceCounit R a := by rw [rTensor_sourceCounit_comul_one, sourceCounit_apply]

/-- In a weak bialgebra the comultiplication is unital exactly when the counit is
multiplicative. -/
theorem comul_one_eq_one_iff_counit_mul :
    comul (R := R) (1 : A) = 1 ↔ ∀ a b : A, counit (R := R) (a * b) = counit a * counit b := by
  refine ⟨fun h a b ↦ ?_, fun h ↦ ?_⟩
  · simpa [h, Algebra.TensorProduct.one_def] using counit_mul_mul (R := R) a 1 b
  · have key (u v : A ⊗[R] A) :
        (TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit)).lTensor A
          (TensorProduct.assoc R A A A (u ⊗ₜ[R] 1) * (1 ⊗ₜ[R] v)) =
        TensorProduct.rid R A (counit.lTensor A u) ⊗ₜ
          TensorProduct.lid R A (counit.rTensor A v) := by
      induction u using TensorProduct.inductionOn with
      | tmul x y =>
        induction v using TensorProduct.inductionOn with
        | tmul x' y' => simp [h, smul_tmul', smul_smul, mul_comm]
        | add v w hv hw => simp only [tmul_add, mul_add, map_add, hv, hw]
      | add u w hu hw => simp only [add_tmul, add_mul, map_add, hu, hw]
    rw [comul_eq_lTensor_lift_lTensor_comul, lTensor_comul_comul_one, key, lTensor_counit_comul,
      rTensor_counit_comul]
    simp [Algebra.TensorProduct.one_def]

/-- If the comultiplication of a weak bialgebra is unital, then `ε(1) • 1 = 1`. -/
theorem algebraMap_counit_one_of_comul_one (h : comul (R := R) (1 : A) = 1) :
    algebraMap R A (counit (R := R) (1 : A)) = 1 := by
  have := congr(TensorProduct.lid R A $(rTensor_counit_comul (R := R) (1 : A)))
  rw [h, Algebra.TensorProduct.one_def] at this
  simpa [Algebra.algebraMap_eq_smul_one] using this

/-- If the comultiplication of a weak bialgebra is unital and the structure map `R → A` is
injective, then the counit is unital. -/
theorem counit_one_of_comul_one [FaithfulSMul R A] (h : comul (R := R) (1 : A) = 1) :
    counit (R := R) (1 : A) = 1 :=
  FaithfulSMul.algebraMap_injective R A (by rw [algebraMap_counit_one_of_comul_one h, map_one])

/-- When the comultiplication is unital, the target counital map is `a ↦ ε(a) 1`. -/
theorem targetCounit_eq_of_comul_one (h : comul (R := R) (1 : A) = 1) :
    targetCounit R = Algebra.linearMap R A ∘ₗ counit := by
  ext a
  simp [targetCounit_apply, h, Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]

/-- When the comultiplication is unital, the source counital map is `a ↦ ε(a) 1`. -/
theorem sourceCounit_eq_of_comul_one (h : comul (R := R) (1 : A) = 1) :
    sourceCounit R = Algebra.linearMap R A ∘ₗ counit := by
  ext a
  simp [sourceCounit_apply, h, Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]

/-- A weak bialgebra whose comultiplication and counit are unital is a bialgebra, with the same
algebra and coalgebra structures. -/
@[instance_reducible, expose]
def toBialgebra (comul_one : comul (R := R) (1 : A) = 1)
    (counit_one : counit (R := R) (1 : A) = 1) : Bialgebra R A :=
  Bialgebra.mk' R A counit_one (comul_one_eq_one_iff_counit_mul.1 comul_one _ _) comul_one
    (comul_mul _ _)

end WeakBialgebra

section Bialgebra

variable [Bialgebra R A]

/-- In a bialgebra, viewed as a weak bialgebra, the target counital map is `a ↦ ε(a) 1`. -/
@[simp]
theorem targetCounit_eq_algebraMap_counit (a : A) :
    targetCounit R a = algebraMap R A (counit a) := by
  simp [targetCounit_eq_of_comul_one (R := R) (A := A) Bialgebra.comul_one]

/-- In a bialgebra, viewed as a weak bialgebra, the source counital map is `a ↦ ε(a) 1`. -/
@[simp]
theorem sourceCounit_eq_algebraMap_counit (a : A) :
    sourceCounit R a = algebraMap R A (counit a) := by
  simp [sourceCounit_eq_of_comul_one (R := R) (A := A) Bialgebra.comul_one]

end Bialgebra

end WeakBialgebra

end TauCeti
