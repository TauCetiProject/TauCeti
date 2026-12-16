/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Comultiplication and counit of a finite product of coalgebras

Mathlib's coalgebra structure on a finite product `Π i, A i` is defined on the elements
`Pi.single i a`. This file records its comultiplication and counit on an arbitrary element, as
sums over the index type: `Δ f = ∑ i, (single i ⊗ single i) (Δ (f i))` and
`ε f = ∑ i, ε (f i)`. It also computes the comultiplication of a component, the iterated
comultiplication, and the counit contractions `ε(a₁) a₂` and `a₁ ε(a₂)` componentwise.

For the algebra `n → R` of functions on a finite type, with indicator functions `eᵢ`, this gives
`Δ f = ∑ i, eᵢ ⊗ f i eᵢ`. Multiplication after comultiplication is then the identity, and
`Δ(1) = ∑ i, eᵢ ⊗ eᵢ` differs from `1 ⊗ 1` as soon as `n` has two elements.

## Main results

* `Pi.comul_eq_sum`, `Pi.counit_eq_sum`: the comultiplication and counit of `Π i, A i`.
* `Pi.comul_apply_eq_map_proj`: `Δ (f j) = (proj j ⊗ proj j) (Δ f)`.
* `Pi.lTensor_comul_comul_eq_sum`: the iterated comultiplication of `Π i, A i`, componentwise.
* `Pi.lift_lsmul_counit_map_single`, `Pi.rid_lTensor_counit_map_single`: the counit
  contractions `ε(a₁) a₂` and `a₁ ε(a₂)` commute with `Pi.single`.
* `Pi.comul_eq_sum_single`: `Δ f = ∑ i, eᵢ ⊗ f i eᵢ` on `n → R`.
* `Pi.mul'_comp_comul`: multiplication after comultiplication is the identity on `n → R`.
* `Pi.comul_one_ne_one`: `Δ(1) ≠ 1 ⊗ 1` on `n → R` when `n` has two distinct elements and `R` is
  nontrivial.
-/

public section

open Coalgebra TensorProduct

namespace Pi

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

section Product

variable {A : n → Type*} [Π i, AddCommMonoid (A i)] [Π i, Module R (A i)]
  [Π i, CoalgebraStruct R (A i)]

/-- The comultiplication of a finite product of coalgebras is
`Δ f = ∑ i, (single i ⊗ single i) (Δ (f i))`. -/
theorem comul_eq_sum (f : Π i, A i) :
    comul (R := R) f =
      ∑ i, map (LinearMap.single R A i) (LinearMap.single R A i) (comul (f i)) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  simp [map_sum]

/-- The counit of a finite product of coalgebras is `ε f = ∑ i, ε (f i)`. -/
theorem counit_eq_sum (f : Π i, A i) : counit (R := R) f = ∑ i, counit (R := R) (f i) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  simp [map_sum]

/-- The comultiplication of the `j`-th component of an element of a finite product of coalgebras is
the `j`-th component of its comultiplication: `Δ (f j) = (proj j ⊗ proj j) (Δ f)`. -/
theorem comul_apply_eq_map_proj (f : Π i, A i) (j : n) :
    comul (R := R) (f j) = map (LinearMap.proj j) (LinearMap.proj j) (comul f) :=
  congr($(comul_comp_proj (R := R) (A := A) j) f)

/-- The iterated comultiplication `(id ⊗ Δ) ∘ Δ` of a finite product of coalgebras is computed
componentwise: `(id ⊗ Δ) (Δ f) = ∑ i, (single i ⊗ single i ⊗ single i) ((id ⊗ Δ) (Δ (f i)))`. -/
theorem lTensor_comul_comul_eq_sum (f : Π i, A i) :
    comul.lTensor _ (comul (R := R) f) =
      ∑ i, map (LinearMap.single R A i) (map (LinearMap.single R A i) (LinearMap.single R A i))
        (comul.lTensor _ (comul (R := R) (f i))) := by
  rw [comul_eq_sum f, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  induction comul (R := R) (f i) using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- The contraction `a₁ ⊗ a₂ ↦ ε(a₁) a₂` of a finite product of coalgebras commutes with placing
`A i ⊗ A i` in the `i`-th components. -/
theorem lift_lsmul_counit_map_single (i : n) (w : A i ⊗[R] A i) :
    TensorProduct.lift (LinearMap.lsmul R (Π i, A i) ∘ₗ counit)
        (map (LinearMap.single R A i) (LinearMap.single R A i) w) =
      Pi.single i (TensorProduct.lift (LinearMap.lsmul R (A i) ∘ₗ counit) w) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, Pi.single_add]
  | tmul a b => simp [Pi.single_smul]

/-- The contraction `a₁ ⊗ a₂ ↦ a₁ ε(a₂)` of a finite product of coalgebras commutes with placing
`A i ⊗ A i` in the `i`-th components. -/
theorem rid_lTensor_counit_map_single (i : n) (w : A i ⊗[R] A i) :
    TensorProduct.rid R (Π i, A i) (counit.lTensor _
        (map (LinearMap.single R A i) (LinearMap.single R A i) w)) =
      Pi.single i (TensorProduct.rid R (A i) (counit.lTensor _ w)) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, Pi.single_add]
  | tmul a b => simp [Pi.single_smul]

end Product

/-- The comultiplication of the functions `n → R` on a finite type is `Δ f = ∑ i, eᵢ ⊗ f i eᵢ`,
where `eᵢ` is the indicator function of `i`. -/
theorem comul_eq_sum_single (f : n → R) :
    comul (R := R) f = ∑ i, Pi.single i 1 ⊗ₜ Pi.single i (f i) := by
  simp [comul_eq_sum]

/-- On the functions `n → R` on a finite type, multiplication after comultiplication is the
identity. -/
theorem mul'_comp_comul : LinearMap.mul' R (n → R) ∘ₗ comul = LinearMap.id :=
  LinearMap.ext fun f ↦ by simp [comul_eq_sum_single, ← Pi.single_mul, Finset.univ_sum_single]

/-- The comultiplication of the functions `n → R` on a finite type with two distinct elements is
not unital. -/
theorem comul_one_ne_one [Nontrivial R] {i j : n} (hij : i ≠ j) :
    comul (R := R) (1 : n → R) ≠ 1 := by
  intro h
  have := congr(LinearMap.mul' R R (map (LinearMap.proj i) (LinearMap.proj j) $h))
  simp [comul_eq_sum_single, Algebra.TensorProduct.one_def, Pi.single_apply, hij] at this

end Pi
