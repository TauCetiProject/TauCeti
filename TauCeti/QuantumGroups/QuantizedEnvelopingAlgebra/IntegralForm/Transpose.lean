/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Chevalley

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Generators

/-!
# The anti-involutions of a specialized integral form

Let `U_R = R ⊗_A U_A` be the specialization of Lusztig's integral form over a commutative
`A = ℤ[v, v⁻¹]`-algebra `R`. The anti-involution `reverse` of `U_v`, which fixes the `Eᵢ` and `Fᵢ`
and sends `K_y` to `K_(-y)`, preserves `U_A`, so it gives an anti-involution of `U_R`. Its composite
`τ` with the Chevalley involution is an anti-involution of `U_R` that exchanges the `Eᵢ^(n)` and the
`Fᵢ^(n)` and fixes the torus. As for the Chevalley involution, there is no hypothesis on `R`.

With `τ`, the linear dual of a left `U_R`-module is again a left `U_R`-module, by
`(u φ)(m) = φ(τ(u) m)`: it is `TauCeti.GradedModuleCat.TwistedDual` for `τ`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormReverse`: the anti-involution `reverse` of `U_A`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedReverse`: the anti-involution `reverse` of `U_R`.
* `TauCeti.QuantizedEnvelopingAlgebra.specializedTranspose`: the anti-involution `τ` of `U_R`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.specializedTranspose_unop_specializedTranspose`: `τ² = id`.
* `specializedTranspose_specializedDividedE`, `specializedTranspose_specializedDividedF`,
  `specializedTranspose_specializedToral`: the values of `τ` on the generators.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

noncomputable section

open LaurentPolynomial MulOpposite TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

section IntegralForm

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K]

variable (D K) in
/-- The anti-involution `reverse` of `U_A`, the restriction of the one of `U_v`. -/
def integralFormReverse : integralForm D K ≃ₐ[ℤ[T;T⁻¹]] (integralForm D K)ᵐᵒᵖ :=
  let r (x : integralForm D K) : integralForm D K :=
    ⟨reverse D (laurentParameter K) x, reverse_mem_integralForm x.property⟩
  have hr (x : integralForm D K) : r (r x) = x := Subtype.ext (reverse_reverse D _ _)
  { toFun x := op (r x)
    invFun x := r x.unop
    left_inv := hr
    right_inv x := congrArg op (hr x.unop)
    map_mul' x y := congrArg op (Subtype.ext (reverse_mul D (laurentParameter K) x.val y.val))
    map_add' x y := congrArg op
      (Subtype.ext (map_add (reverse D (laurentParameter K)) x.val y.val))
    map_smul' a x := congrArg op (Subtype.ext
      ((reverse D (laurentParameter K)).toLinearMap.map_smul_of_tower a x.val)) }

/-- The anti-involution of `U_A` is `reverse` on underlying elements. -/
@[simp]
theorem coe_unop_integralFormReverse (x : integralForm D K) :
    ((integralFormReverse D K x).unop : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      reverse D (laurentParameter K) x :=
  (rfl)

end IntegralForm

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]

/-! ### The reversal -/

variable (D R) in
/-- The anti-involution `reverse` of `U_R`, which fixes the `Eᵢ^(n)` and the `Fᵢ^(n)` and sends
`K_y` to `K_(-y)`. -/
def specializedReverse : IntegralFormBaseChange D R ≃ₐ[R] (IntegralFormBaseChange D R)ᵐᵒᵖ :=
  (Algebra.TensorProduct.congr (AlgEquiv.toOpposite R R) (integralFormReverse D K₀)).trans
    (Algebra.TensorProduct.opAlgEquiv ℤ[T;T⁻¹] R R (integralForm D K₀))

/-- The anti-involution `reverse` of `U_R` sends `r ⊗ x` to `r ⊗ x'`, where `x'` is the image of `x`
under `reverse`. -/
@[simp]
theorem specializedReverse_tmul (r : R) (x : integralForm D K₀) :
    specializedReverse D R (r ⊗ₜ x) = op (r ⊗ₜ (integralFormReverse D K₀ x).unop) := by
  -- `Algebra.TensorProduct.congr` acts on pure tensors factor by factor, by definition.
  exact Algebra.TensorProduct.opAlgEquiv_tmul ℤ[T;T⁻¹] R R (integralForm D K₀) (op r)
    (integralFormReverse D K₀ x)

/-- Applying `reverse` twice gives the identity of `U_R`. -/
@[simp]
theorem specializedReverse_unop_specializedReverse (u : IntegralFormBaseChange D R) :
    specializedReverse D R (specializedReverse D R u).unop = op u := by
  induction u using TensorProduct.inductionOn with
  | add u u' hu hu' => rw [map_add, unop_add, map_add, hu, hu', op_add]
  | tmul r x =>
    rw [specializedReverse_tmul, unop_op, specializedReverse_tmul]
    exact congrArg (fun x => op (r ⊗ₜ x)) (Subtype.ext (by simp))

/-- The anti-involution `reverse` of `U_R` fixes `Eᵢ^(n)`. -/
@[simp]
theorem specializedReverse_specializedDividedE (i : ι) (n : ℕ) :
    specializedReverse D R (specializedDividedE D R i n) = op (specializedDividedE D R i n) := by
  rw [specializedDividedE_def, specializedReverse_tmul]
  exact congrArg (fun x => op (1 ⊗ₜ x)) (Subtype.ext (by simp))

/-- The anti-involution `reverse` of `U_R` fixes `Fᵢ^(n)`. -/
@[simp]
theorem specializedReverse_specializedDividedF (i : ι) (n : ℕ) :
    specializedReverse D R (specializedDividedF D R i n) = op (specializedDividedF D R i n) := by
  rw [specializedDividedF_def, specializedReverse_tmul]
  exact congrArg (fun x => op (1 ⊗ₜ x)) (Subtype.ext (by simp))

/-- The anti-involution `reverse` of `U_R` sends `K_y` to `K_(-y)`. -/
@[simp]
theorem specializedReverse_specializedK (y : Y) :
    specializedReverse D R (specializedK D R y) = op (specializedK D R (-y)) := by
  rw [specializedK_def, specializedReverse_tmul, specializedK_def]
  exact congrArg (fun x => op (1 ⊗ₜ x)) (Subtype.ext (by simp))

/-! ### The transpose -/

variable (D R) in
/-- The anti-involution `τ` of `U_R`, which exchanges the `Eᵢ^(n)` and the `Fᵢ^(n)` and fixes the
torus. It is the composite of the Chevalley involution and `reverse`. -/
def specializedTranspose : IntegralFormBaseChange D R ≃ₐ[R] (IntegralFormBaseChange D R)ᵐᵒᵖ :=
  (specializedChevalleyInvolution D R).trans (specializedReverse D R)

/-- The anti-involution `τ` is the composite of the Chevalley involution and `reverse`. -/
theorem specializedTranspose_apply (u : IntegralFormBaseChange D R) :
    specializedTranspose D R u = specializedReverse D R (specializedChevalleyInvolution D R u) :=
  (rfl)

/-- The anti-involution `τ` sends `r ⊗ x` to `r ⊗ x'`, where `x'` is the image of `x` under the
Chevalley involution followed by `reverse`. -/
theorem specializedTranspose_tmul (r : R) (x : integralForm D K₀) :
    specializedTranspose D R (r ⊗ₜ x) =
      op (r ⊗ₜ (integralFormReverse D K₀ (integralFormChevalleyInvolution D K₀ x)).unop) := by
  rw [specializedTranspose_apply, specializedChevalleyInvolution_tmul, specializedReverse_tmul]

/-- The anti-involution `τ` sends `Eᵢ^(n)` to `Fᵢ^(n)`. -/
@[simp]
theorem specializedTranspose_specializedDividedE (i : ι) (n : ℕ) :
    specializedTranspose D R (specializedDividedE D R i n) = op (specializedDividedF D R i n) := by
  simp [specializedTranspose_apply]

/-- The anti-involution `τ` sends `Fᵢ^(n)` to `Eᵢ^(n)`. -/
@[simp]
theorem specializedTranspose_specializedDividedF (i : ι) (n : ℕ) :
    specializedTranspose D R (specializedDividedF D R i n) = op (specializedDividedE D R i n) := by
  simp [specializedTranspose_apply]

/-- The anti-involution `τ` fixes `K_y`. -/
@[simp]
theorem specializedTranspose_specializedK (y : Y) :
    specializedTranspose D R (specializedK D R y) = op (specializedK D R y) := by
  simp [specializedTranspose_apply]

/-- The anti-involution `τ` fixes the toral binomial `[K_y; c choose n]`. -/
@[simp]
theorem specializedTranspose_specializedToralBinomial (y : Y) (c : ℤ) (n : ℕ) :
    specializedTranspose D R (specializedToralBinomial D R y c n) =
      op (specializedToralBinomial D R y c n) := by
  rw [specializedToralBinomial_def, specializedTranspose_tmul]
  exact congrArg (fun x => op (1 ⊗ₜ x)) (Subtype.ext (by simp))

/-- The anti-involution `τ` fixes the toral binomial `[Kᵢ; 0 choose n]`, taken in the parameter
`vᵢ`. -/
@[simp]
theorem specializedTranspose_specializedSimpleToralBinomial (i : ι) (n : ℕ) :
    specializedTranspose D R (specializedSimpleToralBinomial D R i n) =
      op (specializedSimpleToralBinomial D R i n) := by
  rw [specializedSimpleToralBinomial_def, specializedTranspose_tmul]
  exact congrArg (fun x => op (1 ⊗ₜ x)) (Subtype.ext (by simp [simpleToralBinomial_def]))

/-- The anti-involution `τ` fixes every toral generator. -/
@[simp]
theorem specializedTranspose_specializedToral (a : ToralIndex ι Y) :
    specializedTranspose D R (specializedToral D R a) = op (specializedToral D R a) := by
  rcases a with y | ⟨y, c, n⟩ | ⟨i, n⟩ <;> simp

/-- Applying `τ` twice gives the identity of `U_R`. -/
@[simp]
theorem specializedTranspose_unop_specializedTranspose (u : IntegralFormBaseChange D R) :
    specializedTranspose D R (specializedTranspose D R u).unop = op u := by
  have h : (AlgHom.opComm (specializedTranspose D R).toAlgHom).comp
      (specializedTranspose D R).toAlgHom = AlgHom.id R _ := by
    ext <;> simp [AlgHom.opComm_apply_apply]
  exact unop_injective (by simpa [AlgHom.opComm_apply_apply] using DFunLike.congr_fun h u)

end TauCeti.QuantizedEnvelopingAlgebra
