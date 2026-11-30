/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Finsupp.Pointwise

/-!
# Weight operators and derivations on monoid algebras

Let `R` be a commutative semiring and `G` an additive commutative monoid. An additive map
`w : G →+ R` assigns a weight to each monomial of `R[G]`, and multiplying every monomial by its
weight, `single g r ↦ single g (w g * r)`, is a derivation of `R[G]`
(`AddMonoidAlgebra.weightDerivation`): the Leibniz rule on two monomials is the additivity
`w (g + h) = w g + w h`. All these derivations are diagonal in the monomial basis, so any two of
them commute (`AddMonoidAlgebra.commute_weightDerivation`). This is the monoid-algebra
counterpart of `HahnSeries.weightDerivation` for Hahn series.

For a multiplicative (not necessarily commutative) monoid `G` and a monoid homomorphism
`w : G →* Multiplicative R`, the same diagonal action `single g r ↦ single g ((w g).toAdd * r)` is a
linear endomorphism `MonoidAlgebra.weightLinearMap w` satisfying the noncommutative Leibniz rule
(`MonoidAlgebra.weightLinearMap_mul`). Specializing to `G = FreeMonoid I` and a family of weights
`α` gives `FreeMonoid.weightSum` and `MonoidAlgebra.wordWeightLinearMap`.

For the Laurent polynomial ring `R[x₁^{±1}, …, x_n^{±1}] = R[ℤⁿ]` and the `i`-th coordinate
`m ↦ m i`, the weight derivation is the Euler derivation `x_i ∂/∂x_i` of the torus; for
`G = ℕ` and the cast `ℕ →+ R` it is the Euler operator `x d/dx` of the polynomial ring.

## Main definitions

* `AddMonoidAlgebra.weightDerivation w`: the derivation `single g r ↦ single g (w g * r)`.
* `MonoidAlgebra.weightLinearMap w`: the linear endomorphism
  `single g r ↦ single g ((w g).toAdd * r)`.
* `FreeMonoid.weightSum α`: the sum of a weight family `α` along a word in `FreeMonoid I`.
* `MonoidAlgebra.wordWeightLinearMap α`: the linear endomorphism on `R[FreeMonoid I]` scaling
  each word by `FreeMonoid.weightSum α w`.

## Main results

* `AddMonoidAlgebra.weightDerivation_single` and `AddMonoidAlgebra.coeff_weightDerivation`: the
  weight derivation multiplies the coefficient of `g` by `w g`.
* `AddMonoidAlgebra.commute_weightDerivation`: two weight derivations commute as linear
  endomorphisms.
* `MonoidAlgebra.weightLinearMap_single`, `MonoidAlgebra.coeff_weightLinearMap`, and
  `MonoidAlgebra.weightLinearMap_mul`: monomial action and noncommutative Leibniz rule on `R[G]`.
* `FreeMonoid.weightSum_one`, `FreeMonoid.weightSum_of_mul`, `FreeMonoid.weightSum_of`, and
  `FreeMonoid.weightSum_mul`: evaluation and additivity of `FreeMonoid.weightSum`.
-/

public section

namespace AddMonoidAlgebra

variable {R G : Type*} [CommSemiring R] [AddCommMonoid G]

/-- The linear endomorphism of `R[G]` multiplying the coefficient of `g` by the weight `w g`. -/
private noncomputable def weightLinearMap (w : G →+ R) : R[G] →ₗ[R] R[G] where
  toFun f := ofCoeff ((⇑w : G → R) • f.coeff)
  map_add' f f' := by ext; simp
  map_smul' r f := by ext; simp [mul_left_comm]

private theorem coeff_weightLinearMap (w : G →+ R) (f : R[G]) (g : G) :
    (weightLinearMap w f).coeff g = w g * f.coeff g := rfl

private theorem weightLinearMap_single (w : G →+ R) (g : G) (r : R) :
    weightLinearMap w (single g r) = single g (w g * r) := by
  classical
  ext h; simp only [coeff_weightLinearMap, coeff_single, Finsupp.single_apply]
  split_ifs with hgh <;> simp [hgh]

private theorem weightLinearMap_mul (w : G →+ R) (a b : R[G]) :
    weightLinearMap w (a * b) = a • weightLinearMap w b + b • weightLinearMap w a := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha', add_smul, smul_add]; abel
  | single g r =>
    induction b using induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb', smul_add, add_smul]; abel
    | single h s =>
      simp only [single_mul_single, weightLinearMap_single, smul_eq_mul, map_add]
      rw [add_comm h g, ← single_add]; congr 1; ring

/-- The **weight derivation** of `R[G]` attached to an additive weight `w : G →+ R`: it
multiplies each monomial `single g r` by its weight `w g`. For the Laurent polynomial ring and a
coordinate weight it is an Euler derivation `x_i ∂/∂x_i`. -/
noncomputable def weightDerivation (w : G →+ R) : Derivation R R[G] R[G] :=
  { weightLinearMap w with
    map_one_eq_zero' := by rw [one_def, weightLinearMap_single, map_zero, zero_mul, single_zero]
    leibniz' := weightLinearMap_mul w }

/-- The coefficient of `g` in `weightDerivation w f` is `w g` times that of `f`. -/
@[simp] theorem coeff_weightDerivation (w : G →+ R) (f : R[G]) (g : G) :
    (weightDerivation w f).coeff g = w g * f.coeff g := coeff_weightLinearMap w f g

/-- The weight derivation sends the monomial `single g r` to `single g (w g * r)`. -/
@[simp] theorem weightDerivation_single (w : G →+ R) (g : G) (r : R) :
    weightDerivation w (single g r) = single g (w g * r) := weightLinearMap_single w g r

/-- Any two weight derivations commute, since both are diagonal in the monomial basis. -/
theorem commute_weightDerivation (w v : G →+ R) :
    Commute (weightDerivation w : Module.End R R[G]) (weightDerivation v : Module.End R R[G]) :=
  LinearMap.ext fun f ↦ by
    ext g; simp only [mul_apply_eq_comp, Derivation.coeFn_coe, coeff_weightDerivation]; ring

end AddMonoidAlgebra

namespace FreeMonoid

variable {I A : Type*} [AddCommMonoid A] (α : I → A)

/-- The sum of the weights `α` along a word in `FreeMonoid I`. -/
def weightSum (w : FreeMonoid I) : A := (FreeMonoid.lift (Multiplicative.ofAdd ∘ α) w).toAdd

/-- The weight sum of the empty word is zero. -/
@[simp] theorem weightSum_one : weightSum α (1 : FreeMonoid I) = 0 := by simp [weightSum]

/-- Prepending a letter adds its weight to the weight sum. -/
theorem weightSum_of_mul (i : I) (w : FreeMonoid I) :
    weightSum α (.of i * w) = α i + weightSum α w := by simp [weightSum]

/-- The weight sum of a single-letter word is its weight `α i`. -/
@[simp] theorem weightSum_of (i : I) : weightSum α (.of i) = α i := by simp [weightSum]

/-- The weight sum is additive under word concatenation. -/
@[simp] theorem weightSum_mul (w w' : FreeMonoid I) :
    weightSum α (w * w') = weightSum α w + weightSum α w' := by simp [weightSum]

/-- An additive monoid homomorphism commutes with taking the weight sum along a word. -/
theorem map_weightSum {B : Type*} [AddCommMonoid B] (f : A →+ B) (w : FreeMonoid I) :
    f (weightSum α w) = weightSum (fun i => f (α i)) w :=
  FreeMonoid.inductionOn' w (by simp) fun i w ih => by simp [ih]

end FreeMonoid

namespace MonoidAlgebra

section Monoid

variable {R G : Type*} [CommSemiring R] [Monoid G]

/-- The linear endomorphism of the monoid algebra `R[G]` attached to an additive character
`w : G →* Multiplicative R`, scaling each monomial `single g r` by `(w g).toAdd`. -/
noncomputable def weightLinearMap (w : G →* Multiplicative R) : R[G] →ₗ[R] R[G] where
  toFun f := ofCoeff ((fun g => (w g).toAdd) • f.coeff)
  map_add' f f' := by ext; simp
  map_smul' r f := by ext; simp [mul_left_comm]

/-- The coefficient of `g` in `MonoidAlgebra.weightLinearMap w f` is `(w g).toAdd` times that of
`f`. -/
@[simp] theorem coeff_weightLinearMap (w : G →* Multiplicative R) (f : R[G]) (g : G) :
    (weightLinearMap w f).coeff g = (w g).toAdd * f.coeff g := (rfl)

/-- `MonoidAlgebra.weightLinearMap` scales the monomial `single g r` by `(w g).toAdd`. -/
@[simp] theorem weightLinearMap_single (w : G →* Multiplicative R) (g : G) (r : R) :
    weightLinearMap w (single g r) = single g ((w g).toAdd * r) := by
  classical
  ext h; simp only [coeff_weightLinearMap, coeff_single, Finsupp.single_apply]
  split_ifs with hgh <;> simp [hgh]

/-- `MonoidAlgebra.weightLinearMap` kills `1`. -/
@[simp] theorem weightLinearMap_one (w : G →* Multiplicative R) :
    weightLinearMap w (1 : R[G]) = 0 := by
  rw [one_def, weightLinearMap_single, map_one, toAdd_one, zero_mul, single_zero]

/-- `MonoidAlgebra.weightLinearMap` satisfies the noncommutative Leibniz rule for multiplication on
`R[G]`. -/
theorem weightLinearMap_mul (w : G →* Multiplicative R) (a b : R[G]) :
    weightLinearMap w (a * b) = weightLinearMap w a * b + a * weightLinearMap w b := by
  induction a using induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
  | single g r =>
    induction b using induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [mul_add, map_add, hb, hb']; abel
    | single h s =>
      simp only [single_mul_single, weightLinearMap_single, map_mul, toAdd_mul, ← single_add]
      congr 1; ring

/-- Any two `MonoidAlgebra.weightLinearMap` operators commute, since both are diagonal in the
monomial basis. -/
theorem commute_weightLinearMap (w v : G →* Multiplicative R) :
    Commute (weightLinearMap w : Module.End R R[G]) (weightLinearMap v : Module.End R R[G]) :=
  LinearMap.ext fun f ↦ by ext g; simp only [mul_apply_eq_comp, coeff_weightLinearMap]; ring

end Monoid

section FreeMonoid

variable {R I : Type*} [CommSemiring R] (α : I → R)

/-- The weight operator on `R[FreeMonoid I]` attached to a family of letter weights `α : I → R`,
scaling each basis word `w` by `FreeMonoid.weightSum α w`. -/
noncomputable def wordWeightLinearMap : R[FreeMonoid I] →ₗ[R] R[FreeMonoid I] :=
  weightLinearMap (FreeMonoid.lift (Multiplicative.ofAdd ∘ α))

/-- The coefficient of `w` in `MonoidAlgebra.wordWeightLinearMap α f` is `FreeMonoid.weightSum α w`
times that of `f`. -/
@[simp] theorem coeff_wordWeightLinearMap (f : R[FreeMonoid I]) (w : FreeMonoid I) :
    (wordWeightLinearMap α f).coeff w = FreeMonoid.weightSum α w * f.coeff w :=
  coeff_weightLinearMap _ f w

/-- `MonoidAlgebra.wordWeightLinearMap` scales the monomial `single w r` by
`FreeMonoid.weightSum α w`. -/
@[simp] theorem wordWeightLinearMap_single (w : FreeMonoid I) (r : R) :
    wordWeightLinearMap α (single w r) = single w (FreeMonoid.weightSum α w * r) :=
  weightLinearMap_single _ w r

/-- `MonoidAlgebra.wordWeightLinearMap` kills `1`. -/
@[simp] theorem wordWeightLinearMap_one : wordWeightLinearMap α (1 : R[FreeMonoid I]) = 0 :=
  weightLinearMap_one _

/-- `MonoidAlgebra.wordWeightLinearMap` satisfies the noncommutative Leibniz rule for
multiplication on `R[FreeMonoid I]`. -/
theorem wordWeightLinearMap_mul (a b : R[FreeMonoid I]) :
    wordWeightLinearMap α (a * b) = wordWeightLinearMap α a * b + a * wordWeightLinearMap α b :=
  weightLinearMap_mul _ a b

end FreeMonoid

end MonoidAlgebra
