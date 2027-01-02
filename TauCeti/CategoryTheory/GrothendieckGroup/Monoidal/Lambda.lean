/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Exact
public import TauCeti.RingTheory.LambdaRing.Basic

/-!
# Pre-λ structures on split and exact `K₀`

Let `C` be a braided monoidal preadditive category with binary biproducts, whose tensor product is
additive in each factor, so that its split Grothendieck group `TauCeti.SplitK0 C` is a commutative
ring. Suppose that every object `X` has classes
`l 0 X = 1`, `l 1 X = [X]`, `l 2 X`, … in `SplitK0 C`, depending only on the isomorphism class of
`X`, with the sum formula

```text
l n (X ⊞ Y) = ∑ i + j = n, l i X * l j Y.
```

The series `∑ₙ (l n X) tⁿ` have constant coefficient `1` and turn biproducts into products. They
therefore extend to a homomorphism from the additive group of `SplitK0 C` to the units of the power
series ring, whose coefficients are the operations of the pre-λ structure
`TauCeti.SplitK0.preLambda`. It is the only pre-λ structure with `λⁿ [X] = l n X`
(`TauCeti.SplitK0.eq_preLambda`).

If `C` carries an exact structure `E` with biexact tensor product, the same holds for the exact
Grothendieck ring `TauCeti.ExactK0 E`, provided that the sum formula holds for the outer terms and
the middle term of every conflation: this gives `TauCeti.ExactK0.preLambda`.

The exterior powers of finitely generated projective modules and of vector bundles are of this form,
with `l n X = [⋀ⁿ X]`. So are the exterior powers of representations on finitely generated
projective modules, for the exact structure, as the exterior powers of an extension are filtered
with graded pieces the tensor products of exterior powers of its outer terms.

## Main definitions

* `TauCeti.SplitK0.preLambda`: the pre-λ structure on split `K₀` with prescribed operations on the
  classes of objects.
* `TauCeti.ExactK0.preLambda`: the same for exact `K₀`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §3.1, for the extension of the total exterior
  power from bundles to virtual bundles.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter II, §4.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory PowerSeries

namespace TauCeti

universe w v u

section UnitSeries

variable {A : Type*} [CommRing A]

/-- A power series with constant coefficient `1`, as an element of the additively written group of
units of `A⟦t⟧`. -/
private def unitSeries (a : ℕ → A) (ha : a 0 = 1) : Additive A⟦X⟧ˣ :=
  .ofMul <| IsUnit.unit (a := PowerSeries.mk a) <|
    isUnit_iff_constantCoeff.2 <| by simp [← coeff_zero_eq_constantCoeff_apply, ha]

private theorem unitSeries_eq_add {a b c : ℕ → A} (ha : a 0 = 1) (hb : b 0 = 1) (hc : c 0 = 1)
    (h : ∀ n, c n = ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) :
    unitSeries c hc = unitSeries a ha + unitSeries b hb := by
  rw [unitSeries, unitSeries, unitSeries, ← ofMul_mul]
  refine congrArg Additive.ofMul <| Units.ext <| PowerSeries.ext fun n ↦ ?_
  simp only [IsUnit.unit_spec, Units.val_mul, coeff_mul, coeff_mk, h]

/-- The total operation given by an additive map to the units of `A⟦t⟧`. -/
private def totalHomOfUnits (f : A →+ Additive A⟦X⟧ˣ) : Multiplicative A →* A⟦X⟧ :=
  (Units.coeHom _).comp (AddMonoidHom.toMultiplicativeLeft f)

private theorem totalHomOfUnits_eq_mk {f : A →+ Additive A⟦X⟧ˣ} {x : A} {a : ℕ → A} {ha : a 0 = 1}
    (h : f x = unitSeries a ha) : totalHomOfUnits f (.ofAdd x) = PowerSeries.mk a := by
  simp [totalHomOfUnits, h, unitSeries]

/-- The pre-λ structure given by an additive map to the units of `A⟦t⟧` whose values on a generating
family are series with constant coefficient `1` and linear coefficient the argument. -/
private def preLambdaOfUnits (f : A →+ Additive A⟦X⟧ˣ) {ι : Type*} {x : ι → A}
    (hx : AddSubgroup.closure (Set.range x) = ⊤) (l : ℕ → ι → A) (l_zero : ∀ i, l 0 i = 1)
    (l_one : ∀ i, l 1 i = x i) (hf : ∀ i, f (x i) = unitSeries (l · i) (l_zero i)) :
    PreLambdaStructure A :=
  .ofTotalHomOfClosure (totalHomOfUnits f) hx
    (Set.forall_mem_range.2 fun i ↦ by
      simp [totalHomOfUnits_eq_mk (hf i), ← coeff_zero_eq_constantCoeff_apply, l_zero])
    (Set.forall_mem_range.2 fun i ↦ by simp [totalHomOfUnits_eq_mk (hf i), l_one])

private theorem preLambdaOfUnits_lambda (f : A →+ Additive A⟦X⟧ˣ) {ι : Type*} {x : ι → A}
    (hx : AddSubgroup.closure (Set.range x) = ⊤) (l : ℕ → ι → A) (l_zero : ∀ i, l 0 i = 1)
    (l_one : ∀ i, l 1 i = x i) (hf : ∀ i, f (x i) = unitSeries (l · i) (l_zero i)) (n : ℕ) (i : ι) :
    (preLambdaOfUnits f hx l l_zero l_one hf).lambda n (x i) = l n i := by
  simp [preLambdaOfUnits, totalHomOfUnits_eq_mk (hf i)]

end UnitSeries

namespace SplitK0

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C] [EssentiallySmall.{w} C]
  (l : ℕ → C → SplitK0.{w} C)
  (l_iso : ∀ n ⦃X Y : C⦄, (X ≅ Y) → l n X = l n Y) (l_zero : ∀ X, l 0 X = 1)
  (l_one : ∀ X, l 1 X = of X)
  (l_biprod : ∀ n (X Y : C),
    l n (X ⊞ Y) = ∑ p ∈ Finset.antidiagonal n, l p.1 X * l p.2 Y)

/-- **The pre-λ structure on split `K₀` with prescribed operations on objects.** If the classes
`l n X` depend only on the isomorphism class of `X`, are `1` and `[X]` for `n = 0` and `n = 1`, and
satisfy the sum formula on biproducts, then they are the values `λⁿ [X]` of a pre-λ structure. -/
def preLambda : PreLambdaStructure (SplitK0.{w} C) :=
  preLambdaOfUnits
    (lift
      { obj X := unitSeries (l · X) (l_zero X)
        map_iso _ _ e := by simp only [l_iso _ e]
        map_biprod _ _ := unitSeries_eq_add _ _ _ fun n ↦ l_biprod n _ _ })
    closure_range_of l l_zero l_one fun _ ↦ lift_of _ _

/-- The operations of `TauCeti.SplitK0.preLambda` on the class of an object are the prescribed
ones. -/
@[simp]
theorem preLambda_lambda_of (n : ℕ) (X : C) :
    (preLambda l l_iso l_zero l_one l_biprod).lambda n (of X) = l n X :=
  preLambdaOfUnits_lambda _ _ _ _ _ _ n X

/-- `TauCeti.SplitK0.preLambda` is the only pre-λ structure with the prescribed operations on the
classes of objects. -/
theorem eq_preLambda {Λ : PreLambdaStructure (SplitK0.{w} C)}
    (h : ∀ n (X : C), Λ.lambda n (of X) = l n X) :
    Λ = preLambda l l_iso l_zero l_one l_biprod := by
  refine PreLambdaStructure.ext_of_closure closure_range_of ?_
  rintro _ ⟨X, rfl⟩
  ext n
  simp [h]

end SplitK0

namespace ExactK0

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [EssentiallySmall.{w} C]
  {E : ExactStructure C} [E.IsMonoidal]
  (l : ℕ → C → ExactK0.{w} E) (l_zero : ∀ X, l 0 X = 1) (l_one : ∀ X, l 1 X = of X)
  (l_conflation : ∀ n ⦃S : ShortComplex C⦄, E.Conflation S →
    l n S.X₂ = ∑ p ∈ Finset.antidiagonal n, l p.1 S.X₁ * l p.2 S.X₃)

/-- **The pre-λ structure on exact `K₀` with prescribed operations on objects.** If the classes
`l n X` are `1` and `[X]` for `n = 0` and `n = 1`, and satisfy the sum formula on conflations, then
they are the values `λⁿ [X]` of a pre-λ structure. -/
def preLambda : PreLambdaStructure (ExactK0.{w} E) :=
  preLambdaOfUnits
    (lift
      { obj X := unitSeries (l · X) (l_zero X)
        map_conflation _ hS := unitSeries_eq_add _ _ _ fun n ↦ l_conflation n hS })
    closure_range_of l l_zero l_one fun _ ↦ lift_of _ _

/-- The operations of `TauCeti.ExactK0.preLambda` on the class of an object are the prescribed
ones. -/
@[simp]
theorem preLambda_lambda_of (n : ℕ) (X : C) :
    (preLambda l l_zero l_one l_conflation).lambda n (of X) = l n X :=
  preLambdaOfUnits_lambda _ _ _ _ _ _ n X

/-- `TauCeti.ExactK0.preLambda` is the only pre-λ structure with the prescribed operations on the
classes of objects. -/
theorem eq_preLambda {Λ : PreLambdaStructure (ExactK0.{w} E)}
    (h : ∀ n (X : C), Λ.lambda n (of X) = l n X) :
    Λ = preLambda l l_zero l_one l_conflation := by
  refine PreLambdaStructure.ext_of_closure closure_range_of ?_
  rintro _ ⟨X, rfl⟩
  ext n
  simp [h]

end ExactK0

end TauCeti
