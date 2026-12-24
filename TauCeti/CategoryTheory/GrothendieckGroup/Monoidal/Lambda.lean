/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
public import TauCeti.RingTheory.LambdaRing.Basic

/-!
# Pre-λ structures on split `K₀`

Let `C` be a symmetric monoidal additive category, so that its split Grothendieck group
`TauCeti.SplitK0 C` is a commutative ring. Suppose that every object `X` has classes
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

The exterior powers of finitely generated projective modules and of vector bundles are of this form,
with `l n X = [⋀ⁿ X]`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §3.1, for the extension of the total exterior
  power from bundles to virtual bundles.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society, 2013, Chapter II, §4.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory PowerSeries

namespace TauCeti.SplitK0

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C] [EssentiallySmall.{w} C]

section

variable (l : ℕ → C → SplitK0.{w} C)
  (l_iso : ∀ n ⦃X Y : C⦄, (X ≅ Y) → l n X = l n Y) (l_zero : ∀ X, l 0 X = 1)
  (l_one : ∀ X, l 1 X = of X)
  (l_biprod : ∀ n (X Y : C),
    l n (X ⊞ Y) = ∑ p ∈ Finset.antidiagonal n, l p.1 X * l p.2 Y)

include l_zero in
private theorem isUnit_mk_of_zero_eq_one (X : C) : IsUnit (PowerSeries.mk fun n ↦ l n X) :=
  isUnit_iff_constantCoeff.2 <| by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, l_zero]; exact isUnit_one

/-- The series `∑ₙ (l n X) tⁿ`, as a biproduct-additive invariant with values in the units of
`K₀⟦t⟧`, written additively. -/
private def seriesInvariant : AdditiveInvariant C (Additive (SplitK0.{w} C)⟦X⟧ˣ) where
  obj X := Additive.ofMul (isUnit_mk_of_zero_eq_one l l_zero X).unit
  map_iso X Y e := congrArg Additive.ofMul <| Units.ext <| PowerSeries.ext fun n ↦ by
    simp only [IsUnit.unit_spec, coeff_mk, l_iso n e]
  map_biprod X Y := by
    rw [← ofMul_mul]
    refine congrArg Additive.ofMul <| Units.ext <| PowerSeries.ext fun n ↦ ?_
    simp only [IsUnit.unit_spec, Units.val_mul, coeff_mul, coeff_mk, l_biprod]

/-- The extension of `X ↦ ∑ₙ (l n X) tⁿ` to virtual classes. -/
private def totalHom : Multiplicative (SplitK0.{w} C) →* (SplitK0.{w} C)⟦X⟧ :=
  (Units.coeHom _).comp
    (AddMonoidHom.toMultiplicativeLeft (lift (seriesInvariant l l_iso l_zero l_biprod)))

private theorem totalHom_of (X : C) :
    totalHom l l_iso l_zero l_biprod (.ofAdd (of X)) = PowerSeries.mk fun n ↦ l n X := by
  simp [totalHom, seriesInvariant]

private theorem constantCoeff_totalHom (x : Multiplicative (SplitK0.{w} C)) :
    constantCoeff (totalHom l l_iso l_zero l_biprod x) = 1 := by
  -- The constant coefficient is a homomorphism, trivial on generators.
  have h : (constantCoeff.toMonoidHom.comp
      (totalHom l l_iso l_zero l_biprod)).toAdditiveRight = 0 :=
    hom_ext fun X ↦ by simp [totalHom_of, ← coeff_zero_eq_constantCoeff_apply, l_zero]
  exact congrArg Additive.toMul (DFunLike.congr_fun h x.toAdd)

include l_one in
private theorem coeff_one_totalHom (x : Multiplicative (SplitK0.{w} C)) :
    coeff 1 (totalHom l l_iso l_zero l_biprod x) = x.toAdd := by
  -- Both sides are additive in `x`, since the series have constant coefficient `1`.
  let c : SplitK0.{w} C →+ SplitK0.{w} C :=
    AddMonoidHom.mk' (fun x ↦ coeff 1 (totalHom l l_iso l_zero l_biprod (.ofAdd x))) fun a b ↦ by
      rw [ofAdd_add, map_mul, coeff_one_mul, constantCoeff_totalHom, constantCoeff_totalHom,
        mul_one, mul_one, add_comm]
  have hc : c = AddMonoidHom.id _ := hom_ext fun X ↦ by simp [c, totalHom_of, l_one]
  exact DFunLike.congr_fun hc x.toAdd

/-- **The pre-λ structure on split `K₀` with prescribed operations on objects.** If the classes
`l n X` depend only on the isomorphism class of `X`, are `1` and `[X]` for `n = 0` and `n = 1`, and
satisfy the sum formula on biproducts, then they are the values `λⁿ [X]` of a pre-λ structure. -/
def preLambda : PreLambdaStructure (SplitK0.{w} C) :=
  PreLambdaStructure.ofTotalHom (totalHom l l_iso l_zero l_biprod)
    (constantCoeff_totalHom l l_iso l_zero l_biprod)
    (coeff_one_totalHom l l_iso l_zero l_one l_biprod)

/-- The operations of `TauCeti.SplitK0.preLambda` on the class of an object are the prescribed
ones. -/
@[simp]
theorem preLambda_lambda_of (n : ℕ) (X : C) :
    (preLambda l l_iso l_zero l_one l_biprod).lambda n (of X) = l n X := by
  simp [preLambda, totalHom_of]

/-- `TauCeti.SplitK0.preLambda` is the only pre-λ structure with the prescribed operations on the
classes of objects. -/
theorem eq_preLambda {Λ : PreLambdaStructure (SplitK0.{w} C)}
    (h : ∀ n (X : C), Λ.lambda n (of X) = l n X) :
    Λ = preLambda l l_iso l_zero l_one l_biprod := by
  refine PreLambdaStructure.ext_of_closure closure_range_of ?_
  rintro _ ⟨X, rfl⟩
  ext n
  simp [h]

end

end TauCeti.SplitK0
