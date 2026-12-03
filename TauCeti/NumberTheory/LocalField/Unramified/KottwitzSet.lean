/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedConj
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius

/-!
# The Kottwitz set `B(G)` over `Breve E`

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, and `σ = TauCeti.MaxUnramifiedCompletion.frobenius E` its arithmetic Frobenius. For an
affine group `G = Spec H` over `E`, the **Kottwitz set** `B(G)` is the quotient
`TauCeti.MaxUnramifiedCompletion.KottwitzSet E H` of `G(Breve E) = WithConv (H →ₐ[E] Breve E)` by
`σ`-twisted conjugation `b ↦ g * b * (AlgHom.mapValue σ g)⁻¹`.

For the split multiplicative group `𝔾ₘ = Spec E[T;T⁻¹]`, Laurent evaluation identifies
`KottwitzSet E E[T;T⁻¹]` with the `σ`-conjugacy classes of `(Breve E)ˣ`. Since `σ` preserves the
canonical valuation of `Breve E` (`TauCeti.MaxUnramifiedCompletion.frobenius_valuation_eq`) and
`Breve E` has the same value group as `E`, the normalized valuation extends from `Eˣ` to a
`σ`-invariant homomorphism `breveUnitValuation : (Breve E)ˣ →* Multiplicative ℤ` and descends to
the slope map `KottwitzSet E E[T;T⁻¹] → ℤ`, sending `1` to `0` and any uniformizer of `E` to `1`.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.KottwitzSet`: the Kottwitz set `B(G)` of `σ`-conjugacy classes
  in `WithConv (H →ₐ[E] Breve E)` for `σ = frobenius E`.
* `TauCeti.MaxUnramifiedCompletion.breveValueGroupIsoInt`: the order-monoid isomorphism
  `ValueGroupWithZero (Breve E) ≃*o ℤᵐ⁰` induced by that of `E`.
* `TauCeti.MaxUnramifiedCompletion.breveUnitValuation`: the normalized valuation on `(Breve E)ˣ`
  extending `TauCeti.normalizedValuation E`.
* `TauCeti.MaxUnramifiedCompletion.breveGmValuation`: the descent of `breveUnitValuation` to the
  `σ`-conjugacy classes of `(Breve E)ˣ`.
* `TauCeti.MaxUnramifiedCompletion.kottwitzGmValuation`: the corresponding `ℤ`-valued slope map on
  `KottwitzSet E E[T;T⁻¹]`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §1.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition III.2.1 and §III.2.2.
-/

public section
noncomputable section

open WithConv MonoidHom ValuativeRel IsNonarchimedeanLocalField
open scoped LaurentPolynomial WithZero

namespace TauCeti.MaxUnramifiedCompletion

/-- **The Kottwitz set `B(G)`** of an affine group `G = Spec H` over a nonarchimedean local field
`E`: the set of `σ`-conjugacy classes in `G(Breve E)`, where `σ = frobenius E` is the arithmetic
Frobenius on `Breve E`. -/
abbrev KottwitzSet (E H : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Semiring H] [HopfAlgebra E H] : Type _ :=
  TwistedConjClasses (G := WithConv (H →ₐ[E] Breve E))
    (AlgHom.mapValue (H := H) (frobenius E : Breve E →ₐ[E] Breve E))

variable (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- Since `Breve E` has the same value group as `E`, its value group with zero identifies with
`ℤᵐ⁰`. -/
def breveValueGroupIsoInt : ValueGroupWithZero (Breve E) ≃*o ℤᵐ⁰ :=
  (ValuativeExtension.valueGroupWithZeroOrderMonoidIsoOfSurjective
    (mapValueGroupWithZero_breve_surjective (E := E))).symm.trans (valueGroupWithZeroIsoInt E)

/-- The normalized valuation on `(Breve E)ˣ`, extending `TauCeti.normalizedValuation E` so that
every uniformizer of `E` has value `Multiplicative.ofAdd 1`. -/
def breveUnitValuation : (Breve E)ˣ →* Multiplicative ℤ :=
  invMonoidHom.comp
    ((((Units.mapEquiv (breveValueGroupIsoInt E).toMulEquiv).trans
      WithZero.unitsWithZeroEquiv).toMonoidHom).comp
        (Units.map (valuation (Breve E)).toMonoidWithZeroHom.toMonoidHom))

theorem toAdd_breveUnitValuation_eq_neg_log (u : (Breve E)ˣ) :
    (breveUnitValuation E u).toAdd =
      -WithZero.log (breveValueGroupIsoInt E (valuation (Breve E) (u : Breve E))) := by
  simp [breveUnitValuation, ← WithZero.toAdd_unzero_eq_log]

/-- The valuation on `(Breve E)ˣ` restricts to `TauCeti.normalizedValuation E` on `Eˣ`. -/
@[simp]
theorem breveUnitValuation_algebraMap (u : Eˣ) :
    breveUnitValuation E (Units.map (algebraMap E (Breve E) : E →* Breve E) u) =
      normalizedValuation E u := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_breveUnitValuation_eq_neg_log, toAdd_normalizedValuation_eq_neg_log]
  simp [breveValueGroupIsoInt, ← ValuativeExtension.mapValueGroupWithZero_valuation]

/-- Arithmetic Frobenius `frobenius E` preserves `breveUnitValuation`. -/
@[simp]
theorem breveUnitValuation_frobenius (u : (Breve E)ˣ) :
    breveUnitValuation E (Units.map (frobenius E : Breve E →* Breve E) u) =
      breveUnitValuation E u := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_breveUnitValuation_eq_neg_log, toAdd_breveUnitValuation_eq_neg_log]
  simp

/-- A uniformizer of `E` has `breveUnitValuation` equal to `Multiplicative.ofAdd 1`. -/
theorem breveUnitValuation_algebraMap_of_isUniformizer {π : Eˣ} (hπ : IsUniformizer E π) :
    breveUnitValuation E (Units.map (algebraMap E (Breve E) : E →* Breve E) π) =
      Multiplicative.ofAdd 1 := by
  rw [breveUnitValuation_algebraMap, (isUniformizer_def π).mp hπ]

/-- `breveUnitValuation` descends uniquely to the `σ`-conjugacy classes of `(Breve E)ˣ`. -/
def breveGmValuation :
    (Units.map ((frobenius E : Breve E →ₐ[E] Breve E) : Breve E →* Breve E)).TwistedConjClasses →
      ℤ :=
  TwistedConjClasses.lift (Units.map ((frobenius E : Breve E →ₐ[E] Breve E) : Breve E →* Breve E))
    (fun u ↦ (breveUnitValuation E u).toAdd) fun g b ↦ by
      simp [show ((frobenius E : Breve E →ₐ[E] Breve E) : Breve E →* Breve E) =
        (frobenius E : Breve E →* Breve E) from rfl]

@[simp]
theorem breveGmValuation_mk (u : (Breve E)ˣ) :
    breveGmValuation E (TwistedConjClasses.mk _ u) = (breveUnitValuation E u).toAdd :=
  TwistedConjClasses.lift_mk _ _ _ u

theorem breveGmValuation_one :
    breveGmValuation E (TwistedConjClasses.mk _ 1) = 0 := by
  simp

/-- The slope map `KottwitzSet E E[T;T⁻¹] → ℤ` induced by the discrete valuation of `Breve E`. -/
def kottwitzGmValuation (q : KottwitzSet E E[T;T⁻¹]) : ℤ :=
  breveGmValuation E
    (TauCeti.MultiplicativeGroup.twistedConjClassesEquiv (R := E)
      (frobenius E : Breve E →ₐ[E] Breve E) q)

@[simp]
theorem kottwitzGmValuation_mk_laurentEval (u : (Breve E)ˣ) :
    kottwitzGmValuation E
        (TwistedConjClasses.mk _ (toConv (TauCeti.laurentEval (R := E) u))) =
      (breveUnitValuation E u).toAdd := by
  rw [kottwitzGmValuation,
    TauCeti.MultiplicativeGroup.twistedConjClassesEquiv_mk_toConv_laurentEval,
    breveGmValuation_mk]

/-- A uniformizer of `E` represents a class in `KottwitzSet E E[T;T⁻¹]` of slope `1`. -/
theorem kottwitzGmValuation_mk_laurentEval_uniformizer {π : Eˣ} (hπ : IsUniformizer E π) :
    kottwitzGmValuation E
        (TwistedConjClasses.mk _ (toConv (TauCeti.laurentEval (R := E)
          (Units.map (algebraMap E (Breve E) : E →* Breve E) π)))) = 1 := by
  simp [breveUnitValuation_algebraMap_of_isUniformizer E hπ]

/-- The class of a uniformizer of `E` in `KottwitzSet E E[T;T⁻¹]` differs from the trivial
class `1`. -/
theorem mk_laurentEval_uniformizer_ne_one {π : Eˣ} (hπ : IsUniformizer E π) :
    (TwistedConjClasses.mk _
        (toConv (TauCeti.laurentEval (R := E)
          (Units.map (algebraMap E (Breve E) : E →* Breve E) π))) :
        KottwitzSet E E[T;T⁻¹]) ≠
      TwistedConjClasses.mk _ 1 := by
  intro h
  have hval := congrArg (kottwitzGmValuation E) h
  rw [kottwitzGmValuation_mk_laurentEval_uniformizer E hπ] at hval
  have h1 : (1 : WithConv (E[T;T⁻¹] →ₐ[E] Breve E)) =
      toConv (TauCeti.laurentEval (R := E) (1 : (Breve E)ˣ)) := by
    rw [← TauCeti.MultiplicativeGroup.pointsMulEquiv_symm_apply, map_one]
  rw [h1, kottwitzGmValuation_mk_laurentEval] at hval
  simp at hval

end TauCeti.MaxUnramifiedCompletion
