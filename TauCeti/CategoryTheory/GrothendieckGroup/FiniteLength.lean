/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Basis
import TauCeti.CategoryTheory.Filtration.FiniteFlag.JordanHolder

/-!
# The Grothendieck group of an abelian category of finite length

Let `A` be an essentially small abelian category in which every object is Noetherian and Artinian,
so that every object has a composition series. The Jordan–Hölder multiplicity `[X : S]` of an
object `S` in `X` (`CategoryTheory.jordanHolderMultiplicity`) is additive on short exact sequences
(`CategoryTheory.jordanHolderMultiplicity_eq_add_of_shortExact`), so it descends to a homomorphism
`AbelianK0 A →+ ℤ`, the Jordan–Hölder coordinate of `S`.

Let `Θ : ι → A` be a family of simple objects, pairwise nonisomorphic, such that every simple object
is isomorphic to some `Θ i`. The Jordan–Hölder coordinates of the `Θ i` separate their classes, and
every object has a composition series with factors isomorphic to members of the family, so the
classes `[Θ i]` form a basis of `AbelianK0 A` whose coordinates are the multiplicities. When `ι` is
finite, `(simpleClassBasis Θ _ _).equivFun` is the resulting isomorphism `AbelianK0 A ≃ (ι → ℤ)`,
sending `[Θ i]` to the `i`-th standard basis vector and the class of `X` to its multiplicities
`([X : Θ i])ᵢ`. This is the abelian-category form of the simple-class basis of the Grothendieck
group of finitely generated modules over an Artinian ring (`TauCeti.simpleClassBasis`).

## Main definitions

* `TauCeti.AbelianK0.jordanHolderCoordinate S`: the homomorphism `AbelianK0 A →+ ℤ` sending the
  class of `X` to the multiplicity `[X : S]`.
* `TauCeti.AbelianK0.simpleClassBasis Θ hnoniso hexhaustive`: the basis of `AbelianK0 A` given by
  the classes of a family of representatives of the simple objects.

## Main results

* `TauCeti.AbelianK0.linearIndependent_of_simple`: the classes of pairwise nonisomorphic simple
  objects are linearly independent.
* `TauCeti.AbelianK0.span_range_of_eq_top`: the classes of representatives of all simple objects
  span `AbelianK0 A`.
* `TauCeti.AbelianK0.simpleClassBasis_repr_of_self`: the basis sends `[Θ i]` to the `i`-th
  standard basis vector.
* `TauCeti.AbelianK0.simpleClassBasis_repr_of`: the coordinates of the class of `X` in the basis are
  its Jordan–Hölder multiplicities.

## References

* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, Section 6.
* Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. **166** (2007),
  Example 5.5, where `K₀` of a finite-length heart with `n` simple objects is `ℤⁿ`.
-/

public section

namespace TauCeti.AbelianK0

open CategoryTheory

universe w v u

variable {A : Type u} [Category.{v} A] [Abelian A] [EssentiallySmall.{w} A]
  [∀ X : A, IsNoetherianObject X] [∀ X : A, IsArtinianObject X]

/-! ### Jordan–Hölder coordinates -/

/-- The **Jordan–Hölder coordinate** of an object `S`: the homomorphism `AbelianK0 A →+ ℤ` sending
the class of `X` to the multiplicity `[X : S]` of `S` in `X`. It vanishes unless `S` is simple
(`jordanHolderCoordinate_eq_zero_of_not_simple`). -/
noncomputable def jordanHolderCoordinate (S : A) : AbelianK0.{w} A →+ ℤ :=
  lift
    { obj X := jordanHolderMultiplicity X S
      map_shortExact _ hS := by exact_mod_cast jordanHolderMultiplicity_eq_add_of_shortExact hS S }

/-- The Jordan–Hölder coordinate of `S` on the class of `X` is the multiplicity `[X : S]`. -/
@[simp]
theorem jordanHolderCoordinate_of (S X : A) :
    jordanHolderCoordinate.{w} S (of X) = jordanHolderMultiplicity X S :=
  lift_of _ X

/-- The Jordan–Hölder coordinate of an object that is not simple is zero. -/
theorem jordanHolderCoordinate_eq_zero_of_not_simple {S : A} (hS : ¬ Simple S) :
    jordanHolderCoordinate.{w} S = 0 :=
  hom_ext fun X ↦ by
    rw [jordanHolderCoordinate_of, jordanHolderMultiplicity_eq_zero_of_not_simple X hS,
      Nat.cast_zero, zero_apply]

/-- A simple object has Jordan–Hölder coordinate one on its own class. -/
theorem jordanHolderCoordinate_of_self (S : A) [Simple S] :
    jordanHolderCoordinate.{w} S (of S) = 1 := by
  rw [jordanHolderCoordinate_of, jordanHolderMultiplicity_self, Nat.cast_one]

/-- The Jordan–Hölder coordinate of `S` vanishes on the class of a simple object that is not
isomorphic to `S`. -/
theorem jordanHolderCoordinate_of_eq_zero_of_isEmpty_iso {S X : A} [Simple X]
    (h : IsEmpty (X ≅ S)) : jordanHolderCoordinate.{w} S (of X) = 0 := by
  rw [jordanHolderCoordinate_of, jordanHolderMultiplicity_eq_zero_of_simple_of_isEmpty_iso h,
    Nat.cast_zero]

/-! ### The basis of simple classes -/

variable {ι : Type*} (Θ : ι → A)

/-- **Pairwise nonisomorphic simple objects have linearly independent classes** in `AbelianK0 A`:
the Jordan–Hölder coordinates of the `Θ i` form the dual family. -/
theorem linearIndependent_of_simple [∀ i, Simple (Θ i)]
    (hnoniso : Pairwise fun i j ↦ IsEmpty (Θ i ≅ Θ j)) :
    LinearIndependent ℤ fun i ↦ (of (Θ i) : AbelianK0.{w} A) :=
  LinearIndependent.of_pairwise_dual_eq_zero_one _
    (fun i ↦ (jordanHolderCoordinate (Θ i)).toIntLinearMap)
    (fun _ _ hij ↦ jordanHolderCoordinate_of_eq_zero_of_isEmpty_iso (hnoniso hij.symm))
    fun i ↦ jordanHolderCoordinate_of_self (Θ i)

omit [EssentiallySmall.{w} A] in
/-- If every simple object is isomorphic to some `Θ i`, then every object has a finite flag whose
factors are isomorphic to members of the family: the factors of a composition series. -/
private theorem hasFiniteFlag_isoClosure_ofObj
    (hexhaustive : ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ Θ i)) (X : A) :
    (ExactStructure.abelian A).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X :=
  ExactStructure.hasFiniteFlag_of_isNoetherianObject_of_isArtinianObject X fun Y hY ↦
    (hexhaustive Y hY).elim fun i ⟨e⟩ ↦ ⟨Θ i, ⟨i⟩, ⟨e⟩⟩

/-- **The classes of representatives of the simple objects span `AbelianK0 A`**: every object has a
composition series, whose factors are simple, so its class is a sum of classes `[Θ i]`. This is
`TauCeti.ExactK0.span_eq_top_of_hasFiniteFlag`, transported along `AbelianK0.toExactK0`. -/
theorem span_range_of_eq_top (hexhaustive : ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ Θ i)) :
    Submodule.span ℤ (Set.range fun i ↦ (of (Θ i) : AbelianK0.{w} A)) = ⊤ := by
  have h := congrArg (Submodule.map (toExactK0 A).symm.toIntLinearEquiv.toLinearMap)
    (ExactK0.span_eq_top_of_hasFiniteFlag (hasFiniteFlag_isoClosure_ofObj Θ hexhaustive))
  simpa [Submodule.map_span, ← Set.range_comp, Function.comp_def] using h

variable [∀ i, Simple (Θ i)] (hnoniso : Pairwise fun i j ↦ IsEmpty (Θ i ≅ Θ j))
  (hexhaustive : ∀ X : A, Simple X → ∃ i, Nonempty (X ≅ Θ i))

/-- **The simple-class basis of `AbelianK0 A`.** For a family `Θ` of pairwise nonisomorphic simple
objects representing every simple object, the classes `[Θ i]` form a basis of the Grothendieck
group. Its coordinates are the Jordan–Hölder multiplicities (`simpleClassBasis_repr_of`). -/
noncomputable def simpleClassBasis : Module.Basis ι ℤ (AbelianK0.{w} A) :=
  .mk (linearIndependent_of_simple Θ hnoniso) (span_range_of_eq_top Θ hexhaustive).ge

/-- The basis vector of `simpleClassBasis` at `i` is the class of `Θ i`. -/
@[simp]
theorem simpleClassBasis_apply (i : ι) : simpleClassBasis Θ hnoniso hexhaustive i = of (Θ i) :=
  Module.Basis.mk_apply _ _ i

/-- The simple-class basis sends the class of `Θ i` to the `i`-th standard basis vector. -/
@[simp]
theorem simpleClassBasis_repr_of_self (i : ι) :
    (simpleClassBasis Θ hnoniso hexhaustive).repr (of (Θ i)) = Finsupp.single i 1 := by
  rw [← simpleClassBasis_apply Θ hnoniso hexhaustive i, Module.Basis.repr_self]

/-- The coordinate at `i` in `simpleClassBasis` is the Jordan–Hölder coordinate of `Θ i`; on the
class of an object it is a multiplicity (`simpleClassBasis_repr_of`). -/
theorem simpleClassBasis_repr_apply (x : AbelianK0.{w} A) (i : ι) :
    (simpleClassBasis Θ hnoniso hexhaustive).repr x i = jordanHolderCoordinate (Θ i) x := by
  classical
  refine (simpleClassBasis Θ hnoniso hexhaustive).repr_apply_eq
    (fun x i ↦ jordanHolderCoordinate (Θ i) x) (fun x y ↦ funext fun i ↦ map_add _ x y)
    (fun c x ↦ funext fun i ↦ map_zsmul _ c x) (fun j ↦ funext fun k ↦ ?_) x i
  rw [simpleClassBasis_apply, Finsupp.single_apply]
  by_cases hkj : k = j
  · subst hkj
    rw [ite_eq_left rfl, jordanHolderCoordinate_of_self]
  · rw [ite_eq_right hkj, jordanHolderCoordinate_of_eq_zero_of_isEmpty_iso (hnoniso (Ne.symm hkj))]

/-- **The coordinates of a class in the simple-class basis are its Jordan–Hölder multiplicities**:
the coordinate of `[X]` at `i` is the number `[X : Θ i]` of composition factors of `X` isomorphic
to `Θ i`. -/
@[simp]
theorem simpleClassBasis_repr_of (X : A) (i : ι) :
    (simpleClassBasis Θ hnoniso hexhaustive).repr (of X) i = jordanHolderMultiplicity X (Θ i) := by
  rw [simpleClassBasis_repr_apply, jordanHolderCoordinate_of]

end TauCeti.AbelianK0
